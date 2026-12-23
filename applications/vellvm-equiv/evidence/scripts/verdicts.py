"""Project runner records to the fields used for pairing and verify the round trip.

One JSON line per program, in harness/corpus.txt order (numbered from 1).
Store the two deterministic observations and the optional samples and recorded
llubi ending. Compare output by the SHA-256 of the runner's bounded stdout;
retain its full-output digest separately where available. This omits timings,
paths, diagnostics and the output text. The OCaml verdict is recorded by the
runner; pairing does not rerun the interpreter or recompute that verdict.
"""

import gzip
import hashlib
import json
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'harness'))
import check_corpus
import run_cli as cli


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def observation(record):
    fields = ('end', 'value', 'value_low8', 'stdout_sha256', 'from_ocaml', 'lean_end')
    saved = {k: record[k] for k in fields if k in record}
    saved['output'] = digest(record['stdout'])
    return saved


def compact(keys, records):
    groups = {key: {} for key in keys}
    for record in records:
        key = record['file']
        side, mode = record['side'], record['mode']
        group = groups[key]
        if (side, mode) in group:
            raise ValueError(f'duplicate {side} {mode}: {key}')
        group[side, mode] = record
    for number, key in enumerate(keys, 1):
        group = groups[key]
        v, l = group['vellvm', 'det'], group['llvm2lean', 'det']
        data = {'program': number, 'vellvm': observation(v), 'llvm2lean': observation(l),
                'ocaml_check': v['ocaml_check']}
        if 'ocaml_source' in v:
            data['extended_ocaml'] = True
        if 'source' in v:
            data['recorded_without_dump'] = True
        if ('llubi', 'det') in group:
            data['llubi'] = group['llubi', 'det']['end']
        if l['stage'] == 'run' and l['end'] not in ('frontend', 'timeout', 'resource', 'crash'):
            samples = group.get(('llvm2lean', f'outcomes:{cli.OUTCOMES_K}'))
            if samples is None:
                raise ValueError(f'missing outcomes for {key}; rerun without --no-outcomes')
            data['samples'] = [observation(x) for x in samples['outcomes'] or []]
        yield data


def expand(keys, lines):
    for number, (key, line) in enumerate(zip(keys, lines, strict=True), 1):
        data = json.loads(line)
        if data['program'] != number:
            raise ValueError(f'wrong program index at line {number}')
        for side in ('vellvm', 'llvm2lean'):
            rec = data[side]
            yield dict(rec, file=key, side=side, mode='det', stdout=rec['output'],
                       ocaml_check=data['ocaml_check'] if side == 'vellvm' else 'na')
        if 'samples' in data:
            yield dict(file=key, side='llvm2lean', mode=f'outcomes:{cli.OUTCOMES_K}',
                       outcomes=[dict(x, stdout=x['output']) for x in data['samples']])
        if 'llubi' in data:
            yield dict(file=key, side='llubi', mode='det', end=data['llubi'])


def verify(keys, folder):
    table = (folder / 'agreement.tsv').read_bytes().decode()
    rows = cli.acc.parse_tsv(table)
    if (not table.startswith('\t'.join(cli.TABLE_COLUMNS) + '\n') or
            [row['file'] for row in rows] != keys or
            any(row['ocaml_check'] not in ('match', 'mismatch', 'na', 'ocaml-substitute')
                for row in rows)):
        raise ValueError('agreement table does not cover the manifest with OCaml verdicts')
    archive = folder / 'records.jsonl.gz'
    with gzip.open(archive, 'rt', encoding='utf-8') as lines:
        if cli.render_table(cli.pair(expand(keys, lines))) != table:
            raise ValueError('compact verdicts do not reproduce the agreement table')


def extract(keys, source, folder):
    records = cli.read_jsonl(source)
    table = cli.render_table(cli.pair(records))
    folder.mkdir()
    with gzip.GzipFile(folder / 'records.jsonl.gz', 'wb', mtime=0) as stream:
        for data in compact(keys, records):
            stream.write((json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n').encode())
    (folder / 'agreement.tsv').write_bytes(table.encode())
    verify(keys, folder)


def self_test(key):
    v = cli.base(key, 'vellvm', 'det')
    v.update(end='ret', value='i32 1', value_low8=1, ocaml_check='match')
    l = cli.base(key, 'llvm2lean', 'det')
    l.update(end='ret', stage='run', value=1, value_low8=1)
    try:
        list(compact([key], [v, l]))
    except ValueError as exc:
        if 'missing outcomes' not in str(exc):
            raise
    else:
        raise ValueError('accepted an incomplete run')
    o = dict(l, mode=f'outcomes:{cli.OUTCOMES_K}', outcomes=[l])
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'records.jsonl'
        src.write_text(''.join(json.dumps(r) + '\n' for r in (v, l, o)))
        folder = Path(tmp) / 'result'
        extract([key], src, folder)
        table = folder / 'agreement.tsv'
        table.write_text(table.read_text().replace('agree-weak', 'differ'))
        try:
            verify([key], folder)
        except ValueError as exc:
            if 'do not reproduce' not in str(exc):
                raise
        else:
            raise ValueError('accepted an altered verdict')
    print('Verdict round trip passed; altered verdict rejected')


if __name__ == '__main__':
    manifest = check_corpus.MANIFEST.read_bytes()
    errors = check_corpus.validate_manifest(manifest)
    if errors:
        sys.exit(errors[0])
    keys = manifest.decode().splitlines()
    if sys.argv[1:] == ['--self-test']:
        self_test(keys[0])
    elif len(sys.argv) == 3:
        extract(keys, Path(sys.argv[1]), Path(sys.argv[2]))
    elif len(sys.argv) == 2:
        verify(keys, Path(sys.argv[1]))
    else:
        sys.exit('usage: verdicts.py [RECORDS] DIR')
