#!/usr/bin/env python3
"""Move line citations of a document from one revision of it to another, through the diff.

A citation `<label>:<range>` (for example `LangRef 23.1.3:4045-4060`, or a list
`LangRef 23.1.3:100-104,230`) names lines of the document at the old revision. This script maps
each cited line to the new revision with `diff` (the two files are given as paths) and classifies
the citation:

  unchanged   every cited line is kept and no line is inserted inside the range: re-cite only;
  format      the only differences inside the range are Markdown fences (``` against :::),
              which do not change the text: re-cite only;
  changed     some cited lines are rewritten, or lines are inserted inside the range: a review
              point, the new range covers the rewritten text;
  moved       the cited lines are deleted where they were, but the same text occurs elsewhere in
              the new file: re-cite to the new place;
  gone        every cited line is deleted and the text occurs nowhere in the new file.

Usage:
  langref_recite.py map  OLD NEW RANGE...          print the new range of each old range
  langref_recite.py scan OLD NEW --label L [--new-label L2] [--root R] [--short] PATH...
                                                   find `L:<range>` in the files under PATH and
                                                   print one tab-separated row per range:
                                                   file:line, citation, kind (full, or short
                                                   for a bare `:n` with --short), status, old
                                                   range, new range, new citation, changed hunks,
                                                   hunks that append text right after the range
  langref_recite.py rewrite OLD NEW --label L --new-label L2 FILE...
                                                   print, for each FILE, the rewritten text on
                                                   stdout (unchanged/format/moved citations only;
                                                   the others are left as they are and listed on
                                                   stderr); it never writes the files
  langref_recite.py check OLD NEW --label L --new-label L2 [--short] BEFORE AFTER
                                                   pair the citations of BEFORE (a file citing
                                                   OLD as L) with those of AFTER (the same file
                                                   re-cited, line for line) and print one row per
                                                   re-cited range: file:line, the two citations,
                                                   `same` or `DIFFERS` (the cited lines of OLD
                                                   against those of NEW, fences, blank lines and
                                                   anchors aside), and the quote test before and
                                                   after (`found`, `nf`: a quotation near the
                                                   citation not in the cited lines, `-`: none);
                                                   exit status 1 on a DIFFERS or on a quotation
                                                   found before and not after

Standard library only; run it with `python3 -I`. Needs `diff` on the PATH.
"""
import argparse
import os
import re
import subprocess
import sys

HUNK = re.compile(r'^(\d+)(?:,(\d+))?([acd])(\d+)(?:,(\d+))?$')
LABEL = re.compile(r'^\s*\([^()\s]+\)=\s*$')
FENCE = re.compile(r'^(\s*)(?:`{3,}|:{3,})(\{[^}]*\})?\s*$')


def norm_fence(line):
    """A fence line in either Markdown form (``` or :::) normalised to one form."""
    m = FENCE.match(line)
    return f'{m[1]}:::{m[2] or ""}' if m else line


class LineMap:
    """The line correspondence between two revisions of a file, from `diff` (normal format)."""

    def __init__(self, old_path, new_path):
        self.old = open(old_path, encoding='utf-8').read().split('\n')
        self.new = open(new_path, encoding='utf-8').read().split('\n')
        out = subprocess.run(['diff', old_path, new_path], capture_output=True, text=True).stdout
        # hunks: (old_start, old_end, new_start, new_end), 1-based inclusive; an empty side has
        # end = start - 1 and start = the line after which the other side sits, plus one.
        self.hunks = []
        for line in out.split('\n'):
            m = HUNK.match(line)
            if not m:
                continue
            a1, a2, op, b1, b2 = int(m[1]), int(m[2] or m[1]), m[3], int(m[4]), int(m[5] or m[4])
            if op == 'a':      # lines added after old line a1
                self.hunks.append((a1 + 1, a1, b1, b2))
            elif op == 'd':    # old lines deleted; new side after new line b1
                self.hunks.append((a1, a2, b1 + 1, b1))
            else:
                self.hunks.append((a1, a2, b1, b2))
        self.cosmetic = [self._cosmetic(h) for h in self.hunks]
        # fwd[i] = new line of kept old line i (1-based), None if i is in a hunk
        self.fwd = [None] * (len(self.old) + 2)
        oi, ni = 1, 1
        for (a1, a2, b1, b2) in self.hunks + [(len(self.old) + 1, len(self.old), 0, 0)]:
            while oi < a1:
                self.fwd[oi] = ni
                oi += 1
                ni += 1
            oi = a2 + 1
            ni = b2 + 1
        self.old_counts = {}
        for l in self.old:
            t = _squash(l)
            self.old_counts[t] = self.old_counts.get(t, 0) + 1

    def _cosmetic(self, h):
        """A hunk that only changes fences, blank lines or MyST labels `(name)=` (anchors)."""
        a1, a2, b1, b2 = h

        def text(ls):
            return [_squash(l) for l in ls if l.strip() and not LABEL.match(l)]
        return text(self.old[a1 - 1:a2]) == text(self.new[b1 - 1:b2])

    def meaningful(self, text):
        """A line that identifies its passage: not blank, and not one of the lines (headings
        such as `##### Semantics:`, fences) that occur three times or more in the old file."""
        t = _squash(text)
        return bool(t) and self.old_counts.get(t, 0) < 3

    def hunks_in(self, a, b):
        """Hunks that touch old lines a..b, or insert lines strictly inside them."""
        res = []
        for i, (a1, a2, b1, b2) in enumerate(self.hunks):
            if a2 >= a1:                       # replaces or deletes old lines a1..a2
                if a1 <= b and a2 >= a:
                    res.append(i)
            elif a < a1 <= b:                  # pure insertion before old line a1, inside (a, b]
                res.append(i)
        return res

    def appended(self, a, b):
        """Non-cosmetic hunks that insert text right after old line b (or after the blank lines
        that follow it): the cited lines are unchanged, but their passage gained text."""
        end = b
        while end < len(self.old) and not self.old[end].strip():
            end += 1
        return [i for i, (a1, a2, b1, b2) in enumerate(self.hunks)
                if a2 < a1 and b < a1 <= end + 1 and not self.cosmetic[i]]

    def map_range(self, a, b):
        """(status, new_a, new_b, hunk indices) for the old range a..b."""
        if a < 1 or b > len(self.old) or a > b:
            return ('out-of-range', None, None, [])
        hs = self.hunks_in(a, b)
        real = [i for i in hs if not self.cosmetic[i]]
        na, nb = self._edge(a, 'start'), self._edge(b, 'end')
        if not hs:
            return ('unchanged', na, nb, [])
        if not real:
            return ('format', na, nb, hs)
        kept = [i for i in range(a, b + 1)
                if self.fwd[i] is not None and self.meaningful(self.old[i - 1])]
        if not kept:
            hit = self.find_text(a, b)
            if hit:
                return ('moved', hit[0], hit[1], real)
            replaced = any(self.meaningful(l) for i in real
                           for l in self.new[self.hunks[i][2] - 1:self.hunks[i][3]])
            if not replaced:
                return ('gone', na, nb, real)
        return ('changed', na, nb, real)

    def _edge(self, i, side):
        """The new line for old line i; for a line inside a hunk, the edge of the hunk's new side."""
        if self.fwd[i] is not None:
            return self.fwd[i]
        for (a1, a2, b1, b2) in self.hunks:
            if a1 <= i <= a2:
                if b2 < b1:                    # deleted: the line after which it stood
                    return b1 - 1 if side == 'end' else b1
                return b1 if side == 'start' else b2
        return None

    def find_text(self, a, b):
        """The new range holding the text of old lines a..b (whitespace-insensitive), if unique."""
        lines = [_squash(l) for l in self.old[a - 1:b] if l.strip()]
        if not any(self.meaningful(l) for l in self.old[a - 1:b]):
            return None
        if not lines:
            return None
        key = '\n'.join(lines)
        nonblank = [(j + 1, _squash(l)) for j, l in enumerate(self.new) if l.strip()]
        texts = [t for _, t in nonblank]
        hits = [k for k in range(len(texts) - len(lines) + 1) if texts[k:k + len(lines)] == lines]
        if len(hits) != 1:
            return None
        k = hits[0]
        return (nonblank[k][0], nonblank[k + len(lines) - 1][0])


def _squash(s):
    return re.sub(r'\s+', ' ', norm_fence(s)).strip()


def parse_ranges(spec):
    out = []
    for part in spec.split(','):
        part = part.strip()
        if not part:
            continue
        m = re.fullmatch(r'(\d+)(?:[-–](\d+))?', part)
        if m:
            out.append((int(m[1]), int(m[2] or m[1])))
    return out


def fmt(a, b):
    return f'{a}' if a == b else f'{a}-{b}'


RANGES = r'(\d+(?:[-–]\d+)?(?:,\s?(?=\d{3})\d+(?:[-–]\d+)?)*)'
# Any `<source>:<line>` citation, to find which source a bare `:n` continues.
# A label of LangRef at any revision (`LangRef 23.1.3`, `LangRef c46feed`) counts, so that a bare
# `:n` after a citation of another revision is not taken for one of the label's.
ANY_CITE = re.compile(r'(?:[\w./-]+\.(?:md|rst|txt|cpp|cc|h|hpp|lean|td|tex|ll|c|py|java|sml|thy|v|ml|rs|go)'
                      r'|\bLR|\bLangRef [0-9a-f][\w.]*|\bQCC):\d')
# A source file named in code marks (`llvm/lib/Support/APFloat.cpp`, `LLVM2Lean/IR/Sem/Float.lean`):
# the bare `:n` after it are that file's lines, even without a `:n` of its own.
NAMED_FILE = re.compile(r'`[\w./-]+\.(?:md|rst|txt|cpp|cc|h|hpp|lean|td|tex|ll|c|py)`')
SHORT = re.compile(r'(?:(?<=[\s(`,;\[])|^):' + RANGES + r'(?![\w.])', re.M)


def cite_regex(label):
    """The label followed by `:<ranges>`; a space of the label may be a line break followed by a
    comment marker, as in a wrapped Lean comment."""
    parts = [re.escape(w) for w in label.split(' ')]
    return re.compile(r'(?<![\w.])' + r'\s+(?:(?:--|//+|\*|#)\s*)?'.join(parts) + ':' + RANGES)


def find_citations(text, rx, short):
    """(offset, matched text, ranges spec, kind) for each citation of the label in text; with
    `short`, also each bare `:n` whose nearest preceding `<source>:n` citation (within 800
    characters) is one of the label's."""
    full = [(m.start(), m.end(), m[0], m[1]) for m in rx.finditer(text)]
    out = [(a, t, r, 'full') for a, _, t, r in full]
    if short:
        spans = [(a, e) for a, e, _, _ in full]
        others = [m.start() for rx_other in (ANY_CITE, NAMED_FILE) for m in rx_other.finditer(text)
                  if not any(a <= m.start() < e for a, e in spans)]
        for m in SHORT.finditer(text):
            if any(a <= m.start() < e for a, e in spans):
                continue
            prev_full = max((e for a, e in spans if e <= m.start()), default=None)
            prev_other = max((o for o in others if o < m.start()), default=None)
            if prev_full is None or m.start() - prev_full > 800:
                continue
            if prev_other is not None and prev_other > prev_full:
                continue
            out.append((m.start(), m[0], m[1], 'short'))
    return sorted(out)


def iter_files(paths):
    for p in paths:
        if os.path.isfile(p):
            yield p
            continue
        for root, dirs, files in os.walk(p):
            dirs[:] = sorted(d for d in dirs if d not in ('.lake', '.work', '.git'))
            for f in sorted(files):
                if f.endswith(('.md', '.lean', '.tex', '.txt', '.py')):
                    yield os.path.join(root, f)


def describe(lm, hs):
    return ' '.join(f'@{lm.hunks[i][0]}' for i in hs)


def cmd_map(args):
    lm = LineMap(args.old, args.new)
    for spec in args.ranges:
        for a, b in parse_ranges(spec):
            st, na, nb, hs = lm.map_range(a, b)
            app = describe(lm, lm.appended(a, b))
            print(f'{fmt(a, b)}\t{st}\t{fmt(na, nb) if na else "-"}\t{describe(lm, hs)}'
                  + (f'\ttext appended after: {app}' if app else ''))


def cmd_scan(args):
    lm = LineMap(args.old, args.new)
    rx = cite_regex(args.label)
    new_label = args.new_label or args.label
    for path in iter_files(args.paths):
        rel = os.path.relpath(path, args.root) if args.root else path
        text = open(path, encoding='utf-8', errors='replace').read()
        for off, cited, spec, kind in find_citations(text, rx, args.short):
            n = text.count('\n', 0, off) + 1
            for a, b in parse_ranges(spec):
                st, na, nb, hs = lm.map_range(a, b)
                new = f'{new_label}:{fmt(na, nb)}' if na and st != 'gone' else '-'
                if kind == 'short':
                    new = f':{fmt(na, nb)}' if na and st != 'gone' else '-'
                print('\t'.join([f'{rel}:{n}', ' '.join(cited.split()), kind, st, fmt(a, b),
                                 fmt(na, nb) if na else '-', new, describe(lm, hs),
                                 describe(lm, lm.appended(a, b))]))


def rewrite_text(lm, label, new_label, text, short, where=''):
    """The text with its unchanged, format-only and moved citations of `label` re-cited as
    `new_label`, and the list of those left as they are (`where:line`, citation, reason). A bare
    `:n` is re-cited only with the full citation it continues."""
    rx = cite_regex(label)
    old_words, new_words = label.split(' '), new_label.split(' ')

    def relabel(prefix):
        if len(old_words) != len(new_words):
            return new_label + ':'
        for o, n in zip(old_words, new_words):
            prefix = prefix.replace(o, n, 1)
        return prefix

    pieces, last, left = [], 0, []
    full_moved = False         # whether the full citation a bare `:n` continues was re-cited
    for off, cited, spec, kind in find_citations(text, rx, short):
        at = f'{where}:{text.count(chr(10), 0, off) + 1}'
        if kind == 'short' and not full_moved:
            left.append((at, cited, 'after a citation left as is'))
            continue
        parts = []
        for a, b in parse_ranges(spec):
            st, na, nb, hs = lm.map_range(a, b)
            if st not in ('unchanged', 'format', 'moved'):
                left.append((at, ' '.join(cited.split()), st))
                parts = None
                break
            parts.append(fmt(na, nb))
        if kind == 'full':
            full_moved = parts is not None
        if parts is None:
            continue
        prefix = cited[:len(cited) - len(spec)]
        sep = ', ' if ', ' in spec else ','
        new = (prefix if kind == 'short' else relabel(prefix)) + sep.join(parts)
        pieces.append(text[last:off])
        pieces.append(new)
        last = off + len(cited)
    pieces.append(text[last:])
    return ''.join(pieces), left


def cmd_rewrite(args):
    lm = LineMap(args.old, args.new)
    for path in args.files:
        text, left = rewrite_text(lm, args.label, args.new_label,
                                  open(path, encoding='utf-8').read(), args.short, path)
        for at, cited, why in left:
            print(f'{at}\t{cited}\t{why}\tleft as is', file=sys.stderr)
        sys.stdout.write(text)


QUOTE = re.compile(r'"([^"\n]{8,}?)"|“([^”]{8,}?)”')
COMMENT_LEAD = re.compile(r'\n[ \t]*(?:--+|/-+|-/|//+|;+|#+|\*+|\|)?[ \t]*')


def _plain(s):
    """Text without Markdown roles, links, code marks and emphasis, lower case, one space between
    words: a quotation in a comment and the cited lines compare on it."""
    s = re.sub(r'\{\w+\}`([^`<]*?)\s*<[^>]*>`', r'\1', s)     # {ref}`text <target>`
    s = re.sub(r'\{\w+\}`([^`]*)`', r'\1', s)                 # {ref}`target`
    s = re.sub(r'\[([^\]]*)\]\([^)]*\)', r'\1', s)            # [text](url)
    s = s.replace('’', "'").replace('‘', "'").replace('“', '"').replace('”', '"')
    s = re.sub(r'[`*\\]', '', s)
    return re.sub(r'\s+', ' ', s).strip().lower()


def quote_test(text, start, end, cited):
    """`found` if a quotation near the citation at text[start:end] occurs in the cited lines,
    `nf` if there are quotations and none occurs, `-` if there is none. "Near" is the same
    paragraph, 600 characters before to 300 after, with comment markers removed at line starts;
    a quotation with an ellipsis must have each piece in the cited lines."""
    lo, hi = max(0, start - 600), min(len(text), end + 300)
    p = text.rfind('\n\n', lo, start)
    lo = p + 2 if p >= 0 else lo
    p = text.find('\n\n', end, hi)
    hi = p if p >= 0 else hi
    window = COMMENT_LEAD.sub(' ', text[lo:hi])
    body = _plain(cited)
    quotes = [q[0] or q[1] for q in QUOTE.finditer(window)]
    if not quotes:
        return '-'
    for q in quotes:
        pieces = [x.strip(' ,.;:') for x in re.split(r'…|\.\.\.', _plain(q))]
        pieces = [x for x in pieces if len(x) >= 6]
        if pieces and all(x in body for x in pieces):
            return 'found'
    return 'nf'


def check_texts(lm, label, new_label, before, after, short, where=''):
    """Rows (`where:line`, old range, new range, same, quote test before>after, bad) for every
    citation of `label` in `before` that `after`, the same text line for line, cites as
    `new_label`; and the lines whose citations differ in number."""
    rx_old, rx_new = cite_regex(label), cite_regex(new_label)

    def cites(text):
        by_line = {}
        for lab, rx in (('old', rx_old), ('new', rx_new)):
            for off, cited, spec, kind in find_citations(text, rx, short):
                by_line.setdefault(text.count('\n', 0, off) + 1, []).append(
                    (off, off + len(cited), lab, spec, kind))
        return {n: sorted(v) for n, v in by_line.items()}

    def lines_of(doc, a, b):
        return [_squash(l) for l in doc[a - 1:b] if l.strip() and not LABEL.match(l)]

    cb, ca = cites(before), cites(after)
    rows, uneven = [], []
    for n in sorted(cb):
        if len(cb[n]) != len(ca.get(n, [])):
            uneven.append(f'{where}:{n}')
            continue
        for (bo, be, bl, bs, _), (ao, ae, al, aspec, _) in zip(cb[n], ca[n]):
            if bl != 'old' or al != 'new':
                continue                       # pre-existing new citation, or left as is
            for (a, b), (na, nb) in zip(parse_ranges(bs), parse_ranges(aspec)):
                same = lines_of(lm.old, a, b) == lines_of(lm.new, na, nb)
                qb = quote_test(before, bo, be, '\n'.join(lm.old[a - 1:b]))
                qa = quote_test(after, ao, ae, '\n'.join(lm.new[na - 1:nb]))
                bad = not same or (qb == 'found' and qa != 'found')
                rows.append((f'{where}:{n}', fmt(a, b), fmt(na, nb), same, f'{qb}>{qa}', bad))
    return rows, uneven


def cmd_check(args):
    lm = LineMap(args.old, args.new)
    rows, uneven = check_texts(lm, args.label, args.new_label,
                               open(args.before, encoding='utf-8').read(),
                               open(args.after, encoding='utf-8').read(), args.short, args.after)
    for at in uneven:
        print(f'{at}\tcitations differ in number on this line', file=sys.stderr)
    for at, old, new, same, q, _ in rows:
        print('\t'.join([at, old, new, 'same' if same else 'DIFFERS', q]))
    sys.exit(1 if uneven or any(r[5] for r in rows) else 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    sp = ap.add_subparsers(dest='cmd', required=True)
    p = sp.add_parser('map')
    p.add_argument('old')
    p.add_argument('new')
    p.add_argument('ranges', nargs='+')
    p.set_defaults(fn=cmd_map)
    p = sp.add_parser('scan')
    p.add_argument('old')
    p.add_argument('new')
    p.add_argument('--label', required=True)
    p.add_argument('--new-label')
    p.add_argument('--root')
    p.add_argument('--short', action='store_true',
                   help='also bare `:n` citations that continue one of the label')
    p.add_argument('paths', nargs='+')
    p.set_defaults(fn=cmd_scan)
    p = sp.add_parser('rewrite')
    p.add_argument('old')
    p.add_argument('new')
    p.add_argument('--label', required=True)
    p.add_argument('--new-label', required=True)
    p.add_argument('--short', action='store_true')
    p.add_argument('files', nargs='+')
    p.set_defaults(fn=cmd_rewrite)
    p = sp.add_parser('check')
    p.add_argument('old')
    p.add_argument('new')
    p.add_argument('--label', required=True)
    p.add_argument('--new-label', required=True)
    p.add_argument('--short', action='store_true')
    p.add_argument('before')
    p.add_argument('after')
    p.set_defaults(fn=cmd_check)
    args = ap.parse_args()
    args.fn(args)


if __name__ == '__main__':
    main()
