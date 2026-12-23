"""Build only the executable in a fresh source tree, never in the proof workspace.

The timed runs used a thunk representation. These four trusted implementations
use unsafeCast and are not part of the package's checked libraries. Compiled
clients must access nodes through the constructors and destructors, not approx.
See THIRD-PARTY.md for the sources and licences.
"""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]

COIND = """unsafe def CoInd.foldImpl (x : F (CoInd F)) : CoInd F :=
  unsafeCast (Thunk.pure x)

unsafe def CoInd.unfoldImpl (x : CoInd F) : F (CoInd F) :=
  (unsafeCast x : Thunk (F (CoInd F))).get

unsafe def cofixImpl {α} (f : α → F α) (a : α) : CoInd F :=
  unsafeCast (Thunk.mk fun _ => PF.map F (cofixImpl f) (f a))

"""
HETERO = """unsafe def corecUImpl {σ : Type w} (f : σ → itreeF E R σ) (s : σ) : itree E R :=
  unsafeCast (Thunk.mk fun _ => ((f s).hmap (corecUImpl f) : itreeF E R (itree E R)))

"""


def overlay(path, anchor, definitions, names):
    text = path.read_text()
    if text.count(anchor) != 1 or 'implemented_by' in text:
        raise ValueError(f'expected the unmodified logical version of {path.name}')
    text = text.replace(anchor, definitions + anchor)
    for name in names:
        start = f'\ndef {name} '
        if text.count(start) != 1:
            raise ValueError(f'cannot locate {name}')
        text = text.replace(start, f'\n@[implemented_by {name}Impl]' + start)
    path.write_text(text)


def check_refusals(work):
    probe = work / 'probe.lean'
    anchor = '-- insert here'
    for source in (f'{anchor}\n{anchor}\ndef f ', f'{anchor}\n@[implemented_by g]\ndef f ',
                   f'{anchor}\ndef other '):
        probe.write_text(source)
        try:
            overlay(probe, anchor, '', ['f'])
        except ValueError:
            if probe.read_text() != source:
                raise ValueError('modified a rejected source')
        else:
            raise ValueError('accepted an ambiguous or incompatible runtime source')


def prepare(work):
    for file in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', *ROOT.glob('*.lean')):
        shutil.copy(ROOT / file, work)
    for lib in ('Coinductive', 'ITree', 'Corelib', 'Stdlib', 'ExtLib', 'Flocq', 'Vellvm', 'VellvmDriver'):
        shutil.copytree(ROOT / lib, work / lib)
    overlay(work / 'Coinductive/CoInd.lean', '@[ext]\ntheorem CoInd.ext', COIND,
            ['CoInd.fold', 'CoInd.unfold', 'cofix'])
    overlay(work / 'ITree/Hetero.lean', '/-- Corecursion with the state in any universe:',
            HETERO, ['corecU'])
    # Share only the dependencies already resolved by Lake, not this package's build directory.
    (work / '.lake').mkdir()
    packages = ROOT / '.lake/packages'
    if packages.exists():
        (work / '.lake/packages').symlink_to(packages, target_is_directory=True)
    overrides = ROOT / '.lake/package-overrides.json'
    if overrides.exists():
        config = json.loads(overrides.read_text())
        for pkg in config['packages']:
            if pkg['type'] == 'path':
                pkg['dir'] = str((ROOT / pkg['dir']).resolve())
        (work / '.lake/package-overrides.json').write_text(json.dumps(config))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        prepare(work)
        if sys.argv[1:] == ['--check']:
            check_refusals(work)
            print('Runtime source preparation passed; incompatible sources rejected')
        elif len(sys.argv) == 2:
            subprocess.run(['lake', 'build', 'vellvm-lean'], cwd=work, check=True)
            shutil.copy(work / '.lake/build/bin/vellvm-lean', sys.argv[1])
        else:
            sys.exit('usage: runtime.py --check | OUTPUT')
