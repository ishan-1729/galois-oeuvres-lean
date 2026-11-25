#!/usr/bin/env python3
"""Generate the Lean files of the formalization from data/oeuvres.json (run once; refuses to
overwrite). Each file gets a header quoting the bibliographic note and, for each statement Galois
tags (Théorème, Lemme, Problème), a unit block with the verbatim French text and placeholders."""
import json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FILES = {  # module path, piece id, sections (None = all), English title
    'FractionsContinues': ('fractions', None, 'A theorem on periodic continued fractions (1829)'),
    'NotesAnalyse': ('analyse', None, 'Notes on some points of analysis (1830)'),
    'AnalyseMemoire': ('annonce', None, 'Analysis of a memoir on the algebraic solution of equations (1830)'),
    'EquationsNumeriques': ('numeriques', None, 'Note on the solution of numerical equations (1830)'),
    'TheorieNombres': ('nombres', None, 'On the theory of numbers (1830)'),
    'LettreChevalier': ('lettre', None, 'Letter to Auguste Chevalier (29 May 1832)'),
    'Memoire/Principes': ('memoire', [None, 'PRINCIPES'], 'Mémoire: preface, principles, Lemmas I–IV'),
    'Memoire/Propositions': ('memoire', ['PROPOSITION I', 'PROPOSITION II', 'PROPOSITION III', 'PROPOSITION IV', 'PROPOSITION V'],
                             'Mémoire: Propositions I–V'),
    'Memoire/DegrePremier': ('memoire', ['Application aux équations irréductibles de degré premier', 'PROPOSITION VI',
                                         'PROPOSITION VII', 'PROPOSITION VIII', 'EXEMPLE DU THÉORÈME VII'],
                             'Mémoire: equations of prime degree, Propositions VI–VIII'),
    'EquationsPrimitives': ('primitives', None, 'On primitive equations solvable by radicals (fragment)'),
}

UNIT_IDS = {  # (piece, section, kind, n-th occurrence) -> unit id
}


def nice(s: str) -> str:
    """'PROPOSITION VII' -> 'Proposition VII', '§ I. DÉMONSTRATION …' -> '§ I. Démonstration …'."""
    words = s.split()
    out = []
    for i, w in enumerate(words):
        core = w.strip('.,;:')
        if re.fullmatch(r'[IVXL]+', core) or w == '§':
            out.append(w)
        else:
            out.append(w.lower() if out and any(x not in '§' for x in ' '.join(out)) and out[-1] != '§' else w.capitalize())
    s2 = ' '.join(out)
    return s2[0].upper() + s2[1:] if s2 else s2


def quote(t: str) -> str:
    t = t.replace('-/', '- /').replace('/-', '/ -')
    return '\n>\n'.join('> ' + p for p in t.split('\n\n') if p.strip())


def unit_id(st, counts):
    piece, sec, kind, label = st['piece'], st['section'] or '', st['kind'], st['label'] or ''
    roman = {'I': 1, 'II': 2, 'III': 3, 'IV': 4, 'V': 5, 'VI': 6, 'VII': 7, 'VIII': 8}
    if piece == 'memoire':
        if kind.startswith('Théorème (cité)') and not sec:
            return 'memoire.preface'
        if kind == 'Lemme' and label:
            return 'memoire.lemme' + str(roman[label.strip('. ')])
        m = re.match(r'PROPOSITION (\w+)', sec)
        if m:
            base = 'memoire.prop' + str(roman[m.group(1)])
            counts[base] = counts.get(base, 0) + 1
            return base if counts[base] == 1 else base + chr(ord('a') + counts[base] - 1)
    base = piece + '.theoreme'
    counts[base] = counts.get(base, 0) + 1
    return base if counts[base] == 1 else base + str(counts[base])


def main() -> int:
    data = json.loads((ROOT / 'data' / 'oeuvres.json').read_text(encoding='utf-8'))
    pieces = {p['id']: p for p in data['pieces']}
    counts = {}
    ids = [unit_id(st, counts) for st in data['statements']]
    for mod, (pid, secs, english) in FILES.items():
        path = ROOT / 'GaloisOeuvres' / (mod + '.lean')
        if path.exists():
            print('exists, skipping', path.name); continue
        path.parent.mkdir(parents=True, exist_ok=True)
        p = pieces[pid]
        chosen = [s for s in p['sections'] if secs is None or s['heading'] in secs]
        pages = [s['page'] for s in chosen]
        ns = 'GaloisOeuvres.' + mod.replace('/', '.')
        lines = ['import GaloisOeuvres.Basic', '',
                 '/-!', f'# {p["title"].capitalize()}', '', f'*{english}.* Pages {pages[0]}–{pages[-1]} of the 1897 edition.', '']
        if p['note'] and (secs is None or None in (secs or [])):
            lines += ['Bibliographic note of the 1846/1897 editors:', '', quote(p['note']), '']
        lines += ['Sections: ' + ', '.join((nice(s['heading']) if s['heading'] else '(opening)') + f' (p. {s["page"]})' for s in chosen) + '.',
                  'The full text of each section is in `data/oeuvres.json`.', '-/', '', f'namespace {ns}', '', 'open Polynomial', '']
        for st, uid in zip(data['statements'], ids):
            if st['piece'] != pid or (secs is not None and st['section'] not in secs):
                continue
            head = st['kind'] + (' ' + st['label'] if st['label'] else '') + (f' ({nice(st["section"])})' if st['section'] else '')
            lines += ['/-!', f'## [{uid}] {head}', '', f'*(p. {st["page"]})*', '', quote(st['text']), '',
                      '**Lean reading.** TODO', '', '**Status.** TODO', '-/', '', f'-- TODO({uid})', '']
        lines += [f'-- TODO: add a unit block for every further claim Galois makes in these sections.', '',
                  f'end {ns}', '']
        path.write_text('\n'.join(lines), encoding='utf-8')
        print('wrote', path.relative_to(ROOT))
    return 0


if __name__ == '__main__':
    sys.exit(main())
