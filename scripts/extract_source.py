#!/usr/bin/env python3
"""Extract the *Œuvres mathématiques d'Évariste Galois* (1897; Project Gutenberg #40213) into
data/oeuvres.json.

Usage: python scripts/extract_source.py path/to/40213-t.tex

Reads the Distributed Proofreaders LaTeX source and writes, for each of Galois's eight pieces
(and Picard's introduction), its sections with their text. Footnotes are inlined as
[Note: …] with their attribution, e.g. "(A. Ch.)" for Auguste Chevalier or "(J. Liouville.)".
Galois's tagged statements (Théorème, Lemme, Problème) are also listed separately, with the
original page numbers. Mathematics stays as TeX; the transcribers' \\DPtypo corrections are
applied, and the Project Gutenberg header and licence are left out.
"""
import json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

PIECES = [  # (id, words that identify the heading)
    ('fractions', 'FRACTIONS CONTINUES'),
    ('analyse', 'QUELQUES POINTS'),
    ('annonce', 'RÉSOLUTION ALGÉBRIQUE'),
    ('numeriques', 'ÉQUATIONS NUMÉRIQUES'),
    ('nombres', 'THÉORIE DES NOMBRES'),
    ('lettre', 'Chevalier'),
    ('memoire', 'RÉSOLUBILITÉ'),
    ('primitives', 'PRIMITIVES'),
]


def braced(s: str, i: int):
    """s[i] == '{'; return (content, index after the closing brace)."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '{':
            depth += 1
        elif s[j] == '}':
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
    raise ValueError('unbalanced braces at %d' % i)


def sub_macro(s: str, name: str, nargs: int, fn) -> str:
    out, i = [], 0
    pat = re.compile('\\\\' + name + r'(?![A-Za-z])\s*')
    while True:
        m = pat.search(s, i)
        if not m:
            out.append(s[i:]); break
        out.append(s[i:m.start()])
        j, args = m.end(), []
        try:
            for _ in range(nargs):
                while j < len(s) and s[j] in ' \n':
                    j += 1
                a, j = braced(s, j)
                args.append(a)
        except (ValueError, IndexError):
            out.append(s[m.start():m.end()]); i = m.end(); continue
        out.append(fn(*args))
        i = j
    return ''.join(out)


def clean(t: str) -> str:
    t = re.sub(r'(?m)^%% -----File: \d+\.png---Folio ([^-]+)-+\s*$', r'@@P\1@@', t)
    t = re.sub(r'(?m)(?<!\\)%.*$', '', t)
    t = sub_macro(t, 'DPtypo', 2, lambda a, b: b)
    t = sub_macro(t, 'Annot', 1, lambda a: a)
    t = sub_macro(t, 'Title', 1, lambda a: '*' + a + '*')
    for m in ('emph', 'textit', 'itshape'):
        t = sub_macro(t, m, 1, lambda a: '*' + a + '*')
    t = sub_macro(t, 'textbf', 1, lambda a: '**' + a + '**')
    t = sub_macro(t, 'textsc', 1, lambda a: a)
    t = sub_macro(t, 'Label', 1, lambda a: '')
    t = sub_macro(t, 'Par', 1, lambda a: '**' + a + '**')
    t = sub_macro(t, 'Date', 2, lambda a, b: '\n\n' + b + ' ' + a + '\n\n')
    for k, v in {'primo': '1°', 'secundo': '2°', 'tertio': '3°', 'quarto': '4°', 'quinto': '5°',
                 'OE': 'Œ', 'oe': 'œ', 'ieme': 'ᵉ', 'S': '§'}.items():
        sep = ' ' if k in ('primo', 'secundo', 'tertio', 'quarto', 'quinto') else ''
        t = re.sub('\\\\' + k + r'(?![A-Za-z])\s?', v + sep, t)
    t = re.sub(r'\\Introduction\b', '', t)
    t = re.sub(r'\{(Œ|œ)\}', r'\1', t)
    for m in ('medskip', 'bigskip', 'smallskip', 'noindent', 'phantomsection', 'centering',
              'protect', 'newpage', 'clearpage', 'normalfont', 'small', 'footnotesize'):
        t = re.sub('\\\\' + m + r'(?![A-Za-z])\s*', '', t)
    t = re.sub(r'\\begin\{(center|flushright|minipage)\}(\{[^}]*\})?|\\end\{(center|flushright|minipage)\}', '', t)
    t = t.replace('--', '–').replace("''", '”').replace('``', '“')
    t = re.sub(r'(?<!\\)~', ' ', t)
    return t


def paragraphs(t: str) -> str:
    paras = [' '.join(p.split()) for p in re.split(r'\n\s*\n', t)]
    return '\n\n'.join(p for p in paras if p)


def main() -> int:
    src = Path(sys.argv[1]).read_text(encoding='utf-8')
    lines = src.split('\n')
    start = next(i for i, l in enumerate(lines) if l.strip() == '\\Introduction' and i > 500)
    end = next(i for i, l in enumerate(lines) if l.startswith('\\begin{PGtext}') and i > 3000)
    body = '\n'.join(lines[start:end])
    body = re.sub(r'(?m)^%% -----File: \d+\.png---Folio ([^-]+)-+\s*$', r'@@P\1@@', body)

    # footnotes: \footnotemark … \footnotetext{…} pairs (in order), and inline \footnote{…}
    texts = []
    body = sub_macro(body, 'footnotetext', 1, lambda a: texts.append(a) or '')
    it = iter(texts)
    body = re.sub(r'\\footnotemark(\[[^\]]*\])?', lambda m: ' @@NOTE@@' + str(len(texts)), body)
    out, k = [], 0
    for part in re.split(r'( @@NOTE@@\d+)', body):
        if part.startswith(' @@NOTE@@'):
            out.append(' [Note: ' + ' '.join(texts[k].split()) + ']' if k < len(texts) else ''); k += 1
        else:
            out.append(part)
    body = ''.join(out)
    body = sub_macro(body, 'footnote', 1, lambda a: ' [Note: ' + ' '.join(a.split()) + ']')

    # structure
    heads = []
    for m in re.finditer(r'\\(Chapter|Article|Letter|Section|Subsection)\b', body):
        kind, j = m.group(1), m.end()
        nargs = {'Chapter': 2, 'Article': 3, 'Letter': 1, 'Section': 2, 'Subsection': 1}[kind]
        args = []
        for _ in range(nargs):
            while body[j] in ' \n':
                j += 1
            a, j = braced(body, j)
            args.append(a)
        heads.append((m.start(), j, kind, args))

    intro = body[:heads[0][0]] if heads else body
    out = dict(source='Œuvres mathématiques d\'Évariste Galois, publiées sous les auspices de la Société '
                      'mathématique de France, avec une introduction par M. Émile Picard, Gauthier-Villars, '
                      'Paris, 1897. Project Gutenberg eBook #40213.',
               introduction=None, pieces=[], statements=[])
    page = ['?']

    def finish(t):
        pages = re.findall(r'@@P([^@]+)@@', t)
        first = page[0]
        if pages:
            page[0] = pages[-1].strip()
        c = paragraphs(clean(re.sub(r'@@P[^@]+@@', '', t)))
        return c, first

    def pg_track(t):
        pages = re.findall(r'@@P([^@]+)@@', t)
        if pages:
            page[0] = pages[-1].strip()

    pg_track(intro)
    out['introduction'] = paragraphs(clean(re.sub(r'@@P[^@]+@@', '', intro)))
    cur_piece, cur_sec = None, None
    for k, (s, e, kind, args) in enumerate(heads):
        nxt = heads[k + 1][0] if k + 1 < len(heads) else len(body)
        seg = body[e:nxt]
        # pages up to here
        if kind == 'Chapter':
            pg_track(seg); continue
        title = ' '.join(clean(' '.join(args)).split())
        title = re.sub(r'\s*\[Note:.*', '', title).strip(' .')
        start_page = page[0]
        m = re.match(r'\s*\[Note: (.*?)\]\s*$', clean(' '.join(args)).replace('\n', ' '), re.S)
        text_raw = seg
        if kind in ('Article', 'Letter'):
            pid = next((p for p, key in PIECES if key in title), title)
            note = re.search(r'\[Note: (.*)\]', ' '.join(clean(' '.join(args)).split()))
            cur_piece = dict(id=pid, title=title, page=start_page, note=note.group(1) if note else None, sections=[])
            out['pieces'].append(cur_piece)
            heading = ''
        else:
            heading = title
        # statements
        for sm in re.finditer(r'\\begin\{(Theoreme|Lemme|Probleme|Thm)\}(\[[^\]]*\])?(.*?)\\end\{\1\}', seg, re.S):
            before = seg[:sm.start()]
            pg_here = re.findall(r'@@P([^@]+)@@', before)
            label = (clean(sm.group(2)[1:-1]).strip() if sm.group(2) else None) or None
            stext = paragraphs(clean(re.sub(r'@@P[^@]+@@', '', sm.group(3))))
            if label and '[Note:' in label:  # a footnote attached to the heading, not a label
                stext = re.sub(r'^\.\]\s*', '', stext) + '\n\n' + label.strip(' .') + ']'
                label = None
            out['statements'].append(dict(
                piece=cur_piece['id'], section=heading or None,
                kind={'Theoreme': 'Théorème', 'Lemme': 'Lemme', 'Probleme': 'Problème', 'Thm': 'Théorème (cité)'}[sm.group(1)],
                label=label, text=stext,
                page=(pg_here[-1].strip() if pg_here else start_page)))
        seg2 = re.sub(r'\\begin\{(Theoreme|Lemme|Probleme|Thm)\}(\[([^\]]*)\])?',
                      lambda mm: '\n\n**' + {'Theoreme': 'Théorème', 'Lemme': 'Lemme', 'Probleme': 'Problème', 'Thm': 'Théorème'}[mm.group(1)]
                      + ((' ' + mm.group(3).strip()) if mm.group(3) and 'Note' not in mm.group(3) and 'footnote' not in mm.group(3) else '') + '.** ', seg)
        seg2 = re.sub(r'\\end\{(Theoreme|Lemme|Probleme|Thm)\}', '\n\n', seg2)
        seg2 = re.sub(r'\\begin\{Demonstration\}', '\n\n*Démonstration.* ', seg2)
        seg2 = re.sub(r'\\end\{Demonstration\}', '\n\n', seg2)
        text, first = finish(seg2)
        cur_piece['sections'].append(dict(heading=heading or None, page=first, text=text))
    Path(ROOT / 'data').mkdir(exist_ok=True)
    (ROOT / 'data' / 'oeuvres.json').write_text(json.dumps(out, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
    sys.stdout.reconfigure(encoding='utf-8')
    for p in out['pieces']:
        print(p['id'], p['page'], '|', p['title'][:60], '|', len(p['sections']), 'sections,',
              sum(len(s['text']) for s in p['sections']), 'chars')
    print(len(out['statements']), 'tagged statements')
    return 0


if __name__ == '__main__':
    sys.exit(main())
