# Sources and copyright

## The text
- *Œuvres mathématiques d'Évariste Galois*, published under the auspices of the Société mathématique de France, with an introduction by **Émile Picard**. Gauthier-Villars, Paris, 1897.
- It reprints the edition by **Joseph Liouville** in the *Journal de mathématiques pures et appliquées* (1846), with Liouville's and Auguste Chevalier's notes. Chevalier's are signed "A. Ch.".
- Digital edition: **Project Gutenberg eBook #40213**, released 11 July 2012 and updated 11 June 2021. It was produced by Andrew D. Hwang, K. F. Greiner, Paul Murray and the Online Distributed Proofreading Team at <https://www.pgdp.net>.
  - Catalogue page: <https://www.gutenberg.org/ebooks/40213>
  - Source used here: the LaTeX source, `40213-t/40213-t.tex`.

## Copyright status
| Jurisdiction | Rule | Status |
|---|---|---|
| United States | published before 1931 | public domain (published 1897) |
| India | author's life + 60 years | public domain: Galois d. 1832, Liouville d. 1882, Chevalier d. 1868, Picard d. 1941 (so since 2002) |
| EU / UK | author's life + 70 years | public domain since 2012 |

The text is in French, and no translation is used.

**How the text is used:**
- Quotations in the Lean files and in `data/oeuvres.json` reproduce the public-domain 1897 text.
- None of the Project Gutenberg licence boilerplate or trademark is reproduced.

## How the quotations were produced
`scripts/extract_source.py` reads the Gutenberg LaTeX and writes `data/oeuvres.json`. It records:
- Picard's introduction;
- each of Galois's eight pieces, with its sections and the original page numbers;
- the 18 statements Galois tags as *Théorème*, *Lemme* or *Problème*.

Clean-up applied:
- The transcribers' marked typo corrections (`\DPtypo`) are applied.
- Footnotes are inlined as `[Note: …]` with their attribution.
- Mathematics stays as TeX.

`scripts/make_skeletons.py` turns the statements into the unit blocks of the Lean files. Each further claim Galois makes is quoted verbatim from `data/oeuvres.json` in a unit of its own.
