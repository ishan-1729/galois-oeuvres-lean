# The *Œuvres mathématiques d'Évariste Galois* in Lean 4

Galois's collected mathematical works, as published in 1897 with Émile Picard's introduction ([Project Gutenberg #40213](https://www.gutenberg.org/ebooks/40213), public domain), formalized in Lean 4 and mathlib.

Every statement Galois makes, from the 1829 paper on continued fractions to the last letter to Auguste Chevalier, is a *unit*. Each unit quotes his French verbatim, says how it is read in Lean, and gives the theorems that prove it. Where Galois is wrong, the unit says what is wrong and proves the correct statement.

## Highlights

- **Galois's theorem, both directions.** mathlib proves that an equation solvable by radicals has a solvable group. [`GaloisOeuvres/Radicaux.lean`](GaloisOeuvres/Radicaux.lean) proves the converse, which mathlib does not have: in characteristic zero, an algebraic element whose minimal polynomial has a solvable Galois group is solvable by radicals. The proof adjoins roots of unity and descends a chain of normal subgroups with cyclic quotients through Kummer extensions. The sufficiency claims of the *Mémoire* (Propositions V, VII and VIII, and the preface theorem) rest on it, and so does the solvability of every equation of degree at most four in the fragment on primitive equations.
- **The *Mémoire sur les conditions de résolubilité des équations par radicaux***: Lemmas I–IV and Propositions I–VIII, including the criterion for equations of prime degree (solvable if and only if every root is a rational function of any two of them), with the group as a subgroup of `AGL(1, p)`.
- **The letter to Chevalier**: the decomposition of a group by normal subgroups, the simplicity of `PSL(2, p)` for `p ≥ 5`, its lack of proper subgroups of index below `p`, the subgroups of index `p` for `p = 5, 7, 11`, and Galois's claim that there are none for `p > 11`. That last proof ([`GaloisOeuvres/LettreChevalierClose.lean`](GaloisOeuvres/LettreChevalierClose.lean)) does not use Dickson's classification of the subgroups of `PSL(2, q)`: it counts the elements of the preimage in `SL(2, p)` of a subgroup of index `p` over the conjugacy classes of centralizers, and the resulting equation has no solution when `p > 11`.
- ***Sur la théorie des nombres***: Galois's imaginaries (finite fields), the Frobenius, primitive elements, and the worked example modulo 7.
- **Continued fractions, analysis and numerical equations**: the theorem on reversed periods, Cauchy's mean value theorem as Galois proves it, and the corrected forms of Legendre's method.

## Status

| Status | Units |
|---|---|
| proved | 118 |
| proved (reading): Galois's words admit more than one precise reading; the formalized one is explained | 54 |
| proved (corrected): the claim as printed is false or imprecise; the correct statement is proved | 34 |
| definition | 10 |
| remark: no mathematical content to prove | 13 |
| **total** | **229**, with no `sorry` |

- Every declaration depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`, checked by `scripts/AxiomsAudit.lean`.
- The unit-by-unit map, with page numbers in the 1897 edition, is [docs/UNITS.md](docs/UNITS.md).
- No unit is left open. The units `lettre.impossible_au_dela` and `nombres.reciproque` are proved in separate files, [`LettreChevalierClose.lean`](GaloisOeuvres/LettreChevalierClose.lean) and [`TheorieNombresClose.lean`](GaloisOeuvres/TheorieNombresClose.lean), each with auxiliary files `…CloseAux*.lean`; the unit blocks name the theorems.

**Some of Galois's errors and misprints** (more in [docs/FAITHFULNESS.md](docs/FAITHFULNESS.md)):
- **The rule announced in the *Bulletin de Férussac*** (1830) for primitive equations of degree `p^ν` is false. The counterexample is the semilinear group `AΓL(1, 8)`. Galois withdraws the rule himself in the letter to Chevalier.
- **The converse claimed in *Sur la théorie des nombres*** (a solvable primitive equation of degree `p^ν` has its group in the substitutions `k ↦ (ak + b)^(p^r)`, except in degrees 9 and 25) is false for every prime `p`, already in degree `p⁴`: the group `AGL(1, p²) ≀ C₂` is primitive and solvable, is the group of an equation, and is too large. What is proved instead is a necessary condition, as Jordan completed Galois's idea: for a suitable labelling of the roots by the imaginaries, the group consists of linear substitutions `k ↦ A k + b` and contains all the translations.
- **Proposition VI of the *Mémoire*** fails as stated (adjoin a cube root of unity to `x² + x + 1`). It holds under the hypotheses of Proposition V: the radical has prime index, and the roots of unity are adjoined first.
- **Misprints**: `θ_p = θ_1` for `θ_p = θ` in Proposition V, the pairing for `p = 11` in the letter (the letter `5` appears twice and `4` not at all), and the second of Legendre's forms in the note on numerical equations.
- **Galois's footnote** in *Sur la théorie des nombres*, which offers `x² + x + 1 mod 2` as an example of roots not expressible by radicals: its roots are cube roots of unity.

## Reading a unit

```lean
/-!
## [memoire.prop8] Théorème (Proposition VIII)

*(p. 49)*

> Pour qu'une équation irréductible de degré premier soit soluble par radicaux, il *faut* et il
> *suffit* que deux quelconques des racines étant connues, les autres s'en déduisent rationnellement.

**Lean reading.** An iff, for `p` irreducible of prime degree over a field of characteristic zero
and `Ω` algebraically closed: `SolubleParRadicaux p Ω ↔ RationnellesDeDeux p Ω` …

**Status.** proved
-/
```

Each piece has its own file, and shared conventions are in [`GaloisOeuvres/Basic.lean`](GaloisOeuvres/Basic.lean):
- an *équation* is a polynomial over a field of characteristic zero, with roots in an algebraically closed field;
- *le groupe de l'équation* is the Galois group acting on the roots;
- *soluble par radicaux* means every root lies in mathlib's `solvableByRad`;
- Galois's *imaginaires* are elements of finite fields.

## Layout

```
GaloisOeuvres.lean                     root: imports every piece
GaloisOeuvres/Basic.lean               vocabulary and status conventions
GaloisOeuvres/RadicauxAux.lean         Kummer descent, embeddings of Galois groups
GaloisOeuvres/Radicaux.lean            solvable group ⇒ solvable by radicals
GaloisOeuvres/FractionsContinues.lean  Démonstration d'un théorème sur les fractions continues périodiques (1829)
GaloisOeuvres/NotesAnalyse.lean        Notes sur quelques points d'analyse (1830)
GaloisOeuvres/AnalyseMemoire.lean      Analyse d'un mémoire sur la résolution algébrique des équations (1830)
GaloisOeuvres/EquationsNumeriques.lean Note sur la résolution des équations numériques (1830)
GaloisOeuvres/TheorieNombres.lean      Sur la théorie des nombres (1830)
GaloisOeuvres/TheorieNombresClose*.lean  nombres.reciproque: refutation and corrected converse
GaloisOeuvres/LettreChevalier.lean     Lettre à Auguste Chevalier (1832)
GaloisOeuvres/LettreChevalierClose*.lean lettre.impossible_au_dela: no subgroup of index p for p > 11
GaloisOeuvres/Memoire/                 Mémoire sur les conditions de résolubilité des équations par radicaux
  Principes.lean                       preface, definitions, Lemmas I–IV
  Propositions.lean                    Propositions I–V
  DegrePremier.lean                    Propositions VI–VIII and the example
GaloisOeuvres/EquationsPrimitives.lean Des équations primitives qui sont solubles par radicaux (fragment)
data/oeuvres.json                      the text, extracted from the Gutenberg LaTeX source
docs/UNITS.md                          generated unit map
docs/FAITHFULNESS.md                   modelling choices, corrections, what is not formalized
docs/SOURCES.md                        bibliography and copyright
scripts/                               extraction, skeletons, unit map, axiom audit, checker
```

## Building

Lean v4.36.0 and mathlib v4.36.0 are pinned in `lean-toolchain` and `lakefile.toml`.

```sh
lake exe cache get                       # download prebuilt mathlib
lake build                               # every piece
lake env lean scripts/AxiomsAudit.lean   # axiom audit
python3 scripts/unit_table.py --check    # regenerate docs/UNITS.md and check statuses
```

**Memory:** every file imports all of mathlib, and `lake build` builds as many files at once as the machine has CPU threads. On a machine with many cores and less than about 32 GB of RAM, build a few modules at a time (`lake build GaloisOeuvres.Radicaux`, then `lake build GaloisOeuvres.TheorieNombres GaloisOeuvres.LettreChevalier`, …), or check one file with `python3 scripts/check.py GaloisOeuvres/TheorieNombres.lean`.

On Windows, keep the repo at a short path such as `D:\Projects\galois-oeuvres-lean`, because of the 260-character path limit.

## Contributing

Lean checks the proofs, not whether each statement says what Galois meant. If you find a misreading, please open an issue.

## License

- Lean code and documentation: [Apache License 2.0](LICENSE).
- Quotations from the 1897 text are in the public domain; see [docs/SOURCES.md](docs/SOURCES.md).
