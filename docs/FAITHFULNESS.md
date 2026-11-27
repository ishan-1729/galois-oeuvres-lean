# Faithfulness: how Galois is read

Lean checks the proofs. This file is about the other half: whether each statement says what Galois says. Every unit in `GaloisOeuvres/` quotes Galois verbatim and has a **Lean reading** paragraph. This file collects the conventions that apply throughout, every correction, and what is not formalized.

Every quotation was checked against `data/oeuvres.json` (whitespace-normalized substring match). That file is extracted from the Gutenberg LaTeX by `scripts/extract_source.py`.

## Conventions

Except where noted, these are fixed in `GaloisOeuvres/Basic.lean`.

- **Équation.** A polynomial over a field `K` of characteristic zero; its roots lie in an algebraically closed field `Ω ⊇ K`. Galois works with numbers. Characteristic zero is what his arguments use: separability, and distinct roots of unity.
- **Rationnel, adjoindre.** "Rational" means rational in the coefficients and in the quantities adjoined so far. So the base field `K` plays that role, and adjoining `r` means replacing `K` by `K⟮r⟯`. For Propositions II–V, `Memoire/Propositions.lean` (see its header) works inside a finite Galois extension `M ⊇ K` that contains the roots and the adjoined quantities, and links back to Basic's group (`groupeApres_iff`).
- **Le groupe de l'équation.** The Galois group `p.Gal`, viewed as permutations of the roots through its faithful action (`groupe`). Galois's *permutations* (arrangements) and *substitutions* both become elements of this permutation group. Where his group is a set of arrangements rather than a group (Proposition II, Scolie I), the reading says how the set is modelled.
- **Soluble par radicaux.** Every root lies in mathlib's `solvableByRad K Ω` (`SolubleParRadicaux`).
- **Imaginaires de Galois.** Elements of finite fields (`ZMod p`, `GaloisField p ν`).
- **Results "déduites de la théorie des permutations"** (the 1830 announcement, the letter, the fragment on primitive equations) are read on permutation groups. Where Galois's equation is an elliptic division or modular equation, only the group-theoretic core is formalized (see below).

## The converse of Abel–Ruffini

Galois's sufficiency claims need: *solvable group ⇒ solvable by radicals*. mathlib proves only the other direction (`isSolvable_gal_minpoly`). `GaloisOeuvres/Radicaux.lean` proves the converse (`mem_solvableByRad_of_isSolvable`), with helpers in `RadicauxAux.lean`.

The units that use it include Propositions V, VII (with `memoire.prop7.reciproque`) and VIII, the preface theorem, `annonce.degre_premier`, `lettre.epuisement`, `lettre.primitives`, `lettre.division_somme`, `nombres.suffisance` and `primitives.p2.quatrieme_degre`.

## Corrections

Each entry is a unit with status `proved (corrected)`. The Lean reading in the unit gives the details and names the counterexample theorems.

### Mémoire sur les conditions de résolubilité
| Unit | What is wrong | What is proved |
|---|---|---|
| `memoire.prop1_rationnelles` | "If all roots are rational in one of them, the group has as many permutations as the degree" fails for reducible equations: `(x−1)(x−2)`. | The statement for irreducible equations. |
| `memoire.prop2` | After Galois's erasure of "de degré `p` premier" (reported in Chevalier's note), reading `p` as the degree of the auxiliary equation gives a false statement (adjoin `2^{1/4}` to `x² − 2`). | The general statement: the group splits into `[L ∩ K(r) : K]` cosets, a number dividing `deg q`; and the original statement verbatim when `q` has prime degree. |
| `memoire.prop5_unite` | "Adjoining a `p`-th root of unity does not change the group" is false out of context (`ζ₃` and `x³ − 2`). Galois's justification through Gauss's theorem is incomplete. | The exact effect (the index divides `p − 1`), and Galois's minimality claim stated group-theoretically. |
| `memoire.prop5_suite` | The printed `θ_p = θ_1` contradicts the distinctness just asserted. | `θ_p = θ`. |
| `memoire.prop5_resolvante` | Lagrange's resolvent `R` may vanish; Galois does not exclude it. | `R^ℓ ∈ K`, and, for `α` primitive and `R ≠ 0`, adjoining `R` gives the partial group. A suitable `θ` exists by independence of characters; this is not proved for `θ` itself, and the reduction step goes through mathlib's Kummer theory in `prop5_suffisante`. |
| `memoire.prop6` | The lemma fails as stated: adjoin a cube root of unity to `x² + x + 1`. It also fails for composite indices. | The lemma under the hypotheses of Proposition V: prime index, roots of unity already adjoined. |
| `memoire.prop6.premier_degre` | Without the roots of unity the factors need not all be linear (`x³ − 2` over `ℚ(∛2)`), and the claim tacitly needs `q = n`. | In the corrected setting, either `p` stays irreducible, or `q = n` and `p` splits into linear factors over `K⟮r⟯`. |

### Lettre à Auguste Chevalier and the 1830 announcement
| Unit | What is wrong | What is proved |
|---|---|---|
| `annonce.regle_deux_racines` | The rule for primitive equations of degree `p^ν` is false (`AΓL(1, 8)`). Galois withdraws it in the letter ("trop restreinte"). | `¬ RegleDuBulletin`. |
| `annonce.modulaire_resolubilite` | The rule for modular equations with a particular modulus is false at the group level: a Klein four-group in `PSL(2, 13)`. (The same kind of group in `PSL(2, 5)` confirms Galois's own exception `p = 5`.) | `¬ RegleModulaire 13`. |
| `annonce.modulaire_superieur` | "For higher degrees the modular equations cannot be lowered" is false for `p = 7, 11` when the group is `PSL(2, p)`, the reading of the letter and of Liouville's note. With `PGL(2, p)` it may be right; that reading is not formalized. | Subgroups of index 7 and 11 exist. |
| `lettre.abaissement_5_7_11` | The pairing printed for `p = 11` is impossible (`5` twice, `4` missing). | The corrected pairing (unique by a computer search, not formalized), and index `p` for `p = 5, 7, 11`. |
| `lettre.division_periodes` | For `n ≥ 2` the group of the division equation is not all of `GL(2n, p)`: the Weil pairing confines it to the symplectic similitudes. | The counting Galois states. |

### Sur la théorie des nombres
| Unit | What is wrong | What is proved |
|---|---|---|
| `nombres.sans_racine` | "Aucune racine entière" fails in degree 1. | The statement for degree `≥ 2`. |
| `nombres.note_radicaux` | Galois's example `x² + x + 1 mod 2` of roots "not expressible by radicals" fails: they are cube roots of unity, and every nonzero imaginary is a root of unity. | The degenerate quadratic formula, and the membership in `solvableByRad`. |
| `nombres.racines_egales` | Dividing by `gcd(F, F′)` loses roots of multiplicity divisible by `p` (`x^p − 1`). | The squarefree part has the same roots. |
| `nombres.libri` | `gcd(F, x^{p−1} − 1)` misses the solution `0`. | The exact set of roots. |
| `nombres.solutions_ordre_nu` | `gcd(F, x^{p^ν−1} − 1)` gives all orders dividing `ν`, not only order `ν`, and misses `0`. | The exact set of roots. |
| `nombres.reciproque` | The group of a solvable primitive equation of degree `p^ν` need not consist of substitutions `k ↦ (ak + b)^(p^r)`, outside degrees 9 and 25 as well: for every `p`, `AGL(1, p²) ≀ C₂` in degree `p⁴` is a counterexample, realized as the group of an equation (`not_reciproqueGalois`). | For a suitable labelling of the roots by the imaginaries, the group consists of linear substitutions `k ↦ A k + b` and contains the translations (`reciproque_corrigee`, a necessary condition); the printed claim for `ν = 1`. |

### Des équations primitives (fragment)
| Unit | What is wrong | What is proved |
|---|---|---|
| `primitives.systemes` | "At least one system of conjoint letters" is false: `AGL(1, p) ≀ C₂` on `(ℤ/p)²`. | "At most one", with Galois's argument. |
| `primitives.p2.stabilisateur` | The claim about letters moved by stabilizer elements is false in the same group. Galois drops it in the next paragraph. | The case `ν = 2` of the fixed-point count. |
| `primitives.p2.points_fixes_reduit` | The equation for the fixed letters is misprinted. | The fixed-letter count from the discriminant Galois gives. |

### Fractions continues (1828)
| Unit | What is wrong | What is proved |
|---|---|---|
| `fractions.reciproque` | The converse needs irrational roots (`2x² − 3x − 2`). The 1897 text misprints `a − B` and "entre 0 et 1". The proof covers only short pre-periods. | The converse for every pre-period, and Galois's characterization. |
| `fractions.reciproque_un_terme` | Same misprints. | Galois's one-term step. |
| `fractions.symetrique_reciproque` | Needs irrational roots, and `a, b > 0`. | The corrected statement. |
| `fractions.exemple_developpement` | Two printed developments are wrong: one is not a root, and one term is `2`, not `3`. | The correct developments. |

### Notes sur quelques points d'analyse
| Unit | What is wrong | What is proved |
|---|---|---|
| `analyse.theoreme` | Cauchy's mean value theorem for "deux fonctions quelconques" needs continuity, differentiability and `f′ ≠ 0`. | The theorem with these hypotheses, and counterexamples showing that differentiability and `f′ ≠ 0` are needed. |
| `analyse.demonstration_extremum` | Needs continuity. | Rolle's argument. |
| `analyse.demonstration_phi` | `k` is not determined by `P`. | Fermat's rule, which identifies `φ = F′/f′`. |
| `analyse.corollaire` | Derivatives do not exist *a priori*, and the argument is circular. | The limit, assuming derivatives. |

### Note sur la résolution des équations numériques
| Unit | What is wrong | What is proved |
|---|---|---|
| `numeriques.formes_legendre`, `numeriques.deux_racines` | The second of Legendre's forms is misprinted: it is not a fixed-point form of `F = 0` (at the root `1` of `x² + 2 − 3x` it gives `3`, so there neither form is below `x`). | The first form as printed and the second with `X` and `Y` exchanged; with them, the iterates converge to the nearest roots above and below `a`. |
| `numeriques.identiquement` | `nX − xX′ > 0` fails for `X = xⁿ`. | `≥ 0`, which is what the argument uses. |
| `numeriques.choix_k`, `numeriques.choix_h` | Galois's `k` can be `0`. | Any positive `k` at least that value works. |

## Readings

The 54 `proved (reading)` units are those where Galois's words admit more than one precise statement. Typical cases:
- negative periodic continued fractions;
- "fonction" read as a polynomial in the roots;
- "pas, en général, plus facile" read as equivalence of solvability;
- a claim about a modular or division equation read through its group.

## Not formalized

- **Elliptic and modular equations.** mathlib has no modular equations, division equations of elliptic or abelian functions, or Weil pairing. Units about them prove the group-theoretic core and say so.
- **Gauss's theorem** (roots of unity by radicals of lower degree) is not proved. Where Galois uses it, the statement is made group-theoretically instead.
- **Realizing groups as Galois groups.** `TheorieNombresCloseAux1.lean` proves that every transitive group of permutations of finitely many letters is the group of an irreducible equation over a field of characteristic zero (the field of the rational functions of the letters invariant under the group), acting on the roots as on the letters. It is used for `nombres.reciproque`. The other counterexamples given by permutation groups (`AΓL(1, 8)`, Klein four-groups, `AGL(1, p) ≀ C₂` in the fragment on primitive equations) are stated for the groups and are not connected to this construction.
