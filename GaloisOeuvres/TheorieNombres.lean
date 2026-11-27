import GaloisOeuvres.Radicaux

/-!
# Sur la théorie des nombres

*On the theory of numbers (1830).* Pages 15–23 of the 1897 edition.

Bibliographic note of the 1846/1897 editors:

> *Bulletin des Sciences mathématiques* de M. Férussac, t. XIII, p. 438 (année 1830, cahier de juin); avec la note suivante: «Ce Mémoire fait partie des recherches de M. Galois sur la théorie des permutations et des équations algébriques.» (J. Liouville.)

Sections: (opening) (p. 15).
The full text of each section is in `data/oeuvres.json`.

## Reading

Galois's "imaginaires" are the elements of finite fields. A root `i` of a congruence `F x ≡ 0`
(mod `p`) irreducible of degree `ν` is read as `AdjoinRoot.root F` in `AdjoinRoot F`, for
`F : (ZMod p)[X]` irreducible; when the congruence is given with integer coefficients (`ℤ[X]`), it
is first reduced modulo `p`. "Toutes les racines de `x^(p^ν) = x`" is `GaloisField p ν`, the splitting
field of `X ^ p ^ ν - X` over `ZMod p`. A "fonction rationnelle de `i`" is an element of
`(ZMod p)⟮i⟯`, and "la congruence d'où dépend `α`" is `minpoly (ZMod p) α`. The final part, on
equations of degree `p^ν`, follows the shared conventions of `GaloisOeuvres.Basic` (characteristic
`0`, roots in an algebraically closed `Ω`, the group of the equation acting on `rootSet`).

The preliminaries below collect the lemmas used throughout: the Frobenius identity
`(F x)^(p^n) = F(x^(p^n))`, the subfield of the solutions of `y ^ p ^ m = y`, and the key fact that an
irreducible `G` divides `X ^ p ^ m - X` iff `deg G ∣ m`.
-/

namespace GaloisOeuvres.TheorieNombres

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Preliminaries -/

/-- Frobenius identity `(F x)^(p^n) = F(x^(p^n))`. -/
theorem aeval_pow_prime_pow {L : Type*} [CommRing L] [Algebra (ZMod p) L] (F : (ZMod p)[X])
    (x : L) (n : ℕ) : (aeval x F) ^ p ^ n = aeval (x ^ p ^ n) F := by
  have key : ∀ y : L, (FiniteField.frobeniusAlgHom (ZMod p) L ^ n) y = y ^ p ^ n := by
    intro y
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, ZMod.card, pow_iterate]
  rw [← key, ← key, aeval_algHom_apply]

private theorem charP_of_field (L : Type*) [Field L] [Algebra (ZMod p) L] : CharP L p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p

/-- The elements `y` with `y ^ p ^ m = y` form an intermediate field. -/
def fixeFrob (L : Type*) [Field L] [Algebra (ZMod p) L] (m : ℕ) :
    IntermediateField (ZMod p) L where
  carrier := {y | y ^ p ^ m = y}
  mul_mem' {a b} ha hb := by
    change a ^ p ^ m = a at ha; change b ^ p ^ m = b at hb
    change (a * b) ^ p ^ m = a * b; rw [mul_pow, ha, hb]
  add_mem' {a b} ha hb := by
    have := charP_of_field (p := p) L
    change a ^ p ^ m = a at ha; change b ^ p ^ m = b at hb
    change (a + b) ^ p ^ m = a + b; rw [add_pow_char_pow, ha, hb]
  algebraMap_mem' c := by
    change (algebraMap (ZMod p) L c) ^ p ^ m = _; rw [← map_pow, ZMod.pow_card_pow]
  inv_mem' a ha := by
    change a ^ p ^ m = a at ha; change a⁻¹ ^ p ^ m = a⁻¹; rw [inv_pow, ha]

section Fini

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]

theorem card_eq_pow_finrank' : Fintype.card K = p ^ Module.finrank (ZMod p) K := by
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

theorem finrank_ne_zero' : Module.finrank (ZMod p) K ≠ 0 := Module.finrank_pos.ne'

/-- In a finite field, `y ^ p ^ m = y` for all `y` iff `finrank ∣ m`. -/
theorem forall_pow_eq_iff (m : ℕ) :
    (∀ y : K, y ^ p ^ m = y) ↔ Module.finrank (ZMod p) K ∣ m := by
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have hφ : ∀ y : K, (φ ^ m) y = y ^ p ^ m := by
    intro y
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h; ext y; rw [hφ, h]; rfl
  · intro h y; rw [← hφ, h]; rfl

end Fini

section Imag

variable (F : (ZMod p)[X]) [hF : Fact (Irreducible F)]

instance imag_finite : Module.Finite (ZMod p) (AdjoinRoot F) :=
  (AdjoinRoot.powerBasis hF.out.ne_zero).finite

noncomputable instance imag_fintype : Fintype (AdjoinRoot F) :=
  have : Finite (AdjoinRoot F) := Module.finite_of_finite (ZMod p)
  Fintype.ofFinite _

theorem imag_finrank : Module.finrank (ZMod p) (AdjoinRoot F) = F.natDegree :=
  (AdjoinRoot.powerBasis hF.out.ne_zero).finrank

theorem imag_card : Fintype.card (AdjoinRoot F) = p ^ F.natDegree := by
  rw [card_eq_pow_finrank' (p := p), imag_finrank]

end Imag

/-- **Key lemma.** An irreducible `G` divides `X ^ p ^ m - X` iff its degree divides `m`. -/
theorem dvd_X_pow_sub_X_iff {G : (ZMod p)[X]} (hG : Irreducible G) (m : ℕ) :
    G ∣ X ^ p ^ m - X ↔ G.natDegree ∣ m := by
  have := Fact.mk hG
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero,
    ← imag_finrank G, ← forall_pow_eq_iff]
  refine ⟨fun h y => ?_, fun h => h _⟩
  have hm : AdjoinRoot.root G ∈ fixeFrob (p := p) (AdjoinRoot G) m := h
  have htop : IntermediateField.adjoin (ZMod p) {AdjoinRoot.root G} = ⊤ :=
    IntermediateField.adjoin_root_eq_top G
  have : y ∈ IntermediateField.adjoin (ZMod p) {AdjoinRoot.root G} := htop ▸ trivial
  exact (IntermediateField.adjoin_simple_le_iff.mpr hm) this

private theorem natDegree_pos_of_ne_zero_of_not_isUnit {K : Type*} [Field K] {q : K[X]}
    (h0 : q ≠ 0) (hu : ¬ IsUnit q) : 0 < q.natDegree := by
  refine Nat.pos_of_ne_zero fun hd => hu ?_
  rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree h0, hd]; rfl

private theorem exists_C_mul_of_map_eq_zero {g : ℤ[X]}
    (h : g.map (Int.castRingHom (ZMod p)) = 0) : ∃ χ : ℤ[X], g = C (p : ℤ) * χ := by
  have : C (p : ℤ) ∣ g := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) h
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  obtain ⟨χ, hχ⟩ := this
  exact ⟨χ, hχ⟩

/-- A nontrivial commutative normal subgroup of a primitive permutation group is regular. -/
private theorem card_normal_comm {X : Type*} [Finite X] {G : Subgroup (Equiv.Perm X)}
    [MulAction.IsPreprimitive G X] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : Nat.card N = Nat.card X := by
  classical
  have hfix : MulAction.fixedPoints N X ≠ Set.univ := by
    intro h
    apply hN
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    apply Subtype.ext; apply Equiv.ext; intro x
    exact MulAction.mem_fixedPoints.mp (h ▸ Set.mem_univ x) ⟨n, hn⟩
  have htr : MulAction.IsPretransitive N X :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfix
  obtain ⟨x, -⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hfix
  have hstab : MulAction.stabilizer N x = ⊥ := by
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro y
    obtain ⟨m, rfl⟩ := MulAction.exists_smul_eq N x y
    have hnm : n * m = m * n := Subtype.ext (hcomm _ n.2 _ m.2)
    have : n • m • x = m • x := by
      rw [smul_smul, hnm, mul_smul, MulAction.mem_stabilizer_iff.mp hn]
    exact this
  have h1 := MulAction.index_stabilizer_of_transitive N x
  have := (MulAction.stabilizer N x).index_mul_card
  rw [h1, hstab, Subgroup.card_bot, mul_one] at this
  exact this.symm

/-- A solvable group of permutations which is nontrivial has a nontrivial commutative normal
subgroup (the last nontrivial term of its derived series). -/
private theorem exists_normal_comm {X : Type*} (G : Subgroup (Equiv.Perm X)) [Group.IsSolvable G]
    (hG : (⊤ : Subgroup G) ≠ ⊥) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  have hex : ∃ n, Subgroup.derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  set n₀ := Nat.find hex
  have hn₀ : Subgroup.derivedSeries G n₀ = ⊥ := Nat.find_spec hex
  have hn₀0 : n₀ ≠ 0 := by
    intro h0; rw [h0, Subgroup.derivedSeries_zero] at hn₀; exact hG hn₀
  refine ⟨Subgroup.derivedSeries G (n₀ - 1), Subgroup.derivedSeries_normal G _,
    Nat.find_min hex (by omega), fun a ha b hb => ?_⟩
  have hAA : ⁅Subgroup.derivedSeries G (n₀ - 1), Subgroup.derivedSeries G (n₀ - 1)⁆ = ⊥ := by
    rw [← Subgroup.derivedSeries_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₀0)]; exact hn₀
  have := Subgroup.commutator_mem_commutator ha hb
  rw [hAA, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
  exact this

/-!
## [nombres.irreductible] Irreducible congruences

*(p. 15)*

> Supposons d'abord, pour plus de simplicité, que la congruence en question n'admette aucun facteur commensurable, c'est-à-dire qu'on ne puisse pas trouver trois fonctions $\phi x$, $\psi x$, $\chi x$ telles que \[ \phi x · \psi x = Fx + p · \chi x. \]

**Lean reading.** A definition. For `F : ℤ[X]`, Galois's condition is proved equivalent to the
irreducibility of the reduction `F mod p` in `(ZMod p)[X]` (`irreductible_iff`), which is how
"congruence irréductible" is read in the rest of the file. Galois tacitly excludes trivial
factorizations: the factors `φ, ψ` must have positive degree modulo `p` (otherwise `φ = 1`, `ψ = F`
always works), and the congruence itself must have positive degree modulo `p`; both are made
explicit.

**Status.** proved (reading)
-/

/-- Galois's definition of an irreducible congruence: no `φ x · ψ x = F x + p χ x` with both
factors of positive degree modulo `p`. -/
theorem irreductible_iff (F : ℤ[X]) :
    Irreducible (F.map (Int.castRingHom (ZMod p))) ↔
      0 < (F.map (Int.castRingHom (ZMod p))).natDegree ∧
      ¬ ∃ φ ψ χ : ℤ[X], φ * ψ = F + C (p : ℤ) * χ ∧
        0 < (φ.map (Int.castRingHom (ZMod p))).natDegree ∧
        0 < (ψ.map (Int.castRingHom (ZMod p))).natDegree := by
  set π := Int.castRingHom (ZMod p)
  constructor
  · intro hI
    refine ⟨Irreducible.natDegree_pos hI, ?_⟩
    rintro ⟨φ, ψ, χ, h, hφ, hψ⟩
    have hmap : F.map π = φ.map π * ψ.map π := by
      have := congrArg (Polynomial.map π) h
      rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      simpa [π] using this.symm
    rcases hI.isUnit_or_isUnit hmap with hu | hu
    · exact hφ.ne' (natDegree_eq_zero_of_isUnit hu)
    · exact hψ.ne' (natDegree_eq_zero_of_isUnit hu)
  · rintro ⟨hdeg, hno⟩
    have hF0 : F.map π ≠ 0 := fun h0 => by simp [h0] at hdeg
    refine ⟨fun hu => hdeg.ne' (natDegree_eq_zero_of_isUnit hu), fun a b hab => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨φ, rfl⟩ := Polynomial.map_surjective π (ZMod.intCast_surjective) a
    obtain ⟨ψ, rfl⟩ := Polynomial.map_surjective π (ZMod.intCast_surjective) b
    obtain ⟨χ, hχ⟩ := exists_C_mul_of_map_eq_zero (p := p) (g := φ * ψ - F)
      (by rw [Polynomial.map_sub, Polynomial.map_mul, ← hab, sub_self])
    apply hno
    refine ⟨φ, ψ, χ, by rw [← hχ]; ring, ?_, ?_⟩
    · exact natDegree_pos_of_ne_zero_of_not_isUnit (fun h0 => hF0 (by rw [hab, h0, zero_mul]))
        hcon.1
    · exact natDegree_pos_of_ne_zero_of_not_isUnit (fun h0 => hF0 (by rw [hab, h0, mul_zero]))
        hcon.2

/-!
## [nombres.sans_racine] No root of lower degree

*(p. 15)*

> Dans ce cas, la congruence n'admettra donc aucune racine entière, ni même aucune racine incommensurable de degré inférieur.

**Lean reading.** For `F` irreducible over `ZMod p` and any root `α` of `F` in any field containing
`ZMod p`, the degree of `α` (of its minimal congruence) is exactly `deg F` (`degre_racine`): no root is
an imaginary of lower degree. "Aucune racine entière" (`pas_de_racine_entiere`) is false as stated
for `deg F = 1`: a congruence `a x + b ≡ 0` with `p ∤ a` satisfies Galois's definition (no
factorization into two factors of positive degree) and has the integer root `-b/a`. Galois tacitly
assumes `ν ≥ 2`, and this hypothesis is added; with it the claim holds.

**Status.** proved (corrected)
-/

/-- Every root of an irreducible congruence of degree `ν` is an imaginary of degree exactly `ν`. -/
theorem degre_racine {F : (ZMod p)[X]} (hF : Irreducible F) {L : Type*} [Field L]
    [Algebra (ZMod p) L] {α : L} (hα : aeval α F = 0) :
    (minpoly (ZMod p) α).natDegree = F.natDegree := by
  rw [← minpoly.eq_of_irreducible hF hα,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hF.ne_zero))]

theorem pas_de_racine_entiere {F : (ZMod p)[X]} (hF : Irreducible F) (h2 : 2 ≤ F.natDegree)
    (a : ZMod p) : ¬ F.IsRoot a := fun h => by
  have h1 : F.natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hF h)
  omega

section Imag2

variable (F : (ZMod p)[X]) [hF : Fact (Irreducible F)]

/-!
## [nombres.imaginaires] The `p^ν` imaginaries `a + a₁ i + ⋯ + a_{ν-1} i^{ν-1}`

*(p. 16)*

> Il faut donc regarder les racines de cette congruence comme des espèces de symboles imaginaires … Appelons $i$ l'une des racines de la congruence $Fx = 0$, que nous supposerons du degré $\nu$. Considérons l'expression générale \[ \Tag{(A)} a + a_{1} i + a_{2} i^{2} + \dots + a_{\nu-1} i^{\nu-1}, \] où $a$, $a_{1}$, $a_{2}$, \dots, $a_{\nu-1}$ représentent des nombres entiers. En donnant à ces nombres toutes les valeurs, l'expression \Eq{(A)} en acquiert $p^{\nu}$, qui jouissent, ainsi que je vais le faire voir, des mêmes propriétés que les nombres naturels dans la *théorie des résidus des puissances*.

**Lean reading.** The imaginary `i` is `AdjoinRoot.root F` in the field `AdjoinRoot F`
(`F` irreducible of degree `ν` over `ZMod p`). The map `(a₀, …, a_{ν-1}) ↦ ∑ a_j i^j` from
`Fin ν → ZMod p` is a bijection onto the whole field (`expressions`): every rational function of
`i` "se réduit au `(ν - 1)`ième degré", the `p^ν` expressions are distinct, and there are no
others. That they behave like residues is the content of the next units.

**Status.** proved
-/

theorem expressions_bijective :
    Function.Bijective
      (fun a : Fin F.natDegree → ZMod p => ∑ j, a j • AdjoinRoot.root F ^ (j : ℕ)) := by
  let pb := AdjoinRoot.powerBasis hF.out.ne_zero
  have hb := pb.basis.equivFun.symm.bijective
  have key : (⇑pb.basis.equivFun.symm) =
      (fun a : Fin F.natDegree → ZMod p => ∑ j, a j • AdjoinRoot.root F ^ (j : ℕ)) := by
    funext a; rw [Module.Basis.equivFun_symm_apply]; simp [pb]; rfl
  rw [key] at hb; exact hb

theorem expressions :
    Function.Bijective
        (fun a : Fin F.natDegree → ZMod p => ∑ j, a j • AdjoinRoot.root F ^ (j : ℕ)) ∧
      Fintype.card (AdjoinRoot F) = p ^ F.natDegree :=
  ⟨expressions_bijective F, imag_card F⟩

/-!
## [nombres.ordre_divise] The order of every nonzero imaginary divides `p^ν - 1`

*(p. 16)*

> Ne prenons des expressions \Eq{(A)} que les $p^{\nu} - 1$ valeurs où $a$, $a_{1}$, $a_{2}$, \dots, $a_{\nu-1}$ ne sont pas toutes nulles: soit $\alpha$ l'une de ces expressions. … soit $n$ le plus petit nombre qui soit tel que l'on ait $\alpha^{n} = 1$. On aura un ensemble de $n$ expressions, toutes différentes entre elles, … On voit donc que le nombre $n$ divisera nécessairement le nombre total des quantités \Eq{(A)}. Ce nombre étant $p^{\nu} - 1$, on voit que $n$ divise $p^{\nu} - 1$. De là suit encore que l'on aura \[ \alpha^{p^{\nu}-1}\! = 1, \quad\text{ou bien}\quad \alpha^{p^{\nu}}\! = \alpha. \]

**Lean reading.** For `α ≠ 0` in `AdjoinRoot F`: the least `n` with `α^n = 1` is `orderOf α > 0`,
the powers `α^0, …, α^(n-1)` are distinct, `n ∣ p^ν - 1` and `α^(p^ν - 1) = 1` (`ordre_divise`);
and `α^(p^ν) = α` for every `α`, zero included (`pow_card_imag`). Galois's coset argument is
Lagrange's theorem in the multiplicative group; the proof uses mathlib's version of it.

**Status.** proved
-/

theorem ordre_divise {α : AdjoinRoot F} (hα : α ≠ 0) :
    0 < orderOf α ∧ α ^ orderOf α = 1 ∧ Set.InjOn (α ^ ·) (Set.Iio (orderOf α)) ∧
      orderOf α ∣ p ^ F.natDegree - 1 ∧ α ^ (p ^ F.natDegree - 1) = 1 := by
  have h1 : α ^ (p ^ F.natDegree - 1) = 1 := by
    rw [← imag_card F]; exact FiniteField.pow_card_sub_one_eq_one α hα
  have hpos : 0 < p ^ F.natDegree - 1 := by
    have : 1 < p ^ F.natDegree :=
      Nat.one_lt_pow (Irreducible.natDegree_pos hF.out).ne' hp.out.one_lt
    omega
  have hfin : IsOfFinOrder α := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hpos, h1⟩
  exact ⟨hfin.orderOf_pos, pow_orderOf_eq_one α, pow_injOn_Iio_orderOf,
    orderOf_dvd_of_pow_eq_one h1, h1⟩

theorem pow_card_imag (α : AdjoinRoot F) : α ^ p ^ F.natDegree = α := by
  rw [← imag_card F]; exact FiniteField.pow_card α

end Imag2

/-!
## [nombres.racine_primitive] Primitive roots exist

*(p. 16)*

> Ensuite on prouvera, comme dans la théorie des nombres, qu'il y a des racines primitives $\alpha$ pour lesquelles on ait précisément $p^{\nu} - 1 = n$, et qui reproduisent par conséquent, par l'élévation aux puissances, toute la suite des autres racines.

**Lean reading.** In every finite field `K` (in particular in `AdjoinRoot F`) there is `α` of
multiplicative order `card K - 1` whose powers `α^k`, `k < card K - 1`, give every nonzero element
(`exists_racine_primitive`, `racine_primitive_imag`); conversely any element of that order does so
(`puissances_of_orderOf`). Galois gives no proof ("on prouvera, comme dans la théorie des
nombres"); the proof here is the cyclicity of the multiplicative group of a finite field.

**Status.** proved
-/

/-- An element of order `card - 1` reproduces every nonzero element by its powers. -/
theorem puissances_of_orderOf {K : Type*} [Field K] [Fintype K] {α : K}
    (hα : orderOf α = Fintype.card K - 1) :
    ∀ x : K, x ≠ 0 → ∃ k < Fintype.card K - 1, α ^ k = x := by
  classical
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [orderOf_eq_zero_iff'.mpr (fun n hn => by simp [zero_pow hn.ne'])] at hα
    have : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  let u : Kˣ := Units.mk0 α hα0
  have hu : orderOf u = Nat.card Kˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← hα, ← orderOf_units]; rfl
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hu]
  intro x hx
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (htop ▸ Subgroup.mem_top (Units.mk0 x hx))
  simp only at hk
  have hord : orderOf u = Fintype.card K - 1 := by rw [← orderOf_units]; exact hα
  refine ⟨k % orderOf u, hord ▸ Nat.mod_lt _ (orderOf_pos u), ?_⟩
  have h2 : u ^ (k % orderOf u) = Units.mk0 x hx := by rw [pow_mod_orderOf]; exact hk
  have := congrArg Units.val h2
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at this

/-- A finite field has a generator of its multiplicative group. -/
theorem exists_racine_primitive (K : Type*) [Field K] [Fintype K] :
    ∃ α : K, orderOf α = Fintype.card K - 1 ∧
      ∀ x : K, x ≠ 0 → ∃ k < Fintype.card K - 1, α ^ k = x := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  refine ⟨g, by rw [orderOf_units, hord], fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx))
  refine ⟨k % orderOf g, hord ▸ Nat.mod_lt _ (orderOf_pos g), ?_⟩
  simp only at hk
  have h2 : g ^ (k % orderOf g) = Units.mk0 x hx := by rw [pow_mod_orderOf]; exact hk
  have := congrArg Units.val h2
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at this

theorem racine_primitive_imag (F : (ZMod p)[X]) [Fact (Irreducible F)] :
    ∃ α : AdjoinRoot F, orderOf α = p ^ F.natDegree - 1 ∧
      ∀ x : AdjoinRoot F, x ≠ 0 → ∃ k < p ^ F.natDegree - 1, α ^ k = x := by
  rw [← imag_card F]
  exact exists_racine_primitive _

/-!
## [nombres.primitive_irreductible] A primitive root depends on an irreducible congruence of degree `ν`

*(p. 16)*

> Et l'une quelconque de ces racines primitives ne dépendra que d'une congruence du degré $\nu$, congruence *irréductible*, sans quoi l'équation en $i$ ne le serait pas non plus, parce que les racines de la congruence en $i$ sont toutes des puissances de la racine primitive.

**Lean reading.** For `α` of order `card K - 1` in a finite field `K` over `ZMod p`, `(ZMod p)⟮α⟯` is
all of `K` (`adjoin_eq_top_of_orderOf`; this is Galois's reason: every element, `i` included, is a
power of `α`), hence the minimal polynomial of `α` is irreducible of degree `finrank = ν`
(`primitive_irreductible`).

**Status.** proved
-/

/-- An element of multiplicative order `card - 1` generates the field. -/
theorem adjoin_eq_top_of_orderOf {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K] {α : K}
    (hα : orderOf α = Fintype.card K - 1) : IntermediateField.adjoin (ZMod p) {α} = ⊤ := by
  classical
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [orderOf_eq_zero_iff'.mpr (fun n hn => by simp [zero_pow hn.ne'])] at hα
    have : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  let u : Kˣ := Units.mk0 α hα0
  have hu : orderOf u = Nat.card Kˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← hα, ← orderOf_units]; rfl
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hu]
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (Units.mk0 x hx))
  have : x = α ^ k := by
    have := congrArg Units.val hk
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, u] at this
    exact this.symm
  rw [this]
  exact zpow_mem (IntermediateField.mem_adjoin_simple_self _ _) _

theorem primitive_irreductible {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K] {α : K}
    (hα : orderOf α = Fintype.card K - 1) :
    Irreducible (minpoly (ZMod p) α) ∧
      (minpoly (ZMod p) α).natDegree = Module.finrank (ZMod p) K := by
  have hi : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly.irreducible hi, ?_⟩
  rw [← IntermediateField.adjoin.finrank hi, adjoin_eq_top_of_orderOf hα,
    IntermediateField.finrank_top']

/-!
## [nombres.toutes_racines_xq] Every imaginary is a root of some `x^(p^ν) = x`

*(p. 16)*

> On voit ici cette conséquence remarquable que toutes les quantités algébriques qui peuvent se présenter dans la théorie sont racines d'équations de la forme \[ x^{p^{\nu}}\! = x. \]

**Lean reading.** For any field `L` containing `ZMod p` and any `x ∈ L` algebraic over `ZMod p`,
`x ^ p ^ ν = x` with `ν ≥ 1` the degree of `x` (`racine_de_xq`). More precisely
`x ^ p ^ m = x ↔ deg x ∣ m` (`pow_eq_self_iff`).

**Status.** proved
-/

/-- For `x` algebraic over `ZMod p`: `x ^ p ^ m = x` iff the degree of `x` divides `m`. -/
theorem pow_eq_self_iff {L : Type*} [Field L] [Algebra (ZMod p) L] {x : L}
    (hx : IsIntegral (ZMod p) x) (m : ℕ) :
    x ^ p ^ m = x ↔ (minpoly (ZMod p) x).natDegree ∣ m := by
  rw [← dvd_X_pow_sub_X_iff (minpoly.irreducible hx), minpoly.dvd_iff]
  simp [sub_eq_zero]

/-- Every algebraic quantity `x` satisfies `x ^ p ^ ν = x` with `ν ≥ 1` its degree. -/
theorem racine_de_xq {L : Type*} [Field L] [Algebra (ZMod p) L] {x : L}
    (hx : IsIntegral (ZMod p) x) :
    0 < (minpoly (ZMod p) x).natDegree ∧ x ^ p ^ (minpoly (ZMod p) x).natDegree = x :=
  ⟨minpoly.natDegree_pos hx, (pow_eq_self_iff hx _).mpr dvd_rfl⟩

/-!
## [nombres.divisibilite] `f x · F x = x^(p^ν) - x + p φ x`

*(p. 17)*

> Cette proposition, énoncée algébriquement, est celle-ci: Étant donnés une fonction $Fx$ et un nombre premier $p$, on peut poser \[ fx · Fx = x^{p^{\nu}}\! - x + p \phi x, \] $fx$ et $\phi x$ étant des fonctions entières, toutes les fois que la congruence $Fx = 0\ (\mod p)$ sera irréductible.

**Lean reading.** For `F : ℤ[X]` whose reduction mod `p` is irreducible of degree `ν`, there are
`f, φ : ℤ[X]` with `f · F = X^(p^ν) - X + p φ` (`divisibilite`). `ν` is the degree of the
congruence, i.e. of `F mod p` (if `p` divides the leading coefficient of `F`, Galois's "degré" can
only mean this). The proof: the root of `F mod p` in `AdjoinRoot` satisfies `x^(p^ν) = x`, so
`F mod p ∣ X^(p^ν) - X`, and the quotient is lifted to `ℤ[X]`.

**Status.** proved
-/

/-- **Galois's algebraic form.** `f · F = x^(p^ν) - x + p φ` for every irreducible congruence. -/
theorem divisibilite (F : ℤ[X]) (hF : Irreducible (F.map (Int.castRingHom (ZMod p)))) :
    ∃ f φ : ℤ[X], f * F =
      X ^ p ^ (F.map (Int.castRingHom (ZMod p))).natDegree - X + C (p : ℤ) * φ := by
  set π := Int.castRingHom (ZMod p)
  obtain ⟨h, hh⟩ := (dvd_X_pow_sub_X_iff hF _).mpr dvd_rfl
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective π (ZMod.intCast_surjective) h
  obtain ⟨χ, hχ⟩ := exists_C_mul_of_map_eq_zero (p := p)
    (g := f * F - (X ^ p ^ (F.map π).natDegree - X))
    (by rw [Polynomial.map_sub, Polynomial.map_mul, mul_comm, ← hh]; simp)
  exact ⟨f, χ, by rw [← hχ]; ring⟩

/-!
## [nombres.frobenius] `(F x)^(p^n) = F(x^(p^n))`

*(p. 17)*

> Si l'on veut avoir toutes les racines d'une pareille congruence au moyen d'une seule, il suffit d'observer que l'on a généralement \[ (Fx)^{p^{n}}\! = F(x^{p^{n}}) \]

**Lean reading.** For `F : (ZMod p)[X]`, `F ^ p ^ n = expand (p ^ n) F` as polynomials
(`frobenius_poly`), and `(F x) ^ p ^ n = F (x ^ p ^ n)` for `x` in any commutative ring containing
`ZMod p` (`aeval_pow_prime_pow`, in the preliminaries).

**Status.** proved
-/

/-- `(F x)^(p^n) = F(x^(p^n))` as an identity of polynomials modulo `p`. -/
theorem frobenius_poly (F : (ZMod p)[X]) (n : ℕ) : F ^ p ^ n = expand (ZMod p) (p ^ n) F := by
  have := aeval_pow_prime_pow F (X : (ZMod p)[X]) n
  rw [aeval_X_left_apply] at this
  rw [this, expand_eq_comp_X_pow, comp_eq_aeval]

/-!
## [nombres.conjugues] The roots are `x, x^p, …, x^(p^(ν-1))`

*(p. 17)*

> et que, par conséquent, l'une des racines étant $x$, les autres seront \[ x^{p},\ x^{p^{2}}\!,\ \dots,\ x^{p^{\nu-1}} … \]

**Lean reading.** For `F` irreducible of degree `ν` over `ZMod p` and a root `x` in any field `L`:
every `x^(p^j)` is a root, the `x^(p^j)` for `j < ν` are pairwise distinct, and every root of `F` in
`L` is one of them (`conjugues`). Galois does not say why they are distinct; the proof uses that
`x^(p^d) = x` with `0 < d < ν` would force `ν ∣ d` (`pow_eq_self_iff`).

**Status.** proved
-/

/-- The roots of an irreducible congruence of degree `ν` are `x, x^p, …, x^(p^(ν-1))`. -/
theorem conjugues {F : (ZMod p)[X]} (hF : Irreducible F) {L : Type*} [Field L]
    [Algebra (ZMod p) L] {x : L} (hx : aeval x F = 0) :
    (∀ j, aeval (x ^ p ^ j) F = 0) ∧ Set.InjOn (fun j => x ^ p ^ j) (Set.Iio F.natDegree) ∧
      ∀ y : L, aeval y F = 0 → ∃ j < F.natDegree, y = x ^ p ^ j := by
  classical
  have hint : IsIntegral (ZMod p) x := ⟨F * C F.leadingCoeff⁻¹,
    monic_mul_leadingCoeff_inv hF.ne_zero, by
      rw [← aeval_def, aeval_mul, hx, zero_mul]⟩
  have hdeg := degre_racine hF hx
  have hroot : ∀ j, aeval (x ^ p ^ j) F = 0 := fun j => by
    rw [← aeval_pow_prime_pow, hx, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have hinj : Set.InjOn (fun j => x ^ p ^ j) (Set.Iio F.natDegree) := by
    have key : ∀ i j, i < j → j < F.natDegree → x ^ p ^ i = x ^ p ^ j → False := by
      intro i j hij hj h
      have hpow : x ^ p ^ j = (x ^ p ^ (j - i)) ^ p ^ i := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le]
      rw [hpow] at h
      have := charP_of_field (p := p) L
      have h2 : x = x ^ p ^ (j - i) := by
        have hi := (iterateFrobenius L p i).injective
        apply hi
        simp only [iterateFrobenius_def]
        exact h
      have h3 := (pow_eq_self_iff hint (j - i)).mp h2.symm
      rw [hdeg] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
    intro i hi j hj h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (key i j hij hj h).elim
    · exact hij
    · exact (key j i hij hi h.symm).elim
  refine ⟨hroot, hinj, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hF' : F.map (algebraMap (ZMod p) L) ≠ 0 := Polynomial.map_ne_zero hF.ne_zero
  set S := (Finset.range F.natDegree).image (fun j => x ^ p ^ j)
  have hS : S.card = F.natDegree := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact hinj (by simpa using hi) (by simpa using hj) h
  have hyS : y ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro j hj h; exact hcon j hj h.symm
  have hsub : (insert y S).val ⊆ (F.map (algebraMap (ZMod p) L)).roots := by
    intro z hz
    rw [Finset.insert_val, Multiset.mem_ndinsert] at hz
    rw [mem_roots hF', IsRoot, eval_map, ← aeval_def]
    rcases hz with rfl | hz
    · exact hy
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
      exact hroot j
  have := card_le_degree_of_subset_roots hsub
  rw [Finset.card_insert_of_notMem hyS, hS, natDegree_map] at this
  omega

/-!
## [nombres.note_radicaux] Galois's footnote: these roots need not be "expressible by radicals"

*(p. 17)*

> De ce que les racines de la congruence irréductible de degré $\nu$ \[ Fx = 0 \] sont exprimées par la suite \[ x,\ x^{p},\ x^{p^{2}}\!,\ \dots, x^{p^{\nu-1}}\!, \] on aurait tort de conclure que ces racines soient toujours des quantités exprimables par radicaux. Voici un exemple du contraire: La congruence irréductible \[ x^{2} + x + 1 = 0\ (\mod 2) \] donne \[ x = \frac{-1 + \sqrt{-3}}{2}, \] qui se réduit à \[ \frac{0}{0}\ (\mod 2), \] formule qui n'apprend rien.

**Lean reading.** A footnote of Galois himself (it carries no editor's attribution). What is right:
`x² + x + 1` is irreducible mod `2` (`irreductible_mod_deux`) and the quadratic formula degenerates,
since `-3 ≡ 1` and `2 ≡ 0`, giving `(-1 + 1)/0 = 0/0` (`formule_degeneree`). What is wrong: the
example is not "un exemple du contraire". Its roots are cube roots of unity, `x³ = 1`
(`racine_cubique`), and more generally every Galois imaginary `x ≠ 0` satisfies `x^(p^ν - 1) = 1`,
so in the literal sense every one of them lies in `solvableByRad (ZMod p) L`
(`mem_solvableByRad_zmod`). The footnote only shows that the characteristic-zero formula cannot be
reduced mod `p`.

**Status.** proved (corrected)
-/

theorem irreductible_mod_deux : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot (fun h => by simp [h] at hdeg)]
  intro a
  rw [IsRoot.def]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  revert a
  decide

/-- In characteristic `2` the quadratic formula `(-1 + √-3)/2` degenerates: `-3 = 1` and `2 = 0`,
so it reads `(-1 + 1)/0 = 0/0`. -/
theorem formule_degeneree : (-3 : ZMod 2) = 1 ∧ (-1 + 1 : ZMod 2) = 0 ∧ (2 : ZMod 2) = 0 := by
  decide

/-- The roots of `x² + x + 1` are cube roots of unity. -/
theorem racine_cubique {L : Type*} [Field L] {ω : L} (h : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * h

/-- **Correction.** Every algebraic element over `ZMod p` lies in `solvableByRad` (it is a root of
unity, `x ^ (p ^ ν - 1) = 1`), so, read literally, every Galois imaginary is "expressible by
radicals". -/
theorem mem_solvableByRad_zmod {L : Type*} [Field L] [Algebra (ZMod p) L] {x : L}
    (hx : IsIntegral (ZMod p) x) : x ∈ solvableByRad (ZMod p) L := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨hpos, hpow⟩ := racine_de_xq hx
  set ν := (minpoly (ZMod p) x).natDegree
  have h1 : 1 < p ^ ν := Nat.one_lt_pow hpos.ne' hp.out.one_lt
  have hn : p ^ ν - 1 ≠ 0 := by omega
  have hx1 : x ^ (p ^ ν - 1) = 1 := by
    have : x ^ (p ^ ν - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel h1.le, hpow, one_mul]
    exact mul_right_cancel₀ h0 this
  exact solvableByRad.rad_mem hn (by rw [hx1]; exact one_mem _)

/-!
## [nombres.element_primitif] Galois's footnote: the primitive element

*(p. 17)*

> La proposition générale dont il s'agit ici peut s'énoncer ainsi: Étant donnée une équation algébrique, on pourra trouver une fonction rationnelle $\theta$ de toutes ses racines, de telle sorte que, réciproquement, chacune des racines s'exprime rationnellement en $\theta$. Ce théorème était connu d'Abel, ainsi qu'on peut le voir par la première Partie du Mémoire que ce célèbre géomètre a laissé sur les fonctions elliptiques.

**Lean reading.** Galois's own footnote to "Il est clair qu'ici, comme dans les équations
ordinaires, cette propriété a lieu". For `f` over a perfect field `K` there is `θ` in the
splitting field, a rational function of the roots (`θ ∈ K(roots)`), with every root in `K⟮θ⟯`
(`element_primitif`). Perfectness covers both cases Galois has in mind: ordinary equations
(characteristic `0`) and congruences (finite fields); for inseparable extensions the statement can
fail, so the hypothesis is needed. The historical attribution to Abel is not formalized.

**Status.** proved
-/

/-- Over a perfect field (characteristic `0`, or finite), the splitting field of any equation has
an element `θ`, a rational function of the roots, of which every root is a rational function. -/
theorem element_primitif {K : Type*} [Field K] [PerfectField K] (f : K[X]) :
    ∃ θ : f.SplittingField,
      θ ∈ IntermediateField.adjoin K (f.rootSet f.SplittingField) ∧
      ∀ x ∈ f.rootSet f.SplittingField, x ∈ IntermediateField.adjoin K {θ} := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K f.SplittingField
  refine ⟨θ, ?_, fun x _ => hθ ▸ trivial⟩
  exact IntermediateField.algebra_adjoin_le_adjoin K _
    (by rw [SplittingField.adjoin_rootSet]; trivial)

/-!
## [nombres.sans_racines_egales] `x^(p^ν - 1) - 1` has no equal roots

*(p. 18)*

> … sans quoi la congruence \[ \Tag{(\nu)} x^{p^{\nu-1}}\! - 1 = 0 \] aurait toutes ses racines communes avec la congruence \[ x^{p^{\mu-1}}\! - 1 = 0, \] ce qui est absurde, puisque la congruence \Eq{(\nu)} n'a pas de racines égales, comme on le voit en prenant la dérivée du premier membre.

**Lean reading.** The exponent printed `p^{ν-1}` must be read `p^ν - 1`: as printed,
`x^(p^(ν-1)) - 1 = (x - 1)^(p^(ν-1))` mod `p` has all its roots equal, and Galois's argument needs the
`p^ν - 1` nonzero imaginaries. Read so, `X^(p^ν - 1) - 1` and `X^(p^ν) - X` are separable over
`ZMod p` for `ν ≥ 1` (`sans_racines_egales`); the derivative argument is mathlib's
`separable_X_pow_sub_C` (`p ∤ p^ν - 1`). The inequality `μ ≥ ν` itself is part of `nombres.degre_mu`.

**Status.** proved (reading)
-/

/-- `x ^ (p ^ ν - 1) - 1` and `x ^ p ^ ν - x` have no repeated roots. -/
theorem sans_racines_egales {ν : ℕ} (hν : ν ≠ 0) :
    (X ^ (p ^ ν - 1) - 1 : (ZMod p)[X]).Separable ∧ (X ^ p ^ ν - X : (ZMod p)[X]).Separable := by
  refine ⟨?_, galois_poly_separable p (p ^ ν) (dvd_pow_self p hν)⟩
  have h1 : 1 ≤ p ^ ν := Nat.one_le_pow _ _ hp.out.pos
  have := separable_X_pow_sub_C (n := p ^ ν - 1) (1 : ZMod p)
    (by rw [Nat.cast_sub h1, Nat.cast_pow, ZMod.natCast_self, zero_pow hν, Nat.cast_one,
          zero_sub]
        exact neg_ne_zero.mpr one_ne_zero) one_ne_zero
  rwa [map_one] at this

/-!
## [nombres.fonction_rationnelle] Rational functions of `i` satisfy `h^(p^ν) = h`

*(p. 18)*

> Mais il est aisé de voir que, si l'on a \[ i^{p^{\nu}}\! = i, \] toute fonction rationnelle $h = fi$ donnera encore \[ (fi)^{p^{\nu}}\! = f (i^{p^{\nu}}) = fi, \quad\text{d'où}\quad h^{p^{\nu}}\! = h. \]

**Lean reading.** In any field `L` containing `ZMod p`, if `i ^ p ^ ν = i` then every
`h ∈ (ZMod p)⟮i⟯` satisfies `h ^ p ^ ν = h` (`fonction_rationnelle`): the solutions of
`y ^ p ^ ν = y` form a subfield (`fixeFrob`).

**Status.** proved
-/

/-- If `i ^ p ^ ν = i`, every rational function `h` of `i` satisfies `h ^ p ^ ν = h`. -/
theorem fonction_rationnelle {L : Type*} [Field L] [Algebra (ZMod p) L] {i : L} {ν : ℕ}
    (hi : i ^ p ^ ν = i) : ∀ h ∈ IntermediateField.adjoin (ZMod p) {i}, h ^ p ^ ν = h :=
  fun _ hh => (IntermediateField.adjoin_simple_le_iff.mpr (show i ∈ fixeFrob L ν from hi)) hh

/-!
## [nombres.degre_mu] The degree `μ` of `i` equals `ν`

*(p. 18)*

> Soit en effet $i$ une racine d'une congruence irréductible et telle que toutes les racines de la congruence $x^{p^{\nu}}\! = x$ soient fonctions rationnelles de $i$ … Il est d'abord évident que le degré $\mu$ de la congruence en $i$ ne saurait être plus petit que $\nu$ … Je dis maintenant que $\mu$ ne peut non plus être $> \nu$.

**Lean reading.** Let `L ⊇ ZMod p` be a field in which `X^(p^ν) - X` splits (`ν ≥ 1`), and `i ∈ L` a
rational function of the roots of `x^(p^ν) = x` of which all these roots are rational functions.
Then `deg i = ν` (`degre_mu`). Galois's hypothesis "toutes les racines … soient fonctions
rationnelles de `i`" is used together with `i` itself being one of these quantities, which his
`μ > ν` step uses (`i^(p^ν) = i`) and which holds for the `θ` of the footnote; it is made explicit.
The proof goes through `finrank (ZMod p)(roots) = ν` rather than Galois's two inequalities.

**Status.** proved
-/

/-- **`μ = ν`.** A quantity `i` which is a rational function of the roots of `x ^ p ^ ν = x` and of
which all these roots are rational functions has degree exactly `ν`. -/
theorem degre_mu {L : Type*} [Field L] [Algebra (ZMod p) L] {ν : ℕ} (hν : ν ≠ 0)
    (hs : ((X ^ p ^ ν - X : (ZMod p)[X]).map (algebraMap (ZMod p) L)).Splits) {i : L}
    (hi : i ∈ IntermediateField.adjoin (ZMod p) ((X ^ p ^ ν - X : (ZMod p)[X]).rootSet L))
    (hr : ∀ x ∈ (X ^ p ^ ν - X : (ZMod p)[X]).rootSet L, x ∈ IntermediateField.adjoin (ZMod p) {i}) :
    (minpoly (ZMod p) i).natDegree = ν := by
  set E := IntermediateField.adjoin (ZMod p) ((X ^ p ^ ν - X : (ZMod p)[X]).rootSet L)
  have hE : IsSplittingField (ZMod p) E (X ^ p ^ ν - X) :=
    IntermediateField.adjoin_rootSet_isSplittingField hs
  have hfin : FiniteDimensional (ZMod p) E := hE.finiteDimensional _ (X ^ p ^ ν - X)
  have hrk : Module.finrank (ZMod p) E = ν := by
    rw [(IsSplittingField.algEquiv E (X ^ p ^ ν - X : (ZMod p)[X])).toLinearEquiv.finrank_eq]
    exact GaloisField.finrank p hν
  have heq : IntermediateField.adjoin (ZMod p) {i} = E :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hi)
      (IntermediateField.adjoin_le_iff.mpr hr)
  have hint : IsIntegral (ZMod p) i :=
    (Algebra.IsIntegral.isIntegral (⟨i, hi⟩ : E)).map E.val
  rw [← IntermediateField.adjoin.finrank hint, heq, hrk]

/-!
## [nombres.une_seule_congruence] The roots of `x^(p^ν) = x` depend on one irreducible congruence of degree `ν`

*(p. 18)*

> Il s'agit maintenant de faire voir que, réciproquement à ce que nous venons de dire, les racines de l'équation ou de la congruence $x^{p^{\nu}}\! = x$ dépendront toutes d'une seule congruence du degré $\nu$. … Nous savons donc enfin que toutes les racines de l'équation ou congruence $x^{p^{\nu}}\! = x$ dépendent nécessairement d'une *seule* congruence *irréductible* de degré $\nu$.

**Lean reading.** For every `ν ≥ 1` there are a monic irreducible `F` of degree `ν` over `ZMod p`
and a root `i` of `F` in `GaloisField p ν` (the field of the roots of `x^(p^ν) = x`) with
`(ZMod p)⟮i⟯ = ⊤` (`existence_irreductible`). In particular there are irreducible congruences of
every degree. The first sentence (p. 17) announces this result.

**Status.** proved
-/

/-- **Existence.** For every `ν ≥ 1` the roots of `x ^ p ^ ν = x` all depend on one irreducible
congruence of degree `ν`; in particular irreducible congruences of every degree exist. -/
theorem existence_irreductible {ν : ℕ} (hν : ν ≠ 0) :
    ∃ F : (ZMod p)[X], F.Monic ∧ Irreducible F ∧ F.natDegree = ν ∧
      ∃ i : GaloisField p ν, aeval i F = 0 ∧ IntermediateField.adjoin (ZMod p) {i} = ⊤ := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (ZMod p) (GaloisField p ν)
  have hint : IsIntegral (ZMod p) θ := Algebra.IsIntegral.isIntegral θ
  refine ⟨minpoly (ZMod p) θ, minpoly.monic hint, minpoly.irreducible hint, ?_, θ,
    minpoly.aeval _ _, hθ⟩
  rw [← IntermediateField.adjoin.finrank hint, hθ, IntermediateField.finrank_top',
    GaloisField.finrank p hν]

/-!
## [nombres.factorisation] Finding the irreducible congruences of degree `ν`

*(p. 18)*

> Maintenant, pour avoir cette congruence irréductible d'où dépendent les racines de la congruence $x^{p^{\nu}}\! = x$, la méthode la plus générale sera de délivrer d'abord cette congruence de tous les facteurs communs qu'elle pourrait avoir avec des congruences de degré inférieur et de la forme \[ x^{p^{\mu}}\! = x. \] On obtiendra ainsi une congruence qui devra se partager en congruences irréductibles de degré $\nu$. Et, comme on sait exprimer toutes les racines de chacune de ces congruences irréductibles au moyen d'une seule, il sera aisé de les obtenir toutes par la méthode de M. Gauss.

**Lean reading.** The factorization of `x^(p^ν) - x`: an irreducible `G` divides `X^(p^m) - X` iff
`deg G ∣ m` (`facteurs_irreductibles`). Galois's method: an irreducible factor of `X^(p^ν) - X`
that divides no `X^(p^μ) - X` with `0 < μ < ν` is exactly an irreducible of degree `ν`
(`facteurs_degre_nu`); since `X^(p^ν) - X` is squarefree (`sans_racines_egales`), what remains after
removing the common factors is the product of the distinct irreducibles of degree `ν`. "La méthode
de M. Gauss" (computing the factors once the roots are known as powers of one) is procedural and is
not formalized.

**Status.** proved
-/

theorem facteurs_irreductibles {G : (ZMod p)[X]} (hG : Irreducible G) (m : ℕ) :
    G ∣ X ^ p ^ m - X ↔ G.natDegree ∣ m :=
  dvd_X_pow_sub_X_iff hG m

/-- **Galois's method for the irreducible congruences of degree `ν`.** An irreducible factor of
`x ^ p ^ ν - x` that is prime to every `x ^ p ^ μ - x` with `0 < μ < ν` has degree `ν`, and
conversely. -/
theorem facteurs_degre_nu {G : (ZMod p)[X]} (hG : Irreducible G) {ν : ℕ} (hν : ν ≠ 0) :
    (G ∣ X ^ p ^ ν - X ∧ ∀ μ, 0 < μ → μ < ν → ¬ G ∣ X ^ p ^ μ - X) ↔ G.natDegree = ν := by
  have hd := Irreducible.natDegree_pos hG
  simp only [dvd_X_pow_sub_X_iff hG]
  constructor
  · rintro ⟨h1, h2⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hν) h1
    by_contra hne
    exact h2 _ hd (by omega) dvd_rfl
  · rintro rfl
    exact ⟨dvd_rfl, fun μ hμ hμν h => absurd (Nat.le_of_dvd hμ h) (by omega)⟩

/-!
## [nombres.deduire_les_autres] From one irreducible congruence of degree `ν`, all the others

*(p. 19)*

> Le plus souvent, cependant, il sera aisé de trouver par le tâtonnement une congruence irréductible d'un degré donné $\nu$, et l'on doit en déduire toutes les autres.

**Lean reading.** Read: if `F` and `G` are irreducible of the same degree, `G` splits over
`AdjoinRoot F`, so all roots of `G` are rational functions of a root of `F`; and the two systems of
imaginaries are isomorphic (`deduire_les_autres`). This is the independence of the theory from the
choice of `F`. Trial and error terminates because irreducibles of every degree exist
(`nombres.une_seule_congruence`).

**Status.** proved (reading)
-/

/-- **From one irreducible congruence of degree `ν`, all the others.** If `F` and `G` are
irreducible of the same degree, `G` splits over `AdjoinRoot F` (its roots are rational functions
of a root of `F`), and the two systems of imaginaries are isomorphic. -/
theorem deduire_les_autres (F G : (ZMod p)[X]) [Fact (Irreducible F)] [hG : Fact (Irreducible G)]
    (h : F.natDegree = G.natDegree) :
    (G.map (algebraMap (ZMod p) (AdjoinRoot F))).Splits ∧
      Nonempty (AdjoinRoot F ≃ₐ[ZMod p] AdjoinRoot G) := by
  refine ⟨?_, ⟨FiniteField.algEquivOfCardEq p (by rw [imag_card, imag_card, h])⟩⟩
  have hs := FiniteField.splits_X_pow_card_sub_X p (K := AdjoinRoot F)
  rw [imag_card] at hs
  have hd : G ∣ X ^ p ^ F.natDegree - X := (dvd_X_pow_sub_X_iff hG.out _).mpr (h ▸ dvd_rfl)
  exact hs.of_dvd (Polynomial.map_ne_zero (X_pow_sub_X_ne_zero
    (Nat.one_lt_pow (Irreducible.natDegree_pos (Fact.out : Irreducible F)).ne'
      hp.out.one_lt))) (Polynomial.map_dvd _ hd)

/-!
## [nombres.exemple_base] Example `p = 7`, `ν = 3`: the base `i³ = 2`

*(p. 19)*

> Soient, pour exemple, $p = 7$, $\nu = 3$. Cherchons les racines de la congruence \[ \Tag{(1)} x^{7^{3}} = x\ (\mod 7). \] J'observe que la congruence \[ \Tag{(2)} i^{3} = 2\ (\mod 7) \] étant irréductible, et du degré $3$, toutes les racines de la congruence \Eq{(1)} dépendent rationnellement de celles de la congruence \Eq{(2)}, en sorte que toutes les racines de \Eq{(1)} sont de la forme \[ \Tag{(3)} a + a_{1} i + a_{2} i^{2} \quad\text{ou bien}\quad a + a_{1} \sqrt[3]{2} + a_{2} \sqrt[3]{4}. \]

**Lean reading.** `X³ - 2` is irreducible over `ZMod 7` (`F7_irreducible`); in `K7 = AdjoinRoot (X³ - 2)`
(343 elements, `K7_card`) every element satisfies `x^(7³) = x` and `X^(7³) - X` splits
(`exemple_racines`), so its roots are the `a + a₁ i + a₂ i²`, with unique coordinates (`K7_coord`).

**Status.** proved
-/

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- Galois's congruence `i³ = 2 (mod 7)`. -/
noncomputable abbrev F7 : (ZMod 7)[X] := X ^ 3 - C 2

theorem F7_natDegree : F7.natDegree = 3 := by unfold F7; compute_degree!

theorem F7_irreducible : Irreducible F7 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [F7_natDegree]; omega)
    (by rw [F7_natDegree]), roots_eq_zero_iff_not_isRoot
      (fun h => by have := F7_natDegree; rw [h] at this; simp at this)]
  intro a
  rw [IsRoot.def]
  simp only [F7, eval_sub, eval_pow, eval_X, eval_C]
  revert a
  decide

instance fact_F7 : Fact (Irreducible F7) := ⟨F7_irreducible⟩

/-- The imaginaries `a + a₁ i + a₂ i²` with `i³ = 2 (mod 7)`. -/
abbrev K7 := AdjoinRoot F7

theorem K7_i_cube : AdjoinRoot.root F7 ^ 3 = 2 := by
  have h : AdjoinRoot.mk F7 (X ^ 3 - C 2) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    sub_eq_zero] at h
  rw [h, map_ofNat]

theorem K7_seven : (7 : K7) = 0 := by
  have := charP_of_field (p := 7) K7
  exact_mod_cast CharP.cast_eq_zero K7 7

theorem K7_card : Fintype.card K7 = 343 := by rw [imag_card, F7_natDegree]; norm_num

theorem K7_algebraMap_ne {a b : ZMod 7} (h : a ≠ b) :
    algebraMap (ZMod 7) K7 a ≠ algebraMap (ZMod 7) K7 b :=
  fun h' => h ((algebraMap (ZMod 7) K7).injective h')

/-- Uniqueness of the coordinates `a + a₁ i + a₂ i²`. -/
theorem K7_coord {a b c : ZMod 7}
    (h : algebraMap (ZMod 7) K7 a + algebraMap (ZMod 7) K7 b * AdjoinRoot.root F7 +
      algebraMap (ZMod 7) K7 c * AdjoinRoot.root F7 ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  set g : (ZMod 7)[X] := C a + C b * X + C c * X ^ 2
  have hg : F7 ∣ g := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    simpa [g] using h
  have hdeg : g.natDegree < F7.natDegree := by
    rw [F7_natDegree]
    have : g.natDegree ≤ 2 := by simp only [g]; compute_degree
    omega
  have h0 : g = 0 := eq_zero_of_dvd_of_natDegree_lt hg hdeg
  refine ⟨?_, ?_, ?_⟩
  · simpa [g] using congrArg (fun q => q.coeff 0) h0
  · simpa [g] using congrArg (fun q => q.coeff 1) h0
  · simpa [g] using congrArg (fun q => q.coeff 2) h0

theorem K7_i_ne (a : ZMod 7) : AdjoinRoot.root F7 ≠ algebraMap (ZMod 7) K7 a := by
  intro h
  have := (K7_coord (a := -a) (b := 1) (c := 0) (by rw [h, map_neg, map_one, map_zero]; ring)).2.1
  exact one_ne_zero this

theorem exemple_racines :
    (∀ y : K7, y ^ 7 ^ 3 = y) ∧ ((X ^ 7 ^ 3 - X : (ZMod 7)[X]).map (algebraMap (ZMod 7) K7)).Splits := by
  have h : Fintype.card K7 = 7 ^ 3 := by rw [K7_card]; norm_num
  refine ⟨fun y => by rw [← h]; exact FiniteField.pow_card y, ?_⟩
  have := FiniteField.splits_X_pow_card_sub_X 7 (K := K7)
  rwa [h] at this

/-!
## [nombres.exemple_decomposition] `7³ - 1 = 2 · 3² · 19`

*(p. 19)*

> Il faut maintenant trouver une racine primitive, c'est-à-dire une forme de l'expression \Eq{(3)} qui, élevée à toutes les puissances, donne toutes les racines de la congruence \[ x^{7^{3}-1} = 1, \quad\text{savoir}\quad x^{2^{1} · 3^{2} · 19} = 1\ (\mod 7), \] et nous n'avons besoin pour cela, que d'avoir une racine primitive de chaque congruence \[ x^{2} = 1,\qquad x^{3^{2}} = 1,\qquad x^{19} = 1. \]

**Lean reading.** `7³ - 1 = 2 · 3² · 19` (`decomposition`), and in any commutative monoid the
product of elements of orders `2`, `9`, `19` has order `342 = 7³ - 1` (`produit_racines_primitives`).

**Status.** proved
-/

/-- `7³ - 1 = 2 · 3² · 19`. -/
theorem decomposition : 7 ^ 3 - 1 = 2 ^ 1 * 3 ^ 2 * 19 := by norm_num

/-- A primitive root of `x^342 = 1` is a product of primitive roots of `x² = 1`, `x⁹ = 1`,
`x^19 = 1` (in any commutative monoid). -/
theorem produit_racines_primitives {M : Type*} [CommMonoid M] {a b c : M} (ha : orderOf a = 2)
    (hb : orderOf b = 9) (hc : orderOf c = 19) : orderOf (a * b * c) = 7 ^ 3 - 1 := by
  rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num),
        ha, hb, hc]; norm_num),
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb, hc]
  norm_num

/-!
## [nombres.exemple_racines_2_9] The primitive roots of `x² = 1` and `x⁹ = 1`

*(p. 19)*

> La racine primitive de la première est $-1$; celles de $x^{3^{2}} - 1 = 0$ sont données par les équations \[ x^{3} = 2,\qquad x^{3} = 4, \] en sorte que $i$ est une racine primitive de $x^{3^{2}} = 1$.

**Lean reading.** In `K7`: `orderOf (-1) = 2` (`K7_orderOf_neg_one`), and `-1` is the only element
of order `2` (`K7_ordre_deux`: "la racine primitive"); `orderOf y = 9 ↔ y³ = 2 ∨ y³ = 4`
for every `y` (`K7_ordre_neuf`); hence `orderOf i = 9` (`K7_orderOf_i`).

**Status.** proved
-/

theorem K7_orderOf_neg_one : orderOf (-1 : K7) = 2 := by
  have := charP_of_field (p := 7) K7
  rw [orderOf_neg_one, ringChar.eq K7 7]; rfl

/-- The primitive root of `x² = 1` is `-1`, and it is the only one. -/
theorem K7_ordre_deux (y : K7) : orderOf y = 2 ↔ y = -1 := by
  constructor
  · intro h
    have h2 : y ^ 2 = 1 := h ▸ pow_orderOf_eq_one y
    have h1 : y ≠ 1 := fun h1 => by rw [h1, orderOf_one] at h; norm_num at h
    have : (y - 1) * (y + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (sub_eq_zero.mp h') h1
    · exact eq_neg_of_add_eq_zero_left h'
  · rintro rfl; exact K7_orderOf_neg_one

/-- The primitive roots of `x⁹ = 1` are the roots of `x³ = 2` and `x³ = 4`. -/
theorem K7_ordre_neuf (y : K7) : orderOf y = 9 ↔ y ^ 3 = 2 ∨ y ^ 3 = 4 := by
  have h7 := K7_seven
  have fact3 : (y ^ 3) ^ 3 - 1 = (y ^ 3 - 1) * (y ^ 3 - 2) * (y ^ 3 - 4) := by
    linear_combination ((y ^ 3) ^ 2 - 2 * y ^ 3 + 1) * h7
  have h21 : (2 : K7) ≠ 1 := fun h => one_ne_zero (show (1 : K7) = 0 by linear_combination h)
  have h41 : (4 : K7) ≠ 1 := fun h =>
    one_ne_zero (show (1 : K7) = 0 by linear_combination h7 - 2 * h)
  constructor
  · intro h
    have h9' : y ^ 9 = 1 := h ▸ pow_orderOf_eq_one y
    have h9 : (y ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact h9'
    have h3 : y ^ 3 ≠ 1 := fun h3 => by
      have := orderOf_dvd_of_pow_eq_one h3; rw [h] at this; norm_num at this
    have : (y ^ 3 - 1) * (y ^ 3 - 2) * (y ^ 3 - 4) = 0 := by rw [← fact3, h9, sub_self]
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd (sub_eq_zero.mp h'') h3
      · exact Or.inl (sub_eq_zero.mp h'')
    · exact Or.inr (sub_eq_zero.mp h')
  · intro h
    have h3 : y ^ 3 ≠ 1 := by rcases h with h | h <;> rw [h] <;> assumption
    have h9 : y ^ 3 ^ (1 + 1) = 1 := by
      rw [show 3 ^ (1 + 1) = 3 * 3 by norm_num, pow_mul, ← sub_eq_zero, fact3]
      rcases h with h | h <;> rw [h] <;> ring
    have := orderOf_eq_prime_pow (p := 3) (n := 1) (by rw [pow_one]; exact h3) h9
    rw [this]; norm_num

theorem K7_orderOf_i : orderOf (AdjoinRoot.root F7) = 9 :=
  (K7_ordre_neuf _).mpr (Or.inl K7_i_cube)

/-!
## [nombres.exemple_racine_19] A primitive root of `x^19 = 1`: `-1 + i`

*(p. 20)*

> nous devrons avoir \[ (a + a_{1} i)^{19} = 1, \] ce qui, en développant par la formule de Newton, et réduisant les puissances de $a$, de $a_{1}$ et de $i$, par les formules \[ a^{m(p-1)} = 1, \qquad a_{1}^{m(p-1)} = 1, \qquad i^{3} = 2, \] se réduit à \[ 3 \bigl[a - a^{4} a_{1}^{3} + (a^{5} a_{1}^{2} + a^{2} a_{1}^{5}) i^{2} \bigr] = 1, \] d'où, en séparant, \[ 3a - 3a^{4} a_{1}^{3} = 1, \qquad a^{5} a_{1}^{2} + a^{2} a_{1}^{5} = 0. \] Ces deux dernières équations sont satisfaites en posant $a = -1$, $a_{1} = 1$. Donc \[ -1 + i \] est une racine primitive de $x^{19} = 1$.

**Lean reading.** For `a, a₁ ∈ ZMod 7` nonzero (Galois reduces with `a^(m(p-1)) = 1`, which needs
this), `(a + a₁ i)^19 = 3[a - a⁴a₁³ + (a⁵a₁² + a²a₁⁵) i²]` (`K7_puissance_19`; the coefficient of `i`
vanishes); separating coordinates, `(a + a₁ i)^19 = 1` iff the two displayed congruences hold
(`K7_separation`); and `-1 + i` has order `19` (`K7_orderOf_19`).

**Status.** proved
-/

/-- **Newton's formula reduced.** For `a, a₁ ≢ 0 (mod 7)`,
`(a + a₁ i)^19 = 3[a - a⁴a₁³ + (a⁵a₁² + a²a₁⁵) i²]`. -/
theorem K7_puissance_19 (a b : ZMod 7) (ha : a ≠ 0) (hb : b ≠ 0) :
    (algebraMap (ZMod 7) K7 a + algebraMap (ZMod 7) K7 b * AdjoinRoot.root F7) ^ 19 =
      3 * (algebraMap (ZMod 7) K7 a - algebraMap (ZMod 7) K7 a ^ 4 * algebraMap (ZMod 7) K7 b ^ 3 +
        (algebraMap (ZMod 7) K7 a ^ 5 * algebraMap (ZMod 7) K7 b ^ 2 +
          algebraMap (ZMod 7) K7 a ^ 2 * algebraMap (ZMod 7) K7 b ^ 5) *
          AdjoinRoot.root F7 ^ 2) := by
  set A := algebraMap (ZMod 7) K7 a
  set B := algebraMap (ZMod 7) K7 b
  set i := AdjoinRoot.root F7
  have hA : A ^ 6 = 1 := by
    rw [← map_pow, show (6 : ℕ) = 7 - 1 from rfl, ZMod.pow_card_sub_one_eq_one ha, map_one]
  have hB : B ^ 6 = 1 := by
    rw [← map_pow, show (6 : ℕ) = 7 - 1 from rfl, ZMod.pow_card_sub_one_eq_one hb, map_one]
  have hi : i ^ 3 = 2 := K7_i_cube
  have h7 : (7 : K7) = 0 := K7_seven
  linear_combination ((19)*B*i + (50388)*B^7*i^7 + (27132)*B^13*i^13 + (1)*A + (27132)*A*B^6*i^6 + (50388)*A*B^12*i^12 + (11628)*A^2*B^5*i^5 + (75582)*A^2*B^11*i^11 + (3876)*A^3*B^4*i^4 + (92378)*A^3*B^10*i^10 + (969)*A^4*B^3*i^3 + (92378)*A^4*B^9*i^9 + (171)*A^5*B^2*i^2 + (75582)*A^5*B^8*i^8 + (19)*A^6*B*i + (50388)*A^6*B^7*i^7 + (1)*A^7 + (27132)*A^7*B^6*i^6 + (11628)*A^8*B^5*i^5 + (3876)*A^9*B^4*i^4 + (969)*A^10*B^3*i^3 + (171)*A^11*B^2*i^2 + (19)*A^12*B*i + (1)*A^13) * hA + ((50388)*B*i^7 + (27132)*B*i^13 + (1)*B*i^19 + (27132)*B^7*i^13 + (1)*B^7*i^19 + (1)*B^13*i^19 + (27132)*A*i^6 + (50388)*A*i^12 + (19)*A*i^18 + (50388)*A*B^6*i^12 + (19)*A*B^6*i^18 + (19)*A*B^12*i^18 + (75582)*A^2*B^5*i^11 + (171)*A^2*B^5*i^17 + (171)*A^2*B^11*i^17 + (92378)*A^3*B^4*i^10 + (969)*A^3*B^4*i^16 + (969)*A^3*B^10*i^16 + (92378)*A^4*B^3*i^9 + (3876)*A^4*B^3*i^15 + (3876)*A^4*B^9*i^15 + (75582)*A^5*B^2*i^8 + (11628)*A^5*B^2*i^14 + (11628)*A^5*B^8*i^14) * hB + ((317864)*B*i + (158932)*B*i^4 + (54272)*B*i^7 + (27136)*B*i^10 + (2)*B*i^13 + (1)*B*i^16 + (457976)*A + (228988)*A*i^3 + (100928)*A*i^6 + (50464)*A*i^9 + (38)*A*i^12 + (19)*A*i^15 + (316692)*A^2*B^5*i^2 + (152532)*A^2*B^5*i^5 + (76266)*A^2*B^5*i^8 + (342)*A^2*B^5*i^11 + (171)*A^2*B^5*i^14 + (388892)*A^3*B^4*i + (192508)*A^3*B^4*i^4 + (96254)*A^3*B^4*i^7 + (1938)*A^3*B^4*i^10 + (969)*A^3*B^4*i^13 + (432497)*A^4*B^3 + (215764)*A^4*B^3*i^3 + (107882)*A^4*B^3*i^6 + (7752)*A^4*B^3*i^9 + (3876)*A^4*B^3*i^12 + (244188)*A^5*B^2*i^2 + (122094)*A^5*B^2*i^5 + (23256)*A^5*B^2*i^8 + (11628)*A^5*B^2*i^11) * hi + ((90821)*B*i + (130850)*A + (90483)*A^2*B^5*i^2 + (111112)*A^3*B^4*i + (123571)*A^4*B^3 + (69792)*A^5*B^2*i^2) * h7

/-- **"En séparant".** For `a, a₁ ≢ 0`, `(a + a₁ i)^19 = 1` iff `3a - 3a⁴a₁³ = 1` and
`a⁵a₁² + a²a₁⁵ = 0`. -/
theorem K7_separation (a b : ZMod 7) (ha : a ≠ 0) (hb : b ≠ 0) :
    (algebraMap (ZMod 7) K7 a + algebraMap (ZMod 7) K7 b * AdjoinRoot.root F7) ^ 19 = 1 ↔
      3 * a - 3 * a ^ 4 * b ^ 3 = 1 ∧ a ^ 5 * b ^ 2 + a ^ 2 * b ^ 5 = 0 := by
  rw [K7_puissance_19 a b ha hb]
  constructor
  · intro h
    have key : algebraMap (ZMod 7) K7 (3 * a - 3 * a ^ 4 * b ^ 3 - 1) +
        algebraMap (ZMod 7) K7 0 * AdjoinRoot.root F7 +
        algebraMap (ZMod 7) K7 (3 * (a ^ 5 * b ^ 2 + a ^ 2 * b ^ 5)) * AdjoinRoot.root F7 ^ 2
          = 0 := by
      simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, map_zero]
      linear_combination h
    have := K7_coord key
    refine ⟨sub_eq_zero.mp this.1, ?_⟩
    have h3 := this.2.2
    have : (3 : ZMod 7) ≠ 0 := by decide
    exact (mul_eq_zero.mp h3).resolve_left this
  · rintro ⟨h1, h2⟩
    have e1 := congrArg (algebraMap (ZMod 7) K7) h1
    have e2 := congrArg (algebraMap (ZMod 7) K7) h2
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, map_zero] at e1 e2
    linear_combination e1 + 3 * AdjoinRoot.root F7 ^ 2 * e2

/-- `a = -1`, `a₁ = 1`: `-1 + i` is a primitive root of `x^19 = 1`. -/
theorem K7_orderOf_19 : orderOf (-1 + AdjoinRoot.root F7 : K7) = 19 := by
  have h := (K7_separation (-1) 1 (by decide) (by decide)).mpr (by decide)
  simp only [map_neg, map_one, one_mul] at h
  apply orderOf_eq_prime h
  intro h1
  apply K7_i_ne 2
  rw [map_ofNat]
  linear_combination h1

/-!
## [nombres.exemple_racine_primitive] `i - i²` is a primitive root

*(p. 20)*

> il ne reste plus qu'à multiplier entre elles les trois quantités \[ -1,\quad i,\quad -1 + i, \] et le produit $i - i^{2}$ sera une racine primitive de la congruence \[ x^{7^{3} - 1} = 1. \] Donc ici l'expression $i - i^{2}$ jouit de la propriété que, en l'élevant à toutes les puissances, on obtiendra $7^{3} - 1$ expressions différentes et de la forme \[ a + a_{1} i + a_{2} i^{2}. \]

**Lean reading.** `(-1) · i · (-1 + i) = i - i²`, its order is `7³ - 1`, its powers give every
nonzero element of `K7`, and the powers `(i - i²)^k`, `k < 342`, are pairwise distinct
(`K7_racine_primitive`).

**Status.** proved
-/

/-- The product `(-1) · i · (-1 + i) = i - i²` is a primitive root of `x^(7³-1) = 1`: its powers
give the `7³ - 1` nonzero imaginaries `a + a₁ i + a₂ i²`. -/
theorem K7_racine_primitive :
    (-1) * AdjoinRoot.root F7 * (-1 + AdjoinRoot.root F7) =
        AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 ∧
      orderOf (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 : K7) = 7 ^ 3 - 1 ∧
      (∀ x : K7, x ≠ 0 → ∃ k < 7 ^ 3 - 1,
        (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2) ^ k = x) ∧
      Set.InjOn (fun k => (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 : K7) ^ k)
        (Set.Iio (7 ^ 3 - 1)) := by
  have heq : (-1) * AdjoinRoot.root F7 * (-1 + AdjoinRoot.root F7) =
      AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 := by ring
  have hord : orderOf (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 : K7) = 7 ^ 3 - 1 := by
    rw [← heq]
    exact produit_racines_primitives K7_orderOf_neg_one K7_orderOf_i K7_orderOf_19
  have h343 : 7 ^ 3 - 1 = Fintype.card K7 - 1 := by rw [K7_card]; norm_num
  refine ⟨heq, hord, ?_, by rw [← hord]; exact pow_injOn_Iio_orderOf⟩
  rw [h343]
  exact puissances_of_orderOf (K := K7) (by rw [hord, h343])

/-!
## [nombres.exemple_polynome] The congruence of least degree of `i - i²`: `α³ - α + 2 = 0`

*(p. 20)*

> Si nous voulons avoir la congruence de moindre degré d'où dépend notre racine primitive, il faut éliminer $i$ entre les deux équations \[ i^{3} = 2, \qquad \alpha = i - i^{2}. \] On obtient ainsi \[ \alpha^{3} - \alpha + 2 = 0. \]

**Lean reading.** `(i - i²)³ - (i - i²) + 2 = 0` in `K7`, and `X³ - X + 2` (irreducible,
`G7_irreducible`) is the minimal polynomial of `i - i²` over `ZMod 7` (`K7_minpoly`).

**Status.** proved
-/

/-- The new base congruence `j³ - j + 2 = 0 (mod 7)`. -/
noncomputable abbrev G7 : (ZMod 7)[X] := X ^ 3 - X + C 2

theorem G7_natDegree : G7.natDegree = 3 := by unfold G7; compute_degree!

theorem G7_irreducible : Irreducible G7 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [G7_natDegree]; omega)
    (by rw [G7_natDegree]), roots_eq_zero_iff_not_isRoot
      (fun h => by have := G7_natDegree; rw [h] at this; simp at this)]
  intro a
  rw [IsRoot.def]
  simp only [G7, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  revert a
  decide

instance fact_G7 : Fact (Irreducible G7) := ⟨G7_irreducible⟩

/-- Eliminating `i` between `i³ = 2` and `α = i - i²` gives `α³ - α + 2 = 0`, and this is the
congruence of least degree satisfied by `α`. -/
theorem K7_minpoly :
    (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2) ^ 3 -
        (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2) + 2 = (0 : K7) ∧
      minpoly (ZMod 7) (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 : K7) = G7 := by
  have hi := K7_i_cube
  have h7 := K7_seven
  have hz : (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2) ^ 3 -
      (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2) + 2 = (0 : K7) := by
    linear_combination (-(AdjoinRoot.root F7) ^ 3 + 3 * AdjoinRoot.root F7 ^ 2 -
      3 * AdjoinRoot.root F7 - 1) * hi + (AdjoinRoot.root F7 ^ 2 - AdjoinRoot.root F7) * h7
  refine ⟨hz, (minpoly.eq_of_irreducible_of_monic G7_irreducible ?_ ?_).symm⟩
  · simp only [G7, map_add, map_sub, map_pow, aeval_X, map_ofNat]; exact hz
  · unfold G7; monicity!

/-!
## [nombres.nouvelle_base] The new base `i³ - i + 2 = 0`

*(p. 20)*

> Il sera convenable de prendre pour base des imaginaires et de représenter par $i$ la racine de cette équation, en sorte que \[ \Tag{(i)} i^{3} - i + 2 = 0, \] et l'on aura toutes les imaginaires de la forme \[ a + a_{1} i + a_{2} i^{2}, \] en élevant $i$ à toutes les puissances et réduisant par l'équation \Eq{(i)}.

**Lean reading.** In `AdjoinRoot (X³ - X + 2)` over `ZMod 7` the root `j` has order `7³ - 1` and its
powers give all nonzero elements (`nouvelle_base`). The proof sends `j` to `i - i²` by the
`ZMod 7`-algebra map `AdjoinRoot (X³ - X + 2) → K7`.

**Status.** proved
-/

/-- The new base `j³ - j + 2 = 0 (mod 7)`: `j` itself is a primitive root, so all the imaginaries
`a + a₁ j + a₂ j²` are obtained by raising `j` to all powers. -/
theorem nouvelle_base :
    orderOf (AdjoinRoot.root G7) = 7 ^ 3 - 1 ∧
      ∀ x : AdjoinRoot G7, x ≠ 0 → ∃ k < 7 ^ 3 - 1, AdjoinRoot.root G7 ^ k = x := by
  have hroot : aeval (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 : K7) G7 = 0 := by
    have := minpoly.aeval (ZMod 7) (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 : K7)
    rwa [K7_minpoly.2] at this
  let φ := AdjoinRoot.liftAlgHom G7 (Algebra.ofId (ZMod 7) K7)
    (AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2) (by rwa [aeval_def] at hroot)
  have hφ : φ (AdjoinRoot.root G7) = AdjoinRoot.root F7 - AdjoinRoot.root F7 ^ 2 :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hord : orderOf (AdjoinRoot.root G7) = 7 ^ 3 - 1 := by
    rw [← orderOf_injective φ.toRingHom.toMonoidHom φ.toRingHom.injective,
      ← K7_racine_primitive.2.1]
    exact congrArg orderOf hφ
  have hcard : 7 ^ 3 - 1 = Fintype.card (AdjoinRoot G7) - 1 := by rw [imag_card, G7_natDegree]
  refine ⟨hord, ?_⟩
  rw [hcard]
  exact puissances_of_orderOf (K := AdjoinRoot G7) (by rw [hord, hcard])

/-!
## [nombres.autant_de_racines] As many roots as the degree

*(p. 21)*

> Le principal avantage de la nouvelle théorie que nous venons d'exposer est de ramener les congruences à la propriété (si utile dans les équations ordinaires), d'admettre précisément autant de racines qu'il y a d'unités dans l'ordre de leur degré.

**Lean reading.** For every `F : (ZMod p)[X]` there is `ν ≥ 1` such that `F` splits over
`GaloisField p ν` and has there exactly `deg F` roots counted with multiplicity
(`autant_de_racines`). Read with multiplicities, as for ordinary equations; for `F` constant both
sides are `0`.

**Status.** proved (reading)
-/

/-- **As many roots as the degree.** Every congruence `F ≡ 0 (mod p)` of degree `n` has exactly `n`
roots (counted with multiplicity) among the Galois imaginaries of a suitable order `ν`. -/
theorem autant_de_racines (F : (ZMod p)[X]) :
    ∃ ν, 0 < ν ∧ (F.map (algebraMap (ZMod p) (GaloisField p ν))).Splits ∧
      (F.map (algebraMap (ZMod p) (GaloisField p ν))).roots.card = F.natDegree := by
  have : Finite F.SplittingField := Module.finite_of_finite (ZMod p)
  have : Fintype F.SplittingField := Fintype.ofFinite _
  set ν := Module.finrank (ZMod p) F.SplittingField
  have hν : 0 < ν := Module.finrank_pos
  let e : F.SplittingField ≃ₐ[ZMod p] GaloisField p ν := GaloisField.algEquivGaloisField p ν
    (by rw [Nat.card_eq_fintype_card, card_eq_pow_finrank' (p := p)])
  have hs : (F.map (algebraMap (ZMod p) (GaloisField p ν))).Splits := by
    have := (SplittingField.splits F).map (e : F.SplittingField →+* GaloisField p ν)
    rwa [Polynomial.map_map, show ((e : F.SplittingField →+* GaloisField p ν)).comp
      (algebraMap (ZMod p) F.SplittingField) = algebraMap (ZMod p) (GaloisField p ν) from
      e.toAlgHom.comp_algebraMap] at this
  refine ⟨ν, hν, hs, ?_⟩
  rw [← hs.natDegree_eq_card_roots, natDegree_map]

/-!
## [nombres.racines_egales] Removing the equal roots

*(p. 21)*

> La méthode pour avoir toutes ces racines sera très simple. Premièrement, on pourra toujours préparer la congruence donnée $Fx = 0$ de manière qu'elle n'ait plus de racines égales, ou, en d'autres termes, qu'elle n'ait plus de facteur commun avec $F'x = 0$, et le moyen de le faire est évidemment le même que pour les équations ordinaires.

**Lean reading.** The first claim holds: for `F ≠ 0`, the radical `G` of `F` divides `F`, is
squarefree, has no common factor with `G'` (`IsCoprime G G'`, Galois's "en d'autres termes"; over
the perfect field `ZMod p` this is equivalent to squarefreeness) and has the same roots as `F` in
every field (`sans_racines_multiples`). The second is
false modulo `p`: the method of ordinary equations, dividing `F` by `gcd(F, F')`, throws away every
root whose multiplicity is divisible by `p`. For `F = x^p - 1 = (x - 1)^p` one has `F' = 0`, so
`F / gcd(F, F') = 1` although `F` has the root `1` (`methode_ordinaire_echoue`).

**Status.** proved (corrected)
-/

/-- One can always remove the equal roots: the radical of `F` is squarefree, divides `F`, and has
the same roots as `F` in every field. -/
theorem sans_racines_multiples (F : (ZMod p)[X]) (hF : F ≠ 0) :
    ∃ G : (ZMod p)[X], G ∣ F ∧ Squarefree G ∧ IsCoprime G (derivative G) ∧
      ∀ (L : Type) [Field L] [Algebra (ZMod p) L] (y : L), aeval y G = 0 ↔ aeval y F = 0 := by
  refine ⟨UniqueFactorizationMonoid.radical F, UniqueFactorizationMonoid.radical_dvd_self,
    UniqueFactorizationMonoid.squarefree_radical,
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical,
    fun L _ _ y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (UniqueFactorizationMonoid.radical_dvd_self (a := F))
    rw [hc, aeval_mul, h, zero_mul]
  · obtain ⟨n, c, hc⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hF
    have : aeval y (UniqueFactorizationMonoid.radical F) ^ n = 0 := by
      rw [← map_pow, hc, aeval_mul, h, zero_mul]
    exact pow_eq_zero_iff'.mp this |>.1

/-- **The "ordinary" method fails modulo `p`.** For `F = x^p - 1 = (x - 1)^p` one has `F' = 0`, so
`F / gcd(F, F')` is `1`: the method of ordinary equations throws away the root `1`. -/
theorem methode_ordinaire_echoue :
    derivative (X ^ p - 1 : (ZMod p)[X]) = 0 ∧ (X ^ p - 1 : (ZMod p)[X]) = (X - 1) ^ p ∧
      (X ^ p - 1 : (ZMod p)[X]) /
        EuclideanDomain.gcd (X ^ p - 1) (derivative (X ^ p - 1 : (ZMod p)[X])) = 1 ∧
      (X ^ p - 1 : (ZMod p)[X]).IsRoot 1 := by
  have hd : derivative (X ^ p - 1 : (ZMod p)[X]) = 0 := by
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, ZMod.natCast_self, C_0,
      zero_mul]
  have hne : (X ^ p - 1 : (ZMod p)[X]) ≠ 0 := by
    have := X_pow_sub_C_ne_zero hp.out.pos (1 : ZMod p); rwa [map_one] at this
  refine ⟨hd, by rw [sub_pow_char, one_pow], ?_, by simp [IsRoot]⟩
  rw [hd, EuclideanDomain.gcd_zero_right, EuclideanDomain.div_self hne]

/-!
## [nombres.libri] The integer solutions: `gcd(F, x^(p-1) - 1)`

*(p. 21)*

> Ensuite, pour avoir les solutions entières, il suffira, ainsi que M. Libri paraît en avoir fait le premier la remarque, de chercher le plus grand facteur commun à $Fx = 0$ et à $x^{p-1} = 1$.

**Lean reading.** For `F ≠ 0` and `y` in any field containing `ZMod p`: `y` is a root of
`gcd(F, X^(p-1) - 1)` iff `y` is a root of `F`, `y ≠ 0`, and `y ∈ ZMod p` (`libri`, from the general `racines_pgcd`). So the remark is
right except for the solution `0`, which `x^(p-1) = 1` never has; it must be checked separately (or
`x^p - x` used instead).

**Status.** proved (corrected)
-/

private theorem aeval_gcd_eq_zero {L : Type*} [Field L] [Algebra (ZMod p) L] (y : L)
    (g h : (ZMod p)[X]) :
    aeval y (EuclideanDomain.gcd g h) = 0 ↔ aeval y g = 0 ∧ aeval y h = 0 := by
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left g h
    obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right g h
    exact ⟨by rw [ha, aeval_mul, hy, zero_mul], by rw [hb, aeval_mul, hy, zero_mul]⟩
  · rintro ⟨h1, h2⟩
    rw [EuclideanDomain.gcd_eq_gcd_ab g h, map_add, map_mul, map_mul, h1, h2, zero_mul,
      zero_mul, add_zero]

/-- **The solutions of order `ν`.** The roots of `gcd(F, x^(p^ν - 1) - 1)` are the nonzero roots
`y` of `F` with `y ^ p ^ ν = y`, i.e. those whose degree divides `ν`. -/
theorem racines_pgcd {L : Type*} [Field L] [Algebra (ZMod p) L] (F : (ZMod p)[X]) {ν : ℕ}
    (hν : ν ≠ 0) (y : L) :
    aeval y (EuclideanDomain.gcd F (X ^ (p ^ ν - 1) - 1)) = 0 ↔
      aeval y F = 0 ∧ y ≠ 0 ∧ y ^ p ^ ν = y := by
  have h1 : 1 < p ^ ν := Nat.one_lt_pow hν hp.out.one_lt
  rw [aeval_gcd_eq_zero]
  simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun h0 => ?_, ?_⟩, fun ⟨h0, h⟩ => ?_⟩
  · rw [h0, zero_pow (by omega)] at h; exact zero_ne_one h
  · rw [← Nat.sub_add_cancel h1.le, pow_succ, h, one_mul]
  · apply mul_right_cancel₀ h0
    rw [← pow_succ, Nat.sub_add_cancel h1.le, h, one_mul]

/-- **Libri.** For `ν = 1`: the roots of `gcd(F, x^(p-1) - 1)` are exactly the nonzero integer
solutions of `F ≡ 0`; the solution `0`, if any, is missed. -/
theorem libri {L : Type*} [Field L] [Algebra (ZMod p) L] {F : (ZMod p)[X]} (hF : F ≠ 0) (y : L) :
    aeval y (EuclideanDomain.gcd F (X ^ (p - 1) - 1)) = 0 ↔
      aeval y F = 0 ∧ y ≠ 0 ∧ y ∈ Set.range (algebraMap (ZMod p) L) := by
  have := racines_pgcd (L := L) F one_ne_zero y
  rw [pow_one] at this
  rw [this]
  refine and_congr_right fun h1 => and_congr_right fun _ => ?_
  have hint : IsIntegral (ZMod p) y := ⟨F * C F.leadingCoeff⁻¹,
    monic_mul_leadingCoeff_inv hF, by rw [← aeval_def, aeval_mul, h1, zero_mul]⟩
  have h := pow_eq_self_iff hint 1
  rw [pow_one] at h
  rw [h, Nat.dvd_one, minpoly.natDegree_eq_one_iff]
  rfl

/-!
## [nombres.solutions_ordre_nu] The solutions of order `ν`: `gcd(F, x^(p^ν - 1) - 1)`

*(p. 21)*

> Si maintenant on veut avoir les solutions imaginaires du second degré, on cherchera le plus grand facteur commun à $Fx = 0$ et à $x^{p^{2}-1}\! = 1$, et, en général, les solutions de l'ordre $\nu$ seront données par le plus grand commun diviseur à $Fx = 0$ et à $x^{p^{\nu}-1}\! = 1$.

**Lean reading.** The roots of `gcd(F, X^(p^ν - 1) - 1)` are exactly the nonzero roots `y` of `F`
with `y^(p^ν) = y` (`solutions_ordre_nu`, `racines_pgcd`), that is (for `F ≠ 0`) those whose degree divides `ν`
(`racines_pgcd_degre`). So this gcd gives the solutions of every order dividing `ν` (for `ν = 2`,
the nonzero integer solutions as well as those of the second degree), not only those of order `ν`,
and never the solution `0`; the solutions of order exactly `ν` are obtained after removing those of
the orders `d ∣ ν`, `d < ν`.

**Status.** proved (corrected)
-/

theorem solutions_ordre_nu {L : Type*} [Field L] [Algebra (ZMod p) L] (F : (ZMod p)[X]) {ν : ℕ}
    (hν : ν ≠ 0) (y : L) :
    aeval y (EuclideanDomain.gcd F (X ^ (p ^ ν - 1) - 1)) = 0 ↔
      aeval y F = 0 ∧ y ≠ 0 ∧ y ^ p ^ ν = y :=
  racines_pgcd F hν y

/-- The same, in terms of degrees: for `F ≠ 0`, the roots of `gcd(F, x^(p^ν - 1) - 1)` are the
nonzero roots of `F` whose degree divides `ν` (not only those of degree exactly `ν`). -/
theorem racines_pgcd_degre {L : Type*} [Field L] [Algebra (ZMod p) L] {F : (ZMod p)[X]}
    (hF : F ≠ 0) {ν : ℕ} (hν : ν ≠ 0) (y : L) :
    aeval y (EuclideanDomain.gcd F (X ^ (p ^ ν - 1) - 1)) = 0 ↔
      aeval y F = 0 ∧ y ≠ 0 ∧ (minpoly (ZMod p) y).natDegree ∣ ν := by
  rw [racines_pgcd F hν]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
  · have hint : IsIntegral (ZMod p) y := ⟨F * C F.leadingCoeff⁻¹,
      monic_mul_leadingCoeff_inv hF, by rw [← aeval_def, aeval_mul, h1, zero_mul]⟩
    exact (pow_eq_self_iff hint ν).mp h3
  · have hint : IsIntegral (ZMod p) y := ⟨F * C F.leadingCoeff⁻¹,
      monic_mul_leadingCoeff_inv hF, by rw [← aeval_def, aeval_mul, h1, zero_mul]⟩
    exact (pow_eq_self_iff hint ν).mpr h3

section Substitutions

variable (K : Type*) [Field K] [Finite K] [Algebra (ZMod p) K]

/-!
## [nombres.substitutions] The `p^ν (p^ν - 1) ν` substitutions `x_k ↦ x_{(ak+b)^(p^r)}`

*(p. 21)*

> Soit une équation algébrique $fx = 0$, de degré $p^{\nu}$; supposons que les $p^{\nu}$ racines soient désignées par $x_{k}$, en donnant à l'indice $k$ les $p^{\nu}$ valeurs déterminées par la congruence $k^{p^{\nu}}\! =k\ (\mod p)$. Prenons une fonction quelconque rationnelle $V$ des $p^{\nu}$ racines $x_{k}$. Transformons cette fonction en substituant partout à l'indice $k$ l'indice $(ak + b)^{p^{r}}\!$, $a$, $b$, $r$ étant des constantes arbitraires satisfaisant aux conditions de $a^{p^{\nu}-1}\! = 1$, $b^{p^{\nu}}\! = b\ (\mod p)$ et de $r$ entier. En donnant aux constantes $a$, $b$, $r$ toutes les valeurs dont elles sont susceptibles, on obtiendra en tout $p^{\nu}(p^{\nu} - 1)\nu$ manières de permuter les racines entre elles par des substitutions de la forme $[x_{k}, x_{(ak+b)^{p^{r}}}]$, et la fonction $V$ admettra en général par ces substitutions $p^{\nu}(p^{\nu} - 1)\nu$ formes différentes.

**Lean reading.** The indices `k` are the elements of `GaloisField p ν`. `AGammaL K` is the set of
permutations `k ↦ A k^(p^r) + B` (`A ≠ 0`) of a finite field `K`; it is a subgroup, and
`σ ∈ AGammaL K` iff `σ k = (a k + b)^(p^r)` with `a ≠ 0` (`mem_AGammaL_iff`), Galois's form
(`a^(p^ν - 1) = 1` with `a` an imaginary means `a ≠ 0`). The count is exact: the substitutions are
in bijection with `(A, B, r mod ν)`, so there are `q (q - 1) ν` of them (`card_AGammaL`), i.e.
`p^ν (p^ν - 1) ν` (`nombre_substitutions`). This group is `AΓL(1, p^ν)`. "V admettra en général …
formes différentes": for the general linear form `V = ∑ c_k x_k` (distinct coefficients) the
transforms `∑ c_k x_{σ k}`, `σ ∈ AΓL`, are pairwise distinct, so there are exactly `|AΓL|` of them
(`formes_differentes`, in `MvPolynomial`); "en général" is needed, since a symmetric `V` has one
form only.

**Status.** proved
-/

theorem frob_pow_apply (r : ℕ) (k : K) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ r) k = k ^ p ^ r := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

/-- **Galois's group of substitutions** of the imaginaries `k` (the roots of `k ^ p ^ ν = k`):
the maps `k ↦ A k^(p^r) + B` with `A ≠ 0`, i.e. (`mem_AGammaL_iff`) Galois's
`k ↦ (a k + b)^(p^r)` with `a ≠ 0`. This is the group `AΓL(1, p^ν)`. -/
def AGammaL : Subgroup (Equiv.Perm K) where
  carrier := {σ | ∃ r : ℕ, ∃ A : K, A ≠ 0 ∧ ∃ B : K, ∀ k, σ k = A * k ^ p ^ r + B}
  one_mem' := ⟨0, 1, one_ne_zero, 0, fun k => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨r, A, hA, B, hσ⟩ ⟨s, C, hC, D, hτ⟩
    have := charP_of_field (p := p) K
    refine ⟨s + r, A * C ^ p ^ r, mul_ne_zero hA (pow_ne_zero _ hC), A * D ^ p ^ r + B,
      fun k => ?_⟩
    rw [Equiv.Perm.mul_apply, hσ, hτ, add_pow_char_pow, mul_pow, ← pow_mul, ← pow_add]
    ring
  inv_mem' := by
    rintro σ ⟨r, A, hA, B, hσ⟩
    have := charP_of_field (p := p) K
    have := Fintype.ofFinite K
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_ne_zero' (p := p) (K := K))
    refine ⟨m * r, A⁻¹ ^ p ^ (m * r), pow_ne_zero _ (inv_ne_zero hA),
      (-(A⁻¹ * B)) ^ p ^ (m * r), fun k => ?_⟩
    have key : ∀ y : K, (y ^ p ^ r) ^ p ^ (m * r) = y := by
      intro y
      rw [← pow_mul, ← pow_add, show r + m * r = Module.finrank (ZMod p) K * r by rw [hm, Nat.succ_mul, add_comm],
        pow_mul, ← card_eq_pow_finrank', FiniteField.pow_card_pow]
    have h1 : A * (σ⁻¹ k) ^ p ^ r + B = k := by rw [← hσ]; simp
    have h2 : (σ⁻¹ k) ^ p ^ r = A⁻¹ * k + -(A⁻¹ * B) := by
      calc (σ⁻¹ k) ^ p ^ r = A⁻¹ * (A * (σ⁻¹ k) ^ p ^ r) := (inv_mul_cancel_left₀ hA _).symm
        _ = A⁻¹ * (k - B) := by rw [eq_sub_of_add_eq h1]
        _ = A⁻¹ * k + -(A⁻¹ * B) := by ring
    rw [← key (σ⁻¹ k), h2, add_pow_char_pow, mul_pow]

/-- The substitution `k ↦ A k^(p^r) + B` as a permutation. -/
noncomputable def subst (A : Kˣ) (B : K) (r : ℕ) : Equiv.Perm K :=
  ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ r).toEquiv.trans
    (Units.mulLeft A)).trans (Equiv.addRight B)

theorem subst_apply (A : Kˣ) (B : K) (r : ℕ) (k : K) :
    subst (p := p) K A B r k = A * k ^ p ^ r + B := by
  simp only [subst, Equiv.trans_apply, Equiv.coe_addRight, Units.mulLeft_apply]
  rw [AlgEquiv.toEquiv_eq_coe, AlgEquiv.coe_toEquiv, frob_pow_apply]

/-- **Galois's form.** `σ ∈ AΓL` iff `σ k = (a k + b)^(p^r)` for some `a ≠ 0`, `b`, `r`. -/
theorem mem_AGammaL_iff (σ : Equiv.Perm K) :
    σ ∈ AGammaL (p := p) K ↔ ∃ a : K, a ≠ 0 ∧ ∃ b : K, ∃ r : ℕ, ∀ k, σ k = (a * k + b) ^ p ^ r := by
  have := charP_of_field (p := p) K
  constructor
  · rintro ⟨r, A, hA, B, h⟩
    set φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ r
    have hs : ∀ y, ((φ.symm y) ^ p ^ r) = y := fun y => by
      rw [← frob_pow_apply]; exact φ.apply_symm_apply y
    refine ⟨φ.symm A, fun h0 => hA (by rw [← hs A, h0, zero_pow (pow_ne_zero _ hp.out.ne_zero)]),
      φ.symm B, r, fun k => ?_⟩
    rw [h, add_pow_char_pow, mul_pow, hs, hs]
  · rintro ⟨a, ha, b, r, h⟩
    refine ⟨r, a ^ p ^ r, pow_ne_zero _ ha, b ^ p ^ r, fun k => ?_⟩
    rw [h, add_pow_char_pow, mul_pow]

/-- **Count.** There are exactly `q (q - 1) ν` substitutions, `q = p^ν` the number of imaginaries. -/
theorem card_AGammaL :
    Nat.card (AGammaL (p := p) K) =
      Nat.card K * (Nat.card K - 1) * Module.finrank (ZMod p) K := by
  classical
  have := Fintype.ofFinite K
  set ν := Module.finrank (ZMod p) K
  have hν : 0 < ν := Module.finrank_pos
  set φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have hord : orderOf φ = ν := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _
  let Φ : Kˣ × K × Fin ν → AGammaL (p := p) K := fun x =>
    ⟨subst K x.1 x.2.1 x.2.2, ⟨x.2.2, x.1, x.1.ne_zero, x.2.1, subst_apply K _ _ _⟩⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨A, B, r⟩ ⟨A', B', r'⟩ h
    have h' : ∀ k, (A : K) * k ^ p ^ (r : ℕ) + B = A' * k ^ p ^ (r' : ℕ) + B' := fun k => by
      have := congrArg (fun σ : AGammaL (p := p) K => (σ : Equiv.Perm K) k) h
      simpa only [Φ, subst_apply] using this
    have hp0 : ∀ n : ℕ, (0 : K) ^ p ^ n = 0 := fun n => zero_pow (pow_ne_zero _ hp.out.ne_zero)
    have hB : B = B' := by simpa [hp0] using h' 0
    have hA : A = A' := by
      ext; have := h' 1; rw [one_pow, one_pow, mul_one, mul_one, hB] at this
      exact add_right_cancel this
    have hr : φ ^ (r : ℕ) = φ ^ (r' : ℕ) := by
      ext k
      rw [frob_pow_apply, frob_pow_apply]
      have := h' k; rw [hB, hA, add_left_inj] at this
      exact mul_left_cancel₀ A'.ne_zero this
    rw [pow_inj_mod, hord, Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt r'.2] at hr
    rw [hA, hB, Fin.ext hr]
  have hsurj : Function.Surjective Φ := by
    rintro ⟨σ, r, A, hA, B, h⟩
    refine ⟨⟨Units.mk0 A hA, B, ⟨r % ν, Nat.mod_lt _ hν⟩⟩, Subtype.ext (Equiv.ext fun k => ?_)⟩
    simp only [Φ, subst_apply, Units.val_mk0, h]
    rw [← frob_pow_apply, ← frob_pow_apply, ← hord, pow_mod_orderOf]
  rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units, Nat.card_eq_fintype_card (α := K),
    Nat.card_eq_fintype_card (α := Fin ν), Fintype.card_fin]
  ring

end Substitutions

/-- **Count, Galois's form.** On the `p^ν` imaginaries `k` (`k ^ p ^ ν = k`) there are exactly
`p^ν (p^ν - 1) ν` substitutions `k ↦ (a k + b)^(p^r)`. -/
theorem nombre_substitutions {ν : ℕ} (hν : ν ≠ 0) :
    Nat.card (AGammaL (p := p) (GaloisField p ν)) = p ^ ν * (p ^ ν - 1) * ν := by
  rw [card_AGammaL, GaloisField.card p ν hν, GaloisField.finrank p hν]

/-- **"La fonction `V` admettra en général … `p^ν (p^ν - 1) ν` formes différentes."** For the
linear form `V = ∑ c_k x_k` with distinct rational coefficients (a "general" function of the
roots), distinct substitutions of the group give distinct transforms `∑ c_k x_{σ k}`, so `V` takes
exactly as many forms as there are substitutions. -/
theorem formes_differentes (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K] {c : K → ℚ}
    (hc : Function.Injective c) :
    Function.Injective (fun σ : AGammaL (p := p) K =>
      MvPolynomial.rename (σ : Equiv.Perm K) (∑ k, MvPolynomial.C (c k) * MvPolynomial.X k)) ∧
    Nat.card (Set.range (fun σ : AGammaL (p := p) K =>
      MvPolynomial.rename (σ : Equiv.Perm K) (∑ k, MvPolynomial.C (c k) * MvPolynomial.X k))) =
      Nat.card K * (Nat.card K - 1) * Module.finrank (ZMod p) K := by
  classical
  have hinj : Function.Injective (fun σ : AGammaL (p := p) K =>
      MvPolynomial.rename (σ : Equiv.Perm K) (∑ k, MvPolynomial.C (c k) * MvPolynomial.X k)) := by
    intro σ τ h
    simp only [map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X] at h
    apply Subtype.ext; apply Equiv.ext; intro k
    have hcoef := congrArg (fun q : MvPolynomial K ℚ => q.coeff (Finsupp.single ((σ : Equiv.Perm K) k) 1)) h
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj one_ne_zero, (σ : Equiv.Perm K).injective.eq_iff,
      ← Equiv.eq_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hcoef
    exact ((Equiv.eq_symm_apply _).mp (hc hcoef)).symm
  exact ⟨hinj, by rw [Nat.card_range_of_injective hinj, card_AGammaL]⟩

section Resolubilite

variable (K : Type*) [Field K] [Finite K] [Algebra (ZMod p) K]

/-!
## [nombres.suffisance] If the group consists of these substitutions, the equation is solvable by radicals

*(p. 22)*

> Admettons maintenant que l'équation proposée $fx = 0$ soit telle que toute fonction des racines, invariable par les $p^{\nu}(p^{\nu} - 1)\nu$ permutations que nous venons de construire, ait pour cela même une valeur numérique rationnelle. On remarque que, dans ces circonstances, l'équation $fx = 0$ sera soluble par radicaux, et, pour parvenir à cette conséquence, il suffit d'observer que la valeur substituée à $k$, dans chaque indice, peut, se mettre sous les trois formes \[ (ak + b)^{p^{r}}\! = \bigl[a(k + b^{1})\bigr]^{p^{r}}\! = a' k^{p^{r}} + b” = a' (k+b')^{p^{r}}. \] Les personnes habituées à la théorie des équations le verront sans peine.

**Lean reading.** `f : K[X]` in characteristic `0`, roots labelled `x_k = e k` by a bijection
`e : GaloisField p ν ≃ rootSet f Ω`. The hypothesis is read on the values: every element `V` of the
splitting field fixed by those automorphisms whose action on the indices is one of the
substitutions lies in `K`. By the Galois correspondence this is equivalent to "the group of the
equation consists of such substitutions" (`hypothese_iff`), so it is neither weaker nor stronger than
the formal reading. Conclusion: `SolubleParRadicaux f Ω` (`suffisance`). The three forms are
`trois_formes` (with `b¹ = b' = b/a`, `a' = a^(p^r)`, `b'' = b^(p^r)`); what "les personnes habituées"
are to see is that the group is solvable: translations ⊲ affine maps ⊲ `AΓL`, with quotients in
`K^×` and in the cyclic Galois group of `K` (`isSolvable_AGammaL`, via the homomorphisms `partFrob`,
`partLin`). The final step from a solvable group to radicals is the converse of Abel–Ruffini
(`GaloisOeuvres.mem_solvableByRad_of_isSolvable`, proved in `Radicaux.lean`).

**Status.** proved (reading)
-/

omit [Finite K] in
/-- **The three forms** `(ak + b)^(p^r) = [a(k + b')]^(p^r) = a' k^(p^r) + b'' = a'(k + b')^(p^r)`
with `b' = b/a`, `a' = a^(p^r)`, `b'' = b^(p^r)`. -/
theorem trois_formes {a : K} (ha : a ≠ 0) (b : K) (r : ℕ) (k : K) :
    (a * k + b) ^ p ^ r = (a * (k + b / a)) ^ p ^ r ∧
      (a * (k + b / a)) ^ p ^ r = a ^ p ^ r * k ^ p ^ r + b ^ p ^ r ∧
      a ^ p ^ r * k ^ p ^ r + b ^ p ^ r = a ^ p ^ r * (k + b / a) ^ p ^ r := by
  have := charP_of_field (p := p) K
  have e1 : a * (k + b / a) = a * k + b := by field_simp
  refine ⟨by rw [e1], by rw [e1, add_pow_char_pow, mul_pow], ?_⟩
  rw [← mul_pow a (k + b / a), e1, add_pow_char_pow, mul_pow]

omit [Finite K] in
private theorem diff_formula {σ : Equiv.Perm K} {r : ℕ} {A B : K}
    (h : ∀ k, σ k = A * k ^ p ^ r + B) (x y : K) : σ x - σ y = A * (x - y) ^ p ^ r := by
  have := charP_of_field (p := p) K
  rw [h, h, sub_pow_char_pow]; ring

omit [Finite K] in
private theorem lin_eq {σ : Equiv.Perm K} {r : ℕ} {A B : K} (hA : A ≠ 0)
    (h : ∀ k, σ k = A * k ^ p ^ r + B) (k : K) : (σ k - σ 0) / (σ 1 - σ 0) = k ^ p ^ r := by
  rw [diff_formula K h, diff_formula K h, sub_zero, sub_zero, one_pow, mul_one,
    mul_div_cancel_left₀ _ hA]

/-- The exponent `r` of a substitution (some choice of it). -/
noncomputable def degFrob (σ : AGammaL (p := p) K) : ℕ := Classical.choose σ.2

theorem degFrob_spec (σ : AGammaL (p := p) K) :
    ∃ A : K, A ≠ 0 ∧ ∃ B : K, ∀ k, (σ : Equiv.Perm K) k = A * k ^ p ^ degFrob K σ + B :=
  Classical.choose_spec σ.2

/-- The Frobenius part `σ ↦ (k ↦ k^(p^r))` is a homomorphism to the (cyclic) Galois group. -/
noncomputable def partFrob : AGammaL (p := p) K →* (K ≃ₐ[ZMod p] K) where
  toFun σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ degFrob K σ
  map_one' := by
    obtain ⟨A, hA, B, h⟩ := degFrob_spec (p := p) K 1
    ext k
    rw [frob_pow_apply, ← lin_eq K hA h]
    simp
  map_mul' σ τ := by
    obtain ⟨A, hA, B, hσ⟩ := degFrob_spec K σ
    obtain ⟨C, hC, D, hτ⟩ := degFrob_spec K τ
    obtain ⟨E, hE, F, hστ⟩ := degFrob_spec K (σ * τ)
    ext k
    rw [AlgEquiv.mul_apply, frob_pow_apply, frob_pow_apply, frob_pow_apply, ← lin_eq K hE hστ]
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    rw [diff_formula K hσ, diff_formula K hσ, diff_formula K hτ, diff_formula K hτ]
    simp only [sub_zero, one_pow, mul_one]
    rw [mul_pow, mul_div_mul_left _ _ hA, mul_div_cancel_left₀ _ (pow_ne_zero _ hC)]

private theorem affine_of_ker {σ : AGammaL (p := p) K} (hσ : σ ∈ (partFrob (p := p) K).ker) (x y : K) :
    (σ : Equiv.Perm K) x - (σ : Equiv.Perm K) y =
      ((σ : Equiv.Perm K) 1 - (σ : Equiv.Perm K) 0) * (x - y) := by
  obtain ⟨A, hA, B, h⟩ := degFrob_spec K σ
  have hid : ∀ y : K, y ^ p ^ degFrob K σ = y := fun y => by
    rw [← frob_pow_apply]
    rw [MonoidHom.mem_ker] at hσ
    change (partFrob K σ) y = y
    rw [hσ]; rfl
  rw [diff_formula K h, diff_formula K h, hid, hid]
  ring

/-- The multiplier `σ ↦ σ 1 - σ 0` on the affine substitutions. -/
noncomputable def partLin : (partFrob (p := p) K).ker →* Kˣ where
  toFun σ := Units.mk0 ((σ.1 : Equiv.Perm K) 1 - (σ.1 : Equiv.Perm K) 0)
    (sub_ne_zero.mpr (fun h => one_ne_zero ((σ.1 : Equiv.Perm K).injective h)))
  map_one' := by ext; simp
  map_mul' σ τ := by
    ext
    simp only [Units.val_mul, Units.val_mk0, Subgroup.coe_mul, Equiv.Perm.mul_apply]
    exact affine_of_ker K σ.2 _ _

/-- **Galois's group is solvable** (translations ⊲ affine maps ⊲ `AΓL`, abelian quotients). -/
theorem isSolvable_AGammaL : Group.IsSolvable (AGammaL (p := p) K) := by
  have hT : Group.IsSolvable (partLin (p := p) K).ker := by
    apply Group.isSolvable_of_comm
    have trans : ∀ c : (partLin (p := p) K).ker, ∀ x,
        ((c.1.1 : AGammaL (p := p) K) : Equiv.Perm K) x =
          x + ((c.1.1 : AGammaL (p := p) K) : Equiv.Perm K) 0 := by
      intro c x
      have h1 : ((c.1.1 : AGammaL (p := p) K) : Equiv.Perm K) 1 -
          ((c.1.1 : AGammaL (p := p) K) : Equiv.Perm K) 0 = 1 := by
        have := c.2; rw [MonoidHom.mem_ker] at this; exact congrArg Units.val this
      have := affine_of_ker K c.1.2 x 0
      rw [h1] at this; linear_combination this
    intro a b
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext x
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
    set fa := ((a.1.1 : AGammaL (p := p) K) : Equiv.Perm K)
    set fb := ((b.1.1 : AGammaL (p := p) K) : Equiv.Perm K)
    rw [show fa (fb x) = fb x + fa 0 from trans a _, show fb (fa x) = fa x + fb 0 from trans b _,
      show fb x = x + fb 0 from trans b x, show fa x = x + fa 0 from trans a x]
    ring
  have hK : Group.IsSolvable (partFrob (p := p) K).ker :=
    Group.isSolvable_of_ker_le_range (partLin (p := p) K).ker.subtype (partLin K) (by rw [Subgroup.range_subtype])
  exact Group.isSolvable_of_ker_le_range (partFrob (p := p) K).ker.subtype (partFrob K)
    (by rw [Subgroup.range_subtype])

end Resolubilite

/-- The group of the equation, as permutations of the indices `k`, when the roots are labelled
`x_k = e k` by the imaginaries `k`. -/
noncomputable def groupeIndice {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (f : K[X])
    [Fact ((f.map (algebraMap K Ω)).Splits)] {ν : ℕ} (e : GaloisField p ν ≃ f.rootSet Ω) :
    f.Gal →* Equiv.Perm (GaloisField p ν) :=
  (e.symm.permCongrHom : Equiv.Perm (f.rootSet Ω) ≃* Equiv.Perm (GaloisField p ν)).toMonoidHom.comp
    (Gal.galActionHom f Ω)

theorem groupeIndice_injective {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (f : K[X])
    [Fact ((f.map (algebraMap K Ω)).Splits)] {ν : ℕ} (e : GaloisField p ν ≃ f.rootSet Ω) :
    Function.Injective (groupeIndice f e) :=
  e.symm.permCongrHom.injective.comp (Gal.galActionHom_injective f Ω)

/-- Galois's hypothesis "every function of the roots invariant under the substitutions has a
rational value" is equivalent (Galois correspondence) to: every element of the group of the
equation acts on the roots by one of these substitutions. -/
theorem hypothese_iff {K : Type*} [Field K] [CharZero K] (f : K[X]) {G : Type*} [Group G]
    (ρ : f.Gal →* G) (H : Subgroup G) :
    (∀ V : f.SplittingField, (∀ σ : f.Gal, ρ σ ∈ H → σ V = V) →
        V ∈ Set.range (algebraMap K f.SplittingField)) ↔ ∀ σ, ρ σ ∈ H := by
  have : IsGalois K f.SplittingField := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  constructor
  · intro hV σ
    have hfix : IntermediateField.fixedField (H.comap ρ) = ⊥ := by
      rw [eq_bot_iff]
      intro V hV'
      rw [IntermediateField.mem_bot]
      exact hV V fun τ hτ => (IntermediateField.mem_fixedField_iff _ V).mp hV' τ hτ
    have htop : H.comap ρ = ⊤ :=
      (IntermediateField.fixingSubgroup_fixedField (H.comap ρ)).symm.trans
        (by rw [hfix]; exact IntermediateField.fixingSubgroup_bot)
    exact Subgroup.mem_comap.mp (htop ▸ Subgroup.mem_top σ)
  · intro hall V hV
    exact IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed V).mpr fun σ => hV σ (hall σ))

/-- **Galois's sufficient condition.** If the roots of `f` can be labelled `x_k` by the `p^ν`
imaginaries `k` so that every rational function of the roots invariant under the substitutions
`x_k ↦ x_{(ak+b)^(p^r)}` is rational, then `f` is solvable by radicals. -/
theorem suffisance {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (f : K[X]) [Fact ((f.map (algebraMap K Ω)).Splits)] {ν : ℕ}
    (e : GaloisField p ν ≃ f.rootSet Ω)
    (hV : ∀ V : f.SplittingField,
      (∀ σ : f.Gal, groupeIndice f e σ ∈ AGammaL (p := p) (GaloisField p ν) → σ V = V) →
        V ∈ Set.range (algebraMap K f.SplittingField)) :
    SolubleParRadicaux f Ω := by
  have hall := (hypothese_iff f _ _).mp hV
  let g : f.Gal →* AGammaL (p := p) (GaloisField p ν) := (groupeIndice f e).codRestrict _ hall
  have hg : Function.Injective g := fun a b h =>
    groupeIndice_injective f e (congrArg Subtype.val h)
  have := isSolvable_AGammaL (p := p) (GaloisField p ν)
  have hsol : Group.IsSolvable f.Gal := Group.isSolvable_of_isSolvable_injective hg
  have hf0 : f ≠ 0 := (mem_rootSet.mp (e 0).2).1
  intro x hx
  have hxf : aeval x f = 0 := (mem_rootSet.mp hx).2
  apply mem_solvableByRad_of_isSolvable (isAlgebraic_of_mem_rootSet hx).isIntegral
  exact Group.isSolvable_of_surjective (Gal.restrictDvd_surjective (minpoly.dvd K x hxf) hf0)

/-!
## [nombres.reciproque] The converse: a solvable primitive equation has its group in these substitutions

*(p. 22)*

> Cette remarque aurait peu d'importance si je n'étais parvenu à démontrer que, réciproquement, une équation primitive ne saurait être soluble par radicaux, à moins de satisfaire aux conditions que je viens d'énoncer. (J'excepte les équations du neuvième et du vingt-cinquième degré.) Ainsi, pour chaque nombre de la forme $p^{\nu}$, on pourra former un groupe de permutations tel, que toute fonction des racines invariable par ces permutations devra admettre une valeur rationnelle quand l'équation de degré $p^{\nu}$ sera primitive et soluble par radicaux.

**Lean reading.** Formalized as `ReciproqueGalois p`: an irreducible equation of degree `p^ν`
(`p^ν ≠ 9, 25`) with primitive group, solvable by radicals, admits a labelling of its roots by the
imaginaries under which its group consists of substitutions `k ↦ (ak + b)^(p^r)`. **This claim is
false, for every prime `p`** (`not_reciproqueGalois`, in `TheorieNombresClose.lean`). Under the
claim, the order of the group divides the number `p^ν (p^ν - 1) ν` of Galois's substitutions
(`card_gal_dvd`, `reciproque_borne`). For the field `F` with `p²` elements, the group
`AGL(1, p²) ≀ C₂` of the substitutions `(k₁, k₂) ↦ (a k₁ + n₁, b k₂ + n₂)` and
`(k₁, k₂) ↦ (a k₂ + n₁, b k₁ + n₂)` (`a, b ≠ 0`) of the `p⁴` points of `F × F` is primitive and
solvable (`Couronne.couronne_primitif`, `Couronne.couronne_soluble`, in
`TheorieNombresCloseAux2.lean`), and its order, a multiple of `2 (p² - 1)²`
(`Couronne.two_mul_dvd_card`), does not divide `p⁴ (p⁴ - 1) · 4` (`Couronne.arith`). It is the
group of an equation: every transitive group `Γ` of permutations of finitely many letters `x_k`
acts on the field of rational functions of the letters, and the letters are the roots of an
irreducible equation over the field of the functions invariant under `Γ` (the minimal polynomial
of one letter), whose group is `Γ` acting on the letters (`Realisation.equation`,
`Realisation.galActionHom_racine`, `Realisation.primitif`, `Realisation.soluble`, in
`TheorieNombresCloseAux1.lean`). So degree `p⁴` is an exception for every `p`, and the exceptions
are not only `9` and `25`. (For `p = 2`, the solvable primitive group `S₄ ≀ S₂` of degree `16`
also violates the bound: its order `1152` does not divide `16 · 15 · 4`, `ordre_seize`.) The
exceptions `9` and `25` are genuine (e.g. `AGL(2, 3)`). **What is true** (Galois's idea as
completed by Jordan), `reciproque_corrigee` in `TheorieNombresClose.lean`: under the same
hypotheses, without exceptional degrees, the roots can be labelled by the imaginaries so that the
group consists of *linear* substitutions `k ↦ A k + b`, `A` an invertible linear map of the
`ℤ/p`-vector space of the imaginaries (`AGL`), and contains all the translations `k ↦ k + b`;
Galois's substitutions are of this kind (`AGammaL_le_AGL`), and the degree is necessarily of the
form `p^ν` (`reciproque_corrigee_degre`). This is a necessary condition only, not a criterion; it
does not state the rest of Jordan's description, that the stabilizer of a root acts irreducibly on
the `ℤ/p`-vector space of the imaginaries. For `ν = 1` the printed claim itself is true: it is
Galois's theorem on equations of prime degree (Mémoire, Prop. VII–VIII), `reciproque_premier`. Its
group core (`affine_of_prime_card`) labels the `p` objects by `C^k x₀`, `C` a generator of the
regular normal subgroup of order `p` (the last nontrivial term of the derived series), and
conjugation by `g` sends `C` to `C^a`, so `g` acts by `k ↦ a k + b`.

**Status.** proved (corrected)
-/

/-- If the group of a labelled equation of degree `p^ν` consists of Galois's substitutions, its
order divides `p^ν (p^ν - 1) ν`. -/
theorem card_gal_dvd {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (f : K[X])
    [Fact ((f.map (algebraMap K Ω)).Splits)] {ν : ℕ} (hν : ν ≠ 0)
    (e : GaloisField p ν ≃ f.rootSet Ω)
    (h : ∀ σ, groupeIndice f e σ ∈ AGammaL (p := p) (GaloisField p ν)) :
    Nat.card f.Gal ∣ p ^ ν * (p ^ ν - 1) * ν := by
  let g : f.Gal →* AGammaL (p := p) (GaloisField p ν) := (groupeIndice f e).codRestrict _ h
  have hg : Function.Injective g := fun a b hab =>
    groupeIndice_injective f e (congrArg Subtype.val hab)
  rw [← nombre_substitutions hν]
  exact Subgroup.card_dvd_of_injective g hg

/-- **Galois's converse claim**, read literally: a primitive equation of degree `p^ν`
(`p^ν ≠ 9, 25`) that is solvable by radicals has its roots labelled by the imaginaries `k` so that
its group consists of substitutions `x_k ↦ x_{(ak+b)^(p^r)}`. This is **false** for every prime:
it is refuted in `TheorieNombresClose.lean` (`not_reciproqueGalois`; see the unit
`nombres.reciproque`). -/
def ReciproqueGalois (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (f : K[X])
    [Fact ((f.map (algebraMap K Ω)).Splits)] (ν : ℕ), ν ≠ 0 → ℓ ^ ν ≠ 9 → ℓ ^ ν ≠ 25 →
    Irreducible f → f.natDegree = ℓ ^ ν →
    MulAction.IsPreprimitive (groupe f Ω) (f.rootSet Ω) → SolubleParRadicaux f Ω →
    ∃ e : GaloisField ℓ ν ≃ f.rootSet Ω,
      ∀ σ : f.Gal, groupeIndice f e σ ∈ AGammaL (p := ℓ) (GaloisField ℓ ν)

/-- What `ReciproqueGalois` would give: the order of the group of such an equation divides
`p^ν (p^ν - 1) ν`. The primitive solvable group `S₄ ≀ S₂` of degree `16` (order `1152`) violates
this bound (`16 · 15 · 4 = 960`). -/
theorem reciproque_borne (ℓ : ℕ) [Fact ℓ.Prime] (H : ReciproqueGalois ℓ) (K Ω : Type) [Field K]
    [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (f : K[X])
    [Fact ((f.map (algebraMap K Ω)).Splits)] (ν : ℕ) (hν : ν ≠ 0) (h9 : ℓ ^ ν ≠ 9)
    (h25 : ℓ ^ ν ≠ 25) (hirr : Irreducible f) (hdeg : f.natDegree = ℓ ^ ν)
    (hprim : MulAction.IsPreprimitive (groupe f Ω) (f.rootSet Ω)) (hsol : SolubleParRadicaux f Ω) :
    Nat.card f.Gal ∣ ℓ ^ ν * (ℓ ^ ν - 1) * ν := by
  obtain ⟨e, he⟩ := H K Ω f ν hν h9 h25 hirr hdeg hprim hsol
  exact card_gal_dvd f hν e he

theorem ordre_seize : ¬ (1152 ∣ 2 ^ 4 * (2 ^ 4 - 1) * 4) := by decide

/-- **Group core of the converse for `ν = 1`.** A solvable primitive group of permutations of `p`
objects (`p` prime) is, for a suitable labelling of the objects by `ZMod p`, made of substitutions
`k ↦ a k + b`, `a ≠ 0`. -/
theorem affine_of_prime_card {X : Type*} [Finite X] (G : Subgroup (Equiv.Perm X))
    [Group.IsSolvable G] [MulAction.IsPreprimitive G X] (hX : Nat.card X = p) :
    ∃ e : ZMod p ≃ X, ∀ g ∈ G, ∃ a : ZMod p, a ≠ 0 ∧ ∃ b : ZMod p,
      ∀ k, e.symm (g (e k)) = a * k + b := by
  classical
  have hX1 : 1 < Nat.card X := hX ▸ hp.out.one_lt
  obtain ⟨x₀⟩ : Nonempty X := Nat.card_pos_iff.mp (by omega) |>.1
  have hG : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hX1
    obtain ⟨y, hy⟩ := exists_ne x₀
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ y
    have : g = 1 := by
      have : g ∈ (⊤ : Subgroup G) := Subgroup.mem_top g
      rw [h] at this; exact this
    rw [this, one_smul] at hg; exact hy hg.symm
  obtain ⟨A, hAn, hA, hcomm⟩ := exists_normal_comm G hG
  have hcard : Nat.card A = p := (card_normal_comm A hA hcomm).trans hX
  have := isCyclic_of_prime_card hcard
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := A)
  have hoc : orderOf c = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc, hcard]
  -- the permutation `C` of `X`
  set C : Equiv.Perm X := ((c : G) : Equiv.Perm X)
  have hC : ∀ j : ℕ, ((c ^ j : A) : G) = (c : G) ^ j := fun j => by simp
  have hoC : orderOf C = p := by
    rw [← hoc]
    have h1 : orderOf (c : G) = orderOf c := Subgroup.orderOf_coe c
    have h2 : orderOf ((c : G) : Equiv.Perm X) = orderOf (c : G) := Subgroup.orderOf_coe (c : G)
    rw [h2, h1]
  -- transitivity of `A`
  have hfix : MulAction.fixedPoints A X ≠ Set.univ := by
    intro h
    apply hA
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    apply Subtype.ext; apply Equiv.ext; intro x
    exact MulAction.mem_fixedPoints.mp (h ▸ Set.mem_univ x) ⟨n, hn⟩
  have htr : MulAction.IsPretransitive A X :=
    MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfix
  have hsm : ∀ j : ℕ, c ^ j • x₀ = (C ^ j) x₀ := fun j => by
    simp [Subgroup.smul_def, Equiv.Perm.smul_def, C]
  -- every point is `C^j x₀`
  have hpt : ∀ y : X, ∃ j : ℕ, (C ^ j) x₀ = y := by
    intro y
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A x₀ y
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hc a)
    exact ⟨j, by rw [← ha, ← hj, hsm]⟩
  -- the labelling `k ↦ C^k x₀`
  have hφ : Function.Bijective (fun a : A => a • x₀) :=
    Function.Surjective.bijective_of_nat_card_le (f := fun a : A => a • x₀)
      (fun y => MulAction.exists_smul_eq A x₀ y) (by rw [hcard, hX])
  have hψ : Function.Injective (fun k : ZMod p => c ^ k.val) := by
    intro k l h
    have := pow_injOn_Iio_orderOf (x := c) (by rw [hoc]; exact ZMod.val_lt k)
      (by rw [hoc]; exact ZMod.val_lt l) h
    exact ZMod.val_injective p this
  have he : Function.Bijective (fun k : ZMod p => (C ^ k.val) x₀) := by
    have hinj : Function.Injective (fun k : ZMod p => (C ^ k.val) x₀) := by
      intro k l h
      apply hψ
      apply hφ.1
      simp only [hsm]; exact h
    exact hinj.bijective_of_nat_card_le (by rw [hX, Nat.card_zmod])
  let e : ZMod p ≃ X := Equiv.ofBijective _ he
  refine ⟨e, fun g hg => ?_⟩
  let g' : G := ⟨g, hg⟩
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr
    (hc ⟨g' * (c : G) * g'⁻¹, hAn.conj_mem _ c.2 g'⟩)
  have hm' : g * C * g⁻¹ = C ^ m := by
    have := congrArg (fun a : A => ((a : G) : Equiv.Perm X)) hm
    simp only [hC] at this
    rw [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at this
    exact this.symm
  have hmk : ∀ k : ℕ, g * C ^ k = C ^ (m * k) * g := fun k => by
    rw [pow_mul, ← hm', conj_pow, inv_mul_cancel_right]
  obtain ⟨n, hn⟩ := hpt (g x₀)
  have hpow : ∀ j : ℕ, (C ^ ((j : ZMod p).val)) = C ^ j := fun j => by
    rw [ZMod.val_natCast, ← hoC, pow_mod_orderOf]
  refine ⟨(m : ZMod p), ?_, (n : ZMod p), fun k => ?_⟩
  · intro h0
    have hdvd : orderOf C ∣ m := by
      rw [hoC]; exact (ZMod.natCast_eq_zero_iff m p).mp h0
    rw [orderOf_dvd_iff_pow_eq_one.mp hdvd] at hm'
    have : C = 1 := by
      have h2 : g * C = g := by rw [← mul_one (g * C), ← inv_mul_cancel g, ← mul_assoc, hm', one_mul]
      exact mul_eq_left.mp h2
    rw [this, orderOf_one] at hoC
    exact hp.out.one_lt.ne hoC
  · rw [Equiv.symm_apply_eq]
    show g ((C ^ k.val) x₀) = (C ^ ((m : ZMod p) * k + n).val) x₀
    have hk : (m : ZMod p) * k + n = ((m * k.val + n : ℕ) : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hk, hpow, pow_add, Equiv.Perm.mul_apply, hn, ← Equiv.Perm.mul_apply, hmk,
      Equiv.Perm.mul_apply]


/-- **The converse holds for `ν = 1`** (Galois's theorem on equations of prime degree): an
irreducible equation of prime degree `p` with primitive group, solvable by radicals, admits a
labelling of its roots by the imaginaries of order `1` (the integers mod `p`) under which its group
consists of substitutions `x_k ↦ x_{ak+b}`. This is `ReciproqueGalois` for `ν = 1`. -/
theorem reciproque_premier {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (f : K[X]) [Fact ((f.map (algebraMap K Ω)).Splits)] (hirr : Irreducible f)
    (hdeg : f.natDegree = p ^ 1) (hprim : MulAction.IsPreprimitive (groupe f Ω) (f.rootSet Ω))
    (hsol : SolubleParRadicaux f Ω) :
    ∃ e : GaloisField p 1 ≃ f.rootSet Ω,
      ∀ σ : f.Gal, groupeIndice f e σ ∈ AGammaL (p := p) (GaloisField p 1) := by
  have hdeg0 : (f.map (algebraMap K Ω)).degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap K Ω)) hdeg0
  have hxr : x ∈ f.rootSet Ω := by
    rw [mem_rootSet]; exact ⟨hirr.ne_zero, by rwa [aeval_def, eval₂_eq_eval_map]⟩
  have hG : Group.IsSolvable f.Gal :=
    isSolvable_gal_of_irreducible (hsol x hxr) hirr (mem_rootSet.mp hxr).2
  have : Group.IsSolvable (groupe f Ω) :=
    Group.isSolvable_of_surjective (Gal.galActionHom f Ω).rangeRestrict_surjective
  have hcard : Nat.card (f.rootSet Ω) = p := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hirr.separable
      (Fact.out : (f.map (algebraMap K Ω)).Splits), hdeg, pow_one]
  obtain ⟨e₀, he₀⟩ := affine_of_prime_card (groupe f Ω) hcard
  let ψ := (GaloisField.equivZmodP p).toRingEquiv
  refine ⟨ψ.toEquiv.trans e₀, fun σ => ?_⟩
  obtain ⟨a, ha, b, hab⟩ := he₀ (Gal.galActionHom f Ω σ) ⟨σ, rfl⟩
  refine ⟨0, ψ.symm a, by simpa using ha, ψ.symm b, fun k => ?_⟩
  rw [pow_zero, pow_one]
  change ψ.symm (e₀.symm (Gal.galActionHom f Ω σ (e₀ (ψ k)))) = _
  rw [hab, map_add, map_mul, RingEquiv.symm_apply_apply]

/-!
## [nombres.degre_primitive] Only degrees `p^ν` are both primitive and solvable

*(p. 22)*

> D'ailleurs, il n'y a que les équations d'un pareil degré $p^{\nu}$ qui soient à la fois primitives et solubles par radicaux.

**Lean reading.** An irreducible equation (characteristic `0`) whose group acts primitively on the
roots and which is solvable by radicals has degree `q^k` for a prime `q` (`degre_primitive`; degree
`1 = q^0` is included). Group-theoretic core (`card_premier_puissance`): a solvable primitive
permutation group of a finite set `X` has `|X|` a prime power. Galois gives no proof here; the
proof takes the last nontrivial term `A` of the derived series (abelian, normal), which is
transitive (primitivity) hence regular (`card_normal_comm`, in the preliminaries), and its `q`-torsion, also normal, hence
also regular, so `A` has exponent `q`. The step from radicals to a solvable group is mathlib's
Abel–Ruffini (`isSolvable_gal_of_irreducible`).

**Status.** proved
-/

/-- **Group-theoretic core.** A solvable primitive permutation group acts on a set whose
cardinality is a prime power. -/
theorem card_premier_puissance {X : Type*} [Finite X] [Nonempty X] (G : Subgroup (Equiv.Perm X))
    [Group.IsSolvable G] [MulAction.IsPreprimitive G X] :
    ∃ q k : ℕ, q.Prime ∧ Nat.card X = q ^ k := by
  classical
  by_cases hX : Nat.card X = 1
  · exact ⟨2, 0, Nat.prime_two, by rw [hX, pow_zero]⟩
  have hex : ∃ n, Subgroup.derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  set n₀ := Nat.find hex
  have hn₀ : Subgroup.derivedSeries G n₀ = ⊥ := Nat.find_spec hex
  have hn₀0 : n₀ ≠ 0 := by
    intro h0
    rw [h0, Subgroup.derivedSeries_zero] at hn₀
    apply hX
    obtain ⟨x⟩ := ‹Nonempty X›
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨x⟩⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
    have : g = 1 := by
      have : g ∈ (⊤ : Subgroup G) := Subgroup.mem_top g
      rw [hn₀] at this; exact this
    rw [this, one_smul]
  set A := Subgroup.derivedSeries G (n₀ - 1)
  have hA : A ≠ ⊥ := Nat.find_min hex (by omega)
  have hAA : ⁅A, A⁆ = ⊥ := by
    rw [← Subgroup.derivedSeries_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₀0)]; exact hn₀
  have hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb => by
    have := Subgroup.commutator_mem_commutator ha hb
    rw [hAA, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  have hAn : A.Normal := Subgroup.derivedSeries_normal G _
  obtain ⟨q, hq, hqA⟩ := Nat.exists_prime_and_dvd (fun h => hA (Subgroup.card_eq_one.mp h))
  have := Fact.mk hq
  let B : Subgroup G :=
    { carrier := {g | g ∈ A ∧ g ^ q = 1}
      one_mem' := ⟨A.one_mem, one_pow q⟩
      mul_mem' := fun {a b} ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (hcomm a ha.1 b hb.1), ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hBn : B.Normal := ⟨fun g hg c => ⟨hAn.conj_mem g hg.1 c, by
    rw [conj_pow, hg.2, mul_one, mul_inv_cancel]⟩⟩
  have hBA : B ≤ A := fun g hg => hg.1
  have hB : B ≠ ⊥ := by
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hqA
    intro hB0
    have hyB : (y : G) ∈ B := ⟨y.2, by
      have := pow_orderOf_eq_one y; rw [hy] at this
      exact congrArg Subtype.val this⟩
    rw [hB0, Subgroup.mem_bot] at hyB
    have : y = 1 := Subtype.ext hyB
    rw [this, orderOf_one] at hy
    exact hq.one_lt.ne hy
  have hcB : Nat.card B = Nat.card X :=
    card_normal_comm B hB fun a ha b hb => hcomm a ha.1 b hb.1
  have hcA : Nat.card A = Nat.card X := card_normal_comm A hA hcomm
  have hBA' : B = A := Subgroup.eq_of_le_of_card_ge hBA (by rw [hcA, hcB])
  have hp : IsPGroup q A := by
    rw [IsPGroup.iff_orderOf]
    intro a
    have ha : (a : G) ^ q = 1 := by
      have : (a : G) ∈ B := by rw [hBA']; exact a.2
      exact this.2
    have : orderOf a ∣ q := orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using ha))
    rcases (Nat.dvd_prime hq).mp this with h | h
    · exact ⟨0, by rw [h, pow_zero]⟩
    · exact ⟨1, by rw [h, pow_one]⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
  exact ⟨q, k, hq, hcA ▸ hk⟩

/-- **Only degrees `p^ν`.** An irreducible equation whose group is primitive and which is solvable
by radicals has prime-power degree. -/
theorem degre_primitive {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (f : K[X]) [Fact ((f.map (algebraMap K Ω)).Splits)] (hirr : Irreducible f)
    (hprim : MulAction.IsPreprimitive (groupe f Ω) (f.rootSet Ω))
    (hsol : SolubleParRadicaux f Ω) : ∃ q k : ℕ, q.Prime ∧ f.natDegree = q ^ k := by
  have hdeg : (f.map (algebraMap K Ω)).degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap K Ω)) hdeg
  have hxr : x ∈ f.rootSet Ω := by
    rw [mem_rootSet]; exact ⟨hirr.ne_zero, by rwa [aeval_def, eval₂_eq_eval_map]⟩
  have hG : Group.IsSolvable f.Gal :=
    isSolvable_gal_of_irreducible (hsol x hxr) hirr (mem_rootSet.mp hxr).2
  have : Group.IsSolvable (groupe f Ω) :=
    Group.isSolvable_of_surjective (Gal.galActionHom f Ω).rangeRestrict_surjective
  have : Nonempty (f.rootSet Ω) := ⟨⟨x, hxr⟩⟩
  obtain ⟨q, k, hq, hk⟩ := card_premier_puissance (groupe f Ω)
  refine ⟨q, k, hq, ?_⟩
  rw [← hk, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hirr.separable (Fact.out : (f.map (algebraMap K Ω)).Splits)]

/-!
## [nombres.caracteres] The converse gives characters of solvability

*(p. 22)*

> Le théorème général que je viens d'énoncer précise et développe les conditions que j'avais données dans le *Bulletin* du mois d'avril. Il indique le moyen de former une fonction des racines dont la valeur sera rationnelle, toutes les fois que l'équation primitive de degré $p^{\nu}$ sera soluble par radicaux, et mène, par conséquent, aux caractères de résolubilité de ces équations, par des calculs sinon praticables, du moins qui sont possibles en théorie.

**Lean reading.** Not a new theorem: the claimed criterion is the conjunction of the sufficiency
(`nombres.suffisance`) and of the converse (`nombres.reciproque`), and the "fonction des racines"
is a function whose formal stabilizer is the group of substitutions, so that its value is rational
exactly when the group of the equation lies in that group (`hypothese_iff`, `formes_differentes`).
Since the converse is false in general (`not_reciproqueGalois`, in `TheorieNombresClose.lean`;
it holds for `ν = 1`, `reciproque_premier`), the
announced characters of solvability are correct only for `ν = 1` and the exceptional degrees are
not just `9` and `25`. The computational part ("calculs … possibles en théorie", a resolvent and
the search for its rational roots) is procedural. No further Lean statement.

**Status.** remark
-/

/-!
## [nombres.cas_nu_un] The case `ν = 1`: `p (p - 1)` substitutions `x_k ↦ x_{ak+b}`

*(p. 23)*

> Il est à remarquer que, dans le cas où $\nu = 1$, les diverses valeurs de $k$ ne sont autre chose que la suite des nombres entiers. Les substitutions de la forme $(x_{k}, x_{ak+b})$ seront au nombre de $p(p - 1)$.

**Lean reading.** For `ν = 1` the indices are `ZMod p`, every substitution is `k ↦ a k + b` with
`a ≠ 0` (the Frobenius is trivial), and there are `p (p - 1)` of them (`cas_nu_un`).

**Status.** proved
-/

/-- **The case `ν = 1`.** The indices are the integers mod `p`, the substitutions are the
`k ↦ a k + b`, and there are `p (p - 1)` of them. -/
theorem cas_nu_un :
    Nat.card (AGammaL (p := p) (ZMod p)) = p * (p - 1) ∧
      ∀ σ ∈ AGammaL (p := p) (ZMod p), ∃ a : ZMod p, a ≠ 0 ∧ ∃ b, ∀ k, σ k = a * k + b := by
  refine ⟨?_, ?_⟩
  · rw [card_AGammaL, Nat.card_zmod, Module.finrank_self, mul_one]
  · rintro σ ⟨r, A, hA, B, h⟩
    exact ⟨A, hA, B, fun k => by rw [h, ZMod.pow_card_pow]⟩

/-!
## [nombres.resolvante] The resolvent has degree `1 · 2 · 3 ⋯ (p - 2)`

*(p. 23)*

> La fonction qui, dans le cas des équations solubles par radicaux, doit avoir une valeur rationnelle, dépendra, en général, d'une équation de degré $1 · 2 · 3 \dots (p - 2)$, à laquelle il faudra, par conséquent, appliquer la méthode des racines rationnelles.

**Lean reading.** A function invariant under the `p (p - 1)` substitutions takes, under all
permutations of the roots, at most (in general exactly) as many values as the index of the group,
and the equation having these values as roots has that degree. The index of the affine group in
`Perm (ZMod p)` is `(p - 2)!` (`resolvante`). The "méthode des racines rationnelles" is procedural.

**Status.** proved (reading)
-/

/-- **The resolvent for `ν = 1`.** The function invariant under the `p (p - 1)` substitutions
takes `1 · 2 · 3 ⋯ (p - 2)` values under all permutations: the index of the group is `(p - 2)!`. -/
theorem resolvante : (AGammaL (p := p) (ZMod p)).index = (p - 2).factorial := by
  have h := (AGammaL (p := p) (ZMod p)).index_mul_card
  rw [cas_nu_un.1, Nat.card_perm, Nat.card_zmod] at h
  have h2 := hp.out.two_le
  rw [← Nat.mul_factorial_pred hp.out.ne_zero, ← Nat.mul_factorial_pred (by omega : p - 1 ≠ 0),
    show p - 1 - 1 = p - 2 by omega] at h
  have hpos : 0 < p * (p - 1) := Nat.mul_pos hp.out.pos (by omega)
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h]; ring

end GaloisOeuvres.TheorieNombres
