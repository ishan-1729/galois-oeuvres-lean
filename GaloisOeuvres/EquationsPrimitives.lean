import GaloisOeuvres.Radicaux

/-!
# Des équations primitives qui sont solubles par radicaux

*On primitive equations solvable by radicals (fragment).* Pages 51–61 of the 1897 edition.

Bibliographic note of the 1846/1897 editors: *Voir* la Note 1 de la page 33 (the note on the
publication of the posthumous papers).

Sections: (opening) (p. 51), Des équations primitives de degrée $p^{2}$ (pp. 53–61).
The full text of each section is in `data/oeuvres.json`.

## How the fragment is read

Galois's *groupe de l'équation* is a group of permutations of the roots; group-theoretic
statements are therefore made either for a group `G` acting on a finite set `X` (faithfully when
needed, `FaithfulSMul`) or for a subgroup of `Equiv.Perm X`. *Primitive* is mathlib's
`IsPreprimitive` (transitive, and the only blocks are the trivial ones); a *système de lettres
conjointes* is a block (`MulAction.IsBlock`). In the section on the degree `p²`, the letters are
`a_{k₁,k₂}` with `(k₁, k₂) ∈ ℤ/p × ℤ/p`, a *substitution linéaire* is the map `affine2` of Galois's
formula (A), and the *groupe réduit* acts on the `p + 1` letters `b_0, …, b_{p-1}, b_{1/0}`, read
as the projective line `OnePoint (ℤ/p)` on which `GL(2, ℤ/p)` acts by `k ↦ (mk + n)/(rk + s)`
(mathlib's `OnePoint.instGLAction`). Galois's *substitution de l'ordre `k`* means, in this fragment,
a substitution which *moves `k` letters* (for instance a substitution "de l'ordre `p² - p`" leaves
`p` letters in place).

Two of Galois's intermediate claims are false; the group `AGL(1, p) ≀ C₂` (`couronne`) refutes
both (units `primitives.systemes` and `primitives.p2.stabilisateur`).
-/

namespace GaloisOeuvres.EquationsPrimitives

open Polynomial MulAction OnePoint
open scoped commutatorElement Pointwise

/-! ### Helpers used in several units -/

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  rcases (Nat.dvd_prime Nat.prime_two).mp this with h1 | h1
  · exact (Fact.out : p.Prime).one_lt.ne' h1
  · exact hp h1

/-- An explicit affine substitution of the `p²` letters `a_{k₁,k₂}`:
`(k₁, k₂) ↦ (m₁ k₁ + n₁ k₂ + α₁, m₂ k₁ + n₂ k₂ + α₂)` (Galois's formula (A)). -/
def affine2 {R : Type*} [CommRing R] (m₁ n₁ α₁ m₂ n₂ α₂ : R) (k : R × R) : R × R :=
  (m₁ * k.1 + n₁ * k.2 + α₁, m₂ * k.1 + n₂ * k.2 + α₂)

/-- **When is a linear transformation a substitution?** The transformation (A) is a bijection of the
`p²` letters if and only if `m₁ n₂ - m₂ n₁` is not divisible by `p`. -/
theorem bijective_affine2_iff (m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p) :
    Function.Bijective (affine2 m₁ n₁ α₁ m₂ n₂ α₂) ↔ m₁ * n₂ - m₂ * n₁ ≠ 0 := by
  constructor
  · intro hb hdet
    have key : ∃ v : ZMod p × ZMod p, v ≠ 0 ∧
        affine2 m₁ n₁ α₁ m₂ n₂ α₂ v = affine2 m₁ n₁ α₁ m₂ n₂ α₂ 0 := by
      by_cases h : m₁ = 0 ∧ n₁ = 0
      · by_cases h' : m₂ = 0 ∧ n₂ = 0
        · refine ⟨(1, 0), by simp, ?_⟩
          simp [affine2, h.1, h.2, h'.1, h'.2]
        · refine ⟨(n₂, -m₂), fun hv => h' ?_, ?_⟩
          · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at hv
            exact ⟨hv.2, hv.1⟩
          · simp only [affine2, h.1, h.2, Prod.mk.injEq, Prod.fst_zero, Prod.snd_zero]
            constructor <;> ring
      · refine ⟨(n₁, -m₁), fun hv => h ?_, ?_⟩
        · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at hv
          exact ⟨hv.2, hv.1⟩
        · simp only [affine2, Prod.mk.injEq, Prod.fst_zero, Prod.snd_zero]
          constructor
          · ring
          · linear_combination -hdet
    obtain ⟨v, hv, he⟩ := key
    exact hv (hb.1 he)
  · intro hdet
    apply Finite.injective_iff_bijective.mp
    intro a b hab
    simp only [affine2, Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    have e1 : (m₁ * n₂ - m₂ * n₁) * (a.1 - b.1) = 0 := by linear_combination n₂ * h1 - n₁ * h2
    have e2 : (m₁ * n₂ - m₂ * n₁) * (a.2 - b.2) = 0 := by linear_combination m₁ * h2 - m₂ * h1
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hdet))
      (sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left hdet))

end Helpers

/-!
## [primitives.equation_primitive] Équation primitive

*(p. 51)*

> Cherchons, en général, dans quel cas une équation primitive est soluble par radicaux.

**Lean reading.** Galois uses the notion of primitive equation from the Mémoire: an irreducible
equation which cannot be decomposed, by means of an auxiliary equation, into several equations of
lower degree. In terms of the group, the roots cannot be distributed into systems (blocks) that the
substitutions of the group permute among themselves. `Primitive p Ω` says that the Galois group of
`p`, acting on the roots of `p` in `Ω`, is `IsPreprimitive`: transitive (which, for a separable
`p`, is irreducibility) and without nontrivial blocks. The action is faithful (`faithfulSMul_gal`),
so this is a property of Galois's group of permutations.

**Status.** definition
-/

section EquationPrimitive

variable {K : Type*} [Field K]

/-- **Équation primitive.** The group of the equation (its Galois group acting on the roots in `Ω`)
is primitive: it is transitive and the only blocks are the trivial ones, i.e. the roots cannot be
distributed into systems that its substitutions permute among themselves. -/
def Primitive (p : K[X]) (Ω : Type*) [Field Ω] [Algebra K Ω]
    [Fact ((p.map (algebraMap K Ω)).Splits)] : Prop :=
  IsPreprimitive p.Gal (p.rootSet Ω)

/-- The Galois group acts faithfully on the roots. -/
instance faithfulSMul_gal (p : K[X]) (Ω : Type*) [Field Ω] [Algebra K Ω]
    [Fact ((p.map (algebraMap K Ω)).Splits)] : FaithfulSMul p.Gal (p.rootSet Ω) :=
  ⟨fun h => Gal.galActionHom_injective p Ω (Equiv.ext h)⟩

end EquationPrimitive

/-!
## [primitives.theoreme] Théorème (cité)

*(p. 51)*

> Pour qu'une équation primitive soit résoluble par radicaux, il faut que son degré soit de la forme $p^{\nu}$, $p$ étant premier.

**Lean reading.** The group-theoretic core is `card_eq_prime_pow'`: a solvable group acting
primitively on a finite nonempty set has prime-power degree. The proof is the modern one, not
Galois's (whose sketch, in the following paragraphs, goes through intermediate claims that are
partly false; see `primitives.systemes` and `primitives.indices`): the last nontrivial term `A` of
the derived series is commutative and normal; for a prime `q` dividing `|A|`, the elements of `A`
of order dividing `q` form a nontrivial normal subgroup `E`, which is transitive because `G` is
primitive (`IsPreprimitive.isQuasiPreprimitive`), and regular because it is commutative
(`exists_regular_elementary_normal`); so `N = |E| = q^k`. The field version `theoreme`: if `p` is
irreducible over a field of characteristic `0`, its Galois group is primitive on the roots in an
algebraically closed `Ω`, and its roots are solvable by radicals, then `natDegree p = q^ν` with `q`
prime. Solvability of the Galois group comes from mathlib's Abel–Ruffini direction
(`isSolvable_gal_of_irreducible`). Irreducibility is part of Galois's notion of primitive equation;
the exponent `ν` may be `0` only for a linear equation.

**Status.** proved
-/

section Theoreme

variable {G X : Type*} [Group G] [MulAction G X]

/-- A nontrivial solvable group has a nontrivial commutative normal subgroup (the last nontrivial
term of its derived series). -/
private lemma exists_comm_normal [hG : Group.IsSolvable G] [Nontrivial G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  have hex : ∃ n, Subgroup.derivedSeries G n = ⊥ := hG.solvable
  set m := Nat.find hex with hm_def
  have hm : Subgroup.derivedSeries G m = ⊥ := Nat.find_spec hex
  have m0 : m ≠ 0 := by
    intro h
    rw [h, Subgroup.derivedSeries_zero] at hm
    exact top_ne_bot hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero m0
  refine ⟨Subgroup.derivedSeries G k, Subgroup.derivedSeries_normal _ _, ?_, ?_⟩
  · exact Nat.find_min hex (by omega)
  · intro a ha b hb
    have h1 : ⁅a, b⁆ ∈ Subgroup.derivedSeries G (k + 1) := by
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator ha hb
    rw [show k + 1 = m by omega, hm, Subgroup.mem_bot] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1

/-- The elements of order dividing `q` of a commutative subgroup. -/
private def elemSub (A : Subgroup G) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (q : ℕ) :
    Subgroup G where
  carrier := {a | a ∈ A ∧ a ^ q = 1}
  one_mem' := ⟨A.one_mem, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨A.mul_mem ha hb, by rw [(show Commute a b from hA a ha b hb).mul_pow, ha', hb', one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨A.inv_mem ha, by rw [inv_pow, ha', inv_one]⟩

/-- **Group-theoretic heart of the theorem.** A solvable group acting faithfully and primitively on
a finite set with at least two points has a normal subgroup `E` which is commutative, of exponent a
prime `q`, and acts simply transitively (transitively, and only `1` fixes a point). -/
theorem exists_regular_elementary_normal [Group.IsSolvable G] [IsPreprimitive G X]
    [FaithfulSMul G X] [Finite X] [Nontrivial X] :
    ∃ q : ℕ, q.Prime ∧ ∃ E : Subgroup G, E.Normal ∧ (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
      (∀ a ∈ E, a ^ q = 1) ∧ IsPretransitive E X ∧ ∀ a ∈ E, ∀ x : X, a • x = x → a = 1 := by
  classical
  have : Finite G := Finite.of_injective _ (MulAction.toPerm_injective (α := G) (β := X))
  have : Nontrivial G := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    refine ⟨⟨g, 1, fun h => hxy ?_⟩⟩
    rw [← hg, h, one_smul]
  obtain ⟨A, hAn, hA1, hAc⟩ := exists_comm_normal (G := G)
  -- a prime dividing the order of `A`, and an element of that order
  have : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr hA1
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := A)).ne'
  have := Fact.mk hq
  obtain ⟨a₀, ha₀⟩ := exists_prime_orderOf_dvd_card' (G := A) q hqd
  set E := elemSub A hAc q
  have hEn : E.Normal := by
    refine ⟨fun a ⟨ha, ha'⟩ g => ⟨hAn.conj_mem a ha g, ?_⟩⟩
    rw [conj_pow, ha', mul_one, mul_inv_cancel]
  have hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := fun a ha b hb => hAc a ha.1 b hb.1
  have hEq : ∀ a ∈ E, a ^ q = 1 := fun a ha => ha.2
  -- `E` moves some point
  have ha₀E : (a₀ : G) ∈ E := ⟨a₀.2, by rw [← Subgroup.coe_pow, ← ha₀, pow_orderOf_eq_one]; rfl⟩
  have ha₀1 : (a₀ : G) ≠ 1 := by
    intro h
    have : a₀ = 1 := Subtype.ext h
    rw [this, orderOf_one] at ha₀
    exact hq.one_lt.ne ha₀
  have hfix : fixedPoints E X ≠ Set.univ := by
    intro h
    apply ha₀1
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro x
    have := (Set.eq_univ_iff_forall.mp h x : x ∈ fixedPoints E X) ⟨a₀, ha₀E⟩
    rw [one_smul]
    exact this
  have hEt : IsPretransitive E X := IsQuasiPreprimitive.isPretransitive_of_normal hfix
  refine ⟨q, hq, E, hEn, hEc, hEq, hEt, ?_⟩
  -- an abelian transitive faithful group is regular
  intro a ha x hx
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨⟨b, hb⟩, rfl⟩ := exists_smul_eq E x y
  rw [one_smul, Subgroup.mk_smul, smul_smul, hEc a ha b hb, mul_smul, hx]

/-- The degree of a solvable primitive permutation group is a prime power. -/
theorem card_eq_prime_pow [Group.IsSolvable G] [IsPreprimitive G X] [FaithfulSMul G X] [Finite X]
    [Nonempty X] : ∃ q ν : ℕ, q.Prime ∧ Nat.card X = q ^ ν := by
  classical
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact ⟨2, 0, Nat.prime_two, by rw [pow_zero, Nat.card_eq_one_iff_unique]; exact ⟨hX, inferInstance⟩⟩
  obtain ⟨q, hq, E, -, -, hEq, hEt, hEr⟩ := exists_regular_elementary_normal (G := G) (X := X)
  have : Finite G := Finite.of_injective _ (MulAction.toPerm_injective (α := G) (β := X))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hbij : Function.Bijective (fun a : E => a • x₀) := by
    refine ⟨fun a b hab => ?_, fun y => exists_smul_eq E x₀ y⟩
    have h1 : ((b⁻¹ * a : E) : G) • x₀ = x₀ := by
      change (b⁻¹ * a) • x₀ = x₀
      rw [mul_smul, show a • x₀ = b • x₀ from hab, inv_smul_smul]
    have := hEr _ (b⁻¹ * a).2 x₀ h1
    have : b⁻¹ * a = 1 := Subtype.ext this
    exact (inv_mul_eq_one.mp this).symm
  have hp : IsPGroup q E := fun a => ⟨1, Subtype.ext (by simpa using hEq a a.2)⟩
  have := Fact.mk hq
  obtain ⟨ν, hν⟩ := hp.exists_card_eq
  exact ⟨q, ν, hq, by rw [← Nat.card_eq_of_bijective _ hbij, hν]⟩

/-- The same without assuming the action faithful: the degree of a primitive action of a solvable
group is a prime power (apply the faithful version to the image in `Equiv.Perm X`). -/
theorem card_eq_prime_pow' [Group.IsSolvable G] [IsPreprimitive G X] [Finite X] [Nonempty X] :
    ∃ q ν : ℕ, q.Prime ∧ Nat.card X = q ^ ν := by
  let f := MulAction.toPermHom G X
  have : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  let j : X →ₑ[f.rangeRestrict] X := { toFun := id, map_smul' := fun _ _ => rfl }
  have : IsPreprimitive f.range X :=
    IsPreprimitive.of_surjective (f := j) Function.surjective_id
  exact card_eq_prime_pow (G := f.range)

end Theoreme

section TheoremeEquations

variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

private lemma exists_root_of_irreducible {p : K[X]} (hirr : Irreducible p) :
    ∃ x : Ω, x ∈ p.rootSet Ω ∧ aeval x p = 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (k := Ω)
    (algebraMap K Ω).injective p (degree_pos_of_irreducible hirr).ne'
  exact ⟨x, mem_rootSet.mpr ⟨hirr.ne_zero, hx⟩, hx⟩

variable [CharZero K]

/-- **Théorème.** A primitive equation solvable by radicals has prime-power degree. -/
theorem theoreme {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hirr : Irreducible p)
    (hprim : Primitive p Ω) (hrad : SolubleParRadicaux p Ω) :
    ∃ q ν : ℕ, q.Prime ∧ p.natDegree = q ^ ν := by
  obtain ⟨x, hxr, hx⟩ := exists_root_of_irreducible (Ω := Ω) hirr
  have : Group.IsSolvable p.Gal := isSolvable_gal_of_irreducible (hrad x hxr) hirr hx
  have : IsPreprimitive p.Gal (p.rootSet Ω) := hprim
  have : Nonempty (p.rootSet Ω) := ⟨⟨x, hxr⟩⟩
  obtain ⟨q, ν, hq, h⟩ := card_eq_prime_pow (G := p.Gal) (X := p.rootSet Ω)
  refine ⟨q, ν, hq, ?_⟩
  rw [← card_rootSet_eq_natDegree hirr.separable (Fact.out : (p.map (algebraMap K Ω)).Splits), ← Nat.card_eq_fintype_card, h]

end TheoremeEquations

/-!
## [primitives.gauss] La méthode de décomposition de Gauss

*(p. 51)*

> Et de là suivra immédiatement que, lorsqu'on aura à résoudre par radicaux une équation irréductible dont le degré admettrait des facteurs premiers inégaux, on ne pourra le faire que par la méthode de décomposition due à M. Gauss; sinon l'équation sera insoluble.

**Lean reading.** "The method of decomposition due to Gauss" (that of the *Disquisitiones* for
the cyclotomic equations) is read as: the equation is not primitive, i.e. its roots fall into `Q`
systems of `P` roots, `1 < P < N`, permuted among themselves by the group, so that it is solved
through an auxiliary equation of degree `Q` and equations of degree `P`. `decomposition_de_Gauss`:
an irreducible equation (characteristic `0`) solvable by radicals whose degree is not a prime power
has a block `B` of roots with `1 < |B| < N` and `|B| · Q = N`, `Q` the number of translates of
`B`. This is the contrapositive of `theoreme`, as Galois says ("suivra immédiatement").

**Status.** proved (reading)
-/

section Gauss

variable {K : Type*} [Field K] [CharZero K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- **Corollary (Gauss's method of decomposition).** An irreducible equation solvable by radicals
whose degree is not a prime power is not primitive: its roots fall into `Q` systems of `P` roots,
`1 < P < N = P Q`, which the group permutes among themselves. -/
theorem decomposition_de_Gauss {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hirr : Irreducible p) (hrad : SolubleParRadicaux p Ω)
    (hdeg : ¬ ∃ q ν : ℕ, q.Prime ∧ p.natDegree = q ^ ν) :
    ∃ B : Set (p.rootSet Ω), IsBlock p.Gal B ∧ 1 < B.ncard ∧ B.ncard < p.natDegree ∧
      B.ncard * (orbit p.Gal B).ncard = p.natDegree := by
  classical
  have hcard : Nat.card (p.rootSet Ω) = p.natDegree := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hirr.separable (Fact.out : (p.map (algebraMap K Ω)).Splits)]
  have htr : IsPretransitive p.Gal (p.rootSet Ω) := Gal.galAction_isPretransitive p Ω hirr
  by_contra hcon
  push Not at hcon
  apply hdeg
  refine theoreme (Ω := Ω) hirr ⟨fun {B} hB => ?_⟩ hrad
  rcases B.eq_empty_or_nonempty with he | hne
  · left; rw [he]; exact Set.subsingleton_empty
  have hmul := hB.ncard_block_mul_ncard_orbit_eq hne
  rw [hcard] at hmul
  by_cases h1 : 1 < B.ncard
  · right
    by_cases h2 : B.ncard < p.natDegree
    · exact absurd hmul (hcon B hB h1 h2)
    · apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
      rw [Set.ncard_univ, hcard]; omega
  · left
    exact Set.ncard_le_one_iff_subsingleton.mp (by omega)

end Gauss

/-!
## [primitives.reduction] Réduction au cas d'un groupe qui cesse d'être primitif

*(p. 51)*

> Pour établir la propriété générale que nous venons d'énoncer relativement aux équations primitives qu'on peut résoudre par radicaux, nous pouvons supposer que l'équation que l'on veut résoudre soit primitive, mais cesse de l'être par l'adjonction d'un simple radical. En d'autres termes, nous pouvons supposer que, $n$ étant premier, le groupe de l'équation se partage en $n$ groupes irréductibles conjugués, mais non primitifs. Car, à moins que le degré de l'équation soit premier, un pareil groupe se présentera toujours dans la suite des décompositions.

**Lean reading.** Adjoining a radical of prime degree `n` replaces the group by a normal subgroup
of index `n` (or leaves it unchanged); "se partage en `n` groupes conjugués" is a normal subgroup
of index `n`, "irréductibles" means transitive. `exists_primitive_step`: if `G ≤ Sym(X)` is
solvable and primitive and `|X|` is neither `1` nor prime, then there are `H ≤ K ≤ G` with `H`
normal of prime index in `K`, `K` primitive, `H` transitive but not primitive. The proof takes `K`
minimal among the primitive subgroups of `G` and a normal subgroup `H` of prime index of `K` (it
exists since `K` is solvable, `exists_normal_prime_index`); `H ≠ 1` because otherwise `|K|` would be
prime and `|X|` would divide it. This is exactly the role of the exception "à moins que le degré de
l'équation soit premier". Galois says more: such a group appears *in the sequence of
decompositions*, whatever that sequence is. `exists_primitive_step_suite` proves this full form:
for every chain `G = C₀ ≥ C₁ ≥ ⋯ ≥ C_m = 1` in which each `C_{i+1}` is normal of prime index in
`C_i` or equal to it (one adjunction of a radical of prime degree at each step), some `C_i` is
primitive with `C_{i+1}` normal of prime index, transitive and not primitive (take the last
primitive `C_i`; `C_{i+1} ≠ 1`, otherwise `|C_i|` would be prime). Solvability of `G` is implied
by the existence of the chain. Galois's claim is correct.

**Status.** proved
-/

section Reduction

/-- A nontrivial finite solvable group has a normal subgroup of prime index. -/
private lemma exists_normal_prime_index {K : Type*} [Group K] [Finite K] [hK : Group.IsSolvable K]
    [Nontrivial K] : ∃ H : Subgroup K, H.Normal ∧ H.index.Prime := by
  classical
  have hc : commutator K ≠ ⊤ := by
    intro h
    have hall : ∀ n, Subgroup.derivedSeries K n = ⊤ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Subgroup.derivedSeries_succ, ih]; exact h
    obtain ⟨n, hn⟩ := hK.solvable
    rw [hall] at hn
    exact top_ne_bot hn
  obtain ⟨H, hH, hle⟩ := (eq_top_or_exists_le_coatom (commutator K)).resolve_left hc
  have hN : H.Normal := by
    refine ⟨fun h hh g => ?_⟩
    have e : g * h * g⁻¹ = ⁅g, h⁆ * h := by group
    rw [e]
    exact H.mul_mem (hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top g)
      (Subgroup.mem_top h))) hh
  refine ⟨H, hN, ?_⟩
  have : IsSimpleGroup (K ⧸ H) := Group.isSimpleGroup_of_isCoatom hH
  have hs : Group.IsSolvable (K ⧸ H) :=
    Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective H)
  have hcomm := IsSimpleGroup.comm_iff_isSolvable.mpr hs
  let _ : CommGroup (K ⧸ H) := { (inferInstance : Group (K ⧸ H)) with mul_comm := hcomm }
  rw [Subgroup.index]
  exact IsSimpleGroup.prime_card

/-- **Reduction to a group which ceases to be primitive after one radical.** If a solvable primitive
group of permutations `G` has a degree which is neither `1` nor prime, then some primitive subgroup
`K ≤ G` has a normal subgroup `H` of prime index which is transitive but not primitive (for the
form "in every chain of decompositions", see `exists_primitive_step_suite`). -/
theorem exists_primitive_step {X : Type*} [Finite X] (G : Subgroup (Equiv.Perm X))
    [Group.IsSolvable G] [IsPreprimitive G X] (hX1 : 1 < Nat.card X) (hXp : ¬ (Nat.card X).Prime) :
    ∃ K H : Subgroup (Equiv.Perm X), H ≤ K ∧ K ≤ G ∧ (H.subgroupOf K).Normal ∧
      (H.subgroupOf K).index.Prime ∧ IsPreprimitive K X ∧ IsPretransitive H X ∧
      ¬ IsPreprimitive H X := by
  classical
  have hXnt : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hX1
  set S : Set (Subgroup (Equiv.Perm X)) := {K | K ≤ G ∧ IsPreprimitive K X}
  obtain ⟨K, hKmin⟩ := (Set.toFinite S).exists_minimal ⟨G, le_rfl, inferInstance⟩
  obtain ⟨hKG, hKprim⟩ := hKmin.prop
  have : Group.IsSolvable K :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hKG)
  have : Nontrivial K := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    obtain ⟨g, hg⟩ := exists_smul_eq K x y
    refine ⟨⟨g, 1, fun h => hxy ?_⟩⟩
    rw [← hg, h, one_smul]
  obtain ⟨H', hH'n, hH'p⟩ := exists_normal_prime_index (K := K)
  refine ⟨K, H'.map K.subtype, Subgroup.map_subtype_le H', hKG, ?_, ?_, hKprim, ?_, ?_⟩
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective K.subtype_injective]
    exact hH'n
  · rwa [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective K.subtype_injective]
  · -- `H'` moves some point, hence is transitive (normal in a primitive group)
    have hfix : fixedPoints H' X ≠ Set.univ := by
      intro hall
      have hbot : H' = ⊥ := by
        rw [eq_bot_iff]
        intro h hh
        have : ((h : K) : Equiv.Perm X) = 1 := Equiv.ext fun x =>
          (Set.eq_univ_iff_forall.mp hall x : x ∈ fixedPoints H' X) ⟨h, hh⟩
        exact Subtype.ext this
      rw [hbot, Subgroup.index_bot] at hH'p
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      have hdvd : Nat.card X ∣ Nat.card K := by
        rw [← index_stabilizer_of_transitive K x]
        exact Subgroup.index_dvd_card _
      rcases (Nat.dvd_prime hH'p).mp hdvd with h | h
      · omega
      · exact hXp (h ▸ hH'p)
    have : IsPretransitive H' X := IsQuasiPreprimitive.isPretransitive_of_normal hfix
    refine ⟨fun x y => ?_⟩
    obtain ⟨h, hh⟩ := exists_smul_eq H' x y
    exact ⟨⟨((h : K) : Equiv.Perm X), Subgroup.mem_map_of_mem _ h.2⟩, hh⟩
  · intro hprim
    have hle : K ≤ H'.map K.subtype :=
      hKmin.le_of_le ⟨(Subgroup.map_subtype_le H').trans hKG, hprim⟩ (Subgroup.map_subtype_le H')
    have htop : H' = ⊤ := by
      rw [eq_top_iff]
      intro k _
      obtain ⟨h, hh, hk⟩ := hle k.2
      rw [show k = h from Subtype.ext hk.symm]
      exact hh
    rw [htop, Subgroup.index_top] at hH'p
    exact Nat.not_prime_one hH'p

end Reduction

section ReductionSuite

/-- **"Un pareil groupe se présentera toujours dans la suite des décompositions."** Let
`G = C₀ ≥ C₁ ≥ ⋯ ≥ C_m = 1` be any chain of groups of permutations in which each `C_{i+1}` is
normal in `C_i` of prime index or equal to it (the successive adjunctions of radicals of prime
degree). If `C₀` is primitive and the degree is neither `1` nor prime, then at some step `C_i` is
primitive and `C_{i+1}` is normal of prime index in it, transitive, but not primitive. -/
theorem exists_primitive_step_suite {X : Type*} [Finite X] (C : ℕ → Subgroup (Equiv.Perm X))
    (m : ℕ) (h0 : IsPreprimitive (C 0) X) (hm : C m = ⊥) (hle : ∀ i < m, C (i + 1) ≤ C i)
    (hnorm : ∀ i < m, ((C (i + 1)).subgroupOf (C i)).Normal)
    (hidx : ∀ i < m, ((C (i + 1)).subgroupOf (C i)).index = 1 ∨
      ((C (i + 1)).subgroupOf (C i)).index.Prime)
    (hX1 : 1 < Nat.card X) (hXp : ¬ (Nat.card X).Prime) :
    ∃ i < m, IsPreprimitive (C i) X ∧ ((C (i + 1)).subgroupOf (C i)).index.Prime ∧
      IsPretransitive (C (i + 1)) X ∧ ¬ IsPreprimitive (C (i + 1)) X := by
  classical
  have hXnt : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hX1
  set P : ℕ → Prop := fun i => IsPreprimitive (C i) X
  set i := Nat.findGreatest P m with hi
  have hPi : P i := Nat.findGreatest_spec (P := P) (Nat.zero_le m) h0
  have him : i ≤ m := Nat.findGreatest_le m
  -- the trivial group is not transitive
  have hbot : ¬ IsPreprimitive (⊥ : Subgroup (Equiv.Perm X)) X := by
    intro h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    obtain ⟨g, hg⟩ := h.toIsPretransitive.exists_smul_eq x y
    apply hxy
    rw [← hg, show g = 1 from Subtype.ext (Subgroup.mem_bot.mp g.2), one_smul]
  have hilt : i < m := by
    rcases him.lt_or_eq with h | h
    · exact h
    · exfalso; apply hbot; rw [← hm, ← h]; exact hPi
  have hnext : ¬ P (i + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self i) hilt
  have : IsPreprimitive (C i) X := hPi
  set K := C i
  set H' := (C (i + 1)).subgroupOf K
  have hH'n : H'.Normal := hnorm i hilt
  -- `H'` acts nontrivially, hence transitively
  have hfix : fixedPoints H' X ≠ Set.univ := by
    intro hall
    have hH'bot : H' = ⊥ := by
      rw [eq_bot_iff]
      intro h hh
      have : ((h : K) : Equiv.Perm X) = 1 := Equiv.ext fun x =>
        (Set.eq_univ_iff_forall.mp hall x : x ∈ fixedPoints H' X) ⟨h, hh⟩
      exact Subtype.ext this
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hdvd : Nat.card X ∣ Nat.card K := by
      rw [← index_stabilizer_of_transitive K x]
      exact Subgroup.index_dvd_card _
    rcases hidx i hilt with h1 | hpr
    · change H'.index = 1 at h1
      rw [hH'bot, Subgroup.index_bot] at h1
      rw [h1] at hdvd
      have := Nat.le_of_dvd one_pos hdvd
      omega
    · change H'.index.Prime at hpr
      rw [hH'bot, Subgroup.index_bot] at hpr
      rcases (Nat.dvd_prime hpr).mp hdvd with h | h
      · omega
      · exact hXp (h ▸ hpr)
  have htrH' : IsPretransitive H' X := IsQuasiPreprimitive.isPretransitive_of_normal hfix
  have htr : IsPretransitive (C (i + 1)) X := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨h, hh⟩ := exists_smul_eq H' x y
    exact ⟨⟨((h : K) : Equiv.Perm X), Subgroup.mem_subgroupOf.mp h.2⟩, hh⟩
  have hpr : H'.index.Prime := by
    rcases hidx i hilt with h1 | hpr
    · change H'.index = 1 at h1
      exfalso
      apply hnext
      have hKle : K ≤ C (i + 1) := by
        intro k hk
        have : (⟨k, hk⟩ : K) ∈ H' := by
          rw [Subgroup.index_eq_one] at h1; rw [h1]; trivial
        exact Subgroup.mem_subgroupOf.mp this
      have heq : C (i + 1) = K := le_antisymm (hle i hilt) hKle
      change IsPreprimitive (C (i + 1)) X
      rw [heq]; exact hPi
    · exact hpr
  exact ⟨i, hilt, hPi, hpr, htr, hnext⟩

end ReductionSuite

/-!
## [primitives.non_primitive] Équation non primitive, systèmes de lettres conjointes

*(p. 51)*

> Soit $N$ le degré de l'équation, et supposons qu'après une extraction de racine de degré premier $n$, elle devienne non primitive et se partage en $Q$ équations primitives de degré $P$, au moyen d'une seule équation de degré $Q$.

**Lean reading.** An equation is non primitive when its (transitive) group has a block of roots
of size `P` with `1 < P < N`; the translates of the block are the roots of the `Q` partial
equations of degree `P`, and the auxiliary equation of degree `Q` has the blocks as its "roots".
`NonPrimitive` is this definition for an equation; `nonPrimitive_iff` shows that for an irreducible
equation it is the negation of `Primitive`; `degre_eq_mul` is `N = P · Q` (`P` the size of a block
of a transitive group, `Q` the number of its translates), which Galois uses throughout.

**Status.** proved (reading)
-/

section NonPrimitive

variable {K : Type*} [Field K]

/-- **Équation non primitive.** The group of `p` is transitive on its roots and the roots fall into
blocks of size `P` with `1 < P < N`. -/
def NonPrimitive (p : K[X]) (Ω : Type*) [Field Ω] [Algebra K Ω]
    [Fact ((p.map (algebraMap K Ω)).Splits)] : Prop :=
  IsPretransitive p.Gal (p.rootSet Ω) ∧
    ∃ B : Set (p.rootSet Ω), IsBlock p.Gal B ∧ 1 < B.ncard ∧ B.ncard < Nat.card (p.rootSet Ω)

/-- For an irreducible separable equation, *non primitive* is the negation of *primitive*. -/
theorem nonPrimitive_iff {p : K[X]} {Ω : Type*} [Field Ω] [Algebra K Ω]
    [Fact ((p.map (algebraMap K Ω)).Splits)] (hirr : Irreducible p) :
    NonPrimitive p Ω ↔ ¬ Primitive p Ω := by
  have htr : IsPretransitive p.Gal (p.rootSet Ω) := Gal.galAction_isPretransitive p Ω hirr
  constructor
  · rintro ⟨-, B, hB, h1, h2⟩ hprim
    rcases hprim.isTrivialBlock_of_isBlock hB with h | h
    · exact absurd (Set.ncard_le_one_iff_subsingleton.mpr h) (by omega)
    · rw [h, Set.ncard_univ] at h2; exact lt_irrefl _ h2
  · intro hnp
    refine ⟨htr, ?_⟩
    by_contra hcon
    push Not at hcon
    apply hnp
    refine ⟨fun {B} hB => ?_⟩
    by_cases h1 : 1 < B.ncard
    · right
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
      rw [Set.ncard_univ]
      have := Set.ncard_le_card B
      have := hcon B hB h1
      omega
    · left
      exact Set.ncard_le_one_iff_subsingleton.mp (by omega)

/-- **`N = P Q`**: a block of a transitive group times the number of its translates. -/
theorem degre_eq_mul {H X : Type*} [Group H] [MulAction H X] [IsPretransitive H X] {B : Set X}
    (hB : IsBlock H B) (hne : B.Nonempty) : B.ncard * (orbit H B).ncard = Nat.card X :=
  hB.ncard_block_mul_ncard_orbit_eq hne

end NonPrimitive

/-!
## [primitives.systemes] Deux lettres font partie d'un seul système

*(p. 51–52)*

> Si nous appelons $G$ le groupe de l'équation, ce groupe devra se partager en $n$ groupes conjugués non primitifs, dans lesquels les lettres se rangeront en systèmes composés de $P$ lettres conjointes chacun. … Soit $H$ l'un des groupes conjugués non primitifs. Il est aisé de voir que, dans ce groupe, deux lettres quelconques prises à volonté feront partie d'un certain système de $P$ lettres conjointes, et ne feront partie que d'un seul.
>
> Car, en premier lieu, s'il y avait deux lettres qui ne pussent faire partie d'un même système de $P$ lettres conjointes, le groupe $G$, qui est tel que l'une quelconque de ses substitutions transforme les unes dans les autres toutes les substitutions du groupe $H$, serait non primitif, ce qui est contre l'hypothèse.
>
> En second lieu, si deux lettres faisaient partie de plusieurs systèmes différents, il s'ensuivrait que les groupes qui répondent aux divers systèmes de $P$ lettres conjointes ne seraient pas primitifs, ce qui est encore contre l'hypothèse.

**Lean reading.** `G` primitive, `H` normal of prime index in `G`, transitive, with blocks
("systèmes de lettres conjointes") of size `P` whose groups are primitive ("les `Q` équations
primitives de degré `P`"), read as: no block of `H` lies strictly between a point and the block.
The second half (*at most one* system) is correct, with Galois's argument:
`subsingleton_inter_of_minimal` (the intersection of two blocks is a block, `IsBlock.inter`). The
first half (*at least one* system) is **false**, and so is its argument. Counterexample, for every
odd prime `p`: `G = AGL(1,p) ≀ C₂` (`couronne`) acting on `(ℤ/p)²`, which is primitive
(`couronne_primitif`) and solvable (`couronne_soluble`); `H = AGL(1,p) × AGL(1,p)` (`produit`) is
normal of index `2` (`index_produit`), its rows and columns are blocks of size `p` (`lignes_blocs`;
`p` is prime, so the groups of the systems are primitive), but `pas_de_systeme_commun`: every block
of `H` containing `a_{0,0}` and `a_{1,1}` is the set of all `p²` letters. Galois's own section on
the degree `p²` (where the systems of `H` are "chaque ligne horizontale et chaque ligne verticale")
is an instance of this configuration, in which `a_{0,0}` and `a_{1,1}` share no system.
`ClaimDeuxLettres` states the first half for all such configurations and `not_claimDeuxLettres`
refutes it (with `p = 3`, `B` a row).

**Status.** proved (corrected)
-/

section Systemes

/-- **Two letters lie in at most one system of conjoint letters.** If `B₁` is a block of `H` whose
group is primitive (no block of `H` lies strictly between a point and `B₁`), and `B₂` is another
block of the same size, then `B₁` and `B₂` share at most one letter. -/
theorem subsingleton_inter_of_minimal {H X : Type*} [Group H] [MulAction H X] {B₁ B₂ : Set X}
    (h₁ : IsBlock H B₁) (h₂ : IsBlock H B₂) (hfin : B₁.Finite)
    (hmin : ∀ C : Set X, IsBlock H C → C ⊆ B₁ → C.Subsingleton ∨ C = B₁)
    (hcard : B₂.ncard = B₁.ncard) (hne : B₁ ≠ B₂) : (B₁ ∩ B₂).Subsingleton := by
  rcases hmin _ (h₁.inter h₂) Set.inter_subset_left with h | h
  · exact h
  · rcases B₁.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [h, he]; exact Set.subsingleton_empty
    · exfalso
      have hsub : B₁ ⊆ B₂ := fun y hy => (h.symm ▸ hy : y ∈ B₁ ∩ B₂).2
      have hfin₂ : B₂.Finite := Set.finite_of_ncard_pos (by
        rw [hcard]; exact (Set.ncard_pos hfin).mpr ⟨x, hx⟩)
      exact hne (Set.eq_of_subset_of_ncard_le hsub hcard.le hfin₂)

end Systemes

section ContreExemple

variable {p : ℕ} [Fact p.Prime]

/-- `k ↦ (a k₁ + n₁, b k₂ + n₂)` (rows and columns preserved). -/
def EstDroite (a b : ZMod p) (σ : Equiv.Perm (ZMod p × ZMod p)) : Prop :=
  ∃ n₁ n₂ : ZMod p, ∀ k, σ k = (a * k.1 + n₁, b * k.2 + n₂)

/-- `k ↦ (a k₂ + n₁, b k₁ + n₂)` (rows and columns exchanged). -/
def EstCroisee (a b : ZMod p) (σ : Equiv.Perm (ZMod p × ZMod p)) : Prop :=
  ∃ n₁ n₂ : ZMod p, ∀ k, σ k = (a * k.2 + n₁, b * k.1 + n₂)

section Lemmes

variable {a b a' b' : ZMod p} {σ τ : Equiv.Perm (ZMod p × ZMod p)}

private lemma dd (h : EstDroite a b σ) (h' : EstDroite a' b' τ) :
    EstDroite (a * a') (b * b') (σ * τ) := by
  obtain ⟨n₁, n₂, h⟩ := h; obtain ⟨n₁', n₂', h'⟩ := h'
  exact ⟨a * n₁' + n₁, b * n₂' + n₂, fun k => by
    rw [Equiv.Perm.mul_apply, h', h]; ext <;> simp <;> ring⟩

private lemma dc (h : EstDroite a b σ) (h' : EstCroisee a' b' τ) :
    EstCroisee (a * a') (b * b') (σ * τ) := by
  obtain ⟨n₁, n₂, h⟩ := h; obtain ⟨n₁', n₂', h'⟩ := h'
  exact ⟨a * n₁' + n₁, b * n₂' + n₂, fun k => by
    rw [Equiv.Perm.mul_apply, h', h]; ext <;> simp <;> ring⟩

private lemma cd (h : EstCroisee a b σ) (h' : EstDroite a' b' τ) :
    EstCroisee (a * b') (b * a') (σ * τ) := by
  obtain ⟨n₁, n₂, h⟩ := h; obtain ⟨n₁', n₂', h'⟩ := h'
  exact ⟨a * n₂' + n₁, b * n₁' + n₂, fun k => by
    rw [Equiv.Perm.mul_apply, h', h]; ext <;> simp <;> ring⟩

private lemma cc (h : EstCroisee a b σ) (h' : EstCroisee a' b' τ) :
    EstDroite (a * b') (b * a') (σ * τ) := by
  obtain ⟨n₁, n₂, h⟩ := h; obtain ⟨n₁', n₂', h'⟩ := h'
  exact ⟨a * n₂' + n₁, b * n₁' + n₂, fun k => by
    rw [Equiv.Perm.mul_apply, h', h]; ext <;> simp <;> ring⟩

private lemma d_inv (ha : a ≠ 0) (hb : b ≠ 0) (h : EstDroite a b σ) : EstDroite a⁻¹ b⁻¹ σ⁻¹ := by
  obtain ⟨n₁, n₂, h⟩ := h
  refine ⟨-(a⁻¹ * n₁), -(b⁻¹ * n₂), fun k => ?_⟩
  rw [Equiv.Perm.inv_eq_iff_eq, h]
  ext <;> simp <;> field_simp <;> ring

private lemma c_inv (ha : a ≠ 0) (hb : b ≠ 0) (h : EstCroisee a b σ) : EstCroisee b⁻¹ a⁻¹ σ⁻¹ := by
  obtain ⟨n₁, n₂, h⟩ := h
  refine ⟨-(b⁻¹ * n₂), -(a⁻¹ * n₁), fun k => ?_⟩
  rw [Equiv.Perm.inv_eq_iff_eq, h]
  ext <;> simp <;> field_simp <;> ring

private lemma not_d_c (h : EstDroite a b σ) (h' : EstCroisee a' b' σ) (ha : a ≠ 0) : False := by
  obtain ⟨n₁, n₂, h⟩ := h; obtain ⟨n₁', n₂', h'⟩ := h'
  have e1 := h (1, 0); have e0 := h (0, 0); have f1 := h' (1, 0); have f0 := h' (0, 0)
  rw [e1] at f1; rw [e0] at f0
  simp only [Prod.mk.injEq, mul_one, mul_zero, zero_add] at f1 f0
  exact ha (by linear_combination f1.1 - f0.1)

end Lemmes

/-- An explicit permutation `k ↦ (a k₁ + n₁, b k₂ + n₂)`. -/
def droite (a b n₁ n₂ : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) : Equiv.Perm (ZMod p × ZMod p) where
  toFun k := (a * k.1 + n₁, b * k.2 + n₂)
  invFun k := (a⁻¹ * (k.1 - n₁), b⁻¹ * (k.2 - n₂))
  left_inv k := by ext <;> simp <;> field_simp
  right_inv k := by ext <;> simp <;> field_simp <;> ring

/-- The exchange of the two indices. -/
def echange : Equiv.Perm (ZMod p × ZMod p) := Equiv.prodComm _ _

lemma droite_est (a b n₁ n₂ : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    EstDroite a b (droite a b n₁ n₂ ha hb) := ⟨n₁, n₂, fun _ => rfl⟩

lemma echange_est : EstCroisee (1 : ZMod p) 1 echange := ⟨0, 0, fun k => by simp [echange, Prod.swap]⟩

/-- The group `AGL(1, p) ≀ C₂` of the substitutions `(k₁, k₂) ↦ (m₁ k₁ + n₁, m₂ k₂ + n₂)` and
`(k₁, k₂) ↦ (m₁ k₂ + n₁, m₂ k₁ + n₂)`. -/
def couronne (p : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (ZMod p × ZMod p)) where
  carrier := {σ | ∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧ (EstDroite a b σ ∨ EstCroisee a b σ)}
  one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, Or.inl ⟨0, 0, fun k => by simp⟩⟩
  mul_mem' := by
    rintro σ τ ⟨a, b, ha, hb, hσ | hσ⟩ ⟨a', b', ha', hb', hτ | hτ⟩
    · exact ⟨_, _, mul_ne_zero ha ha', mul_ne_zero hb hb', Or.inl (dd hσ hτ)⟩
    · exact ⟨_, _, mul_ne_zero ha ha', mul_ne_zero hb hb', Or.inr (dc hσ hτ)⟩
    · exact ⟨_, _, mul_ne_zero ha hb', mul_ne_zero hb ha', Or.inr (cd hσ hτ)⟩
    · exact ⟨_, _, mul_ne_zero ha hb', mul_ne_zero hb ha', Or.inl (cc hσ hτ)⟩
  inv_mem' := by
    rintro σ ⟨a, b, ha, hb, hσ | hσ⟩
    · exact ⟨_, _, inv_ne_zero ha, inv_ne_zero hb, Or.inl (d_inv ha hb hσ)⟩
    · exact ⟨_, _, inv_ne_zero hb, inv_ne_zero ha, Or.inr (c_inv ha hb hσ)⟩

/-- Its subgroup `AGL(1, p) × AGL(1, p)` of the substitutions preserving rows and columns. -/
def produit (p : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (ZMod p × ZMod p)) where
  carrier := {σ | ∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧ EstDroite a b σ}
  one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, ⟨0, 0, fun k => by simp⟩⟩
  mul_mem' := by
    rintro σ τ ⟨a, b, ha, hb, hσ⟩ ⟨a', b', ha', hb', hτ⟩
    exact ⟨_, _, mul_ne_zero ha ha', mul_ne_zero hb hb', dd hσ hτ⟩
  inv_mem' := by
    rintro σ ⟨a, b, ha, hb, hσ⟩
    exact ⟨_, _, inv_ne_zero ha, inv_ne_zero hb, d_inv ha hb hσ⟩

lemma produit_le_couronne : produit p ≤ couronne p := fun _ ⟨a, b, ha, hb, h⟩ =>
  ⟨a, b, ha, hb, Or.inl h⟩

/-- `AGL(1,p) × AGL(1,p)` is normal of index `2` (a prime) in `AGL(1,p) ≀ C₂`. -/
theorem index_produit : ((produit p).subgroupOf (couronne p)).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨echange, 1, 1, one_ne_zero, one_ne_zero, Or.inr echange_est⟩, ?_⟩
  rintro ⟨σ, a, b, ha, hb, hσ | hσ⟩
  · simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
    exact Or.inr ⟨⟨a, b, ha, hb, hσ⟩, fun ⟨a', b', ha', hb', h'⟩ =>
      not_d_c h' (dc hσ (echange_est (p := p))) ha'⟩
  · simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
    exact Or.inl ⟨⟨_, _, mul_ne_zero ha one_ne_zero, mul_ne_zero hb one_ne_zero,
      cc hσ (echange_est (p := p))⟩, fun ⟨a', b', ha', hb', h'⟩ => not_d_c h' hσ ha'⟩

omit [Fact p.Prime] in
private lemma smul_mem_of_block {G : Subgroup (Equiv.Perm (ZMod p × ZMod p))}
    {B : Set (ZMod p × ZMod p)} (hB : IsBlock G B) {σ : Equiv.Perm (ZMod p × ZMod p)} (hσ : σ ∈ G)
    {v : ZMod p × ZMod p} (hv : v ∈ B) (hσv : σ v ∈ B) {w : ZMod p × ZMod p} (hw : w ∈ B) :
    σ w ∈ B := by
  have h := hB.smul_eq_of_mem (g := ⟨σ, hσ⟩) hv hσv
  rw [← h]
  exact ⟨w, hw, rfl⟩

/-- A block of `AGL(1,p) × AGL(1,p)` containing `a_{0,0}` and a letter `a_{k₁,k₂}` with `k₁ ≠ 0`
contains the whole row `a_{x,0}`. -/
private lemma ligne_sub (hp : p ≠ 2) {G : Subgroup (Equiv.Perm (ZMod p × ZMod p))}
    (hG : produit p ≤ G) {B : Set (ZMod p × ZMod p)} (hB : IsBlock G B) (h0 : (0, 0) ∈ B)
    {v : ZMod p × ZMod p} (hv : v ∈ B) (hv1 : v.1 ≠ 0) (x : ZMod p) : (x, 0) ∈ B := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  -- closure under the substitutions of `produit` fixing `a_{0,0}`
  have hdiag : ∀ (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) w, w ∈ B → (a * w.1, b * w.2) ∈ B :=
    fun a b ha hb w hw => by
      have := smul_mem_of_block hB (hG ⟨a, b, ha, hb, droite_est a b 0 0 ha hb⟩) h0
        (by simpa [droite] using h0) hw
      simpa [droite] using this
  have htrans : ∀ u w, u ∈ B → w ∈ B → (w.1 + u.1, w.2 + u.2) ∈ B := fun u w hu hw => by
    have := smul_mem_of_block hB (hG ⟨1, 1, one_ne_zero, one_ne_zero,
      droite_est 1 1 u.1 u.2 one_ne_zero one_ne_zero⟩) h0 (by simpa [droite] using hu) hw
    simpa [droite] using this
  have hv' : (v.1, 0) ∈ B := by
    have h1 := hdiag 2 1 h2 one_ne_zero v hv
    have h3 := hdiag (-1) (-1) hm1 hm1 v hv
    have := htrans _ _ h3 h1
    convert this using 2 <;> ring
  by_cases hx : x = 0
  · rw [hx]; exact h0
  · have := hdiag (x / v.1) 1 (div_ne_zero hx hv1) one_ne_zero _ hv'
    convert this using 2 <;> simp [hv1]

/-- **`AGL(1,p) ≀ C₂` is primitive** (`p` odd). -/
theorem couronne_primitif (hp : p ≠ 2) : IsPreprimitive (couronne p) (ZMod p × ZMod p) := by
  have htr : IsPretransitive (couronne p) (ZMod p × ZMod p) := by
    refine ⟨fun x y => ⟨⟨droite 1 1 (y.1 - x.1) (y.2 - x.2) one_ne_zero one_ne_zero,
      1, 1, one_ne_zero, one_ne_zero, Or.inl (droite_est _ _ _ _ _ _)⟩, ?_⟩⟩
    change droite 1 1 (y.1 - x.1) (y.2 - x.2) one_ne_zero one_ne_zero x = y
    ext <;> simp [droite]
  apply IsPreprimitive.of_isTrivialBlock_base (0, 0)
  intro B h0 hB
  by_cases hsub : B ⊆ {(0, 0)}
  · left; exact Set.subsingleton_singleton.anti hsub
  · right
    obtain ⟨v, hv, hv0⟩ := Set.not_subset.mp hsub
    have hsw : ∀ w, w ∈ B → (w.2, w.1) ∈ B := fun w hw => by
      have := smul_mem_of_block hB (σ := echange)
        ⟨1, 1, one_ne_zero, one_ne_zero, Or.inr echange_est⟩ h0 (by simpa [echange] using h0) hw
      simpa [echange, Prod.swap] using this
    have hrow : ∀ x : ZMod p, (x, 0) ∈ B := by
      by_cases hv1 : v.1 = 0
      · have hv2 : v.2 ≠ 0 := fun h => hv0 (Prod.ext hv1 h)
        exact ligne_sub hp produit_le_couronne hB h0 (hsw v hv) hv2
      · exact ligne_sub hp produit_le_couronne hB h0 hv hv1
    apply Set.eq_univ_of_forall
    intro w
    have h1 := hrow w.1
    have h2 := hsw _ (hrow w.2)
    have := smul_mem_of_block hB (σ := droite 1 1 w.1 0 one_ne_zero one_ne_zero)
      (produit_le_couronne ⟨1, 1, one_ne_zero, one_ne_zero, droite_est _ _ _ _ _ _⟩) h0
      (by simpa [droite] using h1) h2
    simpa [droite] using this

/-- **`AGL(1,p) ≀ C₂` is solvable.** -/
theorem couronne_soluble : Group.IsSolvable (couronne p) := by
  set W := couronne p
  let H : Subgroup W := (produit p).subgroupOf W
  let T : Subgroup W :=
    { carrier := {σ | EstDroite 1 1 (σ : Equiv.Perm (ZMod p × ZMod p))}
      one_mem' := ⟨0, 0, fun k => by simp⟩
      mul_mem' := fun ha hb => by simpa using dd ha hb
      inv_mem' := fun ha => by simpa using d_inv one_ne_zero one_ne_zero ha }
  have h1 : Subgroup.derivedSeries W 1 ≤ H := by
    rw [Subgroup.derivedSeries_one, commutator_def, Subgroup.commutator_le]
    rintro ⟨g, a, b, ha, hb, hg | hg⟩ - ⟨h, a', b', ha', hb', hh | hh⟩ -
    · exact Subgroup.mem_subgroupOf.mpr ⟨_, _, by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto, by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto,
        dd (dd (dd hg hh) (d_inv ha hb hg)) (d_inv ha' hb' hh)⟩
    · exact Subgroup.mem_subgroupOf.mpr ⟨_, _, by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto, by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto,
        cc (cd (dc hg hh) (d_inv ha hb hg)) (c_inv ha' hb' hh)⟩
    · exact Subgroup.mem_subgroupOf.mpr ⟨_, _, by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto, by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto,
        dd (cc (cd hg hh) (c_inv ha hb hg)) (d_inv ha' hb' hh)⟩
    · exact Subgroup.mem_subgroupOf.mpr ⟨_, _, by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto, by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto,
        cc (dc (cc hg hh) (c_inv ha hb hg)) (c_inv ha' hb' hh)⟩
  have h2 : Subgroup.derivedSeries W 2 ≤ T := by
    rw [Subgroup.derivedSeries_succ]
    refine (Subgroup.commutator_mono h1 h1).trans ?_
    rw [Subgroup.commutator_le]
    intro g hg h hh
    obtain ⟨a, b, ha, hb, hg⟩ := Subgroup.mem_subgroupOf.mp hg
    obtain ⟨a', b', ha', hb', hh⟩ := Subgroup.mem_subgroupOf.mp hh
    have := dd (dd (dd hg hh) (d_inv ha hb hg)) (d_inv ha' hb' hh)
    have e1 : a * a' * a⁻¹ * a'⁻¹ = 1 := by field_simp
    have e2 : b * b' * b⁻¹ * b'⁻¹ = 1 := by field_simp
    rw [e1, e2] at this
    exact this
  have h3 : Subgroup.derivedSeries W 3 = ⊥ := by
    rw [eq_bot_iff, Subgroup.derivedSeries_succ]
    refine (Subgroup.commutator_mono h2 h2).trans ?_
    rw [Subgroup.commutator_le]
    rintro g ⟨n₁, n₂, hg⟩ h ⟨n₁', n₂', hh⟩
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    apply Subtype.ext; ext k
    · simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg, hh]; ring
    · simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg, hh]; ring
  exact ⟨⟨3, h3⟩⟩

/-- The rows `a_{r,·}` are blocks of size `p` of `AGL(1,p) × AGL(1,p)`, which is therefore not
primitive. -/
theorem lignes_blocs (r : ZMod p) :
    IsBlock (produit p) {k : ZMod p × ZMod p | k.1 = r} ∧
      {k : ZMod p × ZMod p | k.1 = r}.ncard = p := by
  constructor
  · rw [isBlock_iff_smul_eq_or_disjoint]
    rintro ⟨σ, a, b, ha, hb, n₁, n₂, hσ⟩
    have : (⟨σ, a, b, ha, hb, n₁, n₂, hσ⟩ : produit p) • {k : ZMod p × ZMod p | k.1 = r} =
        {k | k.1 = a * r + n₁} := by
      ext k
      constructor
      · rintro ⟨w, hw, rfl⟩
        change (σ w).1 = _
        rw [hσ, ← Set.mem_ofPred_eq.mp hw]
      · intro hk
        have hinv : σ (σ⁻¹ k) = k := by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        refine ⟨σ⁻¹ k, ?_, hinv⟩
        change (σ⁻¹ k).1 = r
        have := hσ (σ⁻¹ k)
        rw [hinv] at this
        have h1 : k.1 = a * (σ⁻¹ k).1 + n₁ := congrArg Prod.fst this
        rw [Set.mem_ofPred_eq.mp hk] at h1
        have h2 : a * (σ⁻¹ k).1 = a * r := by linear_combination -h1
        exact mul_left_cancel₀ ha h2
    rw [this]
    by_cases h : a * r + n₁ = r
    · left; rw [h]
    · right
      rw [Set.disjoint_left]
      intro k hk hk'
      exact h ((Set.mem_ofPred_eq.mp hk).symm.trans (Set.mem_ofPred_eq.mp hk'))
  · have : {k : ZMod p × ZMod p | k.1 = r} = Set.range (fun y : ZMod p => (r, y)) := by
      ext k; simp [Prod.ext_iff, eq_comm]
    rw [this, ← Nat.card_coe_set_eq, Nat.card_range_of_injective (fun y y' h => by
      simpa using h), Nat.card_zmod]

/-- **Refutation of "deux lettres quelconques … feront partie d'un certain système".** In
`H = AGL(1,p) × AGL(1,p)` (`p` odd), the letters `a_{0,0}` and `a_{1,1}` lie together in no
system of `p` conjoint letters: every block of `H` containing both is the set of all `p²` letters.
-/
theorem pas_de_systeme_commun (hp : p ≠ 2) {B : Set (ZMod p × ZMod p)} (hB : IsBlock (produit p) B)
    (h0 : (0, 0) ∈ B) (h1 : (1, 1) ∈ B) : B = Set.univ := by
  have hrow := ligne_sub hp le_rfl hB h0 h1 one_ne_zero
  -- by symmetry (exchange of the two indices conjugates `produit` to itself), columns too
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hdiag : ∀ (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) w, w ∈ B → (a * w.1, b * w.2) ∈ B :=
    fun a b ha hb w hw => by
      have := smul_mem_of_block hB (⟨a, b, ha, hb, droite_est a b 0 0 ha hb⟩ : droite a b 0 0 ha hb ∈ produit p) h0
        (by simpa [droite] using h0) hw
      simpa [droite] using this
  have htrans : ∀ u w, u ∈ B → w ∈ B → (w.1 + u.1, w.2 + u.2) ∈ B := fun u w hu hw => by
    have := smul_mem_of_block hB (⟨1, 1, one_ne_zero, one_ne_zero,
      droite_est 1 1 u.1 u.2 one_ne_zero one_ne_zero⟩ : droite 1 1 u.1 u.2 one_ne_zero one_ne_zero ∈ produit p) h0
      (by simpa [droite] using hu) hw
    simpa [droite] using this
  have hcol : ∀ y : ZMod p, (0, y) ∈ B := by
    have hv : (0, (1 : ZMod p)) ∈ B := by
      have h3 := hdiag 1 (-1) one_ne_zero hm1 _ h1
      have h4 := hdiag (-1) (-1) hm1 hm1 _ h1
      have := htrans _ _ h4 (htrans _ _ h1 h3)
      convert hdiag 1 (2⁻¹) one_ne_zero (inv_ne_zero h2) _ (htrans _ _ h1 (hdiag (-1) 1 hm1 one_ne_zero _ h1)) using 2
      · simp
      · field_simp; ring
    intro y
    by_cases hy : y = 0
    · rw [hy]; exact h0
    · have := hdiag 1 y one_ne_zero hy _ hv
      simpa using this
  apply Set.eq_univ_of_forall
  intro w
  have := htrans _ _ (hrow w.1) (hcol w.2)
  simpa [add_comm] using this

end ContreExemple

section ClaimSystemes

/-- **Galois's claim** (p. 52), first half: `G` solvable and primitive, `H` normal of prime index
in `G`, transitive, with a system `B` of `P` conjoint letters (`1 < P < N`) whose group is
primitive; then any two letters lie together in some system of `P` conjoint letters of `H`. -/
def ClaimDeuxLettres : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)) [Group.IsSolvable G] [IsPreprimitive G X]
    (H : Subgroup (Equiv.Perm X)), H ≤ G → (H.subgroupOf G).Normal →
    (H.subgroupOf G).index.Prime → IsPretransitive H X →
    ∀ B : Set X, IsBlock H B → 1 < B.ncard → B.ncard < Nat.card X →
      (∀ C : Set X, IsBlock H C → C ⊆ B → C.Subsingleton ∨ C = B) →
      ∀ x y : X, ∃ B' : Set X, IsBlock H B' ∧ B'.ncard = B.ncard ∧ x ∈ B' ∧ y ∈ B'

/-- **The claim is false** (`p = 3`: `G = AGL(1,3) ≀ C₂`, `H = AGL(1,3)²`, `B` a row; the letters
`a_{0,0}` and `a_{1,1}` lie in no common system of three letters). -/
theorem not_claimDeuxLettres : ¬ ClaimDeuxLettres := by
  intro hc
  have := Fact.mk Nat.prime_three
  have h3 : (3 : ℕ) ≠ 2 := by norm_num
  have := couronne_soluble (p := 3)
  have := couronne_primitif (p := 3) h3
  have hX : Nat.card (ZMod 3 × ZMod 3) = 9 := by rw [Nat.card_prod, Nat.card_zmod]
  have htr : IsPretransitive (produit 3) (ZMod 3 × ZMod 3) := by
    refine ⟨fun x y => ⟨⟨droite 1 1 (y.1 - x.1) (y.2 - x.2) one_ne_zero one_ne_zero,
      1, 1, one_ne_zero, one_ne_zero, droite_est _ _ _ _ _ _⟩, ?_⟩⟩
    change droite 1 1 (y.1 - x.1) (y.2 - x.2) one_ne_zero one_ne_zero x = y
    ext <;> simp [droite]
  have hnorm : ((produit 3).subgroupOf (couronne 3)).Normal :=
    Subgroup.normal_of_index_eq_two index_produit
  have hrow := lignes_blocs (p := 3) 0
  have hmin : ∀ C : Set (ZMod 3 × ZMod 3), IsBlock (produit 3) C → C ⊆ {k | k.1 = 0} →
      C.Subsingleton ∨ C = {k | k.1 = 0} := by
    intro C hC hCB
    rcases C.eq_empty_or_nonempty with he | hne
    · left; rw [he]; exact Set.subsingleton_empty
    have hmul := hC.ncard_block_mul_ncard_orbit_eq hne
    rw [hX] at hmul
    have hdvd : C.ncard ∣ 9 := Dvd.intro _ hmul
    have hle : C.ncard ≤ 3 := by
      have := Set.ncard_le_ncard hCB (Set.toFinite _); rwa [hrow.2] at this
    have hpos : 0 < C.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    interval_cases h : C.ncard
    · left; exact Set.ncard_le_one_iff_subsingleton.mp h.le
    · norm_num at hdvd
    · right; exact Set.eq_of_subset_of_ncard_le hCB (by rw [hrow.2, h]) (Set.toFinite _)
  obtain ⟨B', hB', hcard, h0, h1⟩ := hc (ZMod 3 × ZMod 3) (couronne 3) (produit 3)
    produit_le_couronne hnorm (by rw [index_produit]; exact Nat.prime_two) htr
    {k | k.1 = 0} hrow.1 (by rw [hrow.2]; norm_num) (by rw [hrow.2, hX]; norm_num) hmin
    (0, 0) (1, 1)
  have := pas_de_systeme_commun (p := 3) h3 hB' h0 h1
  rw [this, Set.ncard_univ, hrow.2, hX] at hcard
  norm_num at hcard

end ClaimSystemes

/-!
## [primitives.indices] `N = P^μ`

*(p. 52–53)*

> Cela posé, soient … les $N$ lettres: supposons que chaque ligne horizontale représente un système de lettres conjointes. … nous obtiendrons ainsi, en tout, $P^{2}$ lettres. Si le nombre total des lettres n'est pas épuisé, on prendra un troisième indice, … et l'on parviendra ainsi à cette conclusion, que $N = P^{\mu}$, $\mu$ étant un certain nombre égal à celui des indices différents dont on aura besoin.

**Lean reading.** `ClaimIndices` states the conclusion `N = P^μ` for `G` solvable and primitive
(the group of a solvable primitive equation), `H` normal in `G` and transitive, `B` a block of `H`
with `1 < P = |B|` whose group is primitive (no block of `H` strictly between a point and `B`);
the prime index of `H` is not needed. Galois's derivation rests on the first half of
`primitives.systemes`, which is false (in the counterexample there, `a_{0,0}` and `a_{1,1}` lie in
no common system), so his proof does not establish the claim; the claim is nevertheless true, and
`indices` proves it by a Clifford-type count. `G` has a regular normal elementary abelian subgroup
`F` (`exists_regular_elementary_normal`); `F ≤ H` (otherwise `H` would centralize `F`, hence lie in
`F`, hence be trivial); the subgroups `V ≤ F` normalized by the stabilizer of a point `x₀` give
blocks `V x₀`; `B` gives a minimal such `U` with `|U| = P`, its conjugates by the stabilizer of
`x₀` in `G` are again minimal and generate `F` (by primitivity of `G`); a maximal product of
conjugates with trivial intersections (`prodSub`, `card_prodSub`) is all of `F`. Recording the
factors gives coordinates (`indices_coord`, used again in `primitives.indices_H`): `F`, hence the
set of letters, is numbered by `μ`-tuples of elements of the factors, each with `P` elements, so
`N = P^μ`. `ClaimIndices` follows (`claimIndices`).

**Status.** proved
-/

section Indices

/-- **Galois's claim `N = P^μ`** (p. 52–53), for a solvable primitive group `G`, a transitive normal
subgroup `H`, and a block `B` of `H` with `1 < |B|` whose group is primitive (no block of `H`
strictly between a point and `B`). -/
def ClaimIndices : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)) [Group.IsSolvable G] [IsPreprimitive G X]
    (H : Subgroup (Equiv.Perm X)), H ≤ G → (H.subgroupOf G).Normal → IsPretransitive H X →
    ∀ B : Set X, IsBlock H B → 1 < B.ncard →
      (∀ C : Set X, IsBlock H C → C ⊆ B → C.Subsingleton ∨ C = B) →
      ∃ μ : ℕ, Nat.card X = B.ncard ^ μ

/-- The product `V A` of two subgroups whose elements commute. -/
private def prodSub {M : Type*} [Group M] (V A : Subgroup M)
    (hc : ∀ v ∈ V, ∀ a ∈ A, v * a = a * v) : Subgroup M where
  carrier := {x | ∃ v ∈ V, ∃ a ∈ A, v * a = x}
  one_mem' := ⟨1, V.one_mem, 1, A.one_mem, mul_one 1⟩
  mul_mem' := by
    rintro _ _ ⟨v, hv, a, ha, rfl⟩ ⟨v', hv', a', ha', rfl⟩
    refine ⟨v * v', V.mul_mem hv hv', a * a', A.mul_mem ha ha', ?_⟩
    calc v * v' * (a * a') = v * (v' * a) * a' := by group
      _ = v * (a * v') * a' := by rw [hc v' hv' a ha]
      _ = v * a * (v' * a') := by group
  inv_mem' := by
    rintro _ ⟨v, hv, a, ha, rfl⟩
    refine ⟨v⁻¹, V.inv_mem hv, a⁻¹, A.inv_mem ha, ?_⟩
    rw [hc v hv a ha, mul_inv_rev]

private lemma card_prodSub {M : Type*} [Group M] [Finite M] (V A : Subgroup M)
    (hc : ∀ v ∈ V, ∀ a ∈ A, v * a = a * v) (hd : V ⊓ A = ⊥) :
    Nat.card (prodSub V A hc) = Nat.card V * Nat.card A := by
  rw [← Nat.card_prod]
  symm
  apply Nat.card_eq_of_bijective (fun x : V × A => (⟨x.1 * x.2, x.1, x.1.2, x.2, x.2.2, rfl⟩ :
    prodSub V A hc))
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨a, ha⟩⟩ ⟨⟨v', hv'⟩, ⟨a', ha'⟩⟩ h
    have h1 : v * a = v' * a' := congrArg Subtype.val h
    have h2 : v'⁻¹ * v = a' * a⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1, mul_inv_cancel_right]
    have h3 : v'⁻¹ * v ∈ V ⊓ A := ⟨V.mul_mem (V.inv_mem hv') hv, h2 ▸ A.mul_mem ha' (A.inv_mem ha)⟩
    rw [hd, Subgroup.mem_bot] at h3
    have hvv : v = v' := (inv_mul_eq_one.mp h3).symm
    subst hvv
    have : a = a' := mul_left_cancel h1
    subst this
    rfl
  · rintro ⟨_, v, hv, a, ha, rfl⟩
    exact ⟨(⟨v, hv⟩, ⟨a, ha⟩), rfl⟩

/-- **Coordinates.** In the situation of `indices`, the letters can be numbered by `μ`-tuples of
indices taking `P = |B|` values each, so that every substitution of `H` acts index by index. -/
private theorem indices_coord {X : Type*} [Finite X] (G : Subgroup (Equiv.Perm X)) [Group.IsSolvable G]
    [IsPreprimitive G X] (H : Subgroup (Equiv.Perm X)) (hHG : H ≤ G)
    (hHn : (H.subgroupOf G).Normal) [IsPretransitive H X] (B : Set X) (hB : IsBlock H B)
    (hB1 : 1 < B.ncard) (hmin : ∀ C : Set X, IsBlock H C → C ⊆ B → C.Subsingleton ∨ C = B) :
    ∃ μ : ℕ, ∃ e : X ≃ (Fin μ → Fin B.ncard), ∀ h ∈ H,
      ∃ φ : Fin μ → Equiv.Perm (Fin B.ncard), ∀ x, e (h x) = fun i => φ i (e x i) := by
  classical
  obtain ⟨x₀, hx₀⟩ : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := Set.ncard_le_one_iff_subsingleton.mpr (Set.subsingleton_of_subsingleton (s := B))
    omega
  obtain ⟨q, hq, E, hEn, hEc, hEq, hEt, hEr⟩ := exists_regular_elementary_normal (G := G) (X := X)
  set F : Subgroup (Equiv.Perm X) := E.map G.subtype
  have hmemF : ∀ a, a ∈ F ↔ ∃ e ∈ E, (e : Equiv.Perm X) = a := fun a => by
    simp [F, Subgroup.mem_map]
  have hFG : F ≤ G := Subgroup.map_subtype_le E
  have hFc : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a := by
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := (hmemF a).mp ha
    obtain ⟨e', he', rfl⟩ := (hmemF b).mp hb
    exact congrArg Subtype.val (hEc e he e' he')
  have hFn : ∀ g ∈ G, ∀ a ∈ F, g * a * g⁻¹ ∈ F := by
    intro g hg a ha
    obtain ⟨e, he, rfl⟩ := (hmemF a).mp ha
    exact (hmemF _).mpr ⟨⟨g, hg⟩ * e * ⟨g, hg⟩⁻¹, hEn.conj_mem e he ⟨g, hg⟩, rfl⟩
  have hFt : ∀ y, ∃ a ∈ F, a x₀ = y := by
    intro y
    obtain ⟨e, he⟩ := exists_smul_eq E x₀ y
    exact ⟨((e : G) : Equiv.Perm X), (hmemF _).mpr ⟨e, e.2, rfl⟩, he⟩
  have hFinj : ∀ a ∈ F, ∀ b ∈ F, a x₀ = b x₀ → a = b := by
    intro a ha b hb hab
    obtain ⟨e, he, rfl⟩ := (hmemF a).mp ha
    obtain ⟨e', he', rfl⟩ := (hmemF b).mp hb
    have h1 : (e'⁻¹ * e) • x₀ = x₀ := by
      rw [mul_smul]; change e'⁻¹ • ((e : Equiv.Perm X) x₀) = x₀
      rw [hab]; exact inv_smul_smul e' x₀
    have := hEr _ (E.mul_mem (E.inv_mem he') he) x₀ h1
    rw [inv_mul_eq_one] at this
    rw [this]
  have hHn' : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro g hg h hh
    have := hHn.conj_mem ⟨h, hHG hh⟩ (Subgroup.mem_subgroupOf.mpr hh) ⟨g, hg⟩
    exact Subgroup.mem_subgroupOf.mp this
  -- Step 1: `F ≤ H`
  have hFH : F ≤ H := by
    by_cases hI : F ⊓ H = ⊥
    · exfalso
      have hcomm : ∀ h ∈ H, ∀ e ∈ F, h * e = e * h := by
        intro h hh e he
        have h1 : h * e * h⁻¹ * e⁻¹ ∈ F ⊓ H := by
          refine ⟨F.mul_mem (hFn h (hHG hh) e he) (F.inv_mem he), ?_⟩
          rw [mul_assoc, mul_assoc]
          refine H.mul_mem hh ?_
          rw [← mul_assoc]
          exact hHn' e (hFG he) _ (H.inv_mem hh)
        rw [hI, Subgroup.mem_bot] at h1
        have := mul_inv_eq_one.mp h1
        rw [mul_inv_eq_iff_eq_mul] at this
        exact this
      have htriv : ∀ h ∈ H, h = 1 := by
        intro h hh
        obtain ⟨e₀, he₀, he₀x⟩ := hFt (h x₀)
        have hhe : h = e₀ := by
          ext y
          obtain ⟨e, he, rfl⟩ := hFt y
          calc h (e x₀) = (h * e) x₀ := rfl
            _ = (e * h) x₀ := by rw [hcomm h hh e he]
            _ = e (e₀ x₀) := by rw [Equiv.Perm.mul_apply, he₀x]
            _ = (e * e₀) x₀ := rfl
            _ = (e₀ * e) x₀ := by rw [hFc e he e₀ he₀]
        have : h ∈ F ⊓ H := ⟨hhe ▸ he₀, hh⟩
        rw [hI, Subgroup.mem_bot] at this
        exact this
      obtain ⟨y, hy⟩ := exists_ne x₀
      obtain ⟨h, hh⟩ := exists_smul_eq H x₀ y
      apply hy
      rw [← hh]
      change (h : Equiv.Perm X) x₀ = x₀
      rw [htriv h h.2]; rfl
    · obtain ⟨i, hiI, hi1⟩ : ∃ i ∈ F ⊓ H, i ≠ 1 := by
        by_contra hc
        push Not at hc
        exact hI ((Subgroup.eq_bot_iff_forall _).mpr hc)
      set N : Subgroup G := (F ⊓ H).subgroupOf G
      have hN : N.Normal := ⟨fun n hn g => by
        have hn' := Subgroup.mem_subgroupOf.mp hn
        exact Subgroup.mem_subgroupOf.mpr ⟨hFn g g.2 n hn'.1, hHn' g g.2 n hn'.2⟩⟩
      have hfix : fixedPoints N X ≠ Set.univ := by
        intro hall
        apply hi1
        ext x
        have := (Set.eq_univ_iff_forall.mp hall x : x ∈ fixedPoints N X)
          ⟨⟨i, hFG hiI.1⟩, Subgroup.mem_subgroupOf.mpr hiI⟩
        exact this
      have : IsPretransitive N X := IsQuasiPreprimitive.isPretransitive_of_normal hfix
      intro e he
      obtain ⟨n, hn⟩ := exists_smul_eq N x₀ (e x₀)
      have hnI : ((n : G) : Equiv.Perm X) ∈ F ⊓ H := Subgroup.mem_subgroupOf.mp n.2
      have : e = ((n : G) : Equiv.Perm X) := hFinj e he _ hnI.1 hn.symm
      rw [this]; exact hnI.2
  -- Step 2: subgroups of `F` normalized by the stabilizer give blocks
  set orb : Subgroup (Equiv.Perm X) → Set X := fun V => {y | ∃ v ∈ V, v x₀ = y}
  have hblock : ∀ K : Subgroup (Equiv.Perm X), F ≤ K → ∀ V : Subgroup (Equiv.Perm X), V ≤ F →
      (∀ k ∈ K, k x₀ = x₀ → ∀ v ∈ V, k * v * k⁻¹ ∈ V) → IsBlock K (orb V) := by
    intro K hFK V hVF hV
    rw [isBlock_iff_smul_eq_of_mem]
    rintro ⟨k, hk⟩ y ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hv₂e⟩
    obtain ⟨e, he, hex⟩ := hFt (k x₀)
    set k₀ := e⁻¹ * k
    have hk₀K : k₀ ∈ K := K.mul_mem (K.inv_mem (hFK he)) hk
    have hk₀x : k₀ x₀ = x₀ := by
      change e⁻¹ (k x₀) = x₀; rw [← hex]; simp
    have hkk : k = e * k₀ := by simp [k₀]
    have hk₀x' : k₀⁻¹ x₀ = x₀ := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hk₀x.symm
    have hkv : ∀ v : Equiv.Perm X, k (v x₀) = (e * (k₀ * v * k₀⁻¹)) x₀ := by
      intro v
      simp only [Equiv.Perm.mul_apply, hk₀x']
      rw [hkk, Equiv.Perm.mul_apply]
    have hconj : ∀ v ∈ V, k₀ * v * k₀⁻¹ ∈ V := hV k₀ hk₀K hk₀x
    have heV : e ∈ V := by
      have h1 : (e * (k₀ * v₁ * k₀⁻¹)) x₀ = v₂ x₀ := by rw [← hkv, hv₂e]; rfl
      have h2 := hFinj _ (F.mul_mem he (hVF (hconj v₁ hv₁))) _ (hVF hv₂) h1
      have : e = v₂ * (k₀ * v₁ * k₀⁻¹)⁻¹ := by rw [← h2, mul_inv_cancel_right]
      rw [this]; exact V.mul_mem hv₂ (V.inv_mem (hconj v₁ hv₁))
    ext z
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨e * (k₀ * v * k₀⁻¹), V.mul_mem heV (hconj v hv), (hkv v).symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hu : k₀⁻¹ * (e⁻¹ * w) * k₀ ∈ V := by
        have := hV k₀⁻¹ (K.inv_mem hk₀K) hk₀x' _ (V.mul_mem (V.inv_mem heV) hw)
        rwa [inv_inv] at this
      refine ⟨(k₀⁻¹ * (e⁻¹ * w) * k₀) x₀, ⟨_, hu, rfl⟩, ?_⟩
      change k ((k₀⁻¹ * (e⁻¹ * w) * k₀) x₀) = w x₀
      rw [hkv]
      congr 1
      group
  -- Step 3: the subgroup `U` of `F` corresponding to `B`
  have hBe : ∀ e ∈ F, e x₀ ∈ B → ∀ y ∈ B, e y ∈ B := by
    intro e he hex y hy
    have h := hB.smul_eq_of_mem (g := ⟨e, hFH he⟩) hx₀ hex
    rw [← h]; exact ⟨y, hy, rfl⟩
  let U : Subgroup (Equiv.Perm X) :=
    { carrier := {e | e ∈ F ∧ e x₀ ∈ B}
      one_mem' := ⟨F.one_mem, hx₀⟩
      mul_mem' := fun {a b} ha hb => ⟨F.mul_mem ha.1 hb.1, hBe a ha.1 ha.2 _ hb.2⟩
      inv_mem' := fun {a} ha => by
        refine ⟨F.inv_mem ha.1, ?_⟩
        have h := hB.smul_eq_of_mem (g := ⟨a, hFH ha.1⟩) hx₀ ha.2
        have : x₀ ∈ (⟨a, hFH ha.1⟩ : H) • B := by rw [h]; exact hx₀
        obtain ⟨y, hy, hyx⟩ := this
        have : a⁻¹ x₀ = y := by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact hyx.symm
        rw [this]; exact hy }
  have hUF : U ≤ F := fun e he => he.1
  have horbU : orb U = B := by
    ext y
    constructor
    · rintro ⟨e, he, rfl⟩; exact he.2
    · intro hy
      obtain ⟨e, he, rfl⟩ := hFt y
      exact ⟨e, ⟨he, hy⟩, rfl⟩
  have hcardorb : ∀ V : Subgroup (Equiv.Perm X), V ≤ F → (orb V).ncard = Nat.card V := by
    intro V hVF
    rw [← Nat.card_coe_set_eq]
    symm
    apply Nat.card_eq_of_bijective (fun v : V => (⟨v.1 x₀, v.1, v.2, rfl⟩ : orb V))
    constructor
    · intro v w h
      exact Subtype.ext (hFinj _ (hVF v.2) _ (hVF w.2) (congrArg Subtype.val h))
    · rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
  have hcardU : Nat.card U = B.ncard := by rw [← hcardorb U hUF, horbU]
  -- invariance under the stabilizer of `x₀` in `H`
  let Inv : Subgroup (Equiv.Perm X) → Prop :=
    fun V => ∀ h ∈ H, h x₀ = x₀ → ∀ v ∈ V, h * v * h⁻¹ ∈ V
  have hUinv : Inv U := by
    intro h hh hx v hv
    refine ⟨hFn h (hHG hh) v hv.1, ?_⟩
    have hhB : ∀ y ∈ B, h y ∈ B := by
      intro y hy
      have hs := hB.smul_eq_of_mem (g := ⟨h, hh⟩) hx₀ (by change h x₀ ∈ B; rw [hx]; exact hx₀)
      rw [← hs]; exact ⟨y, hy, rfl⟩
    have hx' : h⁻¹ x₀ = x₀ := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hx.symm
    change h (v (h⁻¹ x₀)) ∈ B
    rw [hx']; exact hhB _ hv.2
  -- minimality of `U`
  have hUmin : ∀ V : Subgroup (Equiv.Perm X), V ≤ U → Inv V → V = ⊥ ∨ V = U := by
    intro V hVU hV
    have hVF : V ≤ F := hVU.trans hUF
    have hVB : orb V ⊆ B := by rintro _ ⟨v, hv, rfl⟩; exact (hVU hv).2
    rcases hmin _ (hblock H hFH V hVF hV) hVB with hs | heq
    · left
      rw [eq_bot_iff]
      intro v hv
      have := hs ⟨v, hv, rfl⟩ ⟨1, V.one_mem, rfl⟩
      exact (Subgroup.mem_bot).mpr (hFinj _ (hVF hv) _ F.one_mem this)
    · right
      apply le_antisymm hVU
      intro e he
      have : e x₀ ∈ orb V := by rw [heq]; exact he.2
      obtain ⟨v, hv, hve⟩ := this
      rw [hFinj e he.1 v (hVF hv) hve.symm]; exact hv
  -- Step 4: the conjugates of `U` by the stabilizer of `x₀` in `G`
  let Uc : Equiv.Perm X → Subgroup (Equiv.Perm X) := fun g =>
    U.comap (MulAut.conj g⁻¹).toMonoidHom
  have hmemUc : ∀ g x, x ∈ Uc g ↔ g⁻¹ * x * g ∈ U := fun g x => by
    simp [Uc]
  have hUcF : ∀ g ∈ G, Uc g ≤ F := by
    intro g hg x hx
    have := hFn g hg _ (hUF ((hmemUc g x).mp hx))
    simpa [mul_assoc] using this
  have hUcinv : ∀ g ∈ G, g x₀ = x₀ → Inv (Uc g) := by
    intro g hg hgx h hh hx v hv
    rw [hmemUc] at hv ⊢
    have hg' : g⁻¹ * h * g ∈ H := by simpa using hHn' g⁻¹ (G.inv_mem hg) h hh
    have hgx' : g⁻¹ x₀ = x₀ := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hgx.symm
    have hfx : (g⁻¹ * h * g) x₀ = x₀ := by
      simp only [Equiv.Perm.mul_apply, hgx, hx, hgx']
    have := hUinv _ hg' hfx _ hv
    convert this using 1
    group
  have hUcmin : ∀ g ∈ G, g x₀ = x₀ → ∀ V : Subgroup (Equiv.Perm X), V ≤ Uc g → Inv V →
      V = ⊥ ∨ V = Uc g := by
    intro g hg hgx V hV hVinv
    let V' := V.comap (MulAut.conj g).toMonoidHom
    have hmemV' : ∀ x, x ∈ V' ↔ g * x * g⁻¹ ∈ V := fun x => by simp [V', MulAut.conj_apply]
    have hV'U : V' ≤ U := by
      intro x hx
      have := (hmemUc g _).mp (hV ((hmemV' x).mp hx))
      simpa [mul_assoc] using this
    have hV'inv : Inv V' := by
      intro h hh hx v hv
      rw [hmemV'] at hv ⊢
      have hg' : g * h * g⁻¹ ∈ H := hHn' g hg h hh
      have hgx' : g⁻¹ x₀ = x₀ := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hgx.symm
      have hfx : (g * h * g⁻¹) x₀ = x₀ := by
        simp only [Equiv.Perm.mul_apply, hgx, hx, hgx']
      have := hVinv _ hg' hfx _ hv
      convert this using 1
      group
    rcases hUmin V' hV'U hV'inv with h0 | h1
    · left
      rw [eq_bot_iff]
      intro x hx
      have : g⁻¹ * x * g ∈ V' := by rw [hmemV']; simpa [mul_assoc] using hx
      rw [h0, Subgroup.mem_bot] at this
      rw [Subgroup.mem_bot]
      have := congrArg (fun y => g * y * g⁻¹) this
      simpa [mul_assoc] using this
    · right
      apply le_antisymm hV
      intro x hx
      have : g⁻¹ * x * g ∈ V' := by rw [h1]; exact (hmemUc g x).mp hx
      rw [hmemV'] at this
      simpa [mul_assoc] using this
  have hcardUc : ∀ g, Nat.card (Uc g) = Nat.card U := by
    intro g
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨g⁻¹ * x * g, (hmemUc g x).mp x.2⟩
        invFun := fun u => ⟨g * u * g⁻¹, (hmemUc g _).mpr (by simp [mul_assoc])⟩
        left_inv := fun x => Subtype.ext (by simp [mul_assoc])
        right_inv := fun u => Subtype.ext (by simp [mul_assoc]) }
  -- Step 5: the conjugates generate `F`
  let S : Subgroup (Equiv.Perm X) := ⨆ g : {g : Equiv.Perm X // g ∈ G ∧ g x₀ = x₀}, Uc g.1
  have hSF : S ≤ F := iSup_le fun g => hUcF g.1 g.2.1
  have hUS : U ≤ S := by
    refine le_trans ?_ (le_iSup (fun g : {g : Equiv.Perm X // g ∈ G ∧ g x₀ = x₀} => Uc g.1)
      ⟨1, G.one_mem, rfl⟩)
    intro x hx
    rw [hmemUc]; simpa using hx
  have hSinv : ∀ k ∈ G, k x₀ = x₀ → ∀ v ∈ S, k * v * k⁻¹ ∈ S := by
    intro k hk hkx
    suffices S ≤ S.comap (MulAut.conj k).toMonoidHom by
      intro v hv
      have := this hv
      simpa [MulAut.conj_apply] using this
    refine iSup_le fun g => ?_
    intro x hx
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine le_iSup (fun g : {g : Equiv.Perm X // g ∈ G ∧ g x₀ = x₀} => Uc g.1)
      ⟨k * g.1, G.mul_mem hk g.2.1, by simp [Equiv.Perm.mul_apply, g.2.2, hkx]⟩ ?_
    rw [hmemUc]
    have := (hmemUc g.1 x).mp hx
    simpa [mul_assoc] using this
  have hFS : F ≤ S := by
    have hbl := hblock G hFG S hSF hSinv
    rcases hbl.subsingleton_or_eq_univ with hs | hu
    · exfalso
      have hBs : B.Subsingleton := by
        rw [← horbU]; rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
        exact hs ⟨u, hUS hu, rfl⟩ ⟨u', hUS hu', rfl⟩
      have := Set.ncard_le_one_iff_subsingleton.mpr hBs
      omega
    · intro e he
      have : e x₀ ∈ orb S := by rw [hu]; trivial
      obtain ⟨s, hs, hse⟩ := this
      rw [hFinj e he s (hSF hs) hse.symm]; exact hs
  -- Step 6: coordinates along a maximal product of conjugates of `U`
  set P := B.ncard with hP
  have hP0 : 0 < P := by omega
  -- a bijection preserving a subgroup induces a permutation of the coordinates
  have hperm : ∀ (V : Subgroup (Equiv.Perm X)) (ψ : Equiv.Perm X → Fin P),
      (∀ a ∈ V, ∀ b ∈ V, ψ a = ψ b → a = b) → (∀ i, ∃ a ∈ V, ψ a = i) →
      ∀ τ : Equiv.Perm X → Equiv.Perm X, (∀ a ∈ V, τ a ∈ V) → Function.Injective τ →
      ∃ σ : Equiv.Perm (Fin P), ∀ a ∈ V, ψ (τ a) = σ (ψ a) := by
    intro V ψ hinj hsurj τ hτV hτ
    choose ι hιV hι using hsurj
    let f : Fin P → Fin P := fun i => ψ (τ (ι i))
    have hf : Function.Injective f := by
      intro i j hij
      have := hτ (hinj _ (hτV _ (hιV i)) _ (hτV _ (hιV j)) hij)
      rw [← hι i, ← hι j, this]
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun a ha => ?_⟩
    change ψ (τ a) = ψ (τ (ι (ψ a)))
    rw [hinj _ (hιV (ψ a)) _ ha (hι (ψ a))]
  -- a subgroup with `P` elements has coordinates in `Fin P`
  have hψ : ∀ V : Subgroup (Equiv.Perm X), Nat.card V = P → ∃ ψ : Equiv.Perm X → Fin P,
      (∀ a ∈ V, ∀ b ∈ V, ψ a = ψ b → a = b) ∧ (∀ i, ∃ a ∈ V, ψ a = i) := by
    intro V hV
    let eV : V ≃ Fin P := (Finite.equivFin V).trans (finCongr hV)
    refine ⟨fun x => if hx : x ∈ V then eV ⟨x, hx⟩ else ⟨0, hP0⟩, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [ha, hb, dite_true] at hab
      exact congrArg Subtype.val (eV.injective hab)
    · intro i
      refine ⟨eV.symm i, (eV.symm i).2, ?_⟩
      simp [(eV.symm i).2]
  -- subgroups of `F` with coordinates in which `F` and the stabilizer of `x₀` act index by index
  let Good : Subgroup (Equiv.Perm X) → Prop := fun A => A ≤ F ∧ Inv A ∧
    ∃ k : ℕ, ∃ cf : Equiv.Perm X → (Fin k → Fin P),
      (∀ a ∈ A, ∀ b ∈ A, cf a = cf b → a = b) ∧ (∀ v, ∃ a ∈ A, cf a = v) ∧
      (∀ e ∈ A, ∃ φ : Fin k → Equiv.Perm (Fin P), ∀ a ∈ A, cf (e * a) = fun j => φ j (cf a j)) ∧
      (∀ h ∈ H, h x₀ = x₀ → ∃ φ : Fin k → Equiv.Perm (Fin P), ∀ a ∈ A,
        cf (h * a * h⁻¹) = fun j => φ j (cf a j))
  have hbot : Good ⊥ := by
    refine ⟨bot_le, fun h _ _ v hv => by
      rw [Subgroup.mem_bot] at hv ⊢; rw [hv, mul_one, mul_inv_cancel], 0, fun _ => Fin.elim0,
      ?_, ?_, ?_, ?_⟩
    · intro a ha b hb _; rw [Subgroup.mem_bot] at ha hb; rw [ha, hb]
    · intro v; exact ⟨1, Subgroup.one_mem _, funext fun i => i.elim0⟩
    · intro e _; exact ⟨fun i => i.elim0, fun a _ => funext fun i => i.elim0⟩
    · intro h _ _; exact ⟨fun i => i.elim0, fun a _ => funext fun i => i.elim0⟩
  obtain ⟨A, hAmax⟩ := Set.Finite.exists_maximalFor (fun A : Subgroup (Equiv.Perm X) => Nat.card A)
    {A | Good A} (Set.toFinite _) ⟨⊥, hbot⟩
  obtain ⟨hAF, hAinv, k, cf, hcinj, hcsurj, hcmul, hcconj⟩ := hAmax.1
  have hFA : F ≤ A := by
    by_contra hFA
    obtain ⟨g, hgA⟩ : ∃ g : {g : Equiv.Perm X // g ∈ G ∧ g x₀ = x₀}, ¬ Uc g.1 ≤ A := by
      by_contra hall
      push Not at hall
      exact hFA (hFS.trans (iSup_le hall))
    set W := Uc g.1
    have hWF : W ≤ F := hUcF g.1 g.2.1
    have hWinv : Inv W := hUcinv g.1 g.2.1 g.2.2
    have hWinf : Inv (W ⊓ A) := fun h hh hx v hv =>
      ⟨hWinv h hh hx v hv.1, hAinv h hh hx v hv.2⟩
    have hd : W ⊓ A = ⊥ := by
      rcases hUcmin g.1 g.2.1 g.2.2 (W ⊓ A) inf_le_left hWinf with h0 | h1
      · exact h0
      · exact absurd (fun x hx => (show x ∈ W ⊓ A by rw [h1]; exact hx).2) hgA
    have hc : ∀ v ∈ W, ∀ a ∈ A, v * a = a * v := fun v hv a ha => hFc v (hWF hv) a (hAF ha)
    have hWcard : Nat.card W = P := by rw [hcardUc, hcardU]
    obtain ⟨ψ, hψinj, hψsurj⟩ := hψ W hWcard
    let A' := prodSub W A hc
    -- the decomposition `x = w a` is unique
    have huniq : ∀ w ∈ W, ∀ a ∈ A, ∀ w' ∈ W, ∀ a' ∈ A, w * a = w' * a' → w = w' ∧ a = a' := by
      intro w hw a ha w' hw' a' ha' h
      have h2 : w'⁻¹ * w = a' * a⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
      have h3 : w'⁻¹ * w ∈ W ⊓ A :=
        ⟨W.mul_mem (W.inv_mem hw') hw, h2 ▸ A.mul_mem ha' (A.inv_mem ha)⟩
      rw [hd, Subgroup.mem_bot] at h3
      have hww : w = w' := (inv_mul_eq_one.mp h3).symm
      subst hww
      exact ⟨rfl, mul_left_cancel h⟩
    let dw : Equiv.Perm X → Equiv.Perm X := fun x =>
      if h : ∃ w ∈ W, ∃ a ∈ A, w * a = x then h.choose else 1
    let da : Equiv.Perm X → Equiv.Perm X := fun x =>
      if h : ∃ w ∈ W, ∃ a ∈ A, w * a = x then h.choose_spec.2.choose else 1
    have hdwa : ∀ w ∈ W, ∀ a ∈ A, dw (w * a) = w ∧ da (w * a) = a := by
      intro w hw a ha
      have hex : ∃ w' ∈ W, ∃ a' ∈ A, w' * a' = w * a := ⟨w, hw, a, ha, rfl⟩
      have hs := hex.choose_spec
      have hs2 := hs.2.choose_spec
      have := huniq _ hs.1 _ hs2.1 w hw a ha hs2.2
      simp only [dw, da, hex, ↓reduceDIte]
      exact this
    let cf' : Equiv.Perm X → (Fin (k + 1) → Fin P) := fun x => Fin.cons (ψ (dw x)) (cf (da x))
    have hcf' : ∀ w ∈ W, ∀ a ∈ A, cf' (w * a) = Fin.cons (ψ w) (cf a) := by
      intro w hw a ha
      simp only [cf', (hdwa w hw a ha).1, (hdwa w hw a ha).2]
    have hcomb : ∀ (σ : Equiv.Perm (Fin P)) (φ : Fin k → Equiv.Perm (Fin P)) (i : Fin P)
        (v : Fin k → Fin P),
        (Fin.cons (σ i) (fun j => φ j (v j)) : Fin (k + 1) → Fin P) =
          fun j => (Fin.cons σ φ : Fin (k + 1) → Equiv.Perm (Fin P)) j
            ((Fin.cons i v : Fin (k + 1) → Fin P) j) := by
      intro σ φ i v
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    have hA'good : Good A' := by
      refine ⟨?_, ?_, k + 1, cf', ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨v, hv, a, ha, rfl⟩
        exact F.mul_mem (hWF hv) (hAF ha)
      · rintro h hh hx _ ⟨v, hv, a, ha, rfl⟩
        refine ⟨h * v * h⁻¹, hWinv h hh hx v hv, h * a * h⁻¹, hAinv h hh hx a ha, ?_⟩
        group
      · rintro _ ⟨w, hw, a, ha, rfl⟩ _ ⟨w', hw', a', ha', rfl⟩ heq
        rw [hcf' w hw a ha, hcf' w' hw' a' ha'] at heq
        have h1 := congrFun heq 0
        have h2 : cf a = cf a' := funext fun j => by simpa using congrFun heq j.succ
        simp only [Fin.cons_zero] at h1
        rw [hψinj w hw w' hw' h1, hcinj a ha a' ha' h2]
      · intro v
        obtain ⟨w, hw, hwv⟩ := hψsurj (v 0)
        obtain ⟨a, ha, hav⟩ := hcsurj (Fin.tail v)
        refine ⟨w * a, ⟨w, hw, a, ha, rfl⟩, ?_⟩
        rw [hcf' w hw a ha, hwv, hav, Fin.cons_self_tail]
      · rintro _ ⟨w₁, hw₁, a₁, ha₁, rfl⟩
        obtain ⟨σ, hσ⟩ := hperm W ψ hψinj hψsurj (fun x => w₁ * x)
          (fun a ha => W.mul_mem hw₁ ha) (mul_right_injective w₁)
        obtain ⟨φ, hφ⟩ := hcmul a₁ ha₁
        refine ⟨Fin.cons σ φ, ?_⟩
        rintro _ ⟨w, hw, a, ha, rfl⟩
        have he : w₁ * a₁ * (w * a) = (w₁ * w) * (a₁ * a) :=
          calc w₁ * a₁ * (w * a) = w₁ * (a₁ * w) * a := by group
            _ = w₁ * (w * a₁) * a := by rw [hc w hw a₁ ha₁]
            _ = (w₁ * w) * (a₁ * a) := by group
        have hσ' : ψ (w₁ * w) = σ (ψ w) := hσ w hw
        rw [he, hcf' _ (W.mul_mem hw₁ hw) _ (A.mul_mem ha₁ ha), hcf' w hw a ha, hσ', hφ a ha, hcomb]
      · intro h hh hx
        obtain ⟨σ, hσ⟩ := hperm W ψ hψinj hψsurj (fun x => h * x * h⁻¹)
          (fun a ha => hWinv h hh hx a ha) (by intro a b hab; simpa using hab)
        obtain ⟨φ, hφ⟩ := hcconj h hh hx
        refine ⟨Fin.cons σ φ, ?_⟩
        rintro _ ⟨w, hw, a, ha, rfl⟩
        have he : h * (w * a) * h⁻¹ = (h * w * h⁻¹) * (h * a * h⁻¹) := by group
        have hσ' : ψ (h * w * h⁻¹) = σ (ψ w) := hσ w hw
        rw [he, hcf' _ (hWinv h hh hx w hw) _ (hAinv h hh hx a ha), hcf' w hw a ha, hσ', hφ a ha,
          hcomb]
    have hlt : Nat.card A < Nat.card A' := by
      rw [card_prodSub W A hc hd, hWcard]
      have : 0 < Nat.card A := Nat.card_pos
      have := hB1
      nlinarith
    have := hAmax.2 hA'good hlt.le
    exact lt_irrefl _ (lt_of_lt_of_le hlt this)
  -- the letters, numbered by the coordinates of the element of `F` which carries `x₀` to them
  choose fx hfxF hfx using hFt
  have hEbij : Function.Bijective (fun y => cf (fx y)) := by
    constructor
    · intro y y' hyy
      have := hcinj _ (hFA (hfxF y)) _ (hFA (hfxF y')) hyy
      rw [← hfx y, ← hfx y', this]
    · intro v
      obtain ⟨a, ha, hav⟩ := hcsurj v
      refine ⟨a x₀, ?_⟩
      change cf (fx (a x₀)) = v
      rw [hFinj _ (hfxF _) _ (hAF ha) (hfx _), hav]
  refine ⟨k, Equiv.ofBijective _ hEbij, fun h hh => ?_⟩
  have he₀F := hfxF (h x₀)
  have he₀ := hfx (h x₀)
  set e₀ := fx (h x₀)
  have hk₀H : e₀⁻¹ * h ∈ H := H.mul_mem (H.inv_mem (hFH he₀F)) hh
  have hk₀x : (e₀⁻¹ * h) x₀ = x₀ := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, he₀]
  obtain ⟨φ₁, hφ₁⟩ := hcconj _ hk₀H hk₀x
  obtain ⟨φ₂, hφ₂⟩ := hcmul e₀ (hFA he₀F)
  refine ⟨fun j => (φ₁ j).trans (φ₂ j), fun y => ?_⟩
  have hk₀x' : (e₀⁻¹ * h)⁻¹ x₀ = x₀ := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hk₀x.symm
  have hconjA : (e₀⁻¹ * h) * fx y * (e₀⁻¹ * h)⁻¹ ∈ A := hAinv _ hk₀H hk₀x _ (hFA (hfxF y))
  have hk : fx (h y) = e₀ * ((e₀⁻¹ * h) * fx y * (e₀⁻¹ * h)⁻¹) := by
    apply hFinj _ (hfxF _) _ (F.mul_mem he₀F (hAF hconjA))
    rw [hfx]
    simp only [Equiv.Perm.mul_apply]
    rw [hk₀x', hfx]
    simp
  change cf (fx (h y)) = fun j => ((φ₁ j).trans (φ₂ j)) (cf (fx y) j)
  rw [hk, hφ₂ _ hconjA, hφ₁ _ (hFA (hfxF y))]
  rfl

/-- **`N = P^μ`** (p. 52–53). -/
theorem indices {X : Type*} [Finite X] (G : Subgroup (Equiv.Perm X)) [Group.IsSolvable G]
    [IsPreprimitive G X] (H : Subgroup (Equiv.Perm X)) (hHG : H ≤ G)
    (hHn : (H.subgroupOf G).Normal) [IsPretransitive H X] (B : Set X) (hB : IsBlock H B)
    (hB1 : 1 < B.ncard) (hmin : ∀ C : Set X, IsBlock H C → C ⊆ B → C.Subsingleton ∨ C = B) :
    ∃ μ : ℕ, Nat.card X = B.ncard ^ μ := by
  obtain ⟨μ, e, -⟩ := indices_coord G H hHG hHn B hB hB1 hmin
  exact ⟨μ, by rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_fin]⟩

theorem claimIndices : ClaimIndices := by
  intro X _ G _ _ H hHG hHn hHt B hB hB1 hmin
  exact indices G H hHG hHn B hB hB1 hmin

end Indices

/-!
## [primitives.indices_H] La forme des substitutions de `H`

*(p. 53)*

> La forme générale des lettres sera \[ a_{k_{1}, k_{2}, k_{3}, \dots, k_{\mu}}, \] $k_{1}$, $k_{2}$, $k_{3}$, \dots, $k_{\mu}$ étant des indices qui peuvent prendre chacun les $P$ valeurs $0$, $1$, $2$, $3$, \dots, $P - 1$.
>
> On voit aussi, par la manière dont nous avons procédé, que, dans le groupe $H$, toutes les substitutions seront de la forme \[ \bigl[a_{k_{1}, k_{2}, k_{3} \dots k_{\mu}}, \quad a_{\phi(k_{1}), \psi(k_{2}), \chi(k_{3}) \dots, \sigma(k_{\mu})} \bigr], \] puisque chaque indice correspond à un système de lettres conjointes.

**Lean reading.** `ClaimIndicesH`: in the situation of `ClaimIndices` (`G` solvable and
primitive, `H` normal and transitive, `B` a system of `P > 1` letters whose group is primitive),
the letters can be numbered by `μ`-tuples `(k₁, …, k_μ)` of indices with `P` values each so that
every substitution of `H` acts index by index, `k ↦ (φ(k₁), ψ(k₂), …)`. `claimIndicesH` proves it.
Galois's own argument ("par la manière dont nous avons procédé") rests on the false half of
`primitives.systemes`; the proof here is that of `indices` (`indices_coord`): the regular normal
elementary abelian subgroup `F ≤ H` is the direct product of `μ` subgroups `V_j` of order `P`, each
normalized by the stabilizer `H₀` of a letter `x₀` in `H`; a letter `f x₀` (`f ∈ F`) gets the
coordinates of `f`; an element `h = e k₀` of `H` (`e ∈ F`, `k₀ ∈ H₀`) sends it to
`e (k₀ f k₀⁻¹) x₀`, and both conjugation by `k₀` and multiplication by `e` act factor by factor. The
prime index of `H` is not needed. For `N = p²` see also `lignes_et_colonnes`.

**Status.** proved
-/

section IndicesH

/-- **Galois's claim on the form of `H`** (p. 53): the letters are `a_{k₁,…,k_μ}`, each index
taking `P = |B|` values, and every substitution of `H` acts index by index. -/
def ClaimIndicesH : Prop :=
  ∀ (X : Type) [Finite X] (G : Subgroup (Equiv.Perm X)) [Group.IsSolvable G] [IsPreprimitive G X]
    (H : Subgroup (Equiv.Perm X)), H ≤ G → (H.subgroupOf G).Normal → IsPretransitive H X →
    ∀ B : Set X, IsBlock H B → 1 < B.ncard →
      (∀ C : Set X, IsBlock H C → C ⊆ B → C.Subsingleton ∨ C = B) →
      ∃ μ : ℕ, ∃ e : X ≃ (Fin μ → Fin B.ncard), ∀ h ∈ H,
        ∃ φ : Fin μ → Equiv.Perm (Fin B.ncard), ∀ x, e (h x) = fun i => φ i (e x i)

theorem claimIndicesH : ClaimIndicesH := by
  intro X _ G _ _ H hHG hHn hHt B hB hB1 hmin
  exact indices_coord G H hHG hHn B hB hB1 hmin

end IndicesH

/-!
## [primitives.indices_premiers] `N = p^ν`: les lettres indexées par des résidus

*(p. 53)*

> Si $P$ n'est pas un nombre premier, on raisonnera sur le groupe de permutations de l'un quelconque des systèmes de lettres conjointes, comme sur le groupe $G$, en remplaçant chaque indice par un certain nombre de nouveaux indices, et l'on trouvera $P = R^{\alpha}$, et ainsi de suite; d'où enfin $N = p^{\nu}$, $p$ étant un nombre premier.

**Lean reading.** The end point of Galois's construction: the letters are indexed by `ν`-tuples of
residues mod a prime, `N = p^ν`, and the substitutions of the group respect the indexing (this is
how Galois uses it, in the section on `p²` and in the Mémoire for `ν = 1`). It is proved in the
strong form of `exists_affine_indexing`: a solvable group acting faithfully and primitively on `X`
(`|X| ≥ 2`) admits a bijection `X ≃ (ℤ/q)^ν`, `q` prime, in which every element acts by an affine
substitution `k ↦ M k + b` with `M` invertible, and in which all the translations `k ↦ k + b` are
realized. The bijection is given by the regular normal subgroup `E ≅ (ℤ/q)^ν`
(`exists_coords`); an element `g` acts by conjugation on `E`, an additive automorphism, hence a
matrix (`addEquiv_eq_mulVec`), followed by a translation. Galois's recursive descent through
non-prime `P` is not followed, but its intermediate conclusion "on trouvera `P = R^α`" is proved:
`P_puissance_premier`, in the situation of `primitives.indices`, `P = q^a` and `N = q^ν` for one
prime `q`.

**Status.** proved (reading)
-/

section IndicesPremiers

variable {G X : Type*} [Group G] [MulAction G X]

/-- A finite commutative group of prime exponent `q` is `(ℤ/q)^ν` as a group. -/
private lemma exists_coords {E : Type*} [CommGroup E] [Finite E] {q : ℕ} [Fact q.Prime]
    (hE : ∀ a : E, a ^ q = 1) :
    ∃ ν : ℕ, ∃ φ : E → (Fin ν → ZMod q), Function.Bijective φ ∧ ∀ a b, φ (a * b) = φ a + φ b := by
  have h : ∀ x : Additive E, q • x = 0 := fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact hE _
  let _ : Module (ZMod q) (Additive E) := AddCommGroup.zmodModule (n := q) h
  let ψ := (Module.finBasis (ZMod q) (Additive E)).equivFun
  refine ⟨_, fun a => ψ (Additive.ofMul a), ψ.bijective.comp Additive.ofMul.bijective, ?_⟩
  intro a b
  simp only [ofMul_mul, map_add]

/-- An additive automorphism of `(ℤ/q)^ν` is given by an invertible matrix. -/
private lemma addEquiv_eq_mulVec {ν q : ℕ} (f : (Fin ν → ZMod q) ≃+ (Fin ν → ZMod q)) :
    ∃ M : Matrix (Fin ν) (Fin ν) (ZMod q), IsUnit M.det ∧ ∀ w, f w = M.mulVec w := by
  let L : (Fin ν → ZMod q) ≃ₗ[ZMod q] (Fin ν → ZMod q) :=
    { f.toAddMonoidHom.toZModLinearMap q with
      invFun := f.symm, left_inv := f.left_inv, right_inv := f.right_inv }
  refine ⟨LinearMap.toMatrix' (L : (Fin ν → ZMod q) →ₗ[ZMod q] (Fin ν → ZMod q)), ?_, fun w => ?_⟩
  · rw [LinearMap.det_toMatrix']; exact L.isUnit_det'
  · rw [LinearMap.toMatrix'_mulVec]; rfl

/-- **Indexing of the letters by `ν`-tuples of residues mod `q`.** For a solvable group acting
faithfully and primitively on a finite set `X` with at least two points, there are a prime `q`, an
integer `ν` and a bijection `e : X ≃ (ℤ/q)^ν` in which every element of `G` acts by an affine
substitution `k ↦ M k + b` with `M` invertible, and every translation `k ↦ k + b` is realized by an
element of `G`. -/
theorem exists_affine_indexing [Group.IsSolvable G] [IsPreprimitive G X] [FaithfulSMul G X]
    [Finite X] [Nontrivial X] :
    ∃ q ν : ℕ, q.Prime ∧ ∃ e : X ≃ (Fin ν → ZMod q),
      (∀ g : G, ∃ M : Matrix (Fin ν) (Fin ν) (ZMod q), IsUnit M.det ∧
        ∃ b : Fin ν → ZMod q, ∀ x, e (g • x) = M.mulVec (e x) + b) ∧
      (∀ b : Fin ν → ZMod q, ∃ g : G, ∀ x, e (g • x) = e x + b) := by
  classical
  obtain ⟨q, hq, E, hEn, hEc, hEq, hEt, hEr⟩ := exists_regular_elementary_normal (G := G) (X := X)
  have := Fact.mk hq
  have : Finite G := Finite.of_injective _ (MulAction.toPerm_injective (α := G) (β := X))
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  -- `E` is commutative, of exponent `q`: it is `(ℤ/q)^ν`
  let iC : CommGroup E := { (inferInstance : Group E) with
    mul_comm := fun a b => Subtype.ext (hEc a a.2 b b.2) }
  obtain ⟨ν, φ, hφ, hφm⟩ := exists_coords (E := E) (q := q)
    (fun a => Subtype.ext (by simpa using hEq _ a.2))
  let Φ : E ≃ (Fin ν → ZMod q) := Equiv.ofBijective φ hφ
  have hΦm : ∀ a b, Φ (a * b) = Φ a + Φ b := hφm
  have hΦs : ∀ v w, Φ.symm (v + w) = Φ.symm v * Φ.symm w := by
    intro v w; apply Φ.injective; rw [hΦm]; simp
  -- `E` is regular, so `a ↦ a • x₀` identifies `E` with `X`
  have hbij : Function.Bijective (fun a : E => a • x₀) := by
    refine ⟨fun a b hab => ?_, fun y => exists_smul_eq E x₀ y⟩
    have h1 : ((b⁻¹ * a : E) : G) • x₀ = x₀ := by
      change (b⁻¹ * a) • x₀ = x₀
      rw [mul_smul, show a • x₀ = b • x₀ from hab, inv_smul_smul]
    have : b⁻¹ * a = 1 := Subtype.ext (hEr _ (b⁻¹ * a).2 x₀ h1)
    exact (inv_mul_eq_one.mp this).symm
  let o : E ≃ X := Equiv.ofBijective _ hbij
  let e : X ≃ (Fin ν → ZMod q) := o.symm.trans Φ
  have he : ∀ a : E, e (a • x₀) = Φ a := by
    intro a
    change Φ (o.symm (o a)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨q, ν, hq, e, fun g => ?_, fun b => ?_⟩
  · -- conjugation by `g` is an automorphism of `E`, hence linear in the coordinates
    let c : E ≃* E :=
      { toFun := fun a => ⟨g * a * g⁻¹, hEn.conj_mem _ a.2 g⟩
        invFun := fun a => ⟨g⁻¹ * a * g, by simpa using hEn.conj_mem _ a.2 g⁻¹⟩
        left_inv := fun a => Subtype.ext (by simp [mul_assoc])
        right_inv := fun a => Subtype.ext (by simp [mul_assoc])
        map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
    let f : (Fin ν → ZMod q) ≃+ (Fin ν → ZMod q) :=
      { toFun := fun w => Φ (c (Φ.symm w))
        invFun := fun w => Φ (c.symm (Φ.symm w))
        left_inv := fun w => by simp
        right_inv := fun w => by simp
        map_add' := fun v w => by simp only [hΦs, map_mul, hΦm] }
    obtain ⟨M, hM, hfM⟩ := addEquiv_eq_mulVec f
    refine ⟨M, hM, e (g • x₀), fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hbij.2 x
    obtain ⟨a', ha'⟩ := hbij.2 (g • x₀)
    have key : g • (a • x₀) = (c a * a') • x₀ := by
      change g • ((a : G) • x₀) = ((g * a * g⁻¹ * a' : G)) • x₀
      rw [mul_smul, show (a' : G) • x₀ = g • x₀ from ha', ← mul_smul, ← mul_smul,
        inv_mul_cancel_right]
    rw [key, he, he, hΦm, ← ha', he, ← hfM]
    simp [f]
  · refine ⟨(Φ.symm b : G), fun x => ?_⟩
    obtain ⟨a', rfl⟩ := hbij.2 x
    change e ((Φ.symm b : G) • ((a' : G) • x₀)) = _
    rw [← mul_smul, show (Φ.symm b : G) * a' = ((Φ.symm b * a' : E) : G) from rfl]
    change e ((Φ.symm b * a') • x₀) = e (a' • x₀) + b
    rw [he, he, hΦm, Equiv.apply_symm_apply, add_comm]

end IndicesPremiers

section PuissancePremier

/-- **`P = R^α`, and `N = p^ν`.** In the situation of `primitives.indices`, the number `P` of
letters of a system is a power of the prime `q` with `N = q^ν`. -/
theorem P_puissance_premier {X : Type*} [Finite X] (G : Subgroup (Equiv.Perm X))
    [Group.IsSolvable G] [IsPreprimitive G X] (H : Subgroup (Equiv.Perm X)) (hHG : H ≤ G)
    (hHn : (H.subgroupOf G).Normal) [IsPretransitive H X] (B : Set X) (hB : IsBlock H B)
    (hB1 : 1 < B.ncard) (hmin : ∀ C : Set X, IsBlock H C → C ⊆ B → C.Subsingleton ∨ C = B) :
    ∃ q a ν : ℕ, q.Prime ∧ B.ncard = q ^ a ∧ Nat.card X = q ^ ν := by
  obtain ⟨μ, hμ⟩ := indices G H hHG hHn B hB hB1 hmin
  obtain ⟨x, -⟩ : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have : Nonempty X := ⟨x⟩
  obtain ⟨q, ν, hq, hν⟩ := card_eq_prime_pow' (G := G) (X := X)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have := Set.ncard_le_card B
    rw [hμ, pow_zero] at this
    omega
  have hdvd : B.ncard ∣ q ^ ν := by
    rw [← hν, hμ]; exact dvd_pow_self _ hμ0
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  exact ⟨q, a, ν, hq, ha, hν⟩

end PuissancePremier

/-!
## [primitives.p2.lignes] Équations de degré `p²`: lignes et colonnes

*(p. 53–54)*

> Arrêtons-nous un moment pour traiter de suite les équations primitives d'un degré $p^{2}$, $p$ étant premier impair. … Les lettres devront nécessairement, dans le groupe $H$, se ranger ainsi: … chaque ligne horizontale et chaque ligne verticale étant un système de lettres conjointes.
>
> Si l'on permute entre elles les lignes horizontales, le groupe que l'on obtiendra, étant primitif et de degré premier, ne devra contenir que des substitutions de la forme \[ (a_{k_{1},k_{2}},\ a_{mk_{1}+n, k_{2}}), \] les indices étant pris relativement au module $p$.
>
> Il en sera de même pour les lignes qui ne pourront donner que des substitutions de la forme \[ (a_{k_{1},k_{2}},\ a_{k_{1}, qk_{2}+r}). \] Donc enfin toutes les substitutions du groupe $H$ seront de la forme \[ (a_{k_{1},k_{2}},\ a_{m_{1} k_{1}+n_{1}, m_{2} k_{2}+n_{2}}). \]

**Lean reading.** Galois's setting: `G` the (solvable) group of a primitive equation of degree `p²`,
`H` a normal subgroup which is transitive but not primitive. `lignes_et_colonnes` proves all that
Galois asserts here: the letters can be numbered `a_{k₁,k₂}`, `(k₁, k₂) ∈ (ℤ/p)²`, so that every
row and every column is a system of conjoint letters of `H` ("devront nécessairement … se ranger
ainsi"), and every substitution of `H` is `(k₁, k₂) ↦ (m₁ k₁ + n₁, m₂ k₂ + n₂)`; it also proves
what Galois uses tacitly in the next step, that `H` contains all `p²` translations. Galois derives
the arrangement from the false half of `primitives.systemes`; the proof here is different. In the
linear coordinates of `lineaires_p2`, the translations of `G` lie in `H` (otherwise every element of
`H` would commute with them, and `H` would be trivial); a nontrivial block of `H` through `a_{0,0}`
is then a line `L` preserved by the linear parts of `H`; primitivity of `G` gives `g ∈ G` with
`gL ≠ L`, and `gL` is preserved too because `H` is normal; in the basis of `L` and `gL` the
substitutions of `H` are diagonal. The prime index of `H` is not needed, nor is `p` odd. Galois's
own route for the form of `H`, "étant primitif et de degré premier", is Mémoire Prop. VII:
`affine_of_prime_card` (a solvable transitive group of prime degree consists, for a suitable
numbering by `ℤ/p`, of substitutions `k ↦ mk + n`, derived here from `exists_affine_indexing`), and
`lignes_colonnes` derives the form of `H` from it, assuming as Galois does that rows and columns are
systems.

**Status.** proved
-/

section Lignes

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Solvable groups of prime degree** (Mémoire, Prop. VII, used here for the rows and columns).
A solvable transitive group of prime degree `p` consists, for a suitable numbering of the letters
by `ℤ/p`, of substitutions `k ↦ m k + n` only. -/
theorem affine_of_prime_card [Group.IsSolvable G] [IsPretransitive G X] [FaithfulSMul G X] {p : ℕ}
    (hp : p.Prime) (hX : Nat.card X = p) :
    ∃ e : X ≃ ZMod p, ∀ g : G, ∃ m n : ZMod p, m ≠ 0 ∧ ∀ x, e (g • x) = m * e x + n := by
  have : Finite X := Nat.finite_of_card_ne_zero (hX ▸ hp.ne_zero)
  have : IsPreprimitive G X := IsPreprimitive.of_prime_card (hX ▸ hp)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (hX ▸ hp.one_lt)
  obtain ⟨q, ν, hq, e, hg, -⟩ := exists_affine_indexing (G := G) (X := X)
  have hc : q ^ ν = p := by
    rw [← hX, Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨rfl, rfl⟩ := hp.pow_eq_iff.mp hc
  refine ⟨e.trans (Equiv.funUnique (Fin 1) (ZMod q)), fun g => ?_⟩
  obtain ⟨M, hM, b, hb⟩ := hg g
  refine ⟨M 0 0, b 0, ?_, fun x => ?_⟩
  · have := Fact.mk hp
    rw [Matrix.det_unique] at hM
    exact hM.ne_zero
  · simp [hb, Matrix.mulVec, dotProduct]

/-- **The group `H` permutes rows and columns by substitutions of degree `p`.** Let `H` be a
solvable transitive group of substitutions of the `p²` letters `a_{r,c}` (`r ∈ R`, `c ∈ C`, `p`
rows and `p` columns) in which every row and every column is a system of conjoint letters. Then the
rows and the columns can be numbered by residues mod `p` so that every substitution of `H` is
`(k₁, k₂) ↦ (m₁ k₁ + n₁, m₂ k₂ + n₂)`. -/
theorem lignes_colonnes {R C : Type*} {p : ℕ} (hp : p.Prime) (hR : Nat.card R = p)
    (hC : Nat.card C = p) (H : Subgroup (Equiv.Perm (R × C))) [Group.IsSolvable H]
    (hpres : ∀ h ∈ H, ∃ σ : Equiv.Perm R, ∃ τ : Equiv.Perm C, ∀ r c, h (r, c) = (σ r, τ c))
    [htr : IsPretransitive H (R × C)] :
    ∃ e₁ : R ≃ ZMod p, ∃ e₂ : C ≃ ZMod p, ∀ h ∈ H, ∃ m₁ n₁ m₂ n₂ : ZMod p, m₁ ≠ 0 ∧ m₂ ≠ 0 ∧
      ∀ r c, h (r, c) = (e₁.symm (m₁ * e₁ r + n₁), e₂.symm (m₂ * e₂ c + n₂)) := by
  classical
  have : Nonempty R := (Nat.card_pos_iff.mp (hR ▸ hp.pos)).1
  have : Nonempty C := (Nat.card_pos_iff.mp (hC ▸ hp.pos)).1
  obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
  obtain ⟨c₀⟩ := (inferInstance : Nonempty C)
  have htr' : ∀ x y : R × C, ∃ h : H, (h : Equiv.Perm (R × C)) x = y :=
    fun x y => exists_smul_eq H x y
  -- the components of `h` do not depend on the other index
  have h1 : ∀ h ∈ H, ∀ r c c', (h (r, c)).1 = (h (r, c')).1 := by
    intro h hh r c c'
    obtain ⟨σ, τ, hστ⟩ := hpres h hh
    rw [hστ, hστ]
  have h2 : ∀ h ∈ H, ∀ r r' c, (h (r, c)).2 = (h (r', c)).2 := by
    intro h hh r r' c
    obtain ⟨σ, τ, hστ⟩ := hpres h hh
    rw [hστ, hστ]
  let aR : MulAction H R :=
    { smul := fun h r => ((h : Equiv.Perm (R × C)) (r, c₀)).1
      one_smul := fun r => rfl
      mul_smul := fun h h' r => by
        change ((h : Equiv.Perm (R × C)) ((h' : Equiv.Perm (R × C)) (r, c₀))).1 =
          ((h : Equiv.Perm (R × C)) (((h' : Equiv.Perm (R × C)) (r, c₀)).1, c₀)).1
        exact h1 h h.2 _ _ _ }
  let aC : MulAction H C :=
    { smul := fun h c => ((h : Equiv.Perm (R × C)) (r₀, c)).2
      one_smul := fun c => rfl
      mul_smul := fun h h' c => by
        change ((h : Equiv.Perm (R × C)) ((h' : Equiv.Perm (R × C)) (r₀, c))).2 =
          ((h : Equiv.Perm (R × C)) (r₀, ((h' : Equiv.Perm (R × C)) (r₀, c)).2)).2
        exact h2 h h.2 _ _ _ }
  have hdec : ∀ h : H, ∀ r c, (h : Equiv.Perm (R × C)) (r, c) = (h • r, h • c) := by
    intro h r c
    exact Prod.ext (h1 h h.2 r c c₀) (h2 h h.2 r r₀ c)
  have trR : IsPretransitive H R := ⟨fun r r' => by
    obtain ⟨h, hh⟩ := htr' (r, c₀) (r', c₀)
    refine ⟨h, ?_⟩
    have := congrArg Prod.fst hh
    rwa [hdec] at this⟩
  have trC : IsPretransitive H C := ⟨fun c c' => by
    obtain ⟨h, hh⟩ := htr' (r₀, c) (r₀, c')
    refine ⟨h, ?_⟩
    have := congrArg Prod.snd hh
    rwa [hdec] at this⟩
  -- the images of `H` in the permutations of the rows and of the columns
  let fR := MulAction.toPermHom H R
  let fC := MulAction.toPermHom H C
  have : Group.IsSolvable fR.range := Group.isSolvable_of_surjective fR.rangeRestrict_surjective
  have : Group.IsSolvable fC.range := Group.isSolvable_of_surjective fC.rangeRestrict_surjective
  have : IsPretransitive fR.range R := ⟨fun r r' => by
    obtain ⟨h, hh⟩ := exists_smul_eq H r r'
    exact ⟨fR.rangeRestrict h, hh⟩⟩
  have : IsPretransitive fC.range C := ⟨fun c c' => by
    obtain ⟨h, hh⟩ := exists_smul_eq H c c'
    exact ⟨fC.rangeRestrict h, hh⟩⟩
  obtain ⟨e₁, he₁⟩ := affine_of_prime_card (G := fR.range) (X := R) hp hR
  obtain ⟨e₂, he₂⟩ := affine_of_prime_card (G := fC.range) (X := C) hp hC
  refine ⟨e₁, e₂, fun h hh => ?_⟩
  obtain ⟨m₁, n₁, hm₁, h₁⟩ := he₁ (fR.rangeRestrict ⟨h, hh⟩)
  obtain ⟨m₂, n₂, hm₂, h₂⟩ := he₂ (fC.rangeRestrict ⟨h, hh⟩)
  refine ⟨m₁, n₁, m₂, n₂, hm₁, hm₂, fun r c => ?_⟩
  rw [show h = ((⟨h, hh⟩ : H) : Equiv.Perm (R × C)) from rfl, hdec]
  refine Prod.ext ?_ ?_
  · rw [Equiv.eq_symm_apply]; exact h₁ r
  · rw [Equiv.eq_symm_apply]; exact h₂ c

/-- The linear numbering of the letters of a solvable primitive group of degree `p²` (proof of
`lineaires_p2`, which is stated in its own unit below). -/
private lemma coord_p2 [Group.IsSolvable G] [IsPreprimitive G X] [FaithfulSMul G X] {p : ℕ}
    (hp : p.Prime) (hX : Nat.card X = p ^ 2) :
    ∃ e : X ≃ ZMod p × ZMod p,
      (∀ g : G, ∃ m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p, m₁ * n₂ - m₂ * n₁ ≠ 0 ∧
        ∀ x, e (g • x) = affine2 m₁ n₁ α₁ m₂ n₂ α₂ (e x)) ∧
      (∀ α : ZMod p × ZMod p, ∃ g : G, ∀ x, e (g • x) = e x + α) := by
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; exact pow_ne_zero _ hp.ne_zero)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hX]; exact Nat.one_lt_pow two_ne_zero hp.one_lt)
  obtain ⟨q, ν, hq, e, hg, ht⟩ := exists_affine_indexing (G := G) (X := X)
  have hc : q ^ ν = p ^ 2 := by
    rw [← hX, Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hν : ν ≠ 0 := by rintro rfl; simp at hc; exact absurd hc.symm (Nat.one_lt_pow two_ne_zero hp.one_lt).ne'
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (show q ∣ p ^ 2 from hc ▸ dvd_pow_self q hν))
  subst hqp
  have hν2 : ν = 2 := Nat.pow_right_injective hq.two_le hc
  subst hν2
  let t : (Fin 2 → ZMod q) ≃ ZMod q × ZMod q := piFinTwoEquiv fun _ => ZMod q
  refine ⟨e.trans t, fun g => ?_, fun α => ?_⟩
  · obtain ⟨M, hM, b, hb⟩ := hg g
    have := Fact.mk hq
    refine ⟨M 0 0, M 0 1, b 0, M 1 0, M 1 1, b 1, ?_, fun x => ?_⟩
    · rw [Matrix.det_fin_two] at hM
      have := hM.ne_zero
      intro h; apply this; linear_combination h
    · simp only [Equiv.trans_apply, hb, t, piFinTwoEquiv_apply, affine2, Pi.add_apply,
        Matrix.mulVec_fin_two]
      simp
  · obtain ⟨g, hg'⟩ := ht (t.symm α)
    refine ⟨g, fun x => ?_⟩
    simp only [Equiv.trans_apply, hg', t]
    ext <;> simp <;> rfl


end Lignes

section LignesG

variable {G X : Type*} [Group G] [MulAction G X]

/-- The fibres of a map `π` through which every element acts are blocks. -/
private lemma isBlock_fibre {H : Type*} [Group H] [MulAction H X] {Y : Type*} (π : X → Y)
    (hπ : ∀ h : H, ∃ φ : Y → Y, ∀ x, π (h • x) = φ (π x)) (y : Y) : IsBlock H (π ⁻¹' {y}) := by
  rw [isBlock_iff_smul_eq_of_mem]
  intro h a ha hha
  obtain ⟨φ, hφ⟩ := hπ h
  obtain ⟨ψ, hψ⟩ := hπ h⁻¹
  have ha' : π a = y := ha
  have hha' : π (h • a) = y := hha
  have hφy : φ y = y := by rw [← ha', ← hφ, hha', ha']
  have hψy : ψ y = y := by
    have := hψ (h • a)
    rw [inv_smul_smul, ha', hha'] at this
    exact this.symm
  ext z
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change π (h • w) = y
    rw [hφ, show π w = y from hw, hφy]
  · intro hz
    refine ⟨h⁻¹ • z, ?_, smul_inv_smul h z⟩
    change π (h⁻¹ • z) = y
    rw [hψ, show π z = y from hz, hψy]

/-- A vector with zero determinant against a nonzero `u` is a multiple of `u`. -/
private lemma eq_smul_of_det_eq_zero {p : ℕ} [Fact p.Prime] {u v : ZMod p × ZMod p} (hu : u ≠ 0)
    (hd : u.1 * v.2 - v.1 * u.2 = 0) : ∃ s : ZMod p, v = s • u := by
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right h2
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h1]; linear_combination hd

/-- **Rows and columns.** Let `G` be a solvable primitive group of degree `p²` and `H` a normal
subgroup of `G` which is transitive but not primitive. Then the letters can be numbered
`a_{k₁,k₂}`, `(k₁, k₂) ∈ (ℤ/p)²`, so that every substitution of `H` has the form
`(k₁, k₂) ↦ (m₁ k₁ + n₁, m₂ k₂ + n₂)`; `H` contains all the translations `(k₁ + α₁, k₂ + α₂)`;
and every row and every column is a system of conjoint letters of `H`. -/
theorem lignes_et_colonnes [Group.IsSolvable G] [IsPreprimitive G X] [FaithfulSMul G X] {p : ℕ}
    (hp : p.Prime) (hX : Nat.card X = p ^ 2) (H : Subgroup G) (hHn : H.Normal)
    [IsPretransitive H X] (hH : ¬ IsPreprimitive H X) :
    ∃ e : X ≃ ZMod p × ZMod p,
      (∀ h ∈ H, ∃ m₁ n₁ m₂ n₂ : ZMod p, m₁ ≠ 0 ∧ m₂ ≠ 0 ∧
        ∀ x, e (h • x) = (m₁ * (e x).1 + n₁, m₂ * (e x).2 + n₂)) ∧
      (∀ α : ZMod p × ZMod p, ∃ h ∈ H, ∀ x, e (h • x) = e x + α) ∧
      (∀ r : ZMod p, IsBlock H {x | (e x).1 = r}) ∧ (∀ c : ZMod p, IsBlock H {x | (e x).2 = c}) := by
  classical
  have := Fact.mk hp
  obtain ⟨e, hlin, htr⟩ := coord_p2 (G := G) (X := X) hp hX
  have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; exact pow_ne_zero _ hp.ne_zero)
  have hXnt : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hX]; exact Nat.one_lt_pow two_ne_zero hp.one_lt)
  -- the substitutions in coordinates
  set f : G → ZMod p × ZMod p → ZMod p × ZMod p := fun g y => e (g • e.symm y) with hf
  have hfe : ∀ g x, f g (e x) = e (g • x) := fun g x => by simp [f]
  have hfmul : ∀ a b y, f (a * b) y = f a (f b y) := fun a b y => by simp [f, mul_smul]
  have hfinv : ∀ a y, f a (f a⁻¹ y) = y := fun a y => by simp [f]
  have hfinv' : ∀ a y, f a⁻¹ (f a y) = y := fun a y => by simp [f]
  choose M₁ N₁ A₁ M₂ N₂ A₂ hdet hM using hlin
  set ℓ : G → ZMod p × ZMod p → ZMod p × ZMod p :=
    fun g => affine2 (M₁ g) (N₁ g) 0 (M₂ g) (N₂ g) 0 with hℓ
  have hfℓ : ∀ g y, f g y = ℓ g y + f g 0 := by
    intro g y
    have h1 : ∀ z, f g z = affine2 (M₁ g) (N₁ g) (A₁ g) (M₂ g) (N₂ g) (A₂ g) z := fun z => by
      simp only [f]; rw [hM, Equiv.apply_symm_apply]
    rw [h1, h1]
    simp only [ℓ, affine2]; ext <;> simp
  have hℓadd : ∀ g y z, ℓ g (y + z) = ℓ g y + ℓ g z := fun g y z => by
    simp only [ℓ, affine2]; ext <;> simp <;> ring
  have hℓsmul : ∀ g (s : ZMod p) y, ℓ g (s • y) = s • ℓ g y := fun g s y => by
    simp only [ℓ, affine2]; ext <;> simp <;> ring
  have hℓ0 : ∀ g, ℓ g 0 = 0 := fun g => by simp [ℓ, affine2]
  have hℓneg : ∀ g y, ℓ g (-y) = -ℓ g y := fun g y => by
    simp only [ℓ, affine2]; ext <;> simp <;> ring
  have hfadd : ∀ g y z, f g (y + z) = f g y + ℓ g z := fun g y z => by
    rw [hfℓ g (y + z), hfℓ g y, hℓadd]; abel
  have hℓmul : ∀ a b y, ℓ (a * b) y = ℓ a (ℓ b y) := by
    intro a b y
    have e1 : ℓ (a * b) y + f (a * b) 0 = ℓ a (ℓ b y) + ℓ a (f b 0) + f a 0 := by
      rw [← hfℓ, hfmul, hfℓ b y, hfℓ a, hℓadd]
    have e2 : f (a * b) 0 = ℓ a (f b 0) + f a 0 := by rw [hfmul, hfℓ a]
    rw [e2] at e1
    linear_combination e1
  have hfinj : ∀ g, Function.Injective (f g) := fun g y z h => by
    have := congrArg (f g⁻¹) h
    rwa [hfinv', hfinv'] at this
  have hℓinj : ∀ g y, ℓ g y = 0 → y = 0 := fun g y h => by
    apply hfinj g
    rw [hfℓ g y, h, zero_add]
  -- translations of `G`
  have htrG : ∀ α, ∃ t : G, ∀ y, f t y = y + α := fun α => by
    obtain ⟨t, ht⟩ := htr α
    exact ⟨t, fun y => by simp only [f]; rw [ht, Equiv.apply_symm_apply]⟩
  have hℓtr : ∀ t : G, ∀ α, (∀ y, f t y = y + α) → ∀ y, ℓ t y = y := fun t α ht y => by
    have h1 := hfℓ t y
    rw [ht, ht 0, zero_add] at h1
    exact (add_right_cancel h1).symm
  have hconj : ∀ g : G, ∀ h ∈ H, g * h * g⁻¹ ∈ H := fun g h hh => hHn.conj_mem h hh g
  -- an `ℓ`-invariant subgroup gives a block of `G`
  have hblockG : ∀ W : Set (ZMod p × ZMod p), 0 ∈ W → (∀ a ∈ W, ∀ b ∈ W, a + b ∈ W) →
      (∀ a ∈ W, -a ∈ W) → (∀ g : G, ∀ w ∈ W, ℓ g w ∈ W) → IsBlock G (e ⁻¹' W) := by
    intro W _ hadd hneg hinv
    have hsub : ∀ a ∈ W, ∀ b ∈ W, a - b ∈ W := fun a ha b hb => by
      rw [sub_eq_add_neg]; exact hadd a ha _ (hneg b hb)
    have hstab : ∀ g : G, f g 0 ∈ W → ∀ z : X, e z ∈ W → e (g • z) ∈ W := by
      intro g hg z hz
      rw [← hfe, hfℓ]; exact hadd _ (hinv g _ hz) _ hg
    rw [isBlock_iff_smul_eq_of_mem]
    intro g a ha hga
    have ha' : e a ∈ W := ha
    have hga' : e (g • a) ∈ W := hga
    have hg0 : f g 0 ∈ W := by
      have : f g 0 = f g (e a) - ℓ g (e a) := by rw [hfℓ g (e a)]; abel
      rw [this, hfe]; exact hsub _ hga' _ (hinv g _ ha')
    have hgi0 : f g⁻¹ 0 ∈ W := by
      have : f g⁻¹ 0 = f g⁻¹ (e (g • a)) - ℓ g⁻¹ (e (g • a)) := by rw [hfℓ g⁻¹ (e (g • a))]; abel
      rw [this, hfe, inv_smul_smul]; exact hsub _ ha' _ (hinv g⁻¹ _ hga')
    ext z
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hstab g hg0 w hw
    · intro hz
      exact ⟨g⁻¹ • z, hstab g⁻¹ hgi0 z hz, smul_inv_smul g z⟩
  have hprimG : ∀ W : Set (ZMod p × ZMod p), IsBlock G (e ⁻¹' W) → 0 ∈ W →
      ∀ u ∈ W, u ≠ 0 → W = Set.univ := by
    intro W hW h0 u hu hu0
    rcases hW.subsingleton_or_eq_univ with hs | hs
    · exact absurd (e.symm.injective (hs (show e (e.symm u) ∈ W by simpa using hu)
        (show e (e.symm 0) ∈ W by simpa using h0))) hu0
    · apply Set.eq_univ_of_forall; intro v
      have : e.symm v ∈ e ⁻¹' W := by rw [hs]; trivial
      simpa using this
  -- Step A: all the translations lie in `H`
  set S : Set (ZMod p × ZMod p) := {α | ∃ h ∈ H, ∀ y, f h y = y + α} with hS
  have hS0 : (0 : ZMod p × ZMod p) ∈ S := ⟨1, H.one_mem, fun y => by simp [f]⟩
  have hSadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    rintro a ⟨h, hh, ha⟩ b ⟨h', hh', hb⟩
    exact ⟨h * h', H.mul_mem hh hh', fun y => by rw [hfmul, hb, ha, add_assoc, add_comm b]⟩
  have hSneg : ∀ a ∈ S, -a ∈ S := by
    rintro a ⟨h, hh, ha⟩
    refine ⟨h⁻¹, H.inv_mem hh, fun y => ?_⟩
    have := hfinv h y
    rw [ha] at this
    linear_combination this
  have hSinv : ∀ g : G, ∀ a ∈ S, ℓ g a ∈ S := by
    rintro g a ⟨h, hh, ha⟩
    refine ⟨g * h * g⁻¹, hconj g h hh, fun y => ?_⟩
    rw [hfmul, hfmul, ha, hfadd, hfinv]
  have hSall : ∀ α, α ∈ S := by
    by_cases hne : ∃ α ∈ S, α ≠ 0
    · obtain ⟨α, hα, hα0⟩ := hne
      have := hprimG S (hblockG S hS0 hSadd hSneg hSinv) hS0 α hα hα0
      intro β; rw [this]; trivial
    · push Not at hne
      exfalso
      have htriv : ∀ h ∈ H, ∀ y, f h y = y := by
        intro h hh
        have hfix : ∀ α, ℓ h α = α := by
          intro α
          obtain ⟨t, ht⟩ := htrG α
          have hti : ∀ y, f t⁻¹ y = y - α := fun y => by
            have := hfinv t y; rw [ht] at this; linear_combination this
          have hc : h * (t * h⁻¹ * t⁻¹) ∈ H := H.mul_mem hh (hconj t h⁻¹ (H.inv_mem hh))
          have hmem : ℓ h α - α ∈ S := by
            refine ⟨h * (t * h⁻¹ * t⁻¹), hc, fun y => ?_⟩
            rw [hfmul, hfmul, hfmul, hti, ht, hfadd, hfinv]; abel
          exact sub_eq_zero.mp (hne _ hmem)
        have h0 : f h 0 ∈ S := ⟨h, hh, fun y => by rw [hfℓ, hfix]⟩
        intro y
        rw [hfℓ, hfix, hne _ h0, add_zero]
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      obtain ⟨⟨h, hh⟩, hhxy⟩ := exists_smul_eq H x y
      apply hxy
      rw [← hhxy]
      apply e.injective
      change e x = e (h • x)
      rw [← hfe, htriv h hh]
  have htrH : ∀ α, ∃ h ∈ H, ∀ y, f h y = y + α := hSall
  -- Step B: a nontrivial block of `H` gives a line `L` invariant under the linear parts of `H`
  obtain ⟨B, hB, hBs, hBu⟩ : ∃ B : Set X, IsBlock H B ∧ ¬ B.Subsingleton ∧ B ≠ Set.univ := by
    by_contra hc
    push Not at hc
    have htb : ∀ {B : Set X}, IsBlock H B → IsTrivialBlock B := fun {B} hB => by
      by_cases hs : B.Subsingleton
      · exact Or.inl hs
      · exact Or.inr (hc B hB (Set.not_subsingleton_iff.mp hs))
    exact hH { isTrivialBlock_of_isBlock := htb }
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ B, ∃ y ∈ B, x ≠ y := by
    by_contra hc; push Not at hc; exact hBs fun a ha b hb => hc a ha b hb
  obtain ⟨z₀, hz₀⟩ : ∃ z, z ∉ B := by
    by_contra hc; push Not at hc; exact hBu (Set.eq_univ_of_forall hc)
  set W : Set (ZMod p × ZMod p) := {v | e.symm (v + e x) ∈ B} with hW
  have hW0 : (0 : ZMod p × ZMod p) ∈ W := by simpa [W] using hx
  have hWtr : ∀ w ∈ W, ∀ v ∈ W, v + w ∈ W := by
    intro w hw v hv
    obtain ⟨t, htH, ht⟩ := htrH w
    have htB : (⟨t, htH⟩ : H) • B = B := by
      apply hB.smul_eq_of_mem hx
      change t • x ∈ B
      have : t • x = e.symm (w + e x) := by
        apply e.injective; rw [Equiv.apply_symm_apply, ← hfe, ht, add_comm]
      rw [this]; exact hw
    have : e.symm (v + w + e x) = (⟨t, htH⟩ : H) • e.symm (v + e x) := by
      rw [Subgroup.mk_smul]
      apply e.injective; rw [Equiv.apply_symm_apply, ← hfe, Equiv.apply_symm_apply, ht]; abel
    change e.symm (v + w + e x) ∈ B
    rw [this, ← htB]
    exact Set.smul_mem_smul_set hv
  have hWadd : ∀ a ∈ W, ∀ b ∈ W, a + b ∈ W := fun a ha b hb => hWtr b hb a ha
  set u := e y - e x with hu_def
  have huW : u ∈ W := by simpa [W, u] using hy
  have hu0 : u ≠ 0 := by
    intro h; apply hxy; apply e.injective; exact (sub_eq_zero.mp h).symm
  have hWu : ∃ v, v ∉ W := ⟨e z₀ - e x, by simpa [W] using hz₀⟩
  have hnsmul : ∀ n : ℕ, n • u ∈ W := by
    intro n; induction n with
    | zero => simpa using hW0
    | succ n ih => rw [succ_nsmul]; exact hWadd _ ih _ huW
  have hsmul : ∀ s : ZMod p, s • u ∈ W := fun s => by
    rw [← ZMod.natCast_zmod_val s, Nat.cast_smul_eq_nsmul]; exact hnsmul _
  -- a second independent vector of `W` would make `W` everything
  have hspan : ∀ v ∈ W, u.1 * v.2 - v.1 * u.2 = 0 := by
    intro v hv
    by_contra hd
    obtain ⟨z, hz⟩ := hWu
    apply hz
    have hb := (bijective_affine2_iff u.1 v.1 0 u.2 v.2 0).mpr (by
      intro h; apply hd; linear_combination h)
    obtain ⟨⟨a, b⟩, hab⟩ := hb.2 z
    have : z = a • u + b • v := by
      rw [← hab]; simp only [affine2]; ext <;> simp <;> ring
    rw [this]
    have hnv : ∀ n : ℕ, n • v ∈ W := by
      intro n; induction n with
      | zero => simpa using hW0
      | succ n ih => rw [succ_nsmul]; exact hWadd _ ih _ hv
    have : b • v ∈ W := by
      rw [← ZMod.natCast_zmod_val b, Nat.cast_smul_eq_nsmul]; exact hnv _
    exact hWadd _ (hsmul a) _ this
  have hWline : ∀ v ∈ W, ∃ s : ZMod p, v = s • u := fun v hv =>
    eq_smul_of_det_eq_zero hu0 (hspan v hv)
  -- the linear parts of `H` preserve the line of `u`
  have hℓH : ∀ h ∈ H, ∃ s : ZMod p, ℓ h u = s • u := by
    intro h hh
    obtain ⟨t, htH, ht⟩ := htrH (e x - f h (e x))
    have hk : t * h ∈ H := H.mul_mem htH hh
    have hkx : f (t * h) (e x) = e x := by rw [hfmul, ht]; abel
    have hkB : (⟨t * h, hk⟩ : H) • B = B := by
      apply hB.smul_eq_of_mem hx
      change (t * h) • x ∈ B
      have : (t * h) • x = x := e.injective (by rw [← hfe, hkx])
      rw [this]; exact hx
    have hℓk : ℓ (t * h) u = ℓ h u := by rw [hℓmul, hℓtr t _ ht]
    apply hWline
    have : e.symm (ℓ h u + e x) = (⟨t * h, hk⟩ : H) • e.symm (u + e x) := by
      rw [Subgroup.mk_smul]
      apply e.injective
      rw [Equiv.apply_symm_apply, ← hfe, Equiv.apply_symm_apply, hfℓ, hℓadd, ← hℓk]
      have := hfℓ (t * h) (e x)
      rw [hkx] at this
      rw [add_assoc, ← this]
    change e.symm (ℓ h u + e x) ∈ B
    rw [this, ← hkB]
    exact Set.smul_mem_smul_set huW
  -- some element of `G` moves the line of `u` (primitivity of `G`)
  set L : Set (ZMod p × ZMod p) := {v | ∃ s : ZMod p, v = s • u} with hL
  obtain ⟨g, hg⟩ : ∃ g : G, ℓ g u ∉ L := by
    by_contra hc
    push Not at hc
    have hLb := hblockG L ⟨0, by simp⟩
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, by rw [add_smul]⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨-a, by rw [_root_.neg_smul]⟩)
      (by rintro g _ ⟨a, rfl⟩; obtain ⟨b, hb⟩ := hc g; exact ⟨a * b, by rw [hℓsmul, hb, smul_smul]⟩)
    have hLu := hprimG L hLb ⟨0, by simp⟩ u ⟨1, by simp⟩ hu0
    obtain ⟨z, hz⟩ := hWu
    apply hz
    have : z ∈ L := by rw [hLu]; trivial
    obtain ⟨s, rfl⟩ := this
    exact hsmul s
  set u' := ℓ g u with hu'_def
  have hdet' : u.1 * u'.2 - u'.1 * u.2 ≠ 0 := fun hd => hg (eq_smul_of_det_eq_zero hu0 hd)
  have hℓH' : ∀ h ∈ H, ∃ s : ZMod p, ℓ h u' = s • u' := by
    intro h hh
    obtain ⟨s, hs⟩ := hℓH (g⁻¹ * h * g) (by simpa using hconj g⁻¹ h hh)
    refine ⟨s, ?_⟩
    have : h * g = g * (g⁻¹ * h * g) := by group
    rw [hu'_def, ← hℓmul, this, hℓmul, hs, hℓsmul]
  -- Step C: the coordinates along `u` and `u'`
  set c : ZMod p × ZMod p → ZMod p × ZMod p := affine2 u.1 u'.1 0 u.2 u'.2 0 with hc
  have hcbij : Function.Bijective c := (bijective_affine2_iff _ _ _ _ _ _).mpr (by
    intro h; apply hdet'; linear_combination h)
  have hcapp : ∀ k : ZMod p × ZMod p, c k = k.1 • u + k.2 • u' := fun k => by
    simp only [c, affine2]; ext <;> simp <;> ring
  set E : ZMod p × ZMod p ≃ ZMod p × ZMod p := Equiv.ofBijective c hcbij
  have hE : ∀ k, E k = k.1 • u + k.2 • u' := hcapp
  have hform : ∀ h ∈ H, ∃ m₁ n₁ m₂ n₂ : ZMod p, m₁ ≠ 0 ∧ m₂ ≠ 0 ∧
      ∀ x, (e.trans E.symm) (h • x) =
        (m₁ * ((e.trans E.symm) x).1 + n₁, m₂ * ((e.trans E.symm) x).2 + n₂) := by
    intro h hh
    obtain ⟨a, ha⟩ := hℓH h hh
    obtain ⟨d, hd⟩ := hℓH' h hh
    obtain ⟨b, hb⟩ := E.surjective (f h 0)
    refine ⟨a, b.1, d, b.2, ?_, ?_, fun x => ?_⟩
    · rintro rfl; apply hu0; apply hℓinj h; rw [ha, zero_smul]
    · rintro rfl; apply hu0; apply hℓinj g; apply hℓinj h; rw [hd, zero_smul]
    · obtain ⟨k, hk⟩ := E.surjective (e x)
      simp only [Equiv.trans_apply, ← hk, Equiv.symm_apply_apply]
      rw [Equiv.symm_apply_eq, ← hfe, ← hk, hfℓ, ← hb]
      simp only [hE, hℓadd, hℓsmul, ha, hd, smul_smul, add_smul]
      rw [mul_comm k.1 a, mul_comm k.2 d]
      abel
  refine ⟨e.trans E.symm, hform, fun α => ?_, fun r => ?_, fun r => ?_⟩
  · obtain ⟨h, hh, hα⟩ := htrH (E α)
    refine ⟨h, hh, fun x => ?_⟩
    obtain ⟨k, hk⟩ := E.surjective (e x)
    simp only [Equiv.trans_apply, ← hk, Equiv.symm_apply_apply]
    rw [Equiv.symm_apply_eq, ← hfe, ← hk, hα]
    simp only [hE, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  · refine isBlock_fibre (fun x => ((e.trans E.symm) x).1) (fun h => ?_) r
    obtain ⟨m₁, n₁, m₂, n₂, -, -, hm⟩ := hform h h.2
    exact ⟨fun k => m₁ * k + n₁, fun x => by rw [show h • x = (h : G) • x from rfl, hm]⟩
  · refine isBlock_fibre (fun x => ((e.trans E.symm) x).2) (fun h => ?_) r
    obtain ⟨m₁, n₁, m₂, n₂, -, -, hm⟩ := hform h h.2
    exact ⟨fun k => m₂ * k + n₂, fun x => by rw [show h • x = (h : G) • x from rfl, hm]⟩

end LignesG

/-!
## [primitives.p2.circulaires] Les substitutions circulaires de `H`

*(p. 54)*

> Si un groupe $G$ se partage en $n$ groupes conjugués à celui que nous venons de décrire, toutes les substitutions du groupe $G$ devront transformer les unes dans les autres les substitutions circulaires du groupe $H$, qui sont toutes écrites comme il suit: \[ \Tag{(a)} (a_{k_{1},k_{2}},\ \dots,\ a_{k_{1}+\alpha_{1}, k_{2}+\alpha_{2}},\ \dots). \]

**Lean reading.** The circular substitutions of `H` are its substitutions of period `p`.
`circulaire_translation`: a substitution `(k₁, k₂) ↦ (m₁ k₁ + n₁, m₂ k₂ + n₂)` whose `p`-th power
is the identity has `m₁ = m₂ = 1`, so it is the translation (a) (Fermat: `m^p = m` mod `p`). Since
`G` normalizes `H`, it permutes these substitutions. (For the next step Galois tacitly uses that
*all* `p²` translations lie in `H`; this is proved in `lignes_et_colonnes`, unit
`primitives.p2.lignes`.)

**Status.** proved
-/

section Circulaires

variable {p : ℕ} [Fact p.Prime]

/-- **The circular substitutions of `H` are the translations (a).** A substitution
`(k₁, k₂) ↦ (m₁ k₁ + n₁, m₂ k₂ + n₂)` whose period is `p` (its `p`-th power is the identity) has
`m₁ = m₂ = 1`, i.e. it is `(a_{k₁,k₂}, a_{k₁+α₁, k₂+α₂})`. -/
theorem circulaire_translation (m₁ n₁ m₂ n₂ : ZMod p)
    (h : (affine2 m₁ 0 n₁ 0 m₂ n₂)^[p] = id) : m₁ = 1 ∧ m₂ = 1 := by
  have hit : ∀ j : ℕ, ∃ c d : ZMod p, ∀ k : ZMod p × ZMod p,
      (affine2 m₁ 0 n₁ 0 m₂ n₂)^[j] k = (m₁ ^ j * k.1 + c, m₂ ^ j * k.2 + d) := by
    intro j
    induction j with
    | zero => exact ⟨0, 0, fun k => by simp⟩
    | succ j ih =>
      obtain ⟨c, d, hcd⟩ := ih
      refine ⟨m₁ * c + n₁, m₂ * d + n₂, fun k => ?_⟩
      rw [Function.iterate_succ_apply', hcd]
      simp only [affine2, zero_mul, add_zero]
      ext <;> simp <;> ring
  obtain ⟨c, d, hcd⟩ := hit p
  have e0 := hcd 0
  have e1 := hcd (1, 1)
  rw [h] at e0 e1
  simp only [id, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, Prod.ext_iff] at e0 e1
  simp only [mul_one] at e1
  rw [← e0.1, ← e0.2, add_zero, add_zero, ZMod.pow_card, ZMod.pow_card] at e1
  exact ⟨e1.1.symm, e1.2.symm⟩

end Circulaires

/-!
## [primitives.p2.formule_A] Les substitutions de `G` sont linéaires (formule (A))

*(p. 54–55)*

> Supposons donc que l'une des substitutions du groupe $G$ se forme en remplaçant respectivement \begin{align*} k_{1} & \quad\text{par}\quad \phi_{1} (k_{1}, k_{2}),\\ k_{2} & \quad\text{par}\quad \phi_{2} (k_{1}, k_{2}). \end{align*} Si, dans les fonctions $\phi_{1}$, $\phi_{2}$, on substitue pour $k_{1}$ et $k_{2}$ les valeurs $k_{1} + \alpha_{1}$, $k_{2} + \alpha_{2}$, il devra venir des résultats de la forme \[ \phi_{1} + \beta_{1},\quad \phi_{2} + \beta_{2}, \] et de là il est aisé de conclure immédiatement que les substitutions du groupe $G$ doivent être toutes comprises dans la formule \[ \Tag{(A)} (a_{k_{1}, k_{2}},\ a_{m_{1} k_{1} + n_{1} k + \alpha_{1} m_{2} k_{1} + n_{2} k_{2} + \alpha_{2}}), \]

**Lean reading.** The formula (A) is garbled in the edition; it is
`(k₁, k₂) ↦ (m₁ k₁ + n₁ k₂ + α₁, m₂ k₁ + n₂ k₂ + α₂)` (`affine2`), as Galois writes it later.
`affine2_of_normalise`: a permutation `φ` of `(ℤ/p)²` such that for every `α` there is `β` with
`φ (k + α) = φ k + β` for all `k` is of the form (A), with `m₁ n₂ - m₂ n₁ ≠ 0`. Proof:
`k ↦ φ k - φ 0` is additive, hence `ℤ/p`-linear.

**Status.** proved
-/

section FormuleA

variable {p : ℕ} [Fact p.Prime]

/-- **Formula (A).** A substitution of the `p²` letters which transforms the circular substitutions
`k ↦ k + α` into one another is linear, i.e. of the form (A). -/
theorem affine2_of_normalise (φ : ZMod p × ZMod p → ZMod p × ZMod p) (hφ : Function.Bijective φ)
    (h : ∀ α, ∃ β, ∀ k, φ (k + α) = φ k + β) :
    ∃ m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p, m₁ * n₂ - m₂ * n₁ ≠ 0 ∧ φ = affine2 m₁ n₁ α₁ m₂ n₂ α₂ := by
  have hadd : ∀ k α, φ (k + α) - φ 0 = (φ k - φ 0) + (φ α - φ 0) := by
    intro k α
    obtain ⟨β, hβ⟩ := h α
    have h0 := hβ 0
    rw [zero_add] at h0
    rw [hβ k, h0]; abel
  let ψ : ZMod p × ZMod p →+ ZMod p × ZMod p :=
    { toFun := fun k => φ k - φ 0
      map_zero' := sub_self _
      map_add' := hadd }
  let L := ψ.toZModLinearMap p
  have hL : ∀ k : ZMod p × ZMod p, φ k - φ 0 = k.1 • L (1, 0) + k.2 • L (0, 1) := by
    intro k
    have hk : k = k.1 • ((1 : ZMod p), (0 : ZMod p)) + k.2 • ((0 : ZMod p), (1 : ZMod p)) := by
      ext <;> simp
    change L k = _
    conv_lhs => rw [hk]
    rw [map_add, _root_.map_smul, _root_.map_smul]
  have hφeq : φ = affine2 (L (1, 0)).1 (L (0, 1)).1 (φ 0).1 (L (1, 0)).2 (L (0, 1)).2 (φ 0).2 := by
    funext k
    have h1 := hL k
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    ext <;> simp [affine2] <;> ring
  refine ⟨_, _, _, _, _, _, ?_, hφeq⟩
  rw [← bijective_affine2_iff, ← hφeq]
  exact hφ

end FormuleA

/-!
## [primitives.p2.stabilisateur] Les substitutions qui laissent `a_{0,0}` en place

*(p. 55)*

> Or nous savons, par le \no [Note: Ce Mémoire faisant suite à un travail de Galois que je ne possède pas, il m'est impossible d'indiquer le Mémoire cité ici et plus bas. (A. Ch.)], que les substitutions du groupe $G$ ne peuvent embrasser que $p^{2} - 1$ ou $p^{2} - p$ lettres. Ce n'est point $p^{2} - p$, puisque, dans ce cas, le groupe $G$ serait non primitif. Si donc, dans le groupe $G$, on ne considère que les permutations où la lettre $a_{0,0}$, par exemple, conserve toujours la même place, on n'aura que des substitutions de l'ordre $p^{2} - 1$ entre les $p^{2} - 1$ autres lettres.

**Lean reading.** The first sentence (a linear substitution other than the identity which fixes a
letter moves `p² - 1` or `p² - p` letters) is the case `ν = 2` of `card_fixed_affine` (unit
`primitives.p2.points_fixes`). The second sentence is **false**: in the setting of this section
(`G` primitive, `H` normal of prime index with rows and columns as systems), `G` can contain
substitutions moving exactly `p² - p` letters. `substitution_p2_moins_p`: the primitive solvable
group `couronne p = AGL(1,p) ≀ C₂` (unit `primitives.systemes`), in which
`H = AGL(1,p) × AGL(1,p)` is normal of index `2` with rows and columns as systems, contains
`(k₁, k₂) ↦ (2k₁, k₂)`, which fixes exactly the `p` letters `a_{0,k₂}`. Hence also the conclusion
(all substitutions fixing `a_{0,0}` move the other `p² - 1` letters) fails. Galois himself drops
this assumption in the next paragraph.

**Status.** proved (corrected)
-/

section Stabilisateur

variable {p : ℕ} [Fact p.Prime]

/-- **Refutation of "ce n'est point `p² - p`".** The primitive group `AGL(1,p) ≀ C₂` contains the
substitution `(k₁, k₂) ↦ (2k₁, k₂)`, which leaves exactly the `p` letters `a_{0,k₂}` in place and
moves the other `p² - p`. -/
theorem substitution_p2_moins_p (hp : p ≠ 2) :
    ∃ σ ∈ couronne p, {k : ZMod p × ZMod p | σ k = k}.ncard = p ∧
      {k : ZMod p × ZMod p | σ k ≠ k}.ncard = p ^ 2 - p := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  refine ⟨droite 2 1 0 0 h2 one_ne_zero,
    produit_le_couronne ⟨2, 1, h2, one_ne_zero, droite_est _ _ _ _ _ _⟩, ?_⟩
  have hfix : {k : ZMod p × ZMod p | droite 2 1 0 0 h2 one_ne_zero k = k} = {k | k.1 = 0} := by
    ext k
    simp only [droite, Equiv.coe_fn_mk, add_zero, one_mul, Prod.ext_iff, and_true, Set.mem_ofPred_eq]
    constructor
    · intro h; linear_combination h
    · intro h; rw [h, mul_zero]
  have hcard : {k : ZMod p × ZMod p | droite 2 1 0 0 h2 one_ne_zero k = k}.ncard = p := by
    rw [hfix]; exact (lignes_blocs 0).2
  refine ⟨hcard, ?_⟩
  have hc : {k : ZMod p × ZMod p | droite 2 1 0 0 h2 one_ne_zero k ≠ k} =
      {k | droite 2 1 0 0 h2 one_ne_zero k = k}ᶜ := rfl
  rw [hc, Set.ncard_compl, hcard, Nat.card_prod, Nat.card_zmod, sq]

end Stabilisateur

/-!
## [primitives.p2.plus_composes] Les groupes seront souvent beaucoup plus composés

*(p. 55)*

> Mais rappelons-nous ici que c'est simplement pour la démonstration que nous avons supposé que le groupe primitif $G$ se partageât en groupes conjugués non primitifs. Comme cette condition n'est nullement nécessaire, les groupes seront souvent beaucoup plus composés.

**Lean reading.** A remark on the method: the hypothesis that `G` itself splits into non-primitive
conjugate groups was a device of the proof (justified in general by `exists_primitive_step_suite`,
unit `primitives.reduction`: along any chain of adjunctions some primitive group splits in this
way), and the primitive groups to be determined need not satisfy it. "Souvent beaucoup plus
composés" is not a precise statement; the groups in question are determined in the following
units (`lineaires_p2`: all of them are linear).

**Status.** remark
-/

/-!
## [primitives.p2.lineaires] Le groupe primitif de `p²` lettres est linéaire

*(p. 55–56)*

> Soit donc $G$ un groupe qui contienne quelque substitution de l'ordre $p^{2} - p$; je dis d'abord que toutes les substitutions de ce groupe seront linéaires, c'est-à-dire de la forme \Eq{(A)}. … Nous sommes donc arrivés à cette conclusion, que le groupe primitif de permutations de $p^{2}$ lettres doit ne contenir que des substitutions de la forme \Eq{(A)}.

**Lean reading.** The conclusion, for the groups of solvable primitive equations of degree `p²`
(Galois's standing assumption): `lineaires_p2`, a solvable group acting faithfully and primitively
on `p²` letters is, for a suitable numbering of the letters by `(ℤ/p)²`, made of substitutions (A)
with `m₁ n₂ - m₂ n₁ ≠ 0`, and contains all the translations (a). It is the case `ν = 2` of
`exists_affine_indexing`. Galois's argument is a sketch: it relies on results of a lost memoir
("*Voyez* l'endroit cité"), on the false claim of `primitives.p2.stabilisateur` for the
substitutions moving `p² - 1` letters ("La chose est reconnue vraie …"), and on an unjustified
reduction ("nous pouvons supposer un groupe qui les contienne sans contenir celles-ci"); the proof
here is different. (The intermediate claim on the `p` fixed letters has its own unit,
`primitives.p2.lettres_conjointes`; the decomposition of the stabilizer of those letters into
substitutions `(a_{k₁,k₂}, a_{k₁, φ k₂})` and substitutions of period `p` is quoted from the lost
memoir and not argued.)

**Status.** proved
-/

section Lineaires

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Solvable primitive groups of degree `p²` are linear.** For a suitable numbering of the
letters by pairs of residues mod `p`, every substitution has the form (A), with
`m₁ n₂ - m₂ n₁ ≠ 0`; and all the translations (Galois's circular substitutions (a)) occur. -/
theorem lineaires_p2 [Group.IsSolvable G] [IsPreprimitive G X] [FaithfulSMul G X] {p : ℕ}
    (hp : p.Prime) (hX : Nat.card X = p ^ 2) :
    ∃ e : X ≃ ZMod p × ZMod p,
      (∀ g : G, ∃ m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p, m₁ * n₂ - m₂ * n₁ ≠ 0 ∧
        ∀ x, e (g • x) = affine2 m₁ n₁ α₁ m₂ n₂ α₂ (e x)) ∧
      (∀ α : ZMod p × ZMod p, ∃ g : G, ∀ x, e (g • x) = e x + α) :=
  coord_p2 hp hX

end Lineaires

/-!
## [primitives.p2.lettres_conjointes] Les `p` lettres fixes sont conjointes

*(p. 55)*

> Alors les $p$ lettres qui, dans une substitution de l'ordre $p^{2} - p$, ne varieront pas, devront être des lettres conjointes.

**Lean reading.** The setting is a group of linear substitutions (A). Galois does not say for which
group the fixed letters are "conjointes" (he refers to the lost memoir); what he uses next
("Supposons que ces lettres conjointes soient `a_{0,0}, a_{0,1}, …, a_{0,p-1}`") is that they are
aligned, like the rows and columns of `primitives.p2.lignes`. `lettres_fixes_alignees`: if a linear
substitution leaves exactly `p` letters in place, these letters form a line `{k₀ + s u}`, `u ≠ 0`
(a translate of the fixed vectors of the linear part); after a linear change of numbering this
line is the column `a_{0,·}`.

**Status.** proved (reading)
-/

section LettresConjointes

variable {p : ℕ} [Fact p.Prime]

/-- **Les `p` lettres fixes sont alignées.** If a linear substitution (A) of the `p²` letters leaves
exactly `p` letters in place, these letters form a line `{k₀ + s u}` (`u ≠ 0`), i.e. a system of
letters along the direction `u`. -/
theorem lettres_fixes_alignees (m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p)
    (h : {k | affine2 m₁ n₁ α₁ m₂ n₂ α₂ k = k}.ncard = p) :
    ∃ k₀ u : ZMod p × ZMod p, u ≠ 0 ∧
      {k | affine2 m₁ n₁ α₁ m₂ n₂ α₂ k = k} = Set.range (fun s : ZMod p => k₀ + s • u) := by
  classical
  set f := affine2 m₁ n₁ α₁ m₂ n₂ α₂
  set L := affine2 m₁ n₁ 0 m₂ n₂ 0
  have hp := (Fact.out : p.Prime)
  obtain ⟨k₀, hk₀⟩ : {k | f k = k}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [h]; exact hp.ne_zero)
  have hk₀' : f k₀ = k₀ := hk₀
  have hfL : ∀ k, f k - f k₀ = L (k - k₀) := fun k => by
    simp only [f, L, affine2]; ext <;> simp <;> ring
  have hLsmul : ∀ (s : ZMod p) v, L (s • v) = s • L v := fun s v => by
    simp only [L, affine2]; ext <;> simp <;> ring
  set W : Set (ZMod p × ZMod p) := {v | L v = v}
  have hmem : ∀ k, f k = k ↔ k - k₀ ∈ W := by
    intro k
    change f k = k ↔ L (k - k₀) = k - k₀
    rw [← hfL, hk₀']
    constructor
    · intro h'; rw [h']
    · intro h'; exact sub_left_injective h'
  have himg : {k | f k = k} = (fun v => v + k₀) '' W := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hk; exact ⟨k - k₀, (hmem k).mp hk, sub_add_cancel k k₀⟩
    · rintro ⟨v, hv, rfl⟩; rw [hmem]; simpa using hv
  have hWcard : W.ncard = p := by
    have h2 : {k | f k = k}.ncard = W.ncard := by
      rw [himg, Set.ncard_image_of_injective _ (add_left_injective k₀)]
    omega
  obtain ⟨u, huW, hu0⟩ := Set.exists_ne_of_one_lt_ncard (by rw [hWcard]; exact hp.one_lt)
    (0 : ZMod p × ZMod p)
  have hinj : Function.Injective (fun s : ZMod p => s • u) := by
    intro s t hst
    have : (s - t) • u = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr hst
    rcases smul_eq_zero.mp this with h' | h'
    · exact sub_eq_zero.mp h'
    · exact absurd h' hu0
  have hrangeW : Set.range (fun s : ZMod p => s • u) = W := by
    apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨s, rfl⟩
      change L (s • u) = s • u
      rw [hLsmul]; rw [show L u = u from huW]
    · rw [hWcard, Set.ncard_range_of_injective hinj, Nat.card_zmod]
    · exact Set.toFinite _
  refine ⟨k₀, u, hu0, ?_⟩
  ext k
  rw [Set.mem_ofPred_eq, hmem, ← hrangeW]
  constructor
  · rintro ⟨s, hs⟩; refine ⟨s, ?_⟩; simp only at hs ⊢; rw [hs]; abel
  · rintro ⟨s, hs⟩; refine ⟨s, ?_⟩; simp only at hs ⊢; rw [← hs]; abel

end LettresConjointes

/-!
## [primitives.p2.substitution] Quand une transformation linéaire est une substitution

*(p. 56–57)*

> Quel est d'abord le nombre total des substitutions linéaires? Premièrement, il est clair que toute transformation de la forme \[ k_{1},\ k_{2},\quad m_{1}k_{1} + n_{1}k_{2} + \alpha_{1},\ m_{2}k_{1} + n_{2}k_{2} + \alpha_{2} \] ne sera pas pour cela une substitution; … Ainsi la condition pour qu'une pareille transformation soit réellement une substitution est que $m_{1}n_{2} - m_{2}n_{1}$ ne soit ni nul ni divisible par le module $p$, ce qui est la même chose.

**Lean reading.** `substitution_iff`: the map (A) on `(ℤ/p)²` is a bijection if and only if
`m₁ n₂ - m₂ n₁ ≠ 0` in `ℤ/p`. ("Il faut" and "il suffit": the condition is an iff, as Galois's
argument through the solvability of the linear system shows.)

**Status.** proved
-/

section Substitution

variable {p : ℕ} [Fact p.Prime]

/-- **The condition `m₁ n₂ - m₂ n₁ ≢ 0 (mod p)`.** -/
theorem substitution_iff (m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p) :
    Function.Bijective (affine2 m₁ n₁ α₁ m₂ n₂ α₂) ↔ m₁ * n₂ - m₂ * n₁ ≠ 0 :=
  bijective_affine2_iff m₁ n₁ α₁ m₂ n₂ α₂

end Substitution

/-!
## [primitives.p2.points_fixes] Les lettres fixes d'une substitution linéaire

*(p. 57)*

> Je dis maintenant que, bien que ce groupe à substitutions linéaires n'appartienne pas toujours, comme on le verra, à des équations solubles par radicaux, il jouira toutefois de cette propriété, que, si dans une quelconque de ses substitutions il y a $n$ lettres de fixes, $n$ divisera le nombre des lettres. Et, en effet, quel que soit le nombre des lettres qui restent fixes, on pourra exprimer cette circonstance par des équations linéaires … on aura $p^{m}$ systèmes de valeurs, $m$ étant un certain nombre. Dans le cas qui nous occupe, $m$ est nécessairement $< 2$ et se trouve par conséquent être $0$ ou $1$.

**Lean reading.** For any number `ν` of indices: `card_fixed_affine`, if the linear substitution
`k ↦ M k + b` of `(ℤ/p)^ν` fixes some letter, the set of fixed letters has `p^m` elements with
`m ≤ ν` (an affine subspace: a translate of the kernel of `M - 1`), so `n = p^m` divides `p^ν`, and
`m = ν` only for the identity. "`n` lettres de fixes" is read with `n ≥ 1` (a substitution without
fixed letter has `n = 0`, which does not divide `p^ν`). For `ν = 2` and a substitution other than
the identity, `m ∈ {0, 1}`, as Galois says. The incidental claim that the linear group "n'appartienne
pas toujours … à des équations solubles par radicaux" is `lineaire_non_soluble`: for `p ≥ 5` the
group `GL(2, ℤ/p)` of the substitutions (A) leaving `a_{0,0}` in place is not solvable (its
subgroup `SL(2, ℤ/p)` is perfect, mathlib's `Matrix.SL2.commutator_eq_top`), so neither is the total
linear group; for `p = 3` it is solvable (`isSolvable_GL_deux_trois`).

**Status.** proved (reading)
-/

section PointsFixes

variable {p : ℕ} [Fact p.Prime]

/-- **Fixed letters of a linear substitution.** If the linear substitution `k ↦ M k + b` of the
`p^ν` letters fixes some letter, the number `n` of fixed letters is a power `p^m` with `m ≤ ν` (so
`n` divides the number of letters), and `m = ν` only for the identity. -/
theorem card_fixed_affine {ν : ℕ} (M : Matrix (Fin ν) (Fin ν) (ZMod p)) (b : Fin ν → ZMod p)
    {k₀ : Fin ν → ZMod p} (hk₀ : M.mulVec k₀ + b = k₀) :
    ∃ m ≤ ν, {k | M.mulVec k + b = k}.ncard = p ^ m ∧
      (m = ν → ∀ k, M.mulVec k + b = k) := by
  classical
  let W : AddSubgroup (Fin ν → ZMod p) :=
    { carrier := {v | M.mulVec v = v}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv => by simp only [Set.mem_ofPred_eq] at *; rw [Matrix.mulVec_add, hu, hv]
      neg_mem' := fun {v} hv => by simp only [Set.mem_ofPred_eq] at *; rw [Matrix.mulVec_neg, hv] }
  have hset : {k | M.mulVec k + b = k} = (fun v => v + k₀) '' (W : Set (Fin ν → ZMod p)) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hk
      refine ⟨k - k₀, ?_, sub_add_cancel k k₀⟩
      change M.mulVec (k - k₀) = k - k₀
      rw [Matrix.mulVec_sub]
      linear_combination hk - hk₀
    · rintro ⟨v, hv, rfl⟩
      change M.mulVec v = v at hv
      rw [Matrix.mulVec_add, hv]
      linear_combination hk₀
  have hcard : {k | M.mulVec k + b = k}.ncard = Nat.card W := by
    rw [hset, Set.ncard_image_of_injective _ (add_left_injective k₀), ← Nat.card_coe_set_eq]
    rfl
  have hdvd : Nat.card W ∣ p ^ ν := by
    have := AddSubgroup.card_addSubgroup_dvd_card W
    rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at this
  obtain ⟨m, hm, hmW⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  refine ⟨m, hm, hcard.trans hmW, fun hmν => ?_⟩
  have htop : W = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [hmW, hmν, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hall : ∀ v, M.mulVec v = v := fun v => by
    have : v ∈ W := htop ▸ AddSubgroup.mem_top v
    exact this
  intro k
  have hb : b = 0 := by rw [hall] at hk₀; simpa using hk₀
  rw [hall, hb, add_zero]

/-- **The linear group is not always solvable.** For `p ≥ 5`, the group `GL(2, ℤ/p)` of the linear
substitutions leaving `a_{0,0}` in place is not solvable. -/
theorem lineaire_non_soluble (hp5 : 5 ≤ p) : ¬ Group.IsSolvable (GL (Fin 2) (ZMod p)) := by
  intro hs
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have h4 : (2 : ZMod p) ^ 2 ≠ 1 := by
    intro h
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have hc := Matrix.SL2.commutator_eq_top h2 h4
  have : Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :=
    Group.isSolvable_of_isSolvable_injective Matrix.SpecialLinearGroup.toGL_injective
  obtain ⟨n, hn⟩ := this.solvable
  have hall : ∀ m, Subgroup.derivedSeries (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) m = ⊤ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Subgroup.derivedSeries_succ, ih, ← commutator_def, hc]
  rw [hall] at hn
  let t : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) := ⟨!![1, 1; 0, 1], by simp⟩
  have ht : t ∈ (⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) :=
    hn ▸ Subgroup.mem_top t
  rw [Subgroup.mem_bot] at ht
  have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) ht
  simp [t] at this

end PointsFixes

/-!
## [primitives.p2.ordre] L'ordre du groupe linéaire total

*(p. 57–58)*

> Donc le nombre des substitutions ne saurait être plus grand que \[ p^{2}(p^{2} - 1)(p^{2} - p). \] … Or, nous avons vu *a priori* que le nombre des substitutions où $a_{0,0}$ reste fixe ne pouvait être plus grand que $(p^{2} - 1)(p^{2} - p)$. Donc il est précisément égal à $(p^{2} - 1)(p^{2} - p)$, et le groupe linéaire total aura en tout \[ p^{2}(p^{2} - 1)(p^{2} - p) \text{ permutations}. \]

**Lean reading.** `card_groupe_lineaire`: the set of linear substitutions (A) with
`m₁ n₂ - m₂ n₁ ≠ 0` has exactly `p²(p² - 1)(p² - p)` elements, and those fixing `a_{0,0}` (no
constant term) number `(p² - 1)(p² - p)`. Distinct parameters give distinct maps, so this is
`p² · |GL(2, ℤ/p)|`, computed with mathlib's `Matrix.card_GL_field`, not by Galois's route
(an upper bound from the fixed-letter property, whose derivation in the text is obscure, and a
lower bound from the `(p² - 1)(p² - p)` distinct products of the substitutions (m′) with those of
the cyclic group, proved in unit `primitives.p2.produits`).

**Status.** proved
-/

section Ordre

variable {p : ℕ} [Fact p.Prime]

/-- `GL(2, ℤ/p)` as the set of matrices with nonzero determinant. -/
private lemma card_det_ne_zero :
    Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod p) // A.det ≠ 0} = (p ^ 2 - 1) * (p ^ 2 - p) := by
  have e : GL (Fin 2) (ZMod p) ≃ {A : Matrix (Fin 2) (Fin 2) (ZMod p) // A.det ≠ 0} :=
    { toFun := fun u => ⟨u.1, u.det_ne_zero⟩
      invFun := fun A => Matrix.GeneralLinearGroup.mkOfDetNeZero A.1 A.2
      left_inv := fun u => Units.ext rfl
      right_inv := fun A => rfl }
  rw [← Nat.card_congr e, Matrix.card_GL_field, ZMod.card]
  simp [Fin.prod_univ_two]

/-- **The total linear group.** There are exactly `p²(p² - 1)(p² - p)` linear substitutions of the
`p²` letters, and `(p² - 1)(p² - p)` of them leave `a_{0,0}` in place. -/
theorem card_groupe_lineaire :
    {f : ZMod p × ZMod p → ZMod p × ZMod p | ∃ m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p,
        m₁ * n₂ - m₂ * n₁ ≠ 0 ∧ f = affine2 m₁ n₁ α₁ m₂ n₂ α₂}.ncard =
      p ^ 2 * ((p ^ 2 - 1) * (p ^ 2 - p)) ∧
    {f : ZMod p × ZMod p → ZMod p × ZMod p | ∃ m₁ n₁ m₂ n₂ : ZMod p,
        m₁ * n₂ - m₂ * n₁ ≠ 0 ∧ f = affine2 m₁ n₁ 0 m₂ n₂ 0}.ncard = (p ^ 2 - 1) * (p ^ 2 - p) := by
  let D := {A : Matrix (Fin 2) (Fin 2) (ZMod p) // A.det ≠ 0}
  let Φ : D × (ZMod p × ZMod p) → (ZMod p × ZMod p → ZMod p × ZMod p) := fun A =>
    affine2 (A.1.1 0 0) (A.1.1 0 1) A.2.1 (A.1.1 1 0) (A.1.1 1 1) A.2.2
  have hΦ : Function.Injective Φ := by
    rintro ⟨⟨A, hA⟩, a⟩ ⟨⟨B, hB⟩, b⟩ h
    have h0 := congrFun h (0, 0)
    have h1 := congrFun h (1, 0)
    have h2 := congrFun h (0, 1)
    simp only [Φ, affine2, Prod.mk.injEq, mul_zero, mul_one, zero_add, add_zero] at h0 h1 h2
    have ha : a = b := Prod.ext h0.1 h0.2
    subst ha
    have : A = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · exact add_right_cancel h1.1
      · exact add_right_cancel h2.1
      · exact add_right_cancel h1.2
      · exact add_right_cancel h2.2
    subst this
    rfl
  have hrange : {f : ZMod p × ZMod p → ZMod p × ZMod p | ∃ m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p,
        m₁ * n₂ - m₂ * n₁ ≠ 0 ∧ f = affine2 m₁ n₁ α₁ m₂ n₂ α₂} = Set.range Φ := by
    ext f
    constructor
    · rintro ⟨m₁, n₁, α₁, m₂, n₂, α₂, hdet, rfl⟩
      exact ⟨(⟨!![m₁, n₁; m₂, n₂], by rw [Matrix.det_fin_two_of]; intro h; apply hdet; linear_combination h⟩, (α₁, α₂)), rfl⟩
    · rintro ⟨⟨⟨A, hA⟩, a⟩, rfl⟩
      exact ⟨_, _, _, _, _, _, by rw [Matrix.det_fin_two] at hA; intro h; apply hA; linear_combination h, rfl⟩
  let Ψ : D → (ZMod p × ZMod p → ZMod p × ZMod p) := fun A => Φ (A, 0)
  have hΨ : Function.Injective Ψ := fun A B h => by
    have := hΦ h
    simpa using this
  have hrange' : {f : ZMod p × ZMod p → ZMod p × ZMod p | ∃ m₁ n₁ m₂ n₂ : ZMod p,
        m₁ * n₂ - m₂ * n₁ ≠ 0 ∧ f = affine2 m₁ n₁ 0 m₂ n₂ 0} = Set.range Ψ := by
    ext f
    constructor
    · rintro ⟨m₁, n₁, m₂, n₂, hdet, rfl⟩
      exact ⟨⟨!![m₁, n₁; m₂, n₂], by rw [Matrix.det_fin_two_of]; intro h; apply hdet; linear_combination h⟩, rfl⟩
    · rintro ⟨⟨A, hA⟩, rfl⟩
      exact ⟨_, _, _, _, by rw [Matrix.det_fin_two] at hA; intro h; apply hA; linear_combination h, rfl⟩
  constructor
  · rw [hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hΦ, Nat.card_prod,
      card_det_ne_zero, Nat.card_prod, Nat.card_zmod]
    ring
  · rw [hrange', ← Nat.card_coe_set_eq, Nat.card_range_of_injective hΨ, card_det_ne_zero]

end Ordre

/-!
## [primitives.p2.mprime] Les substitutions (m′)

*(p. 57)*

> Ne considérons maintenant que les substitutions linéaires où la lettre $a_{0,0}$ ne varie pas; … Or, premièrement, en substituant $p$ à l'indice $k_{2}$, toutes les substitutions de la forme \[ (a_{k_{1}, k_{2}},\ a_{m_{1}k_{1}, k_{2}}) \] donneront en tout $p - 1$ substitutions. On en aura $p^{2} - p$ en ajoutant au terme $k_{2}$ le terme $m_{2}k_{1}$, ainsi qu'il suit: \[ \Tag{(m')} (k_{1},\ k_{2},\ m_{1}k_{1},\ m_{2}k_{1} + k_{2}). \]

**Lean reading.** `substitutions_mprime`: the maps `(k₁, k₂) ↦ (m₁ k₁, m₂ k₁ + k₂)`, `m₁ ≠ 0`, are
`p² - p` distinct substitutions (those with `m₂ = 0` are the `p - 1` of the first kind), closed
under composition, each leaving every `a_{0,k₂}` (in particular `a_{0,0}`) in place.

**Status.** proved
-/

section Mprime

variable {p : ℕ} [Fact p.Prime]

/-- **The substitutions (m′).** The substitutions `(k₁, k₂) ↦ (m₁ k₁, m₂ k₁ + k₂)`, `m₁ ≠ 0`, are
`p² - p` distinct linear substitutions, closed under composition, which leave in place every
letter `a_{0,k₂}` (in particular `a_{0,0}`). -/
theorem substitutions_mprime :
    {f : ZMod p × ZMod p → ZMod p × ZMod p | ∃ m₁ m₂ : ZMod p, m₁ ≠ 0 ∧
        f = affine2 m₁ 0 0 m₂ 1 0}.ncard = p ^ 2 - p ∧
    (∀ m₁ m₂ m₁' m₂' : ZMod p, affine2 m₁ 0 0 m₂ 1 0 ∘ affine2 m₁' 0 0 m₂' 1 0 =
        affine2 (m₁ * m₁') 0 0 (m₂ * m₁' + m₂') 1 0) ∧
    (∀ m₁ m₂ k₂ : ZMod p, affine2 m₁ 0 0 m₂ 1 0 (0, k₂) = (0, k₂)) := by
  refine ⟨?_, fun m₁ m₂ m₁' m₂' => ?_, fun m₁ m₂ k₂ => by simp [affine2]⟩
  · let Φ : {m : ZMod p // m ≠ 0} × ZMod p → (ZMod p × ZMod p → ZMod p × ZMod p) :=
      fun a => affine2 a.1.1 0 0 a.2 1 0
    have hΦ : Function.Injective Φ := by
      rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨c, hc⟩, d⟩ h
      have h1 := congrFun h (1, 0)
      simp only [Φ, affine2, Prod.mk.injEq] at h1
      simp at h1
      obtain ⟨rfl, rfl⟩ := h1
      rfl
    have hr : {f : ZMod p × ZMod p → ZMod p × ZMod p | ∃ m₁ m₂ : ZMod p, m₁ ≠ 0 ∧
        f = affine2 m₁ 0 0 m₂ 1 0} = Set.range Φ := by
      ext f
      constructor
      · rintro ⟨m₁, m₂, h, rfl⟩; exact ⟨(⟨m₁, h⟩, m₂), rfl⟩
      · rintro ⟨⟨⟨m₁, h⟩, m₂⟩, rfl⟩; exact ⟨m₁, m₂, h, rfl⟩
    rw [hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hΦ, Nat.card_prod,
      Nat.card_zmod]
    have : Nat.card {m : ZMod p // m ≠ 0} = p - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
    rw [this, Nat.sub_mul, one_mul, sq]
  · funext k
    simp only [Function.comp, affine2]
    ext <;> simp <;> ring

end Mprime

/-!
## [primitives.p2.cyclique] Le groupe cyclique de `p² - 1` substitutions

*(p. 57–58)*

> D'un autre côté, il est aisé de trouver un groupe linéaire de $p^{2} - 1$ permutations, tel que, dans chacune de ses substitutions, toutes les lettres, à l'exception de $a_{0,0}$, varient. Car, en remplaçant le double indice $k_{1}$, $k_{2}$ par l'indice simple $k_{1} + ik_{2}$, $i$ étant une racine primitive de \[ x^{p^{2}-1}\! - 1 = 0\ (\mod p), \] il est clair que toute substitution de la forme \[ [a_{k_{1}+k_{2} l},\ a_{(m_{1}+m_{2}l)(k_{1}+k_{2}l)}] \] sera une substitution linéaire; mais, dans ces substitutions, aucune lettre ne reste à la même place, et elles sont au nombre de $p^{2} - 1$.

**Lean reading.** `i` is one of Galois's imaginaries: a generator of the multiplicative group of
the field with `p²` elements (`GaloisField p 2`); the `l` of the formula is this `i`, and "aucune
lettre" means none except `a_{0,0}`, as in the first sentence. `groupe_cyclique_p2`: such an `i`
exists (`orderOf i = p² - 1`), `(k₁, k₂) ↦ k₁ + i k₂` is a bijection `(ℤ/p)² ≃ 𝔽_{p²}`, and for each
of the `p² - 1` nonzero `c` the substitution `k ↦ c k` is linear (formula (A) without constant
term, with nonzero determinant) and, if `c ≠ 1`, fixes no letter other than `a_{0,0}`.

**Status.** proved
-/

section Cyclique

variable {p : ℕ} [Fact p.Prime]

/-- **The cyclic group of order `p² - 1`** (Galois's indexing of the letters by `k₁ + i k₂`).
Let `i` be a primitive root of `x^{p²-1} = 1` in the field with `p²` elements. Then
`(k₁, k₂) ↦ k₁ + i k₂` is a bijection, and for each of the `p² - 1` nonzero `c`, the substitution
`k ↦ c k` is linear (of the form (A) with `α₁ = α₂ = 0`) and, for `c ≠ 1`, moves every letter except
`a_{0,0}`. -/
theorem groupe_cyclique_p2 :
    ∃ i : GaloisField p 2, orderOf i = p ^ 2 - 1 ∧
      ∃ e : ZMod p × ZMod p ≃ GaloisField p 2,
        (∀ k, e k = algebraMap (ZMod p) _ k.1 + algebraMap (ZMod p) _ k.2 * i) ∧
        (∀ c : GaloisField p 2, c ≠ 0 →
          (∃ m₁ n₁ m₂ n₂ : ZMod p, m₁ * n₂ - m₂ * n₁ ≠ 0 ∧
            ∀ k, e.symm (c * e k) = affine2 m₁ n₁ 0 m₂ n₂ 0 k) ∧
          (c ≠ 1 → ∀ k, e.symm (c * e k) = k → k = 0)) ∧
        Nat.card (GaloisField p 2)ˣ = p ^ 2 - 1 := by
  classical
  set F := GaloisField p 2
  have hF : Nat.card F = p ^ 2 := GaloisField.card p 2 two_ne_zero
  have hU : Nat.card Fˣ = p ^ 2 - 1 := by
    rw [Nat.card_units, hF]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hou : orderOf u = p ^ 2 - 1 := by
    rw [← hU, orderOf_eq_card_of_forall_mem_zpowers hu]
  have hoi : orderOf (u : F) = p ^ 2 - 1 := by rw [orderOf_units, hou]
  let f : ZMod p × ZMod p → F := fun k =>
    algebraMap (ZMod p) F k.1 + algebraMap (ZMod p) F k.2 * u
  have hp := (Fact.out : p.Prime)
  have hnot : ∀ a : ZMod p, (u : F) ≠ algebraMap (ZMod p) F a := by
    intro a ha
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have : (u : F) ^ (p - 1) = 1 := by
      rw [ha, ← map_pow, ZMod.pow_card_sub_one_eq_one ha0, map_one]
    have hd := orderOf_dvd_of_pow_eq_one this
    rw [hoi] at hd
    have h2 := hp.two_le
    have : p < p ^ 2 := by nlinarith
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hfinj : Function.Injective f := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    simp only [f] at h
    by_cases h2 : a₂ = b₂
    · subst h2
      simp only [add_left_inj] at h
      rw [(algebraMap (ZMod p) F).injective h]
    · exfalso
      have hne : a₂ - b₂ ≠ 0 := sub_ne_zero.mpr h2
      apply hnot ((b₁ - a₁) / (a₂ - b₂))
      rw [map_div₀, map_sub, map_sub, eq_div_iff (by
        rw [← map_sub]; exact (_root_.map_ne_zero _).mpr hne)]
      linear_combination h
  have hfbij : Function.Bijective f :=
    hfinj.bijective_of_nat_card_le (by rw [hF, Nat.card_prod, Nat.card_zmod, sq])
  let e : ZMod p × ZMod p ≃ F := Equiv.ofBijective f hfbij
  refine ⟨u, hoi, e, fun k => rfl, fun c hc => ?_, hU⟩
  have hc' : ∀ k, c * e k = e (affine2 (e.symm c).1 (e.symm (c * u)).1 0 (e.symm c).2
      (e.symm (c * u)).2 0 k) := by
    intro k
    have h1 : c = f (e.symm c) := (e.apply_symm_apply c).symm
    have h2 : c * u = f (e.symm (c * u)) := (e.apply_symm_apply (c * u)).symm
    change c * f k = f _
    simp only [f, affine2, map_add, map_mul, add_zero] at h1 h2 ⊢
    linear_combination (algebraMap (ZMod p) F k.1) * h1 + (algebraMap (ZMod p) F k.2) * h2
  refine ⟨⟨_, _, _, _, ?_, fun k => by rw [hc', Equiv.symm_apply_apply]⟩, fun hc1 k hk => ?_⟩
  · rw [← bijective_affine2_iff]
    have : affine2 (e.symm c).1 (e.symm (c * u)).1 0 (e.symm c).2 (e.symm (c * u)).2 0 =
        e.symm ∘ (fun x => c * x) ∘ e := by
      funext k; simp [hc']
    rw [this]
    exact e.symm.bijective.comp ((mulLeft_bijective₀ c hc).comp e.bijective)
  · have h1 : c * e k = e k := by
      have := congrArg e hk
      rwa [Equiv.apply_symm_apply] at this
    have h2 : (c - 1) * e k = 0 := by linear_combination h1
    have h3 : e k = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hc1)
    have h4 : e 0 = 0 := by simp [e, f]
    exact e.injective (h3.trans h4.symm)

end Cyclique

/-!
## [primitives.p2.produits] Les `(p² - 1)(p² - p)` substitutions qui laissent `a_{0,0}` en place

*(p. 58)*

> Nous avons donc un système de $p^{2} - 1$ permutations tel que, dans chacune de ses substitutions, toutes les lettres varient, à l'exception de $a_{0,0}$. Combinant ces substitutions avec les $p^{2} - p$ dont il est parlé plus haut, nous aurons \[ (p^{2} - 1)(p^{2} - p) \text{ substitutions}. \]

**Lean reading.** `produits_cyclique_mprime`: in Galois's indexing `k₁ + i k₂` of
`primitives.p2.cyclique`, the compositions `k ↦ c · m′(k)` of a multiplication by `c ≠ 0` with a
substitution (m′) `(k₁, k₂) ↦ (m₁ k₁, m₂ k₁ + k₂)` are `(p² - 1)(p² - p)` distinct substitutions,
all leaving `a_{0,0}` in place. Distinctness, which Galois leaves implicit, holds because every (m′)
leaves `a_{0,1}` in place, while a multiplication by `c ≠ 1` moves every letter except `a_{0,0}`.
(These substitutions are linear by `groupe_cyclique_p2` and `substitutions_mprime`.) With the upper
bound, this is Galois's computation of the order in `primitives.p2.ordre`.

**Status.** proved
-/

section Produits

variable {p : ℕ} [Fact p.Prime]

/-- **Galois's lower bound.** Composing the `p² - 1` multiplications of the cyclic group
(`groupe_cyclique_p2`) with the `p² - p` substitutions (m′) gives `(p² - 1)(p² - p)` distinct
linear substitutions, all leaving `a_{0,0}` in place. -/
theorem produits_cyclique_mprime :
    ∃ i : GaloisField p 2, orderOf i = p ^ 2 - 1 ∧
      ∃ e : ZMod p × ZMod p ≃ GaloisField p 2,
        (∀ k, e k = algebraMap (ZMod p) _ k.1 + algebraMap (ZMod p) _ k.2 * i) ∧
        {f : ZMod p × ZMod p → ZMod p × ZMod p | ∃ c : GaloisField p 2, ∃ m₁ m₂ : ZMod p,
            c ≠ 0 ∧ m₁ ≠ 0 ∧ f = fun k => e.symm (c * e (affine2 m₁ 0 0 m₂ 1 0 k))}.ncard =
          (p ^ 2 - 1) * (p ^ 2 - p) ∧
        (∀ (c : GaloisField p 2) (m₁ m₂ : ZMod p), e.symm (c * e (affine2 m₁ 0 0 m₂ 1 0 0)) = 0) := by
  classical
  obtain ⟨i, hi, e, he, -, hU⟩ := groupe_cyclique_p2 (p := p)
  have he01 : e (0, 1) = i := by rw [he]; simp
  have he0 : e 0 = 0 := by rw [he]; simp
  have hi0 : i ≠ 0 := by
    intro h
    have := e.injective (he01.trans (h.trans he0.symm))
    simp at this
  let Φ : {c : GaloisField p 2 // c ≠ 0} × {m : ZMod p // m ≠ 0} × ZMod p →
      (ZMod p × ZMod p → ZMod p × ZMod p) :=
    fun a k => e.symm (a.1.1 * e (affine2 a.2.1.1 0 0 a.2.2 1 0 k))
  have hΦ : Function.Injective Φ := by
    rintro ⟨⟨c, hc⟩, ⟨m₁, hm₁⟩, m₂⟩ ⟨⟨c', hc'⟩, ⟨m₁', hm₁'⟩, m₂'⟩ hcc
    have h01 := congrFun hcc (0, 1)
    have h10 := congrFun hcc (1, 0)
    simp only [Φ, affine2, mul_zero, mul_one, zero_add, add_zero, EmbeddingLike.apply_eq_iff_eq]
      at h01 h10
    rw [he01] at h01
    have hcc' : c = c' := mul_right_cancel₀ hi0 h01
    subst hcc'
    have := e.injective (mul_left_cancel₀ hc h10)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  have hr : {f : ZMod p × ZMod p → ZMod p × ZMod p | ∃ c : GaloisField p 2, ∃ m₁ m₂ : ZMod p,
      c ≠ 0 ∧ m₁ ≠ 0 ∧ f = fun k => e.symm (c * e (affine2 m₁ 0 0 m₂ 1 0 k))} = Set.range Φ := by
    ext f
    constructor
    · rintro ⟨c, m₁, m₂, hc, hm, rfl⟩; exact ⟨(⟨c, hc⟩, ⟨m₁, hm⟩, m₂), rfl⟩
    · rintro ⟨⟨⟨c, hc⟩, ⟨m₁, hm⟩, m₂⟩, rfl⟩; exact ⟨c, m₁, m₂, hc, hm, rfl⟩
  have hcF : Nat.card {c : GaloisField p 2 // c ≠ 0} = p ^ 2 - 1 := by
    rw [← hU]; exact Nat.card_congr unitsEquivNeZero.symm
  have hcZ : Nat.card {m : ZMod p // m ≠ 0} = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  refine ⟨i, hi, e, he, ?_, fun c m₁ m₂ => ?_⟩
  · rw [hr, Set.ncard_range_of_injective hΦ, Nat.card_prod, Nat.card_prod, hcF, hcZ,
      Nat.card_zmod]
    congr 1
    rw [Nat.sub_mul, one_mul, sq]
  · have : affine2 m₁ 0 0 m₂ 1 0 (0 : ZMod p × ZMod p) = 0 := by simp [affine2]
    rw [this, he0, mul_zero, ← he0, Equiv.symm_apply_apply]

end Produits

/-!
## [primitives.p2.abaissement] Abaissement au degré `p² - 1`

*(p. 58)*

> Premièrement, comme les substitutions circulaires d'un pareil groupe sont telles, que toute autre substitution du groupe les transforme les unes dans les autres, on pourra abaisser l'équation d'un degré et considérer une équation de degré $p^{2} - 1$ dont le groupe n'aurait que des substitutions de la forme \[ (b_{k_{1}, k_{2}},\ b_{m_{1}k_{1}+n_{1}k_{2},\: m_{2}k_{1}+n_{2}k_{2}}), \]

**Lean reading.** Group-theoretic content (adjoining one root reduces the group to the
stabilizer of a letter): `abaissement`, a linear substitution `f` transforms the translation by `α`
into the translation by `L α` (`L` its linear part), so the circular substitutions are permuted;
and if `f` leaves `a_{0,0}` in place it has no constant term, i.e. it acts on the other `p² - 1`
letters by `(b_{k₁,k₂}, b_{m₁k₁+n₁k₂, m₂k₁+n₂k₂})`, sending nonzero indices to nonzero indices.

**Status.** proved (reading)
-/

section Abaissement

variable {p : ℕ} [Fact p.Prime]

/-- **Abaissement d'un degré.** In a linear group the circular substitutions are transformed into
one another (`f ∘ (k ↦ k + α) = (k ↦ k + L α) ∘ f`), and a linear substitution leaving `a_{0,0}` in
place has no constant term: on the remaining `p² - 1` letters it acts by
`(b_{k₁,k₂}, b_{m₁k₁+n₁k₂, m₂k₁+n₂k₂})`, sending nonzero indices to nonzero indices. -/
theorem abaissement (m₁ n₁ α₁ m₂ n₂ α₂ : ZMod p) (hdet : m₁ * n₂ - m₂ * n₁ ≠ 0) :
    (∀ α k, affine2 m₁ n₁ α₁ m₂ n₂ α₂ (k + α) =
      affine2 m₁ n₁ α₁ m₂ n₂ α₂ k + affine2 m₁ n₁ 0 m₂ n₂ 0 α) ∧
    (affine2 m₁ n₁ α₁ m₂ n₂ α₂ 0 = 0 →
      α₁ = 0 ∧ α₂ = 0 ∧ ∀ k, k ≠ 0 → affine2 m₁ n₁ α₁ m₂ n₂ α₂ k ≠ 0) := by
  refine ⟨fun α k => ?_, fun h0 => ?_⟩
  · simp only [affine2, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    ext <;> ring
  · simp only [affine2, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, Prod.mk_eq_zero] at h0
    refine ⟨h0.1, h0.2, fun k hk hk0 => hk ?_⟩
    have hb := ((bijective_affine2_iff m₁ n₁ α₁ m₂ n₂ α₂).mpr hdet).1
    apply hb
    rw [hk0]
    simp [affine2, h0.1, h0.2, Prod.ext_iff]

end Abaissement

/-!
## [primitives.p2.reduit] Le groupe réduit sur les `p + 1` systèmes

*(p. 59)*

> J'observe maintenant que ce groupe est non primitif, en sorte que toutes les lettres où le rapport des deux indices est le même sont des lettres conjointes. Si l'on remplace par une seule lettre chaque système de lettres conjointes, on aura un groupe dont toutes les substitutions seront de la forme \[ \biggl(b_{\efrac{k_{1}}{k_{2}}},\ b_{\efrac{m_{1} k_{1} + n_{1} k_{2}}{m_{2} k_{1} + n_{2} k_{2}}}\biggr), \] $\dfrac{k_{1}}{k_{2}}$ étant les nouveaux indices. En remplaçant ce rapport par un seul indice $k$, on voit que les $p + 1$ lettres seront \[ b_{0}, \quad b_{1}, \quad b_{2}, \quad b_{3}, \quad \dots, \quad b_{p-1}, \quad b_{\efrac{1}{0}}, \] et les substitutions seront de la forme \[ \biggl(k,\ \frac{mk + n}{rk + s}\biggr). \]

**Lean reading.** `rapport v` is the index `k₁/k₂ ∈ ℤ/p ∪ {∞}` of the letter `b_v` (`∞` is
`b_{1/0}`). `rapport_eq_iff`: two nonzero letters have the same ratio iff they are proportional
(the systems of conjoint letters); `rapport_affine2`: the ratio of the image under
`(b_{k₁,k₂}, b_{m₁k₁+n₁k₂, m₂k₁+n₂k₂})` is `k ↦ (m₁ k + n₁)/(m₂ k + n₂)` applied to the ratio, i.e.
the action of the matrix on the projective line. Together they say that the systems are blocks and
that the induced group is the group of the substitutions `(k, (mk + n)/(rk + s))`.

**Status.** proved
-/

section Reduit

variable {p : ℕ} [Fact p.Prime]

/-- The index `k₁/k₂` of the system of conjoint letters containing `b_{k₁,k₂}`: a point of the
projective line `ℤ/p ∪ {∞}` (`∞` is Galois's `b_{1/0}`). -/
def rapport (v : ZMod p × ZMod p) : OnePoint (ZMod p) :=
  if v.2 = 0 then ∞ else ((v.1 / v.2 : ZMod p) : OnePoint (ZMod p))

/-- Two nonzero letters have the same ratio iff they are proportional. -/
theorem rapport_eq_iff {v w : ZMod p × ZMod p} (hv : v ≠ 0) (hw : w ≠ 0) :
    rapport v = rapport w ↔ ∃ c : ZMod p, c ≠ 0 ∧ w = (c * v.1, c * v.2) := by
  unfold rapport
  constructor
  · intro h
    by_cases hv2 : v.2 = 0
    · by_cases hw2 : w.2 = 0
      · have hv1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 hv2)
        have hw1 : w.1 ≠ 0 := fun h1 => hw (Prod.ext h1 hw2)
        refine ⟨w.1 / v.1, div_ne_zero hw1 hv1, Prod.ext ?_ ?_⟩
        · field_simp
        · simp [hv2, hw2]
      · simp [hv2, hw2] at h
    · by_cases hw2 : w.2 = 0
      · simp [hv2, hw2] at h
      · simp only [hv2, hw2, ite_false, coe_eq_coe] at h
        refine ⟨w.2 / v.2, div_ne_zero hw2 hv2, Prod.ext ?_ ?_⟩
        · field_simp
          field_simp at h
          linear_combination -h
        · field_simp
  · rintro ⟨c, hc, rfl⟩
    by_cases hv2 : v.2 = 0
    · simp [hv2]
    · simp only [hv2, ite_false, mul_eq_zero, hc, false_or]
      rw [coe_eq_coe]
      field_simp

/-- **The reduced group.** On the systems of conjoint letters (indexed by `k = k₁/k₂`), the linear
substitution `(b_{k₁,k₂}, b_{m₁k₁+n₁k₂, m₂k₁+n₂k₂})` acts by `k ↦ (m₁ k + n₁)/(m₂ k + n₂)`: this
is the action of the matrix on the projective line. -/
theorem rapport_affine2 (g : GL (Fin 2) (ZMod p)) {v : ZMod p × ZMod p} (hv : v ≠ 0) :
    rapport (affine2 (g 0 0) (g 0 1) 0 (g 1 0) (g 1 1) 0 v) = g • rapport v := by
  have hdet := g.det_ne_zero
  rw [Matrix.det_fin_two] at hdet
  unfold rapport affine2
  by_cases hv2 : v.2 = 0
  · have hv1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 hv2)
    simp only [hv2, mul_zero, add_zero, ite_true, smul_infty_eq_ite, mul_eq_zero, hv1, or_false]
    by_cases h10 : g 1 0 = 0
    · simp [h10]
    · simp only [h10, ite_false, coe_eq_coe]
      field_simp
  · simp only [hv2, ite_false, smul_some_eq_ite, add_zero]
    have key : g 1 0 * v.1 + g 1 1 * v.2 = v.2 * (g 1 0 * (v.1 / v.2) + g 1 1) := by
      field_simp
    by_cases h : g 1 0 * (v.1 / v.2) + g 1 1 = 0
    · simp [h, key]
    · have h' : g 1 0 * v.1 + g 1 1 * v.2 ≠ 0 := by rw [key]; exact mul_ne_zero hv2 h
      simp only [h, h', ite_false, coe_eq_coe]
      field_simp

end Reduit

/-!
## [primitives.p2.points_fixes_reduit] Les lettres fixes d'une substitution du groupe réduit

*(p. 59)*

> Cherchons combien de lettres, dans chacune de ces substitutions, restent à la même place; il faut pour cela résoudre l'équation \[ (rk + s)k - m(mk + n) = 0, \] qui aura deux, ou une, ou aucune racine, suivant que $(m - s)^{2} + 4nr$ sera résidu quadratique, nul ou non résidu quadratique. Suivant ces trois cas, la substitution sera de l'ordre $p - 1$, ou $p$, ou $p + 1$.

**Lean reading.** The equation is misprinted: the fixed letters `k` satisfy
`(rk + s)k - (mk + n) = 0`, whose discriminant is the `(m - s)² + 4nr` that Galois gives.
`card_points_fixes_reduit` (`p` odd, substitution other than the identity, i.e. the matrix not
scalar): the number of fixed letters among the `p + 1` (`b_{1/0}` included) is `1` if
`(m - s)² + 4nr = 0`, `2` if it is a nonzero square, `0` if it is a non-square. So the substitution
moves `p`, `p - 1` or `p + 1` letters. Galois's "résidu quadratique" means a nonzero square.

**Status.** proved (corrected)
-/

section PointsFixesReduit

variable {p : ℕ} [Fact p.Prime]

/-- Number of roots of a quadratic, by its discriminant (characteristic `≠ 2`). -/
private lemma ncard_roots_quadratic {F : Type*} [Field F] [NeZero (2 : F)] {a b c : F}
    (ha : a ≠ 0) :
    (discrim a b c = 0 → {x : F | a * (x * x) + b * x + c = 0}.ncard = 1) ∧
    (discrim a b c ≠ 0 → IsSquare (discrim a b c) →
      {x : F | a * (x * x) + b * x + c = 0}.ncard = 2) ∧
    (¬ IsSquare (discrim a b c) → {x : F | a * (x * x) + b * x + c = 0}.ncard = 0) := by
  refine ⟨fun hD => ?_, fun hD hs => ?_, fun hs => ?_⟩
  · have : {x : F | a * (x * x) + b * x + c = 0} = {-b / (2 * a)} := by
      ext x
      rw [Set.mem_ofPred_eq, quadratic_eq_zero_iff ha (s := 0) (by rw [hD, mul_zero]) x]
      simp
    rw [this, Set.ncard_singleton]
  · obtain ⟨s, hs⟩ := hs
    have hs0 : s ≠ 0 := by rintro rfl; exact hD (by rw [hs, mul_zero])
    have : {x : F | a * (x * x) + b * x + c = 0} = {(-b + s) / (2 * a), (-b - s) / (2 * a)} := by
      ext x
      rw [Set.mem_ofPred_eq, quadratic_eq_zero_iff ha hs x]
      simp
    rw [this, Set.ncard_pair]
    intro h
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    field_simp at h
    have h3 : 2 * s = 0 := by linear_combination h
    exact hs0 ((mul_eq_zero.mp h3).resolve_left h2)
  · have : {x : F | a * (x * x) + b * x + c = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact quadratic_ne_zero_of_discrim_ne_sq (fun s h => hs ⟨s, by rw [h, sq]⟩) x
    rw [this, Set.ncard_empty]

/-- **Fixed letters of a substitution of the reduced group.** A substitution
`k ↦ (m k + n)/(r k + s)` of the `p + 1` letters `b_0, …, b_{p-1}, b_{1/0}`, other than the
identity, leaves one, two or no letter in place according as `(m - s)² + 4 n r` is zero, a nonzero
square, or a non-square. -/
theorem card_points_fixes_reduit (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p))
    (hg : ¬ (g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1)) :
    ((g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0 = 0 →
      {x : OnePoint (ZMod p) | g • x = x}.ncard = 1) ∧
    ((g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0 ≠ 0 →
      IsSquare ((g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0) →
      {x : OnePoint (ZMod p) | g • x = x}.ncard = 2) ∧
    (¬ IsSquare ((g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0) →
      {x : OnePoint (ZMod p) | g • x = x}.ncard = 0) := by
  classical
  have : NeZero (2 : ZMod p) := ⟨two_ne_zero_zmod hp⟩
  set D := (g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0
  set T : Set (ZMod p) := {c | g 1 0 * (c * c) + (g 1 1 - g 0 0) * c + -g 0 1 = 0}
  have hT : ∀ c : ZMod p, g • (c : OnePoint (ZMod p)) = c ↔ c ∈ T := by
    intro c
    rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
    simp only [Matrix.GeneralLinearGroup.fixpointPolynomial, map_sub, map_mul, map_add,
      aeval_X_pow, aeval_C, aeval_X, Algebra.algebraMap_self_apply, T, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linear_combination h
  have hS : {x : OnePoint (ZMod p) | g • x = x} =
      ((↑) : ZMod p → OnePoint (ZMod p)) '' T ∪ {x | x = ∞ ∧ g 1 0 = 0} := by
    ext x
    cases x with
    | infty => simp [smul_infty_eq_self_iff]
    | coe c => simp [hT c]
  have hdisj : Disjoint (((↑) : ZMod p → OnePoint (ZMod p)) '' T) {x | x = ∞ ∧ g 1 0 = 0} := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, -, rfl⟩ ⟨h, -⟩
    exact coe_ne_infty c h
  rw [hS, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ coe_injective]
  have hdet := g.det_ne_zero
  rw [Matrix.det_fin_two] at hdet
  by_cases h10 : g 1 0 = 0
  · have h2 : {x : OnePoint (ZMod p) | x = ∞ ∧ g 1 0 = 0} = {∞} := by ext x; simp [h10]
    rw [h2, Set.ncard_singleton]
    have hD : D = (g 0 0 - g 1 1) ^ 2 := by simp [D, h10]
    by_cases hms : g 0 0 = g 1 1
    · have h01 : g 0 1 ≠ 0 := fun h => hg ⟨h, h10, hms⟩
      have hT0 : T = ∅ := by
        ext c; simp [T, h10, hms, h01]
      have hD0 : D = 0 := by rw [hD, hms, sub_self]; ring
      rw [hT0, Set.ncard_empty]
      refine ⟨fun _ => rfl, fun h => absurd hD0 h, fun h => absurd ⟨0, by rw [hD0, mul_zero]⟩ h⟩
    · have hsm : g 1 1 - g 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hms)
      have hT1 : T = {g 0 1 / (g 1 1 - g 0 0)} := by
        ext c
        simp only [T, h10, Set.mem_ofPred_eq, Set.mem_singleton_iff, zero_mul, zero_add]
        constructor
        · intro h; field_simp; linear_combination h
        · intro h; rw [h]; field_simp; ring
      have hD0 : D ≠ 0 := by rw [hD]; exact pow_ne_zero _ (sub_ne_zero.mpr hms)
      have hDs : IsSquare D := by rw [hD]; exact ⟨g 0 0 - g 1 1, sq _⟩
      rw [hT1, Set.ncard_singleton]
      exact ⟨fun h => absurd h hD0, fun _ _ => rfl, fun h => absurd hDs h⟩
  · have h2 : {x : OnePoint (ZMod p) | x = ∞ ∧ g 1 0 = 0} = ∅ := by ext x; simp [h10]
    rw [h2, Set.ncard_empty, add_zero]
    have : discrim (g 1 0) (g 1 1 - g 0 0) (-g 0 1) = D := by simp only [discrim, D]; ring
    have hq := ncard_roots_quadratic (F := ZMod p) (b := g 1 1 - g 0 0) (c := -g 0 1) h10
    rw [this] at hq
    exact ⟨hq.1, hq.2.1, hq.2.2⟩

end PointsFixesReduit

/-!
## [primitives.p2.ordre_reduit] L'ordre du groupe réduit

*(p. 59)*

> On peut prendre pour type des deux premiers cas les substitutions de la forme \[ (k,\ mk + n), \] où la seule lettre $b_{\efrac{1}{0}}$ ne varie pas, et de là on voit que le nombre total des substitutions du groupe réduit est \[ (p + 1)p(p - 1). \]

**Lean reading.** `card_groupe_reduit` (`p` odd): the image of `GL(2, ℤ/p)` in the permutations of
the `p + 1` letters has `(p + 1) p (p - 1)` elements. The kernel consists of the scalar matrices
(`smul_eq_self_of_scalar`, and `scalar_of_smul_eq_self`: a non-scalar matrix fixes at most two
letters, by `card_points_fixes_reduit`), and there are `p - 1` of them. Galois's route
(transitivity on the `p + 1` letters and the `p(p - 1)` substitutions `k ↦ mk + n` fixing
`b_{1/0}`) gives the same number; the formula itself is what is proved. "On peut prendre pour type
des deux premiers cas les substitutions de la forme `(k, mk + n)`": `type_affine`, a substitution
leaving some letter in place is transformed, by a substitution of the group, into one of the form
`k ↦ mk + n` (`m ≠ 0`), which leaves `b_{1/0}` in place.

**Status.** proved
-/

section OrdreReduit

variable {p : ℕ} [Fact p.Prime]

/-- The matrix `!![a, b; c, d]` as an element of `GL(2, ℤ/p)`. -/
noncomputable def mat2 (a b c d : ZMod p) (h : a * d - b * c ≠ 0) : GL (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [Matrix.det_fin_two_of])

@[simp] lemma mat2_apply (a b c d : ZMod p) (h : a * d - b * c ≠ 0) (i j : Fin 2) :
    (mat2 a b c d h) i j = !![a, b; c, d] i j := rfl

private lemma mul_apply' (g h : GL (Fin 2) (ZMod p)) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma card_onePoint : Nat.card (OnePoint (ZMod p)) = p + 1 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Option (ZMod p)) = p + 1
  rw [Fintype.card_option, ZMod.card]

/-- Scalar matrices act trivially on the projective line. -/
theorem smul_eq_self_of_scalar (g : GL (Fin 2) (ZMod p))
    (hg : g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1) (x : OnePoint (ZMod p)) : g • x = x := by
  have hdet := g.det_ne_zero
  rw [Matrix.det_fin_two, hg.1, hg.2.1, hg.2.2] at hdet
  have h11 : g 1 1 ≠ 0 := by intro h; apply hdet; rw [h]; ring
  cases x with
  | infty => rw [smul_infty_eq_self_iff]; exact hg.2.1
  | coe k =>
    rw [smul_some_eq_ite, hg.2.1, hg.1, hg.2.2, zero_mul, zero_add, ite_eq_right h11, add_zero,
      coe_eq_coe]
    field_simp

/-- Conversely (`p` odd), a matrix acting trivially on the `p + 1` letters is scalar: a
non-scalar one fixes at most two letters. -/
theorem scalar_of_smul_eq_self (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p))
    (hg : ∀ x : OnePoint (ZMod p), g • x = x) : g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1 := by
  by_contra hns
  have hall : {x : OnePoint (ZMod p) | g • x = x} = Set.univ := Set.eq_univ_of_forall hg
  have hc : {x : OnePoint (ZMod p) | g • x = x}.ncard = p + 1 := by
    rw [hall, Set.ncard_univ, card_onePoint]
  have h3 := (Fact.out : p.Prime).two_le
  obtain ⟨h1, h2, h0⟩ := card_points_fixes_reduit hp g hns
  by_cases hD : (g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0 = 0
  · rw [h1 hD] at hc; omega
  · by_cases hs : IsSquare ((g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0)
    · rw [h2 hD hs] at hc
      have : p = 1 := by omega
      omega
    · rw [h0 hs] at hc; omega

/-- **Order of the reduced group.** The substitutions `k ↦ (m k + n)/(r k + s)`, `m s - n r ≠ 0`,
of the `p + 1` letters (`p` odd) form a group of `(p + 1) p (p - 1)` substitutions. -/
theorem card_groupe_reduit (hp : p ≠ 2) :
    Nat.card (MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p))).range =
      (p + 1) * p * (p - 1) := by
  classical
  set f := MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p))
  have hker : ∀ g, g ∈ f.ker ↔ (g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1) := by
    intro g
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      exact scalar_of_smul_eq_self hp g fun x => congrArg (fun σ : Equiv.Perm _ => σ x) h
    · intro h
      ext x
      exact smul_eq_self_of_scalar g h x
  -- the kernel consists of the `p - 1` nonzero scalars
  have hcardker : Nat.card f.ker = p - 1 := by
    let φ : {c : ZMod p // c ≠ 0} → f.ker := fun c =>
      ⟨mat2 c.1 0 0 c.1 (by simpa using mul_ne_zero c.2 c.2), (hker _).mpr (by simp)⟩
    have hφ : Function.Bijective φ := by
      constructor
      · intro c d h
        have := congrArg (fun g : f.ker => (g : GL (Fin 2) (ZMod p)) 0 0) h
        exact Subtype.ext (by simpa [φ] using this)
      · rintro ⟨g, hg⟩
        obtain ⟨h01, h10, h00⟩ := (hker g).mp hg
        have hdet := g.det_ne_zero
        rw [Matrix.det_fin_two, h01, h10] at hdet
        have h0 : g 0 0 ≠ 0 := fun h => hdet (by rw [h]; ring)
        refine ⟨⟨g 0 0, h0⟩, Subtype.ext (Units.ext ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [φ, h01, h10, h00]
    rw [← Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ZMod.card]
  have hGL : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Matrix.card_GL_field, ZMod.card]
    simp [Fin.prod_univ_two]
  have hmul : Nat.card (GL (Fin 2) (ZMod p)) = Nat.card f.range * Nat.card f.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  rw [hGL, hcardker] at hmul
  have h2 := (Fact.out : p.Prime).two_le
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  have e : ((k + 2) ^ 2 - 1) * ((k + 2) ^ 2 - (k + 2)) = (k + 2 + 1) * (k + 2) * (k + 2 - 1) *
      (k + 2 - 1) := by
    rw [show (k + 2) ^ 2 - 1 = (k + 3) * (k + 1) from Nat.sub_eq_of_eq_add (by ring),
      show (k + 2) ^ 2 - (k + 2) = (k + 2) * (k + 1) from Nat.sub_eq_of_eq_add (by ring),
      show k + 2 - 1 = k + 1 by omega]
    ring
  rw [e] at hmul
  exact (Nat.eq_of_mul_eq_mul_right (by omega) hmul).symm

/-- **Type of the substitutions with a fixed letter.** A substitution `k ↦ (mk + n)/(rk + s)` of
the `p + 1` letters which leaves some letter in place is transformed, by a substitution of the
same group, into one of the form `k ↦ m k + n` (`m ≠ 0`), which leaves `b_{1/0}` in place. -/
theorem type_affine (g : GL (Fin 2) (ZMod p)) {x : OnePoint (ZMod p)} (hx : g • x = x) :
    ∃ h : GL (Fin 2) (ZMod p), ∃ m n : ZMod p, m ≠ 0 ∧ (h * g * h⁻¹) • (∞ : OnePoint (ZMod p)) = ∞ ∧
      ∀ c : ZMod p, (h * g * h⁻¹) • (c : OnePoint (ZMod p)) = ((m * c + n : ZMod p) : OnePoint (ZMod p)) := by
  classical
  -- a substitution sending `x` to `∞`
  obtain ⟨h, hh⟩ : ∃ h : GL (Fin 2) (ZMod p), h • x = ∞ := by
    cases x with
    | infty => exact ⟨1, one_smul _ _⟩
    | coe c =>
      refine ⟨mat2 0 1 1 (-c) (by ring_nf; exact neg_ne_zero.mpr one_ne_zero), ?_⟩
      rw [smul_some_eq_ite]; simp
  have hinf : (h * g * h⁻¹) • (∞ : OnePoint (ZMod p)) = ∞ := by
    rw [mul_smul, mul_smul, ← hh, inv_smul_smul, hx]
  refine ⟨h, ?_⟩
  generalize h * g * h⁻¹ = k at hinf ⊢
  have h10 : k 1 0 = 0 := smul_infty_eq_self_iff.mp hinf
  have hdet := k.det_ne_zero
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have h11 : k 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  have h00 : k 0 0 ≠ 0 := left_ne_zero_of_mul hdet
  refine ⟨k 0 0 / k 1 1, k 0 1 / k 1 1, div_ne_zero h00 h11, hinf, fun c => ?_⟩
  rw [smul_some_eq_ite, h10, zero_mul, zero_add, ite_eq_right_iff.mpr (fun h => absurd h h11),
    OnePoint.coe_eq_coe]
  field_simp

end OrdreReduit

/-!
## [primitives.p2.ordre_p] Si le groupe réduit contient des substitutions de l'ordre `p`

*(p. 59–60)*

> C'est après avoir ainsi réduit ce groupe que nous allons le traiter généralement. Nous chercherons d'abord dans quel cas un diviseur de ce groupe, qui contiendrait des substitutions de l'ordre $p$, pourrait appartenir à une équation soluble par radicaux.
>
> Dans ce cas, l'équation serait primitive et elle ne pourrait être soluble par radicaux, à moins que l'on n'eût $p + 1 = 2^{n}$, $n$ étant un certain nombre.

**Lean reading.** A "diviseur" of the reduced group is a subgroup `Γ ≤ GL(2, ℤ/p)` acting on the
`p + 1` letters; "soluble par radicaux" is: `Γ` solvable; a substitution "de l'ordre `p`" moves
exactly `p` letters (fixes exactly one). The tacit hypothesis that makes the reduced equation
primitive is that no letter is fixed by all of `Γ` (this is what primitivity of the equation of
degree `p²` gives: a common fixed point would be a line invariant under the linear parts, whose
cosets would be systems). `primitif_et_puissance_de_deux`: then `Γ` is primitive on the `p + 1`
letters (a substitution `g` fixing one letter `x₀` permutes the other `p` cyclically, since `g^p`
is scalar; so every block containing `x₀` and another letter is everything), and by
`card_eq_prime_pow'`, `p + 1` is a prime power, hence (being even) `p + 1 = 2^n`. Without the
added hypothesis the claim fails (the group of the substitutions `k ↦ k + n` fixes `b_{1/0}`), so
the statement is a reading of Galois's context.

**Status.** proved (reading)
-/

section OrdreP

variable {p : ℕ} [Fact p.Prime]

/-- `g` is a scalar matrix. -/
def IsScal (g : GL (Fin 2) (ZMod p)) : Prop := g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1

private lemma isScal_iff (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p)) :
    IsScal g ↔ ∀ x : OnePoint (ZMod p), g • x = x :=
  ⟨fun h => smul_eq_self_of_scalar g h, scalar_of_smul_eq_self hp g⟩

/-- A substitution with exactly one fixed letter has a `p`-th power acting trivially. -/
private lemma pow_p_smul_of_one_fixed (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p))
    (hg1 : {x : OnePoint (ZMod p) | g • x = x}.ncard = 1) (x : OnePoint (ZMod p)) :
    g ^ p • x = x := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hns : ¬ IsScal g := by
    intro hs
    have hall : {x : OnePoint (ZMod p) | g • x = x} = Set.univ :=
      Set.eq_univ_of_forall (smul_eq_self_of_scalar g hs)
    rw [hall, Set.ncard_univ, card_onePoint] at hg1
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨h1, h2', h0⟩ := card_points_fixes_reduit hp g hns
  have hD : (g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0 = 0 := by
    by_contra hD
    by_cases hs : IsSquare ((g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0)
    · rw [h2' hD hs] at hg1; omega
    · rw [h0 hs] at hg1; omega
  -- `g = c + N` with `N² = 0`
  set c : ZMod p := (g 0 0 + g 1 1) / 2
  set N : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p)) - c • 1
  have hN : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp <;>
      first | ring1 | linear_combination -hD | linear_combination hD
  have hM : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) = c • 1 + N := by simp [N]
  have hpow : ∀ k : ℕ, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (k + 1) =
      c ^ (k + 1) • 1 + (((k : ZMod p) + 1) * c ^ k) • N := by
    intro k
    induction k with
    | zero => simp [hM]
    | succ k ih =>
      rw [pow_succ, ih, hM]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hN, smul_zero, add_zero]
      push_cast
      module
  have hgp : ((g ^ p : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = c ^ p • 1 := by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
    have h := hpow k
    rw [← hk] at h
    have h0 : (k : ZMod p) + 1 = 0 := by
      have : ((k + 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Dvd.intro 1 (by omega))
      exact_mod_cast this
    rw [Units.val_pow_eq_pow_val, h, h0, zero_mul, zero_smul, add_zero]
  apply smul_eq_self_of_scalar
  refine ⟨?_, ?_, ?_⟩ <;> rw [hgp] <;> simp

/-- **Primitivity and `p + 1 = 2^n`.** Let `Γ ≤ GL(2, ℤ/p)` (`p` odd) be a solvable group of
substitutions `k ↦ (mk + n)/(rk + s)` of the `p + 1` letters, with no letter fixed by all of `Γ`,
containing a substitution of order `p` (i.e. moving exactly `p` letters). Then the reduced equation
is primitive, and `p + 1 = 2^n`. -/
theorem primitif_et_puissance_de_deux (hp : p ≠ 2) (Γ : Subgroup (GL (Fin 2) (ZMod p)))
    [Group.IsSolvable Γ] (hfix : ∀ x : OnePoint (ZMod p), ∃ γ ∈ Γ, γ • x ≠ x)
    {g : GL (Fin 2) (ZMod p)} (hgΓ : g ∈ Γ)
    (hg1 : {x : OnePoint (ZMod p) | g • x = x}.ncard = 1) :
    IsPreprimitive Γ (OnePoint (ZMod p)) ∧ ∃ n : ℕ, p + 1 = 2 ^ n := by
  classical
  obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp hg1
  have hgx₀ : g • x₀ = x₀ := by
    have : x₀ ∈ {x : OnePoint (ZMod p) | g • x = x} := hx₀ ▸ rfl
    exact this
  have hfixed : ∀ y, g • y = y → y = x₀ := fun y hy => by
    have : y ∈ {x : OnePoint (ZMod p) | g • x = x} := hy
    rwa [hx₀] at this
  -- `g` permutes the `p` other letters cyclically
  set σ := MulAction.toPerm (α := GL (Fin 2) (ZMod p)) (β := OnePoint (ZMod p)) g
  have hσ : ∀ (k : ℕ) y, (σ ^ k) y = g ^ k • y := by
    intro k y
    induction k generalizing y with
    | zero => simp
    | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]; rfl
  have hσp : σ ^ p = 1 := Equiv.ext fun y => by
    rw [hσ]; exact pow_p_smul_of_one_fixed hp g hg1 y
  have hσx₀ : σ x₀ = x₀ := hgx₀
  have hcycle : ∀ y, y ≠ x₀ → ∀ z, z ≠ x₀ → ∃ k : ℕ, g ^ k • y = z := by
    intro y hy
    set O := orbit (Subgroup.zpowers σ) y
    have hOsub : O ⊆ {x₀}ᶜ := by
      rintro _ ⟨⟨τ, hτ⟩, rfl⟩ h
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
      apply hy
      have h' : (σ ^ k) y = x₀ := h
      rw [← Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hσx₀ k] at h'
      exact (σ ^ k).injective h'
    have hOcard : O.ncard = p := by
      have hdvd : O.ncard ∣ p := by
        have h1 : O.ncard ∣ Nat.card (Subgroup.zpowers σ) := by
          rw [← index_stabilizer]; exact Subgroup.index_dvd_card _
        rw [Nat.card_zpowers] at h1
        exact h1.trans (orderOf_dvd_of_pow_eq_one hσp)
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd with h | h
      · exfalso
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h
        have hy' : y ∈ O := mem_orbit_self y
        have hσy : σ y ∈ O := ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
        rw [ha] at hy' hσy
        have : g • y = y :=
          (Set.mem_singleton_iff.mp hσy).trans (Set.mem_singleton_iff.mp hy').symm
        exact hy (hfixed y this)
      · exact h
    have hO : O = {x₀}ᶜ := by
      apply Set.eq_of_subset_of_ncard_le hOsub _ (Set.toFinite _)
      rw [hOcard, Set.ncard_compl, Set.ncard_singleton, card_onePoint]
      omega
    intro z hz
    have : z ∈ O := hO ▸ hz
    obtain ⟨⟨τ, hτ⟩, rfl⟩ := this
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hτ)
    exact ⟨n, (hσ n y).symm⟩
  -- transitivity
  obtain ⟨γ, hγΓ, hγ⟩ := hfix x₀
  have htr : IsPretransitive Γ (OnePoint (ZMod p)) := by
    rw [isPretransitive_iff_orbit_eq_univ x₀]
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z = x₀
    · rw [hz]; exact mem_orbit_self x₀
    · obtain ⟨k, hk⟩ := hcycle _ hγ z hz
      refine ⟨⟨g ^ k * γ, Γ.mul_mem (Γ.pow_mem hgΓ k) hγΓ⟩, ?_⟩
      change (g ^ k * γ) • x₀ = z
      rw [mul_smul, hk]
  -- primitivity
  have hprim : IsPreprimitive Γ (OnePoint (ZMod p)) := by
    apply IsPreprimitive.of_isTrivialBlock_base x₀
    intro B hx₀B hB
    by_cases hsub : B ⊆ {x₀}
    · left; exact Set.subsingleton_singleton.anti hsub
    · right
      obtain ⟨y, hyB, hy⟩ := Set.not_subset.mp hsub
      have hgB : ∀ k : ℕ, (⟨g ^ k, Γ.pow_mem hgΓ k⟩ : Γ) • B = B := by
        intro k
        apply hB.smul_eq_of_mem hx₀B
        change g ^ k • x₀ ∈ B
        have : g ^ k • x₀ = x₀ := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, mul_smul, hgx₀, ih]
        rw [this]; exact hx₀B
      apply Set.eq_univ_of_forall
      intro z
      by_cases hz : z = x₀
      · rw [hz]; exact hx₀B
      · obtain ⟨k, hk⟩ := hcycle y hy z hz
        rw [← hgB k]
        exact ⟨y, hyB, hk⟩
  refine ⟨hprim, ?_⟩
  obtain ⟨q, ν, hq, hcard⟩ := card_eq_prime_pow' (G := Γ) (X := OnePoint (ZMod p))
  rw [card_onePoint] at hcard
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have h2q : 2 ∣ q := by
    have : 2 ∣ q ^ ν := by rw [← hcard]; exact (Nat.odd_iff.mp hodd ▸ by omega : 2 ∣ p + 1)
    exact Nat.prime_two.dvd_of_dvd_pow this
  have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
  exact ⟨ν, hq2 ▸ hcard⟩

end OrdreP

/-!
## [primitives.p2.involutions] Les substitutions dont la période est de deux termes

*(p. 60)*

> Nous pouvons supposer que le groupe ne contienne que des substitutions de l'ordre $p$ et de l'ordre $p + 1$. Toutes les substitutions de l'ordre $p + 1$ seront par conséquent semblables, et leur période sera de deux termes.
>
> Prenons donc l'expression \[ \biggl(k,\ \frac{mk + n}{rk + s}\biggr), \] et voyons dans quel cas cette substitution peut avoir une période de deux termes. Il faut pour cela que la substitution inverse se confonde avec elle. La substitution inverse est \[ \biggl(k,\ \frac{-sk + n}{rk - m}\biggr). \] Donc on doit avoir $m = -s$,

**Lean reading.** `inverse_reduit`: the inverse of `k ↦ (mk + n)/(rk + s)` is
`k ↦ (-sk + n)/(rk - m)` (the matrix `!![-s, n; r, -m]` is a scalar multiple of the inverse).
`involution_iff` (`p` odd, substitution other than the identity): it is an involution iff
`m = -s`. Both are correct. The first paragraph is not justified by Galois: neither the reduction
to a group containing only substitutions moving `p` or `p + 1` letters, nor the claim that the
latter are all involutions, is argued, and the reduction cannot keep the whole group: for `p = 3`
the reduced group contains `k ↦ (k + 1)/(2k + 1)`, which moves the four letters and is not of
period two (`ordres_p_et_p1_trois`, second part). Reading: for `p > 3` no group satisfies the
hypotheses at all (`primitives.p2.p_egal_3`), so the claims are vacuous; for `p = 3` the group can
be replaced by its substitutions with `ms - nr = 1` (which still contain `k ↦ k + 1` and fix no
letter), and for these the claims hold: `ordres_p_et_p1_trois`, every such substitution other than
the identity leaves exactly one letter in place, or none and has a period of two terms. The
conclusion of the section is proved below by another argument.

**Status.** proved (reading)
-/

section Involutions

variable {p : ℕ} [Fact p.Prime]

/-- **The inverse substitution.** The inverse of `k ↦ (m k + n)/(r k + s)` is
`k ↦ (-s k + n)/(r k - m)`. -/
theorem inverse_reduit (g : GL (Fin 2) (ZMod p)) (x : OnePoint (ZMod p)) :
    mat2 (-g 1 1) (g 0 1) (g 1 0) (-g 0 0) (by
      have := g.det_ne_zero; rw [Matrix.det_fin_two] at this
      intro h; apply this; linear_combination h) • x = g⁻¹ • x := by
  set h := mat2 (-g 1 1) (g 0 1) (g 1 0) (-g 0 0) _
  have hsc : (h * g) 0 1 = 0 ∧ (h * g) 1 0 = 0 ∧ (h * g) 0 0 = (h * g) 1 1 := by
    simp only [mul_apply', h, mat2_apply]
    simp
    refine ⟨by ring, by ring, by ring⟩
  calc h • x = h • (g • (g⁻¹ • x)) := by rw [smul_inv_smul]
    _ = (h * g) • (g⁻¹ • x) := by rw [mul_smul]
    _ = g⁻¹ • x := smul_eq_self_of_scalar _ hsc _

/-- **Substitutions with a period of two terms.** A substitution `k ↦ (m k + n)/(r k + s)` other
than the identity (`p` odd) is an involution iff `m = -s`. -/
theorem involution_iff (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p))
    (hg : ¬ (g 0 1 = 0 ∧ g 1 0 = 0 ∧ g 0 0 = g 1 1)) :
    (∀ x : OnePoint (ZMod p), g • g • x = x) ↔ g 0 0 = -g 1 1 := by
  constructor
  · intro h
    have hsc := scalar_of_smul_eq_self hp (g * g) fun x => by rw [mul_smul]; exact h x
    simp only [mul_apply'] at hsc
    by_contra ht
    have ht' : g 0 0 + g 1 1 ≠ 0 := fun h' => ht (by linear_combination h')
    apply hg
    refine ⟨?_, ?_, ?_⟩
    · have : g 0 1 * (g 0 0 + g 1 1) = 0 := by linear_combination hsc.1
      exact (mul_eq_zero.mp this).resolve_right ht'
    · have : g 1 0 * (g 0 0 + g 1 1) = 0 := by linear_combination hsc.2.1
      exact (mul_eq_zero.mp this).resolve_right ht'
    · have : (g 0 0 - g 1 1) * (g 0 0 + g 1 1) = 0 := by linear_combination hsc.2.2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ht')
  · intro ht x
    rw [← mul_smul]
    apply smul_eq_self_of_scalar
    simp only [mul_apply', ht]
    refine ⟨by ring, by ring, by ring⟩

private lemma not_isSquare_two_zmod3 : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩; revert hr; revert r; decide

private lemma zmod3_sq (t : ZMod 3) : t = 0 ∨ t ^ 2 = 1 := by revert t; decide

private lemma zmod3_un_moins_quatre : (1 : ZMod 3) - 4 = 0 := by decide

private lemma zmod3_a : (0 : ZMod 3) ^ 2 - 4 = 2 := by decide

private lemma zmod3_b : ((1 : ZMod 3) - 1) ^ 2 + 4 * 1 * 2 = 2 := by decide

private lemma zmod3_det : (1 : ZMod 3) * 1 - 1 * 2 ≠ 0 := by decide

private lemma zmod3_un_ne : ¬ ((1 : ZMod 3) = -1) := by decide

/-- **The substitutions of determinant `1` for `p = 3`.** A substitution `k ↦ (mk + n)/(rk + s)`
of the four letters with `ms - nr = 1`, other than the identity, either leaves exactly one letter
in place (it is "de l'ordre `p`") or leaves none and has a period of two terms. On the other hand,
the substitution `k ↦ (k + 1)/(2k + 1)` of the whole reduced group leaves no letter in place but
is not of period two. -/
theorem ordres_p_et_p1_trois :
    (∀ g : GL (Fin 2) (ZMod 3), (g : Matrix (Fin 2) (Fin 2) (ZMod 3)).det = 1 → ¬ IsScal g →
      {x : OnePoint (ZMod 3) | g • x = x}.ncard = 1 ∨
        ({x : OnePoint (ZMod 3) | g • x = x}.ncard = 0 ∧ ∀ x : OnePoint (ZMod 3), g • g • x = x)) ∧
    ∃ g : GL (Fin 2) (ZMod 3), {x : OnePoint (ZMod 3) | g • x = x}.ncard = 0 ∧
      ¬ ∀ x : OnePoint (ZMod 3), g • g • x = x := by
  have h3 : (3 : ℕ) ≠ 2 := by norm_num
  have hsq := not_isSquare_two_zmod3
  refine ⟨fun g hdet hns => ?_, ?_⟩
  · rw [Matrix.det_fin_two] at hdet
    obtain ⟨h1, -, h0⟩ := card_points_fixes_reduit h3 g hns
    have hD : (g 0 0 - g 1 1) ^ 2 + 4 * g 0 1 * g 1 0 = (g 0 0 + g 1 1) ^ 2 - 4 := by
      linear_combination (-4) * hdet
    rcases zmod3_sq (g 0 0 + g 1 1) with ht | ht
    · right
      refine ⟨h0 ?_, (involution_iff h3 g hns).mpr (by linear_combination ht)⟩
      rw [hD, ht, zmod3_a]; exact hsq
    · left
      exact h1 (by rw [hD, ht]; exact zmod3_un_moins_quatre)
  · refine ⟨mat2 1 1 2 1 (by exact zmod3_det), ?_, ?_⟩
    · have hns : ¬ ((mat2 (1 : ZMod 3) 1 2 1 (by exact zmod3_det)) 0 1 = 0 ∧
          (mat2 (1 : ZMod 3) 1 2 1 (by exact zmod3_det)) 1 0 = 0 ∧
          (mat2 (1 : ZMod 3) 1 2 1 (by exact zmod3_det)) 0 0 = (mat2 (1 : ZMod 3) 1 2 1 (by exact zmod3_det)) 1 1) := by
        simp
      refine (card_points_fixes_reduit h3 _ hns).2.2 ?_
      simp only [mat2_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [zmod3_b]; exact hsq
    · intro hinv
      have hns : ¬ ((mat2 (1 : ZMod 3) 1 2 1 (by exact zmod3_det)) 0 1 = 0 ∧
          (mat2 (1 : ZMod 3) 1 2 1 (by exact zmod3_det)) 1 0 = 0 ∧
          (mat2 (1 : ZMod 3) 1 2 1 (by exact zmod3_det)) 0 0 = (mat2 (1 : ZMod 3) 1 2 1 (by exact zmod3_det)) 1 1) := by
        simp
      have := (involution_iff h3 _ hns).mp hinv
      simp at this
      exact zmod3_un_ne this

end Involutions

/-!
## [primitives.p2.forme_N] La forme `k ↦ m + N/(k - m)`, `N` commun

*(p. 60)*

> et toutes les substitutions en question seront \[ \biggl(k,\ \frac{mk + n}{k - m}\biggr), \] ou encore \[ k,\ m + \frac{N}{k - m}, \] $N$ étant un certain nombre qui est le même pour toutes les substitutions, puisque ces substitutions doivent être transformées les unes dans les autres par toutes les substitutions de l'ordre $p$, $(k, k+m)$;

**Lean reading.** (Normalizing `r = 1`: an involution with `r = 0` fixes `b_{1/0}`, so it does not
move `p + 1` letters.) `invol m N` is the matrix of `k ↦ m + N/(k - m) = (mk + N - m²)/(k - m)`
(`invol_smul`), `N ≠ 0`. `translation_invol`: transforming it by `k ↦ k + a` gives `invol (m + a) N`,
with the same `N`: so the involutions obtained from one of them by the substitutions of order `p`
share their `N`, and their `m` runs over all of `ℤ/p`.

**Status.** proved (reading)
-/

section FormeN

variable {p : ℕ} [Fact p.Prime]

/-- Galois's involutions `k ↦ m + N/(k - m) = (m k + N - m²)/(k - m)`. -/
noncomputable def invol (m N : ZMod p) (hN : N ≠ 0) : GL (Fin 2) (ZMod p) :=
  mat2 m (N - m ^ 2) 1 (-m) (by intro h; apply hN; linear_combination -h)

/-- The involution `σ_{m,N}` sends `k` to `m + N/(k - m)`. -/
theorem invol_smul (m N : ZMod p) (hN : N ≠ 0) (k : ZMod p) (hk : k ≠ m) :
    invol m N hN • (k : OnePoint (ZMod p)) = ((m + N / (k - m) : ZMod p) : OnePoint (ZMod p)) := by
  have hk' : k - m ≠ 0 := sub_ne_zero.mpr hk
  rw [invol, smul_some_eq_ite]
  simp only [mat2_apply]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, one_mul]
  rw [ite_eq_right (by rw [← sub_eq_add_neg]; exact hk'), coe_eq_coe, ← sub_eq_add_neg]
  field_simp
  ring

/-- **`N` is the same for all the involutions**: transforming `σ_{m,N}` by the substitution
`k ↦ k + a` of order `p` gives `σ_{m+a,N}`. -/
theorem translation_invol (m N a : ZMod p) (hN : N ≠ 0) :
    mat2 1 a 0 1 (by simp) * invol m N hN * mat2 1 (-a) 0 1 (by simp) = invol (m + a) N hN := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply', invol]; ring

end FormeN

/-!
## [primitives.p2.commutation] `(m - n)² = 2N`

*(p. 60)*

> or ces substitutions doivent, de plus, être conjuguées les unes des autres. Si donc \[ \biggl(k,\ m + \frac{N}{k - m}\biggr), \qquad \biggl(k,\ n + \frac{N}{k - m}\biggr) \] sont deux pareilles substitutions, il faut que l'on ait \[ n + \frac{N}{\dfrac{N}{k-m} + m - n} = m + \frac{N}{\dfrac{N}{k-n} + n - m}, \] savoir \[ (m - n)^{2} = 2N. \]

**Lean reading.** "Conjuguées" here means *permutable* (the displayed equation says that the two
compositions agree), and the second substitution should read `n + N/(k - n)`.
`invol_commute_iff` (`p` odd, `m ≠ n`, `N ≠ 0`): `invol m N` and `invol n N` commute as
substitutions of the `p + 1` letters iff `(m - n)² = 2N`. The equivalence is correct. Why two such
involutions must commute is not justified: their product could also move `p` letters (it does
exactly when `(m - n)² = 4N`).

**Status.** proved
-/

section Commutation

variable {p : ℕ} [Fact p.Prime]

/-- **Two involutions commute iff `(m - n)² = 2N`.** -/
theorem invol_commute_iff (hp : p ≠ 2) {m n N : ZMod p} (hN : N ≠ 0) (hmn : m ≠ n) :
    (∀ x : OnePoint (ZMod p), invol m N hN • invol n N hN • x = invol n N hN • invol m N hN • x) ↔
      (m - n) ^ 2 = 2 * N := by
  set A := invol m N hN
  set B := invol n N hN
  constructor
  · intro h
    have hsc := scalar_of_smul_eq_self hp ((B * A)⁻¹ * (A * B)) fun x => by
      calc ((B * A)⁻¹ * (A * B)) • x = (B * A)⁻¹ • (A • B • x) := by
            rw [mul_smul (B * A)⁻¹ (A * B), mul_smul A B]
        _ = (B * A)⁻¹ • (B • A • x) := by rw [h x]
        _ = x := by rw [← mul_smul B A, inv_smul_smul]
    set E := (B * A)⁻¹ * (A * B)
    have hAB : A * B = (B * A) * E := (mul_inv_cancel_left (B * A) (A * B)).symm
    have hent : ∀ i j, (A * B) i j = (B * A) i j * E 0 0 := by
      intro i j
      rw [hAB, mul_apply' (B * A) E]
      fin_cases j <;> simp [hsc.1, hsc.2.1, ← hsc.2.2]
    have h10 := hent 1 0
    have h00 := hent 0 0
    simp only [mul_apply', A, B, invol, mat2_apply] at h10 h00
    simp at h10 h00
    have hmn' : m - n ≠ 0 := sub_ne_zero.mpr hmn
    have hE : E 0 0 = -1 := by
      have : (m - n) * (E 0 0 + 1) = 0 := by linear_combination -h10
      linear_combination (mul_eq_zero.mp this).resolve_left hmn'
    rw [hE] at h00
    linear_combination -h00
  · intro h x
    have hneg : A * B = -(B * A) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mul_apply', A, B, invol, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (-1 : ZMod p) * h
    rw [← mul_smul, ← mul_smul, hneg, OnePoint.neg_smul]

end Commutation

/-!
## [primitives.p2.trois_valeurs] `m` ne peut avoir plus de trois valeurs

*(p. 60–61)*

> Donc la différence entre deux valeurs de $m$ ne peut acquérir que deux valeurs différentes; donc $m$ ne peut avoir plus de trois valeurs; donc enfin $p = 3$.

**Lean reading.** `card_le_of_sq_sub`: if any two distinct elements of `S ⊆ ℤ/p` differ by a square
root of `2N` (only two possible values), then `S` has at most `2` elements unless `p = 3` (and at
most `3` in all cases); hence if `m` takes all `p` values (`translation_invol`), `p ≤ 3`, i.e.
`p = 3` for `p` odd.

**Status.** proved
-/

section TroisValeurs

variable {p : ℕ} [Fact p.Prime]

/-- **At most three values.** If any two distinct elements of a set `S ⊆ ℤ/p` differ by a square
root of `2N`, then `S` has at most two elements unless `p = 3`; so if `m` takes all `p` values,
`p ≤ 3`. -/
theorem card_le_of_sq_sub {S : Set (ZMod p)} {N : ZMod p}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x - y) ^ 2 = 2 * N) :
    (p ≠ 3 → S.ncard ≤ 2) ∧ S.ncard ≤ 3 ∧ (S = Set.univ → p ≤ 3) := by
  have h2 : p ≠ 3 → S.ncard ≤ 2 := by
    intro hp3
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard (Set.toFinite S)).mp hlt
    have e1 := h a ha b hb hab
    have e2 := h a ha c hc hac
    have e3 := h b hb c hc hbc
    have f1 : (b - c) * (2 * a - b - c) = 0 := by linear_combination e2 - e1
    have f2 : (a - c) * (a + c - 2 * b) = 0 := by linear_combination e1 - e3
    have g1 : 2 * a - b - c = 0 := (mul_eq_zero.mp f1).resolve_left (sub_ne_zero.mpr hbc)
    have g2 : a + c - 2 * b = 0 := (mul_eq_zero.mp f2).resolve_left (sub_ne_zero.mpr hac)
    have g3 : (3 : ZMod p) * (a - b) = 0 := by linear_combination g1 + g2
    have h3 : (3 : ZMod p) = 0 := (mul_eq_zero.mp g3).resolve_right (sub_ne_zero.mpr hab)
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
    rw [ZMod.natCast_eq_zero_iff] at this
    rcases (Nat.dvd_prime Nat.prime_three).mp this with h1 | h1
    · exact (Fact.out : p.Prime).one_lt.ne' h1
    · exact hp3 h1
  refine ⟨h2, ?_, fun hS => ?_⟩
  · by_cases hp3 : p = 3
    · subst hp3
      calc S.ncard ≤ Nat.card (ZMod 3) := Set.ncard_le_card S
        _ = 3 := Nat.card_zmod 3
    · exact (h2 hp3).trans (by norm_num)
  · by_contra hp3
    have := h2 (by omega)
    rw [hS, Set.ncard_univ, Nat.card_zmod] at this
    omega

end TroisValeurs

/-!
## [primitives.p2.p_egal_3] Seulement pour `p = 3`

*(p. 61)*

> Ainsi, c'est seulement dans ce cas que le groupe réduit pourra contenir des substitutions de l'ordre $p$.

**Lean reading.** The conclusion of the section, in the setting of `primitives.p2.ordre_p`:
`p_egal_trois`, if `Γ ≤ GL(2, ℤ/p)` (`p` odd) is solvable, fixes no letter of the projective line,
and contains a substitution moving exactly `p` letters, then `p = 3`. The claim is true, but
Galois's derivation has the gaps noted in the three previous units; the proof here is different.
By `primitif_et_puissance_de_deux` the image of `Γ` is primitive and solvable on `p + 1 = 2^n`
letters, so it has a regular normal elementary abelian `2`-subgroup `E` of order `p + 1`
(`exists_regular_elementary_normal`). Its elements `≠ 1` are involutions, lifting to matrices of
trace `0`, and two distinct commuting ones lift to anticommuting matrices
(`anticomm_of_commute`). Three independent elements `e₁, e₂, e₃` (they exist if `p + 1 ≥ 8`) give
`A₁A₂A₃ = -A₁A₂A₃`, impossible for invertible matrices in odd characteristic. So `p + 1 ≤ 4`. As in
`primitives.p2.ordre_p`, the hypothesis that `Γ` fixes no letter is read from the context (without
it, the substitutions `k ↦ k + n` would be a counterexample for every `p`). That `p = 3` does occur
is `p_egal_trois_iff` (unit `primitives.p2.quatrieme_degre`).

**Status.** proved (reading)
-/

section PEgalTrois

variable {p : ℕ} [Fact p.Prime]

/-- Two commuting involutions of the reduced group, whose product is not the identity, lift to
anticommuting matrices. -/
private lemma anticomm_of_commute (hp : p ≠ 2) (a b : GL (Fin 2) (ZMod p))
    (ha2 : ∀ x : OnePoint (ZMod p), a • a • x = x) (hb2 : ∀ x : OnePoint (ZMod p), b • b • x = x)
    (ha1 : ¬ IsScal a) (hb1 : ¬ IsScal b)
    (hab : ∀ x : OnePoint (ZMod p), a • b • x = b • a • x) (hne : ¬ IsScal (a * b)) :
    ((a * b : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = -((b * a : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hta := (involution_iff hp a ha1).mp ha2
  have htb := (involution_iff hp b hb1).mp hb2
  have hsc := scalar_of_smul_eq_self hp ((b * a)⁻¹ * (a * b)) fun x => by
    calc ((b * a)⁻¹ * (a * b)) • x = (b * a)⁻¹ • (a • b • x) := by
          rw [mul_smul (b * a)⁻¹ (a * b), mul_smul a b]
      _ = (b * a)⁻¹ • (b • a • x) := by rw [hab x]
      _ = x := by rw [← mul_smul b a, inv_smul_smul]
  set E := (b * a)⁻¹ * (a * b)
  have hAB : a * b = (b * a) * E := (mul_inv_cancel_left (b * a) (a * b)).symm
  have hent : ∀ i j, (a * b) i j = (b * a) i j * E 0 0 := by
    intro i j
    rw [hAB, mul_apply' (b * a) E]
    fin_cases j <;> simp [hsc.1, hsc.2.1, ← hsc.2.2]
  -- `E 0 0 = ± 1`, comparing determinants
  have hdet : ((b * a : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 :=
    (b * a).det_ne_zero
  have hdeteq : ((a * b : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
      ((b * a : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).det := by
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, mul_comm]
  rw [Matrix.det_fin_two, Matrix.det_fin_two, hent 0 0, hent 0 1, hent 1 0, hent 1 1] at hdeteq
  rw [Matrix.det_fin_two] at hdet
  have hc2 : (E 0 0 - 1) * (E 0 0 + 1) = 0 := by
    have : ((b * a) 0 0 * (b * a) 1 1 - (b * a) 0 1 * (b * a) 1 0) * (E 0 0 ^ 2 - 1) = 0 := by
      linear_combination hdeteq
    have := (mul_eq_zero.mp this).resolve_left hdet
    linear_combination this
  rcases mul_eq_zero.mp hc2 with hc | hc
  · -- `E = 1`: `a b = b a`, and then `a b` would be scalar
    exfalso
    have hc1 : E 0 0 = 1 := sub_eq_zero.mp hc
    apply hne
    have e : ∀ i j, (a * b) i j = (b * a) i j := fun i j => by rw [hent, hc1, mul_one]
    have e01 := e 0 1
    have e10 := e 1 0
    have e00 := e 0 0
    have e11 := e 1 1
    simp only [IsScal, mul_apply'] at e01 e10 e00 e11 ⊢
    refine ⟨?_, ?_, ?_⟩
    · have : 2 * (a 0 0 * b 0 1 + a 0 1 * b 1 1) = 0 := by
        linear_combination e01 + (b 0 1) * hta + (a 0 1) * htb
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : 2 * (a 1 0 * b 0 0 + a 1 1 * b 1 0) = 0 := by
        linear_combination e10 + (b 1 0) * hta + (a 1 0) * htb
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : 2 * ((a 0 0 * b 0 0 + a 0 1 * b 1 0) - (a 1 0 * b 0 1 + a 1 1 * b 1 1)) = 0 := by
        linear_combination e00 - e11 + (b 0 0 - b 1 1) * hta + (a 0 0 - a 1 1) * htb
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
  · have hc1 : E 0 0 = -1 := eq_neg_of_add_eq_zero_left hc
    ext i j
    rw [Matrix.neg_apply, hent, hc1, mul_neg_one]

/-- **Only `p = 3`.** Let `Γ ≤ GL(2, ℤ/p)` (`p` odd) be a solvable group of substitutions
`k ↦ (mk + n)/(rk + s)` of the `p + 1` letters, with no letter fixed by all of `Γ`, containing a
substitution of order `p`. Then `p = 3`. -/
theorem p_egal_trois (hp : p ≠ 2) (Γ : Subgroup (GL (Fin 2) (ZMod p))) [Group.IsSolvable Γ]
    (hfix : ∀ x : OnePoint (ZMod p), ∃ γ ∈ Γ, γ • x ≠ x)
    {g : GL (Fin 2) (ZMod p)} (hgΓ : g ∈ Γ)
    (hg1 : {x : OnePoint (ZMod p) | g • x = x}.ncard = 1) : p = 3 := by
  classical
  obtain ⟨hprim, n, hn⟩ := primitif_et_puissance_de_deux hp Γ hfix hgΓ hg1
  by_contra hp3
  have hpp := (Fact.out : p.Prime)
  have hp5 : 5 ≤ p := by
    have := hpp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by decide)
    omega
  have h8 : 8 ≤ p + 1 := by
    rw [hn]
    by_contra h
    have hn2 : n ≤ 2 := by
      by_contra h'
      exact h (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ n)))
    have : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hn2
    omega
  -- the image `Γ'` of `Γ` in the permutations of the `p + 1` letters
  set Y := OnePoint (ZMod p)
  let f := MulAction.toPermHom Γ Y
  have : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
  let j : Y →ₑ[f.rangeRestrict] Y := { toFun := id, map_smul' := fun _ _ => rfl }
  have : IsPreprimitive f.range Y := IsPreprimitive.of_surjective (f := j) Function.surjective_id
  have : Nontrivial Y := ⟨⟨∞, ((0 : ZMod p) : Y), (coe_ne_infty 0).symm⟩⟩
  obtain ⟨q, hq, E, -, hEc, hEq, hEt, hEr⟩ :=
    exists_regular_elementary_normal (G := f.range) (X := Y)
  -- `E` has `p + 1` elements
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Y)
  have hbij : Function.Bijective (fun a : E => a • x₀) := by
    refine ⟨fun a b hab => ?_, fun y => exists_smul_eq E x₀ y⟩
    have h1 : ((b⁻¹ * a : E) : f.range) • x₀ = x₀ := by
      change (b⁻¹ * a) • x₀ = x₀
      rw [mul_smul, show a • x₀ = b • x₀ from hab, inv_smul_smul]
    have : b⁻¹ * a = 1 := Subtype.ext (hEr _ (b⁻¹ * a).2 x₀ h1)
    exact (inv_mul_eq_one.mp this).symm
  have hcardE : Nat.card E = p + 1 := by rw [Nat.card_eq_of_bijective _ hbij, card_onePoint]
  -- `E` has exponent `2`
  have hq2 : q = 2 := by
    have := Fact.mk Nat.prime_two
    have h2d : 2 ∣ Nat.card E := by
      rw [hcardE]
      have := hpp.odd_of_ne_two hp
      rcases this with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := E) 2 h2d
    have hdvd : orderOf a ∣ q := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      simpa using hEq _ a.2))
    rw [ha] at hdvd
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdvd).symm
  subst hq2
  -- three independent elements of `E`
  have hnot : ∀ S : Set E, S.ncard ≤ 4 → ∃ e : E, e ∉ S := by
    intro S hS
    by_contra hc
    push Not at hc
    have : S = Set.univ := Set.eq_univ_of_forall hc
    rw [this, Set.ncard_univ, hcardE] at hS
    omega
  have h4 : ∀ a b c d : E, ({a, b, c, d} : Set E).ncard ≤ 4 := by
    intro a b c d
    refine (Set.ncard_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
    rw [Set.ncard_singleton]
  obtain ⟨e₁, he₁⟩ := hnot {1, 1, 1, 1} (h4 _ _ _ _)
  obtain ⟨e₂, he₂⟩ := hnot {1, e₁, e₁, e₁} (h4 _ _ _ _)
  obtain ⟨e₃, he₃⟩ := hnot {1, e₁, e₂, e₁ * e₂} (h4 _ _ _ _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he₁ he₂ he₃
  -- lifts to matrices
  have hlift : ∀ e : E, ∃ a : GL (Fin 2) (ZMod p), ∀ x : Y, a • x = ((e : f.range) : Equiv.Perm Y) x := by
    intro e
    obtain ⟨γ, hγ⟩ := ((e : f.range)).2
    exact ⟨γ, fun x => by rw [← hγ]; rfl⟩
  have hinv : ∀ e : E, e * e = 1 := fun e => by
    rw [← sq]; exact Subtype.ext (by simpa using hEq _ e.2)
  have hcomm : ∀ e e' : E, e * e' = e' * e := fun e e' => Subtype.ext (hEc _ e.2 _ e'.2)
  have hperm : ∀ (e : E) x, ((e : f.range) : Equiv.Perm Y) x = e • x := fun e x => rfl
  have key : ∀ (e e' : E) (a b : GL (Fin 2) (ZMod p)), (∀ x : Y, a • x = e • x) →
      (∀ x : Y, b • x = e' • x) →
      e ≠ 1 → e' ≠ 1 → e ≠ e' →
      ((a * b : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
        -((b * a : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    intro e e' a b ha hb he he' hee'
    have htriv : ∀ (c : GL (Fin 2) (ZMod p)) (d : E), (∀ x : Y, c • x = d • x) → IsScal c → d = 1 := by
      intro c d hc hs
      apply Subtype.ext; apply Subtype.ext
      ext x
      change d • x = x
      rw [← hc]; exact smul_eq_self_of_scalar c hs x
    apply anticomm_of_commute hp a b
    · intro x; rw [ha, ha, smul_smul, hinv, one_smul]
    · intro x; rw [hb, hb, smul_smul, hinv, one_smul]
    · exact fun hs => he (htriv a e ha hs)
    · exact fun hs => he' (htriv b e' hb hs)
    · intro x; rw [hb, ha, ha, hb, smul_smul, smul_smul, hcomm]
    · intro hs
      apply hee'
      have h1 : e * e' = 1 := htriv (a * b) (e * e') (fun x => by rw [mul_smul, mul_smul, hb, ha]) hs
      calc e = e * (e' * e') := by rw [hinv, mul_one]
        _ = (e * e') * e' := by rw [mul_assoc]
        _ = e' := by rw [h1, one_mul]
  obtain ⟨a₁, ha₁⟩ := hlift e₁
  obtain ⟨a₂, ha₂⟩ := hlift e₂
  obtain ⟨a₃, ha₃⟩ := hlift e₃
  have h13 := key e₁ e₃ a₁ a₃ ha₁ ha₃ he₁.1 he₃.1 (Ne.symm he₃.2.1)
  have h23 := key e₂ e₃ a₂ a₃ ha₂ ha₃ he₂.1 he₃.1 (Ne.symm he₃.2.2.1)
  have he₁₂ : e₁ * e₂ ≠ 1 := by
    intro h
    apply he₂.2.1
    calc e₂ = (e₁ * e₁) * e₂ := by rw [hinv, one_mul]
      _ = e₁ * (e₁ * e₂) := by rw [mul_assoc]
      _ = e₁ := by rw [h, mul_one]
  have h123 := key (e₁ * e₂) e₃ (a₁ * a₂) a₃ (fun x => by rw [mul_smul, mul_smul, ha₂, ha₁]; rfl)
    ha₃ he₁₂ he₃.1 (Ne.symm he₃.2.2.2)
  simp only [Matrix.GeneralLinearGroup.coe_mul] at h13 h23 h123
  set A₁ := (a₁ : Matrix (Fin 2) (Fin 2) (ZMod p))
  set A₂ := (a₂ : Matrix (Fin 2) (Fin 2) (ZMod p))
  set A₃ := (a₃ : Matrix (Fin 2) (Fin 2) (ZMod p))
  have this : A₃ * (A₁ * A₂) = A₁ * A₂ * A₃ :=
    calc A₃ * (A₁ * A₂) = (A₃ * A₁) * A₂ := (mul_assoc _ _ _).symm
      _ = -(A₁ * A₃) * A₂ := by rw [h13, neg_neg]
      _ = -(A₁ * (A₃ * A₂)) := by rw [neg_mul, mul_assoc]
      _ = A₁ * (A₂ * A₃) := by rw [h23, mul_neg]
      _ = A₁ * A₂ * A₃ := (mul_assoc _ _ _).symm
  have hXX : A₁ * A₂ * A₃ = -(A₁ * A₂ * A₃) := h123.trans (by rw [this])
  have hX : A₁ * A₂ * A₃ + A₁ * A₂ * A₃ = 0 := by
    nth_rewrite 2 [hXX]; exact add_neg_cancel _
  have h2X : (2 : ZMod p) • (A₁ * A₂ * A₃) = 0 := by rw [two_smul]; exact hX
  have hX0 : A₁ * A₂ * A₃ = 0 := by
    rcases smul_eq_zero.mp h2X with h | h
    · exact absurd h (two_ne_zero_zmod hp)
    · exact h
  have hne := Units.ne_zero (a₁ * a₂ * a₃)
  rw [Units.val_mul, Units.val_mul] at hne
  exact hne hX0

end PEgalTrois

/-!
## [primitives.p2.quatrieme_degre] La réduite du quatrième degré

*(p. 61)*

> Et, en effet, la réduite sera alors du quatrième degré, et, par conséquent, soluble par radicaux.

**Lean reading.** For `p = 3` the reduced group acts on `p + 1 = 4` letters, and every group of
permutations of four letters is solvable: `isSolvable_perm_fin_four` (through the Klein four-group
of `A₄`, mathlib's `alternatingGroup.kleinFour`), `isSolvable_perm_of_card_le_four`. The field
statement `soluble_par_radicaux_of_natDegree_le_four`: over a field of characteristic `0`, an
equation of degree at most `4` is solvable by radicals (each root has a minimal polynomial of
degree `≤ 4`, whose Galois group embeds in a symmetric group on at most four letters; then
`mem_solvableByRad_of_isSolvable`). That the case `p = 3` really occurs: `isSolvable_GL_deux_trois`
and `p_egal_trois_iff`, the whole reduced group for `p = 3` is solvable, fixes no letter and
contains `k ↦ k + 1`; with `p_egal_trois` this gives "`p = 3` if and only if" for the existence of
such a group.

**Status.** proved
-/

section QuatriemeDegre

/-- The symmetric group on four letters is solvable (`A₄` has the normal Klein four-group `V` with
`A₄/V` of order `3`, and `S₄/A₄` has order `2`). -/
theorem isSolvable_perm_fin_four : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have h := two_mul_nat_card_alternatingGroup (α := Fin 4)
    rw [Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 from rfl] at h
    omega
  have hV4 : Nat.card (alternatingGroup.kleinFour (Fin 4)) = 4 :=
    alternatingGroup.kleinFour_card_of_card_eq_four h4
  have hQ : Nat.card (alternatingGroup (Fin 4) ⧸ alternatingGroup.kleinFour (Fin 4)) = 3 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (alternatingGroup.kleinFour (Fin 4))
    rw [hA, hV4] at h
    omega
  set A := alternatingGroup (Fin 4)
  set V := alternatingGroup.kleinFour (Fin 4)
  have : V.Normal := alternatingGroup.normal_kleinFour h4
  have : IsKleinFour V := alternatingGroup.kleinFour_isKleinFour h4
  have : IsMulCommutative V := IsKleinFour.isMulCommutative
  have hV : Group.IsSolvable V := inferInstance
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (A ⧸ V) := isCyclic_of_prime_card hQ
  have hQs : Group.IsSolvable (A ⧸ V) :=
    Group.isSolvable_of_comm (IsCyclic.commGroup (α := A ⧸ V)).mul_comm
  have hAs : Group.IsSolvable A :=
    Group.isSolvable_of_ker_le_range V.subtype (QuotientGroup.mk' V)
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  exact Group.isSolvable_of_ker_le_range A.subtype Equiv.Perm.sign
    (by rw [Subgroup.range_subtype]; exact fun x hx => (Equiv.Perm.mem_alternatingGroup).mpr hx)

/-- Any group of permutations of at most four letters is solvable. -/
theorem isSolvable_perm_of_card_le_four {α : Type*} [Finite α] (h : Nat.card α ≤ 4) :
    Group.IsSolvable (Equiv.Perm α) := by
  have : Nonempty (α ↪ Fin 4) := by
    have := Fintype.ofFinite α
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact h
  obtain ⟨ι⟩ := this
  have := isSolvable_perm_fin_four
  exact Group.isSolvable_of_isSolvable_injective (Equiv.Perm.viaEmbeddingHom_injective ι)

end QuatriemeDegre

section PEgalTroisIff

variable {p : ℕ} [Fact p.Prime]

/-- The general linear group `GL(2, ℤ/3)` is solvable: it acts on the four letters of the
projective line with a commutative kernel (the scalars). -/
theorem isSolvable_GL_deux_trois : Group.IsSolvable (GL (Fin 2) (ZMod 3)) := by
  have := Fact.mk Nat.prime_three
  set f := MulAction.toPermHom (GL (Fin 2) (ZMod 3)) (OnePoint (ZMod 3))
  have hscal : ∀ g ∈ f.ker, IsScal g := fun g hg =>
    scalar_of_smul_eq_self (by norm_num) g fun x =>
      congrArg (fun σ : Equiv.Perm _ => σ x) (MonoidHom.mem_ker.mp hg)
  have hcomm : ∀ a b : f.ker, a * b = b * a := by
    intro a b
    obtain ⟨h01, h10, h00⟩ := hscal a a.2
    obtain ⟨k01, k10, k00⟩ := hscal b b.2
    apply Subtype.ext; apply Units.ext
    ext i j
    have e1 := mul_apply' (a : GL (Fin 2) (ZMod 3)) b i j
    have e2 := mul_apply' (b : GL (Fin 2) (ZMod 3)) a i j
    simp only [Subgroup.coe_mul] at *
    rw [Matrix.GeneralLinearGroup.coe_mul] at *
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  have : Group.IsSolvable f.ker := Group.isSolvable_of_comm hcomm
  have : Group.IsSolvable (Equiv.Perm (OnePoint (ZMod 3))) :=
    isSolvable_perm_of_card_le_four (by rw [card_onePoint])
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])

/-- **"C'est seulement dans ce cas …" and "Et, en effet, …"** For `p` odd, a solvable group of
substitutions `k ↦ (mk + n)/(rk + s)` of the `p + 1` letters, fixing no letter, and containing a
substitution of order `p` (moving exactly `p` letters) exists if and only if `p = 3`. -/
theorem p_egal_trois_iff (hp : p ≠ 2) :
    (∃ Γ : Subgroup (GL (Fin 2) (ZMod p)), Group.IsSolvable Γ ∧
      (∀ x : OnePoint (ZMod p), ∃ γ ∈ Γ, γ • x ≠ x) ∧
      ∃ g ∈ Γ, {x : OnePoint (ZMod p) | g • x = x}.ncard = 1) ↔ p = 3 := by
  constructor
  · rintro ⟨Γ, hs, hfix, g, hg, hg1⟩
    exact p_egal_trois hp Γ hfix hg hg1
  · rintro rfl
    have := isSolvable_GL_deux_trois
    refine ⟨⊤, inferInstance, fun x => ?_, mat2 1 1 0 1 (by norm_num), Subgroup.mem_top _, ?_⟩
    · cases x with
      | infty =>
        refine ⟨mat2 0 1 1 0 (by norm_num), Subgroup.mem_top _, ?_⟩
        rw [smul_infty_eq_ite]
        simp
      | coe c =>
        refine ⟨mat2 1 1 0 1 (by norm_num), Subgroup.mem_top _, ?_⟩
        rw [smul_some_eq_ite]
        simp
    · have hns : ¬ ((mat2 (1 : ZMod 3) 1 0 1 (by norm_num)) 0 1 = 0 ∧
          (mat2 (1 : ZMod 3) 1 0 1 (by norm_num)) 1 0 = 0 ∧
          (mat2 (1 : ZMod 3) 1 0 1 (by norm_num)) 0 0 = (mat2 (1 : ZMod 3) 1 0 1 (by norm_num)) 1 1) := by
        simp
      exact (card_points_fixes_reduit (by norm_num) _ hns).1 (by simp)

end PEgalTroisIff

section QuatriemeDegreEquations

variable {K : Type*} [Field K] [CharZero K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- **An equation of the fourth degree is solvable by radicals.** -/
theorem soluble_par_radicaux_of_natDegree_le_four {p : K[X]} (hp : p ≠ 0) (h4 : p.natDegree ≤ 4) :
    SolubleParRadicaux p Ω := by
  intro x hx
  have hxp : aeval x p = 0 := (mem_rootSet.mp hx).2
  have hint : IsIntegral K x := ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp, by
    rw [eval₂_mul, ← aeval_def, hxp, zero_mul]⟩
  apply GaloisOeuvres.mem_solvableByRad_of_isSolvable hint
  set q := minpoly K x
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  have hqp : q.natDegree ≤ 4 :=
    (natDegree_le_of_dvd (minpoly.dvd K x hxp) hp).trans h4
  have : Fact ((q.map (algebraMap K Ω)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hcard : Nat.card (q.rootSet Ω) ≤ 4 := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree (minpoly.irreducible hint).separable
      Fact.out]
    exact hqp
  have := isSolvable_perm_of_card_le_four hcard
  exact Group.isSolvable_of_isSolvable_injective (Gal.galActionHom_injective q Ω)

end QuatriemeDegreEquations

end GaloisOeuvres.EquationsPrimitives
