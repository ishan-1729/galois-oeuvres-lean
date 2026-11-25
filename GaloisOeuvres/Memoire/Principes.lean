import GaloisOeuvres.Radicaux

/-!
# Mémoire sur les conditions de résolubilité des équations par radicaux

*Mémoire: preface, principles, Lemmas I–IV.* Pages 33–37 of the 1897 edition.

Bibliographic note of the 1846/1897 editors:

> Ce Mémoire et le suivant ont été retrouvés dans les papiers de Galois et publiés pour la première fois en 1846 par Liouville, qui les avait fait précéder de la note suivante: «En insérant dans leur Recueil la lettre qu'on vient de lire, les éditeurs de la *Revue encyclopédique* annonçaient qu'ils publieraient prochainement les manuscrits laissés par Galois. Mais celle promesse n'a pas été tenue. M. Auguste Chevalier avait cependant préparé le travail. Il nous a remis et l'on trouvera dans les feuilles qui vont suivre: »1° Un Mémoire entier sur les conditions de résolubilité des équations par radicaux, avec l'application aux équations de degré premier; »2° Un fragment d'un second Mémoire où Galois traite de la théorie générale des équations qu'il nomme *primitives*. »Nous avons conservé la plupart des notes que M. Auguste Chevalier avait jointes aux Mémoires dont nous venons de parler. Ces notes sont toutes marquées des initiales A. Ch. Les notes non signées sont de Galois lui-même. »Nous compléterons cette publication par quelques autres morceaux extraits des papiers de Galois, et qui, sans avoir une grande importance, pourront cependant encore être lus avec intérêt par les géomètres.» Les extraits dont parle Liouville dans la dernière phrase de cette note n'ont jamais été publiés.

Sections: (opening) (p. 33), Principes (p. 34).
The full text of each section is in `data/oeuvres.json`.
-/

namespace GaloisOeuvres.Memoire.Principes

open Polynomial MulAction
open scoped IntermediateField

variable {K : Type*} [Field K]

/-!
## [memoire.preface_condition] La condition générale de résolubilité

*(p. 33)*

> On trouvera ici une *condition* générale à laquelle *satisfait toute équation soluble par radicaux*, et qui réciproquement assure leur résolubilité.

**Lean reading.** The preface does not say what the condition is; Proposition V of the Mémoire
says it is the solvability of the group of the equation (the group can be reduced to the identity
by successive adjunctions of radicals, i.e. it is solvable). So the claim is read as: for every
equation `p` over a field `K` of characteristic zero (the convention of `Basic.lean`), with roots in
an algebraically closed `Ω`, `p` is soluble par radicaux if and only if `p.Gal` is a solvable group.
"Toute équation" is kept at full strength: `p` is arbitrary (reducible, with repeated roots, even
`p = 0`). The two directions are separate theorems. The necessity (`soluble_isSolvable`) uses
mathlib's Abel–Ruffini direction factor by factor (every irreducible factor has a root in `Ω`, which
is a radical expression), holds in every characteristic and does not depend on `Radicaux.lean`. The
sufficiency (`isSolvable_soluble`) is the converse `mem_solvableByRad_of_isSolvable` of
`Radicaux.lean`, applied to the minimal polynomial of each root.

**Status.** proved (reading)
-/

/-- **Necessity** (Abel–Ruffini direction, mathlib): if an equation is soluble par radicaux, its
group is solvable. This direction does not use `Radicaux.lean`. -/
theorem soluble_isSolvable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (p : K[X])
    (h : SolubleParRadicaux p Ω) : Group.IsSolvable p.Gal := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    infer_instance
  have key : ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors p, Group.IsSolvable f.Gal := by
    intro f hf
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
    have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf
    have hdeg : f.degree ≠ 0 := fun hd =>
      hirr.not_isUnit (isUnit_iff_degree_eq_zero.mpr hd)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f hdeg
    have hxp : x ∈ p.rootSet Ω := by
      rw [mem_rootSet]
      obtain ⟨q, rfl⟩ := hdvd
      exact ⟨hp0, by rw [map_mul, hx, zero_mul]⟩
    exact isSolvable_gal_of_irreducible (h x hxp) hirr hx
  have hprod := gal_prod_isSolvable key
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp0
  have hdvd : p ∣ (UniqueFactorizationMonoid.normalizedFactors p).prod :=
    ⟨(↑u⁻¹ : K[X]), by conv_rhs => rw [← hu]
                       rw [mul_assoc, Units.mul_inv, mul_one]⟩
  have hne : (UniqueFactorizationMonoid.normalizedFactors p).prod ≠ 0 :=
    fun h => hp0 (by rw [← hu, h, zero_mul])
  exact Group.isSolvable_of_surjective (Gal.restrictDvd_surjective hdvd hne)

/-- **Sufficiency** (the converse of Abel–Ruffini, `Radicaux.lean`): in characteristic zero, an
equation whose group is solvable is soluble par radicaux. -/
theorem isSolvable_soluble {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero K]
    (p : K[X]) (hs : Group.IsSolvable p.Gal) : SolubleParRadicaux p Ω := by
  intro x hx
  rw [mem_rootSet] at hx
  have hdvd : minpoly K x ∣ p := minpoly.dvd K x hx.2
  have hint : IsIntegral K x := (isAlgebraic_iff_isIntegral).mp ⟨p, hx.1, hx.2⟩
  have : Group.IsSolvable (minpoly K x).Gal :=
    Group.isSolvable_of_surjective (Gal.restrictDvd_surjective hdvd hx.1)
  exact GaloisOeuvres.mem_solvableByRad_of_isSolvable hint this

/-- **The general condition** (Proposition V, announced in the preface): an equation is soluble par
radicaux if and only if its group is solvable. -/
theorem soluble_iff_isSolvable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero K]
    (p : K[X]) : SolubleParRadicaux p Ω ↔ Group.IsSolvable p.Gal :=
  ⟨soluble_isSolvable p, isSolvable_soluble p⟩

/-!
## [memoire.preface] Théorème (cité)

*(p. 34)*

> Pour qu'une équation de degré premier, qui n'a pas de diviseurs commensurables, soit soluble par radicaux, il *faut* et il *suffit* que toutes les racines soient des fonctions rationnelles de deux quelconques d'entre elles.

**Lean reading.** "Sans diviseurs commensurables" is `Irreducible p` over `K` (characteristic
zero); "de degré premier" is `p.natDegree.Prime`; the two sides are `SolubleParRadicaux p Ω` and
`RationnellesDeDeux p Ω` of `Basic.lean` (every root lies in `K⟮a, b⟯` for any two distinct roots
`a, b`), and the claim is an iff (`preface`). This is Proposition VIII, proved here directly since
that file cannot be imported. The proof has three steps, each a theorem of this file:
(1) `soluble_iff_isSolvable` (above); (2) `rationnellesDeDeux_iff`: by the Galois correspondence in
the splitting field, `RationnellesDeDeux` says exactly that only the identity of `p.Gal` fixes two
roots; (3) the group theory of Proposition VII, for any faithful transitive action of prime degree:
a solvable group has a nontrivial abelian normal subgroup, which is transitive (preprimitivity of
prime degree) and regular, hence cyclic of order `n`, and an element fixing two points commutes with
it and is the identity (`eq_one_of_fix_two`); conversely, if only the identity fixes two points the
point stabilizers have order `< n`, so the Sylow `n`-subgroup has order `n` and is unique, hence
normal, equal to its own centralizer, with abelian automorphism group, so the group is
metabelian (`isSolvable_of_fix_two`). Galois's own proof (Propositions VI–VIII) has two weak
points: the necessity rests on Proposition VI and on a result of Cauchy that he only cites (a
transitive group of prime degree of order `n` is generated by an `n`-cycle), and the sufficiency in
Proposition VIII ends with "Donc, etc.", leaving to the reader that the group, having a unique
`n`-cycle subgroup, consists of affine maps `x_k ↦ x_{ak+b}` and is therefore solvable.

**Status.** proved
-/

section PrimeDegree

variable {G X : Type*} [Group G] [MulAction G X]

/-- In a faithful transitive action of prime degree, a nontrivial normal subgroup is transitive. -/
private lemma pretransitive_of_normal [Finite X] [FaithfulSMul G X] [IsPretransitive G X]
    (hp : (Nat.card X).Prime) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    IsPretransitive N X := by
  have : IsPreprimitive G X := IsPreprimitive.of_prime_card hp
  apply IsQuasiPreprimitive.isPretransitive_of_normal
  intro h
  apply hN
  rw [eq_bot_iff]
  intro n hn
  rw [Subgroup.mem_bot]
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro x
  have hx : x ∈ fixedPoints N X := h ▸ Set.mem_univ x
  rw [one_smul]
  exact hx ⟨n, hn⟩

/-- A transitive abelian subgroup acts freely. -/
private lemma free_of_comm [FaithfulSMul G X] (N : Subgroup G) [IsPretransitive N X]
    (hc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) {n : G} (hn : n ∈ N) {x : X} (hx : n • x = x) :
    n = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨m, rfl⟩ := exists_smul_eq N x y
  rw [one_smul]
  change n • ((m : G) • x) = (m : G) • x
  rw [smul_smul, hc n hn m m.2, mul_smul, hx]

/-- A regular subgroup has as many elements as there are points. -/
private lemma card_eq_of_free (N : Subgroup G) [IsPretransitive N X] (x : X)
    (hfree : ∀ n ∈ N, n • x = x → n = 1) : Nat.card N = Nat.card X := by
  refine Nat.card_congr (Equiv.ofBijective (fun n : N => n • x) ⟨?_, ?_⟩)
  · intro m n h
    simp only at h
    have h1 : ((n⁻¹ * m : N) : G) • x = x := by
      change (n⁻¹ * m : N) • x = x
      rw [mul_smul, h, inv_smul_smul]
    have := hfree _ (n⁻¹ * m).2 h1
    rw [OneMemClass.coe_eq_one, inv_mul_eq_one] at this
    exact this.symm
  · intro y
    exact exists_smul_eq N x y

/-- A solvable group is trivial or has a nontrivial abelian normal subgroup (the last nontrivial
term of its derived series). -/
private lemma exists_abelian_normal [h : Group.IsSolvable G] :
    (⊤ : Subgroup G) = ⊥ ∨
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
  classical
  have hex : ∃ n, Subgroup.derivedSeries G n = ⊥ := h.solvable
  rcases hn : Nat.find hex with _ | m
  · left
    have := Nat.find_spec hex
    rw [hn] at this
    simpa using this
  · right
    refine ⟨Subgroup.derivedSeries G m, Subgroup.derivedSeries_normal G m, ?_, ?_⟩
    · intro h0
      exact Nat.find_min hex (show m < Nat.find hex by omega) h0
    · intro a ha b hb
      have h1 := Nat.find_spec hex
      rw [hn, Subgroup.derivedSeries_succ] at h1
      have := Subgroup.commutator_mem_commutator ha hb
      rwa [h1, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this

/-- **Proposition VII, group-theoretic core.** In a solvable group acting faithfully and
transitively on a set with a prime number of elements, only the identity fixes two points. -/
theorem eq_one_of_fix_two [Finite X] [FaithfulSMul G X] [IsPretransitive G X]
    (hp : (Nat.card X).Prime) [Group.IsSolvable G] (g : G) {a b : X} (hab : a ≠ b)
    (ha : g • a = a) (hb : g • b = b) : g = 1 := by
  rcases exists_abelian_normal (G := G) with htop | ⟨N, hNn, hN, hc⟩
  · have : g ∈ (⊤ : Subgroup G) := trivial
    rwa [htop] at this
  have : IsPretransitive N X := pretransitive_of_normal hp N hN
  have hfree : ∀ n ∈ N, ∀ x : X, n • x = x → n = 1 :=
    fun n hn x hx => free_of_comm N hc hn hx
  obtain ⟨ν, hν⟩ := exists_smul_eq N a b
  have hνb : (ν : G) • a = b := hν
  have hconj : g * ν * g⁻¹ = ν := by
    have hmem : g * ν * g⁻¹ ∈ N := hNn.conj_mem _ ν.2 g
    have h1 : ((ν : G)⁻¹ * (g * ν * g⁻¹)) • a = a := by
      have hga : g⁻¹ • a = a := inv_smul_eq_iff.mpr ha.symm
      rw [mul_smul, mul_smul, mul_smul, hga, hνb, hb, ← hνb, inv_smul_smul]
    have := hfree _ (N.mul_mem (N.inv_mem ν.2) hmem) a h1
    rw [inv_mul_eq_one] at this
    exact this.symm
  have hcomm : Commute g ν := by
    rw [mul_inv_eq_iff_eq_mul] at hconj
    exact hconj
  have : Fact (Nat.card X).Prime := ⟨hp⟩
  have hcard : Nat.card N = Nat.card X := card_eq_of_free N a (fun n hn => hfree n hn a)
  have hν1 : ν ≠ 1 := by
    rintro rfl
    exact hab (by simpa using hνb)
  have htopN := zpowers_eq_top_of_prime_card hcard hν1
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro x
  obtain ⟨m, rfl⟩ := exists_smul_eq N a x
  have hm : m ∈ Subgroup.zpowers ν := htopN ▸ Subgroup.mem_top m
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
  rw [one_smul]
  change g • (((ν ^ k : N) : G) • a) = ((ν ^ k : N) : G) • a
  rw [smul_smul, Subgroup.coe_zpow, (hcomm.zpow_right k).eq, mul_smul, ha]

/-- **Proposition VIII, group-theoretic core.** A finite group acting faithfully and transitively
on a set with a prime number of elements, in which only the identity fixes two points, is
solvable. -/
theorem isSolvable_of_fix_two [Finite X] [Finite G] [FaithfulSMul G X] [IsPretransitive G X]
    (hp : (Nat.card X).Prime)
    (H : ∀ g : G, ∀ a b : X, a ≠ b → g • a = a → g • b = b → g = 1) : Group.IsSolvable G := by
  set q := Nat.card X with hq
  have : Fact q.Prime := ⟨hp⟩
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  obtain ⟨a⟩ : Nonempty X := inferInstance
  obtain ⟨b, hba⟩ := exists_ne a
  -- the stabilizer of `a` acts freely on the other points, so it has fewer than `q` elements
  have hstab : Nat.card (stabilizer G a) < q := by
    let f : stabilizer G a → X := fun s => (s : G) • b
    have hf : Function.Injective f := by
      intro s t hst
      have h1 : ((t : G)⁻¹ * s) • b = b := by
        simp only [f] at hst
        rw [mul_smul, hst, inv_smul_smul]
      have h2 : ((t : G)⁻¹ * s) • a = a := by
        rw [mul_smul, (mem_stabilizer_iff.mp s.2), inv_smul_eq_iff, (mem_stabilizer_iff.mp t.2)]
      have := H _ a b hba.symm h2 h1
      rw [inv_mul_eq_one] at this
      exact Subtype.ext this.symm
    have hns : a ∉ Set.range f := by
      rintro ⟨s, hs⟩
      have : (s : G) • b = (s : G) • a := by rw [mem_stabilizer_iff.mp s.2]; exact hs
      exact hba (smul_left_cancel _ this)
    have hle := Nat.card_le_card_of_injective f hf
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hsurj : Function.Surjective f :=
        (Function.Injective.bijective_of_nat_card_le hf h.ge).2
      exact hns (hsurj a)
  have hstab0 : 0 < Nat.card (stabilizer G a) := Nat.card_pos
  have hG : Nat.card G = q * Nat.card (stabilizer G a) := by
    rw [← Subgroup.index_mul_card (stabilizer G a), index_stabilizer_of_transitive]
  -- the Sylow `q`-subgroup has order `q` and is unique
  obtain ⟨P⟩ : Nonempty (Sylow q G) := inferInstance
  have hndvd : ¬ q ∣ Nat.card (stabilizer G a) := fun h => by
    have := Nat.le_of_dvd hstab0 h; omega
  have hPcard : Nat.card P = q := by
    rw [Sylow.card_eq_multiplicity, hG, Nat.factorization_mul hp.ne_zero hstab0.ne',
      Finsupp.add_apply, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd,
      pow_one]
  have hPindex : (P : Subgroup G).index = Nat.card (stabilizer G a) := by
    have := Subgroup.index_mul_card (P : Subgroup G)
    rw [hPcard, hG, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hsyl : Nat.card (Sylow q G) = 1 := by
    have h1 := card_sylow_modEq_one q G
    have h2 := Sylow.card_dvd_index P
    rw [hPindex] at h2
    have h3 := Nat.le_of_dvd hstab0 h2
    have h4 : Nat.card (Sylow q G) % q = 1 % q := h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hp.one_lt] at h4
    exact h4
  have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hsyl).1
  set N : Subgroup G := (P : Subgroup G) with hN
  have hNn : N.Normal := Sylow.normal_of_subsingleton P
  have hNbot : N ≠ ⊥ := by
    intro h
    have : Nat.card N = 1 := by rw [h]; exact Subgroup.card_bot
    rw [hPcard] at this
    exact hp.one_lt.ne' this
  have : IsPretransitive N X := pretransitive_of_normal hp N hNbot
  have hcyc : IsCyclic N := isCyclic_of_prime_card hPcard
  have hc : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
    intro x hx y hy
    have := (IsCyclic.commGroup (α := N)).mul_comm ⟨x, hx⟩ ⟨y, hy⟩
    exact congrArg Subtype.val this
  -- `G / C(N)` embeds in the abelian group `Aut N`, and `C(N) = N`
  have : Group.IsSolvable N :=
    Group.isSolvable_of_comm (fun x y => Subtype.ext (hc _ x.2 _ y.2))
  have : Group.IsSolvable (MulAut N) :=
    Group.isSolvable_of_isSolvable_injective (f := (IsCyclic.mulAutMulEquiv N).toMonoidHom)
      (IsCyclic.mulAutMulEquiv N).injective
  refine Group.isSolvable_of_ker_le_range N.subtype (MulAut.conjNormal (H := N)) ?_
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hcg : ∀ n ∈ N, g * n = n * g := by
    intro n hn
    have := congrArg (fun φ : MulAut N => ((φ ⟨n, hn⟩ : N) : G)) hg
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at this
    rw [mul_inv_eq_iff_eq_mul] at this
    exact this
  obtain ⟨m, hm⟩ := exists_smul_eq N a (g • a)
  have hm' : (m : G) • a = g • a := hm
  have key : (m : G)⁻¹ * g = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro x
    obtain ⟨n, rfl⟩ := exists_smul_eq N a x
    rw [one_smul]
    change ((m : G)⁻¹ * g) • ((n : G) • a) = (n : G) • a
    rw [smul_smul, mul_assoc, hcg n n.2, ← mul_assoc, hc _ (N.inv_mem m.2) _ n.2, mul_assoc,
      mul_smul, mul_smul, ← hm', inv_smul_smul]
  rw [inv_mul_eq_one] at key
  exact ⟨m, key⟩

end PrimeDegree

/-- **Galois correspondence, in the form used here.** In a finite Galois extension, `x` is a
rational function of the quantities `S` iff every automorphism fixing `S` fixes `x`. -/
theorem mem_adjoin_iff_forall_fix {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsGalois K E] (S : Set E) (x : E) :
    x ∈ IntermediateField.adjoin K S ↔ ∀ g : E ≃ₐ[K] E, (∀ s ∈ S, g s = s) → g x = x := by
  constructor
  · intro hx g hg
    let H : Subgroup (E ≃ₐ[K] E) := fixingSubgroup (E ≃ₐ[K] E) S
    have hle : IntermediateField.adjoin K S ≤ IntermediateField.fixedField H := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro f hf
      exact (mem_fixingSubgroup_iff _).mp hf s hs
    exact (IntermediateField.mem_fixedField_iff H x).mp (hle hx) g
      ((mem_fixingSubgroup_iff _).mpr fun s hs => hg s hs)
  · intro h
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K S),
      IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    exact h g fun s hs => hg s (IntermediateField.subset_adjoin K S hs)

section Racines

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

private theorem factSplits (p : K[X]) : Fact ((p.map (algebraMap K Ω)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

attribute [local instance] factSplits

/-- The embedding of the abstract splitting field into `Ω`. -/
private noncomputable abbrev ι (p : K[X]) (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] :
    p.SplittingField →ₐ[K] Ω :=
  IsScalarTower.toAlgHom K p.SplittingField Ω

/-- The root in the splitting field corresponding to a root in `Ω`. -/
private noncomputable abbrev lift {p : K[X]} (x : p.rootSet Ω) : p.SplittingField :=
  ((Gal.rootsEquivRootsAux p Ω).symm x : p.rootSet p.SplittingField)

private lemma ι_lift {p : K[X]} (x : p.rootSet Ω) : ι p Ω (lift x) = x := by
  conv_rhs => rw [← (Gal.rootsEquivRootsAux p Ω).apply_symm_apply x]
  rfl

private lemma coe_smul {p : K[X]} (g : p.Gal) (x : p.rootSet Ω) :
    ((g • x : p.rootSet Ω) : Ω) = ι p Ω (g (lift x)) := rfl

private lemma smul_eq_iff {p : K[X]} (g : p.Gal) (x : p.rootSet Ω) :
    g • x = x ↔ g (lift x) = lift x := by
  rw [Subtype.ext_iff, coe_smul]
  conv_lhs => rhs; rw [← ι_lift x]
  exact (ι p Ω).injective.eq_iff

private lemma eq_one_of_forall_smul {p : K[X]} (g : p.Gal) (h : ∀ x : p.rootSet Ω, g • x = x) :
    g = 1 := by
  apply Gal.galActionHom_injective p Ω
  rw [map_one]
  ext x
  exact congrArg Subtype.val (h x)

private lemma mem_map_ι {p : K[X]} (S : Set p.SplittingField) (x : p.SplittingField) :
    ι p Ω x ∈ IntermediateField.adjoin K (ι p Ω '' S) ↔ x ∈ IntermediateField.adjoin K S := by
  rw [← IntermediateField.adjoin_map, IntermediateField.mem_map]
  exact ⟨fun ⟨y, hy, he⟩ => (ι p Ω).injective he ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- The value of a function of the roots, transported through an element of the group. -/
private lemma ι_aeval_lift (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (g : p.Gal) :
    ι p Ω (g (MvPolynomial.aeval (fun r => lift r) φ)) =
      MvPolynomial.aeval (fun r => ((Gal.galActionHom p Ω g r : p.rootSet Ω) : Ω)) φ := by
  rw [show g (MvPolynomial.aeval (fun r => lift r) φ) =
      g.toAlgHom (MvPolynomial.aeval (fun r => lift r) φ)
      from rfl, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  rfl

private lemma ι_aeval_lift_one (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) :
    ι p Ω (MvPolynomial.aeval (fun r => lift r) φ) =
      MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [ι_lift]

variable [CharZero K]

private theorem isGalois_splittingField (p : K[X]) : IsGalois K p.SplittingField := ⟨⟩

attribute [local instance] isGalois_splittingField

private lemma mem_adjoin_lift_iff {p : K[X]} (S : Set (p.rootSet Ω)) (x : p.rootSet Ω) :
    (x : Ω) ∈ IntermediateField.adjoin K ((↑) '' S) ↔
      ∀ g : p.Gal, (∀ s ∈ S, g • s = s) → g • x = x := by
  have hS : ((↑) '' S : Set Ω) = ι p Ω '' (lift '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun s _ => (ι_lift s).symm
  rw [hS, ← ι_lift x, mem_map_ι, mem_adjoin_iff_forall_fix]
  simp only [Set.forall_mem_image, smul_eq_iff]
  rfl

/-- `RationnellesDeDeux` says exactly that only the identity of the group fixes two roots. -/
theorem rationnellesDeDeux_iff (p : K[X]) :
    RationnellesDeDeux p Ω ↔
      ∀ g : p.Gal, ∀ a b : p.rootSet Ω, a ≠ b → g • a = a → g • b = b → g = 1 := by
  constructor
  · intro h g a b hab ha hb
    apply eq_one_of_forall_smul (Ω := Ω)
    intro x
    have hx := h a a.2 b b.2 (fun e => hab (Subtype.ext e)) x x.2
    have : ((↑) '' ({a, b} : Set (p.rootSet Ω)) : Set Ω) = {(a : Ω), (b : Ω)} :=
      Set.image_pair _ _ _
    rw [← this, mem_adjoin_lift_iff] at hx
    exact hx g (by simp [ha, hb])
  · intro h a ha b hb hab x hx
    have : ((↑) '' ({⟨a, ha⟩, ⟨b, hb⟩} : Set (p.rootSet Ω)) : Set Ω) = {a, b} :=
      Set.image_pair _ _ _
    rw [← this, show x = ((⟨x, hx⟩ : p.rootSet Ω) : Ω) from rfl, mem_adjoin_lift_iff]
    intro g hg
    rw [h g ⟨a, ha⟩ ⟨b, hb⟩ (fun e => hab (congrArg Subtype.val e)) (hg _ (by simp))
      (hg _ (by simp)), one_smul]

/-- **Théorème de la préface** (= Proposition VIII). An irreducible equation of prime degree is
soluble par radicaux iff all its roots are rational functions of any two of them. -/
theorem preface {p : K[X]} (hirr : Irreducible p) (hdeg : p.natDegree.Prime) :
    SolubleParRadicaux p Ω ↔ RationnellesDeDeux p Ω := by
  have hsep : p.Separable := hirr.separable
  have hcard : Nat.card (p.rootSet Ω) = p.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have : IsPretransitive p.Gal (p.rootSet Ω) := Gal.galAction_isPretransitive p Ω hirr
  have : FaithfulSMul p.Gal (p.rootSet Ω) :=
    ⟨fun h => Gal.galActionHom_injective p Ω (Equiv.ext h)⟩
  rw [soluble_iff_isSolvable, rationnellesDeDeux_iff]
  rw [← hcard] at hdeg
  constructor
  · intro hs g a b hab ha hb
    exact eq_one_of_fix_two hdeg g hab ha hb
  · intro H
    exact isSolvable_of_fix_two hdeg H

end Racines

/-!
## [memoire.preface_modulaires] Les équations modulaires

*(p. 34)*

> Les autres applications de la théorie sont elles-mêmes autant de théories particulières. … Elles sont en partie relatives aux équations modulaires de la théorie des fonctions elliptiques, que nous démontrons ne pouvoir se résoudre par radicaux.

**Lean reading.** Mathlib has no modular equations of elliptic functions, so the analytic part is
not formalized. The algebraic core, as Galois explains it in the letter to Chevalier, is that the
group of the modular equation of degree `q + 1` (`q` prime), after adjunction of a square root, is
`PSL(2, 𝔽_q)` acting on the `q + 1` points of the projective line, and that this group is not
solvable for `q ≥ 5`; by `soluble_iff_isSolvable` an equation with a non-solvable group is not
soluble par radicaux. What is proved is that core: `PSL(2, ZMod q)` is not solvable for every prime
`q ≥ 5` (it is perfect, by mathlib's `SL2Simple.PSL_commutator_eq_top`, and nontrivial). The
identification of the Galois group of the modular equation with `PSL(2, 𝔽_q)` is not formalized.
(For `q = 2, 3` the modular equations are solvable, so "ne pouvoir se résoudre" needs `q ≥ 5`,
which Galois states in the letter.) `modulaire_non_soluble` closes the gap between the group and the
equation as far as possible without modular functions: any equation whose group contains a subgroup
isomorphic to `PSL(2, 𝔽_q)`, `q ≥ 5` (e.g. the subgroup left after adjoining a square root), is
not soluble par radicaux. This uses only the necessity direction, so it does not depend on
`Radicaux.lean`.

**Status.** proved (reading)
-/

/-- `PSL(2, 𝔽_q)`, the group of the modular equation of degree `q + 1` after adjunction of a
square root, is not solvable for `q ≥ 5`. -/
theorem psl2_non_resoluble (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) :
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod q)) := by
  intro hs
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h4 : (2 : ZMod q) ^ 2 ≠ 1 := by
    intro h
    have h' : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hc := SL2Simple.PSL_commutator_eq_top (F := ZMod q) ⟨2, h2, h4⟩
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial
    (G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod q))
  rw [hc] at hlt
  exact lt_irrefl _ hlt

/-- An equation whose group contains a copy of `PSL(2, 𝔽_q)`, `q ≥ 5` prime (as the modular
equation of degree `q + 1` does, after adjunction of a square root), is not soluble par radicaux. -/
theorem modulaire_non_soluble {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (p : K[X])
    (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (H : Subgroup p.Gal)
    (e : H ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod q)) :
    ¬ SolubleParRadicaux p Ω := by
  intro h
  have := soluble_isSolvable p h
  exact psl2_non_resoluble q hq (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

/-!
## [memoire.def_reductible] Définition: équation réductible, irréductible

*(p. 34)*

> **Définitions.** Une équation est dite *réductible* quand elle admet des diviseurs rationnels; *irréductible* dans le cas contraire.

**Lean reading.** A *diviseur rationnel* of `p : K[X]` is a divisor in `K[X]` (rational coefficients,
in the sense of the next unit) of degree strictly between `0` and `deg p` (constants and associates
of `p` are not proper divisors). `Reductible p` says this literally, and
`reductible_iff_not_irreducible` shows that for a non-constant `p` it is the negation of mathlib's
`Irreducible p`, which is how "irréductible" is read throughout (`Basic.lean`).

**Status.** definition
-/

/-- **Réductible**: `p` has a rational divisor, i.e. a divisor in `K[X]` of degree strictly between
`0` and the degree of `p`. -/
def Reductible (p : K[X]) : Prop :=
  ∃ q : K[X], q ∣ p ∧ 0 < q.natDegree ∧ q.natDegree < p.natDegree

/-- For a non-constant equation, *irréductible* (no rational divisor) is mathlib's `Irreducible`. -/
theorem reductible_iff_not_irreducible {p : K[X]} (hp : 0 < p.natDegree) :
    Reductible p ↔ ¬ Irreducible p := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hpos : ∀ c : K[X], c ≠ 0 → ¬ IsUnit c → 0 < c.natDegree := by
    intro c hc hcu
    by_contra h
    apply hcu
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hc]
    simp only [Nat.cast_eq_zero]
    omega
  constructor
  · rintro ⟨q, ⟨r, rfl⟩, hq0, hqp⟩ hirr
    have hr0 : r ≠ 0 := fun h => hp0 (by simp [h])
    have hq0' : q ≠ 0 := fun h => hp0 (by simp [h])
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · exact absurd (natDegree_eq_zero_of_isUnit hu) hq0.ne'
    · rw [natDegree_mul hq0' hr0, natDegree_eq_zero_of_isUnit hu] at hqp
      omega
  · intro hirr
    have hnu : ¬ IsUnit p := fun hu => by rw [natDegree_eq_zero_of_isUnit hu] at hp; omega
    rw [irreducible_iff] at hirr
    push Not at hirr
    obtain ⟨a, b, rfl, ha, hb⟩ := hirr hnu
    have ha0 : a ≠ 0 := fun h => hp0 (by simp [h])
    have hb0 : b ≠ 0 := fun h => hp0 (by simp [h])
    refine ⟨a, dvd_mul_right a b, hpos a ha0 ha, ?_⟩
    rw [natDegree_mul ha0 hb0]
    have := hpos b hb0 hb
    omega

/-!
## [memoire.def_rationnel] Définition: rationnel

*(p. 34–35)*

> Il faut ici expliquer ce qu'on doit entendre par le mot *rationnel*, car il se représentera souvent. Quand l'équation a *tous* ses coefficients numériques et rationnels, cela veut dire simplement que l'équation peut se décomposer en facteurs qui aient leurs coefficients numériques et rationnels. Mais quand les coefficients d'une équation ne seront *pas tous* numériques et rationnels, alors il faudra entendre par diviseur rationnel un diviseur dont les coefficients s'exprimeraient en fonction rationnelle des coefficients de la proposée. Il y a plus: on pourra convenir de regarder comme rationnelle toute fonction rationnelle d'un certain nombre de quantités déterminées, supposées connues *a priori*. Par exemple, on pourra choisir une certaine racine d'un nombre entier, et regarder comme rationnelle toute fonction rationnelle de ce radical.

**Lean reading.** As fixed in `Basic.lean`: the rational quantities form the base field `K` (for
numerical rational coefficients, `K = ℚ`; otherwise `K` is the field generated by the coefficients
and the quantities supposed known), and a quantity `x ∈ Ω` is rational after the quantities `S` are
taken as known when `x ∈ K⟮S⟯` (`Rationnelle K S x`). A rational divisor of `p` is a divisor in
`K[X]` (previous unit). `rationnelle_empty` checks that with nothing adjoined the rational quantities
are exactly (the image of) `K`.

**Status.** definition
-/

/-- **Rationnel.** `x` is a rational function, with coefficients in the field `K` of the rational
quantities, of the quantities `S` taken as known. -/
def Rationnelle (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] (S : Set Ω) (x : Ω) :
    Prop :=
  x ∈ IntermediateField.adjoin K S

/-- With nothing adjoined, the rational quantities are those of `K`. -/
theorem rationnelle_empty {Ω : Type*} [Field Ω] [Algebra K Ω] (x : Ω) :
    Rationnelle K ∅ x ↔ x ∈ Set.range (algebraMap K Ω) := by
  rw [Rationnelle, IntermediateField.adjoin_empty, IntermediateField.mem_bot]

/-!
## [memoire.def_adjoindre] Définition: adjoindre

*(p. 35)*

> Lorsque nous conviendrons de regarder ainsi comme connues de certaines quantités, nous dirons que nous les *adjoignons* à l'équation qu'il s'agit de résoudre. Nous dirons que ces quantités sont *adjointes* à l'équation. Cela posé, nous appellerons *rationnelle* toute quantité qui s'exprimera en fonction rationnelle des coefficients de l'équation et d'un certain nombre de quantités *adjointes* à l'équation et convenues arbitrairement. Quand nous nous servirons d'équations auxiliaires, elles seront rationnelles, si leurs coefficients sont rationnels en notre sens.

**Lean reading.** Adjoining `S` replaces the field `K` of rational quantities by `K⟮S⟯`
(`IntermediateField.adjoin K S`); an auxiliary equation is rational when it lies in `K⟮S⟯[X]`.
This is why results about adjunction are stated for an arbitrary base field and then applied to the
bigger one (`Basic.lean`). The convention is coherent because successive adjunctions amount to one
adjunction: `rationnelle_adjoindre` shows that a quantity rational over `K⟮S⟯` after adjoining `T` is
exactly a quantity rational over `K` after adjoining `S ∪ T`.

**Status.** definition
-/

/-- Adjoining `S`, and then `T`, is adjoining `S ∪ T`. -/
theorem rationnelle_adjoindre {Ω : Type*} [Field Ω] [Algebra K Ω] (S T : Set Ω) (x : Ω) :
    Rationnelle (IntermediateField.adjoin K S) T x ↔ Rationnelle K (S ∪ T) x := by
  rw [Rationnelle, Rationnelle, ← IntermediateField.adjoin_adjoin_left,
    IntermediateField.mem_restrictScalars]

/-!
## [memoire.adjonction_reductible] L'adjonction peut rendre réductible une équation irréductible

*(p. 35)*

> On voit, au surplus, que les propriétés et les difficultés d'une équation peuvent être tout à fait différentes suivant les quantités qui lui sont adjointes. Par exemple, l'adjonction d'une quantité peut rendre réductible une équation irréductible.

**Lean reading.** An existence claim: there is an equation, irreducible over its field of rational
quantities, which becomes reducible over the field obtained by adjoining a suitable quantity.
`adjonction_reductible` gives the instance Galois has in mind (next unit): for a prime `n ≥ 3` and a
primitive `n`-th root of unity `ζ` in a field of characteristic zero, `(xⁿ - 1)/(x - 1)` is
irreducible over `ℚ` and reducible (`Reductible`, previous units) over `ℚ⟮ζ⟯`;
`adjonction_reductible_exemple` exhibits one
concretely in `ℂ` (`n = 3`, `ζ = e^{2πi/3}`).

**Status.** proved
-/

/-- The core of the cyclotomic example: adjoining an irrational element of `ℚ(ζ)` makes
`Φₙ` reducible (`n` prime). -/
private lemma cyclo_reductible {n : ℕ} [hn : Fact n.Prime] {Ω : Type*} [Field Ω] [CharZero Ω]
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) (η : Ω) (hη : η ∈ ℚ⟮ζ⟯)
    (hbot : η ∉ (⊥ : IntermediateField ℚ Ω)) :
    ¬ Irreducible ((cyclotomic n ℚ).map (algebraMap ℚ ℚ⟮η⟯)) := by
  intro hirr
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral hn.out.pos).tower_top
  obtain ⟨g, hgdeg, hg⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval ⟨η, hη⟩
  have hdeg : (cyclotomic n ℚ).natDegree = n - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hn.out]
  rw [IntermediateField.adjoin.powerBasis_dim, ← cyclotomic_eq_minpoly_rat hζ hn.out.pos,
    hdeg] at hgdeg
  have hηg : η = aeval ζ g := by
    have := congrArg (IntermediateField.val ℚ⟮ζ⟯) hg
    rw [← aeval_algHom_apply, IntermediateField.adjoin.powerBasis_gen] at this
    exact this
  set F := ℚ⟮η⟯
  set Q : F[X] := g.map (algebraMap ℚ F) - C (IntermediateField.AdjoinSimple.gen ℚ η) with hQ
  have hQroot : aeval ζ Q = 0 := by
    rw [hQ, map_sub, aeval_map_algebraMap, aeval_C,
      IntermediateField.AdjoinSimple.algebraMap_gen, hηg, sub_self]
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [hQ, sub_eq_zero] at h0
    have h1 : g.natDegree = 0 := by
      have := congrArg natDegree h0
      rwa [natDegree_map, natDegree_C] at this
    apply hbot
    rw [hηg, eq_C_of_natDegree_eq_zero h1, aeval_C]
    exact IntermediateField.algebraMap_mem _ _
  have hroot : aeval ζ ((cyclotomic n ℚ).map (algebraMap ℚ F)) = 0 := by
    rw [aeval_map_algebraMap, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact IsPrimitiveRoot.isRoot_cyclotomic hn.out.pos hζ
  have hmin : minpoly F ζ = (cyclotomic n ℚ).map (algebraMap ℚ F) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot ((cyclotomic.monic n ℚ).map _)).symm
  have hle : (minpoly F ζ).natDegree ≤ Q.natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F ζ hQroot) hQ0
  have hQdeg : Q.natDegree ≤ g.natDegree := by
    rw [hQ]
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_map, natDegree_C]
    simp
  rw [hmin, natDegree_map, hdeg] at hle
  omega

/-- Over any field, `(xⁿ - 1)/(x - 1)` (`n` prime) is reducible in the sense of `Reductible`
exactly when it is not irreducible. -/
private lemma reductible_cyclo_iff {n : ℕ} [hn : Fact n.Prime] (F : Type*) [Field F] [Algebra ℚ F] :
    Reductible ((cyclotomic n ℚ).map (algebraMap ℚ F)) ↔
      ¬ Irreducible ((cyclotomic n ℚ).map (algebraMap ℚ F)) := by
  apply reductible_iff_not_irreducible
  rw [natDegree_map, natDegree_cyclotomic, Nat.totient_prime hn.out]
  have := hn.out.two_le
  omega

/-- **L'adjonction peut rendre réductible une équation irréductible**: adjoining a primitive
`n`-th root of unity (`n ≥ 3` prime) makes `(xⁿ - 1)/(x - 1)` reducible. -/
theorem adjonction_reductible {n : ℕ} [hn : Fact n.Prime] (h3 : 3 ≤ n) {Ω : Type*} [Field Ω]
    [CharZero Ω] {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) :
    Irreducible (cyclotomic n ℚ) ∧ Reductible ((cyclotomic n ℚ).map (algebraMap ℚ ℚ⟮ζ⟯)) := by
  refine ⟨cyclotomic.irreducible_rat hn.out.pos, (reductible_cyclo_iff _).mpr
    (cyclo_reductible hζ ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ) ?_)⟩
  intro h
  rw [IntermediateField.mem_bot] at h
  obtain ⟨q, hq⟩ := h
  have := minpoly.eq_X_sub_C Ω q
  rw [hq, ← cyclotomic_eq_minpoly_rat hζ hn.out.pos] at this
  have := congrArg natDegree this
  rw [natDegree_cyclotomic, Nat.totient_prime hn.out, natDegree_X_sub_C] at this
  omega

/-- A concrete instance in `ℂ`: `x² + x + 1` becomes reducible when `e^{2πi/3}` is adjoined. -/
theorem adjonction_reductible_exemple :
    ∃ (P : ℚ[X]) (η : ℂ), Irreducible P ∧ Reductible (P.map (algebraMap ℚ ℚ⟮η⟯)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨_, _, adjonction_reductible le_rfl (Complex.isPrimitiveRoot_exp 3 (by norm_num))⟩

/-!
## [memoire.cyclotomique] L'équation (xⁿ − 1)/(x − 1) = 0

*(p. 35)*

> Ainsi, quand on adjoint à l'équation \[ \frac{x^{n} - 1}{x - 1} = 0, \] où $n$ est premier, une racine d'une des équations auxiliaires de M. Gauss, cette équation se décompose en facteurs et devient, par conséquent, réductible.

**Lean reading.** For `n` prime, `(xⁿ - 1)/(x - 1)` is the cyclotomic polynomial `Φₙ`
(`Φₙ · (x - 1) = xⁿ - 1`), irreducible over `ℚ`. Gauss's auxiliary equations (*Disquisitiones*,
§ 343 ff.) have rational coefficients and, as roots, the Gaussian periods: sums of powers of a
primitive root `ζ`, which lie in `ℚ(ζ)` and (for the auxiliary equations of degree `> 1`) are
irrational. The claim is proved for every such quantity: if `η ∈ ℚ⟮ζ⟯` is not rational, `Φₙ` is
not irreducible over `ℚ⟮η⟯`. (Proof: `η = g(ζ)` with `deg g < n - 1`, so `ζ` is a root of
`g(X) - η ∈ ℚ⟮η⟯[X]`, a nonzero polynomial of degree `< n - 1 = deg Φₙ`.) Reading "une racine d'une
des équations auxiliaires" as "an irrational element of `ℚ(ζ)`" is slightly more general than the
periods; for `n = 2` there is no auxiliary equation and the hypothesis is vacuous (`ℚ(ζ) = ℚ`).
"Se décompose en facteurs et devient réductible" is stated with `Reductible` (a divisor of degree
strictly between `0` and `n - 1`). `cyclotomique_periode` checks the hypothesis for an actual
Gaussian period: for `n ≥ 5`, the two-term period `ζ + ζ⁻¹` (a root of the auxiliary equation of
degree `(n - 1)/2`) is irrational, and adjoining it makes the equation reducible. (For `n = 3` this
period is `-1`, the trivial auxiliary equation.) That `ζ + ζ⁻¹` is a root of a rational equation of
degree `(n - 1)/2` is not formalized.

**Status.** proved (reading)
-/

/-- **The example of the cyclotomic equation.** For `n` prime, `(xⁿ - 1)/(x - 1) = Φₙ` is
irreducible over `ℚ`, and becomes reducible as soon as one adjoins an irrational quantity of
`ℚ(ζ)`, such as a root of one of Gauss's auxiliary equations. -/
theorem cyclotomique {n : ℕ} [hn : Fact n.Prime] {Ω : Type*} [Field Ω] [CharZero Ω] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ n) :
    cyclotomic n ℚ * (X - 1) = X ^ n - 1 ∧ Irreducible (cyclotomic n ℚ) ∧
      ∀ η ∈ ℚ⟮ζ⟯, η ∉ (⊥ : IntermediateField ℚ Ω) →
        Reductible ((cyclotomic n ℚ).map (algebraMap ℚ ℚ⟮η⟯)) :=
  ⟨cyclotomic_prime_mul_X_sub_one ℚ n, cyclotomic.irreducible_rat hn.out.pos,
    fun η hη hbot => (reductible_cyclo_iff _).mpr (cyclo_reductible hζ η hη hbot)⟩

/-- **A Gaussian period.** For `n ≥ 5` prime, the period `η = ζ + ζ⁻¹` of two terms (a root of
Gauss's auxiliary equation of degree `(n - 1)/2`) is irrational, so adjoining it makes
`(xⁿ - 1)/(x - 1)` reducible. -/
theorem cyclotomique_periode {n : ℕ} [hn : Fact n.Prime] (h5 : 5 ≤ n) {Ω : Type*} [Field Ω]
    [CharZero Ω] {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) :
    ζ + ζ⁻¹ ∉ (⊥ : IntermediateField ℚ Ω) ∧
      Reductible ((cyclotomic n ℚ).map (algebraMap ℚ ℚ⟮ζ + ζ⁻¹⟯)) := by
  have hmem : ζ + ζ⁻¹ ∈ ℚ⟮ζ⟯ :=
    add_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ)
      (inv_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ))
  have hbot : ζ + ζ⁻¹ ∉ (⊥ : IntermediateField ℚ Ω) := by
    intro h
    rw [IntermediateField.mem_bot] at h
    obtain ⟨q, hq⟩ := h
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.out.ne_zero
    set Q : ℚ[X] := C 1 * X ^ 2 + C (-q) * X + C 1 with hQ
    have hQdeg : Q.natDegree = 2 := natDegree_quadratic one_ne_zero
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hQdeg
      exact absurd hQdeg (by norm_num)
    have hQζ : aeval ζ Q = 0 := by
      simp only [hQ, map_add, map_mul, aeval_C, aeval_X, map_pow, map_one, map_neg, hq]
      field_simp
      ring
    have hle := natDegree_le_of_dvd (minpoly.dvd ℚ ζ hQζ) hQ0
    rw [← cyclotomic_eq_minpoly_rat hζ hn.out.pos, natDegree_cyclotomic,
      Nat.totient_prime hn.out, hQdeg] at hle
    omega
  exact ⟨hbot, (reductible_cyclo_iff _).mpr (cyclo_reductible hζ _ hmem hbot)⟩

/-!
## [memoire.def_substitution] Définition: substitution

*(p. 35)*

> Les substitutions sont le passage d'une permutation à l'autre. La permutation d'où l'on part pour indiquer les substitutions est toute arbitraire, quand il s'agit de fonctions; car il n'y a aucune raison pour que, dans une fonction de plusieurs lettres, une lettre occupe un rang plutôt qu'un autre. Cependant, comme on ne peut guère se former l'idée d'une substitution sans se former celle d'une permutation, nous ferons, dans le langage, un emploi fréquent des permutations, et nous ne considérerons les substitutions que comme le passage d'une permutation à une autre.

**Lean reading.** A *permutation* (arrangement) of the letters `X` is a bijection `α : ι ≃ X` from
the places `ι` to the letters: the letter `α i` stands in place `i`. The *substitution* leading from
the arrangement `α` to the arrangement `β` replaces, in every place, the letter of `α` by that of
`β`: it is the permutation `β ∘ α⁻¹` of the letters (`substitution α β : Equiv.Perm X`). This is
the sense in which `Basic.lean` reads both of Galois's words as elements of `Equiv.Perm` of the
roots. `substitution_comp` records that passing from `α` to `β` and then from `β` to `γ` is passing
from `α` to `γ`.

**Status.** definition
-/

/-- **Substitution**: the passage from the arrangement `α` of the letters to the arrangement `β`,
as a permutation of the letters. -/
def substitution {ι X : Type*} (α β : ι ≃ X) : Equiv.Perm X :=
  α.symm.trans β

/-- Passing from `α` to `β`, then from `β` to `γ`, is passing from `α` to `γ`. -/
theorem substitution_comp {ι X : Type*} (α β γ : ι ≃ X) :
    substitution β γ * substitution α β = substitution α γ := by
  ext x
  simp [substitution]

/-!
## [memoire.substitutions_produit] Un groupe de substitutions contient ST

*(p. 35–36)*

> Quand nous voudrons grouper des substitutions, nous les ferons toutes provenir d'une même permutation. Comme il s'agit toujours de questions où la disposition primitive des lettres n'influe en rien dans les groupes que nous considérerons, on devra avoir les mêmes substitutions, quelle que soit la permutation d'où l'on sera parti. Donc, si dans un pareil groupe on a les substitutions $S$ et $T$, on est sûr d'avoir la substitution $ST$.

**Lean reading.** A *groupe* in Galois's sense is a set `A` of arrangements; the substitutions it
gives from the starting arrangement `α ∈ A` are the `substitution α β`, `β ∈ A`. Galois's
hypothesis is that this set does not depend on the starting arrangement chosen in `A`; his
conclusion is that it is closed under composition. `substitutions_produit` proves exactly this
argument (for `S * T` and, since `S, T` are arbitrary, also for `T * S`, so the order in which
Galois composes does not matter). With the identity (`substitution α α`), finiteness gives a
subgroup; that is how the group of an equation is a `Subgroup` (`groupe` in `Basic.lean`).

**Status.** proved (reading)
-/

/-- The substitutions of the set of arrangements `A`, counted from the arrangement `α`. -/
def substitutionsDepuis {ι X : Type*} (A : Set (ι ≃ X)) (α : ι ≃ X) : Set (Equiv.Perm X) :=
  {s | ∃ β ∈ A, s = substitution α β}

/-- **Galois's argument**: if the substitutions of `A` do not depend on the starting arrangement,
they are closed under composition. -/
theorem substitutions_produit {ι X : Type*} (A : Set (ι ≃ X))
    (hA : ∀ α ∈ A, ∀ α' ∈ A, substitutionsDepuis A α = substitutionsDepuis A α')
    {α : ι ≃ X} (hα : α ∈ A) {S T : Equiv.Perm X} (hS : S ∈ substitutionsDepuis A α)
    (hT : T ∈ substitutionsDepuis A α) : S * T ∈ substitutionsDepuis A α := by
  obtain ⟨γ, hγ, rfl⟩ := hT
  rw [hA α hα γ hγ] at hS
  obtain ⟨δ, hδ, rfl⟩ := hS
  exact ⟨δ, hδ, substitution_comp α γ δ⟩

/-!
## [memoire.lemme1] Lemme I. (Principes)

*(p. 36)*

> Une équation irréductible ne peut avoir aucune racine commune avec une équation rationnelle, sans la diviser.

**Lean reading.** `p q : K[X]`, `p` irreducible, and a common root `x` in any field extension `L`
of `K`: then `p ∣ q`. No hypothesis on the characteristic is needed. Galois's proof (the gcd of `p`
and `q` is again rational and has the root `x`, so it is `p` up to a constant) is the proof of
`minpoly.dvd`, used here through `p = minpoly K x · lc(p)`. The case `q = 0` is included (`p ∣ 0`).

**Status.** proved
-/

/-- **Lemme I.** An irreducible polynomial with a root in common with a rational polynomial
divides it. -/
theorem lemme1 {L : Type*} [Field L] [Algebra K L] {p q : K[X]} (hp : Irreducible p) {x : L}
    (hpx : aeval x p = 0) (hqx : aeval x q = 0) : p ∣ q := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
  have h := minpoly.eq_of_irreducible hp hpx
  have hp' : p = minpoly K x * C p.leadingCoeff := by
    rw [← h, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]
  rw [hp']
  exact (IsUnit.mul_right_dvd (isUnit_C.mpr hlc.isUnit)).mpr (minpoly.dvd K x hqx)

/-!
## [memoire.lemme1_pgcd] Le plus grand commun diviseur est encore rationnel

*(p. 36)*

> Car le plus grand commun diviseur entre l'équation irréductible et l'autre équation sera encore rationnel; donc, etc.

**Lean reading.** Galois's proof of Lemma I. The claim used is that the greatest common divisor of
two rational equations is rational: computing it in a bigger field `L` (where the common root lives)
gives the same polynomial as computing it in `K[X]`, because Euclid's algorithm only uses rational
operations on the coefficients. `lemme1_pgcd` states this for any field homomorphism `K →+* L`
(mathlib's `Polynomial.gcd_map`). The rest of his argument ("donc, etc.": the gcd has the common
root, so it is a nonconstant divisor of the irreducible equation, hence equal to it up to a
constant) is the proof of `lemme1`.

**Status.** proved
-/

/-- **The gcd of two rational equations is rational**: Euclid's algorithm commutes with extending
the field. -/
theorem lemme1_pgcd {L : Type*} [Field L] [DecidableEq K] [DecidableEq L] (f : K →+* L)
    (p q : K[X]) :
    EuclideanDomain.gcd (p.map f) (q.map f) = (EuclideanDomain.gcd p q).map f :=
  gcd_map f

/-!
## [memoire.lemme2] Lemme II. (Principes)

*(p. 36)*

> Étant donnée une équation quelconque, qui n'a pas de racines égales, dont les racines sont $a$, $b$, $c$, \dots, on peut toujours former une fonction $V$ des racines, telle qu'aucune des valeurs que l'on obtient en permutant dans celle fonction les racines de toutes manières, ne soit égale à une autre.

**Lean reading.** The roots `a, b, c, …` are a family `r : ι → Ω` indexed by a finite type (with
multiplicity); "pas de racines égales" is `Function.Injective r`. A "fonction des racines" is a
polynomial `φ` in variables indexed by `ι` (with integer, hence rational, coefficients), and its
value after permuting the roots by `σ` is `φ(r ∘ σ)`; "aucune valeur n'est égale à une autre" is the
injectivity of `σ ↦ φ(r ∘ σ)` on all `n!` permutations. `Ω` is any field of characteristic zero.
`lemme2` proves the existence, and shows that Galois's hypothesis is necessary, so the statement is
an iff: if two roots coincide, the transposition exchanging them leaves every function unchanged.
The existence is obtained with Galois's own choice (next unit).

**Status.** proved
-/

/-- Galois's linear function: integer coefficients `A, B, C, …` such that the `n!` values of
`Aa + Bb + Cc + ⋯` are distinct. The coefficients are powers `tⁱ` of an integer `t` avoiding the
finitely many roots of the nonzero polynomials `∑ᵢ (r(σ i) - r(τ i)) Xⁱ`, `σ ≠ τ`. -/
private lemma exists_lineaire {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*} [Fintype ι]
    (r : ι → Ω) (hr : Function.Injective r) :
    ∃ c : ι → ℤ, Function.Injective fun σ : Equiv.Perm ι => ∑ i, (c i : Ω) * r (σ i) := by
  classical
  let e := Fintype.equivFin ι
  let P : Equiv.Perm ι → Equiv.Perm ι → Polynomial Ω := fun σ τ =>
    ∑ i, C (r (σ i) - r (τ i)) * X ^ (e i : ℕ)
  have hP : ∀ σ τ, σ ≠ τ → P σ τ ≠ 0 := by
    intro σ τ hne h0
    obtain ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ τ i := by
      by_contra h
      push Not at h
      exact hne (Equiv.ext h)
    have h1 := congrArg (fun q => q.coeff (e i₀ : ℕ)) h0
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
    rw [Finset.sum_eq_single i₀ (fun j _ hj => ite_eq_right fun h => hj (e.injective (Fin.ext h)).symm)
      (fun h => absurd (Finset.mem_univ _) h)] at h1
    simp only [↓reduceIte] at h1
    exact hi₀ (hr (sub_eq_zero.mp h1))
  let B : Set Ω :=
    ⋃ q : {q : Equiv.Perm ι × Equiv.Perm ι // q.1 ≠ q.2}, {x | IsRoot (P q.1.1 q.1.2) x}
  have hB : B.Finite :=
    Set.finite_iUnion fun q => Polynomial.finite_setOfPred_isRoot (hP _ _ q.2)
  have hinf : (Set.range (Nat.cast : ℕ → Ω)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (hinf.sdiff hB).nonempty
  refine ⟨fun i => (t : ℤ) ^ (e i : ℕ), fun σ τ h => ?_⟩
  by_contra hne
  apply ht
  refine Set.mem_iUnion.mpr ⟨⟨(σ, τ), hne⟩, ?_⟩
  simp only [Set.mem_ofPred_eq, IsRoot.def, P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have h' : ∑ i, (((t : ℤ) ^ (e i : ℕ) : ℤ) : Ω) * r (σ i) =
      ∑ i, (((t : ℤ) ^ (e i : ℕ) : ℤ) : Ω) * r (τ i) := h
  push_cast at h'
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Lemme II.** For a finite family of roots `r`, there is a function `V = φ(r)` of the roots
whose values under all permutations of the roots are distinct, if and only if the roots are
distinct ("pas de racines égales"). -/
theorem lemme2 {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*} [Fintype ι] (r : ι → Ω) :
    (∃ φ : MvPolynomial ι ℤ,
      Function.Injective fun σ : Equiv.Perm ι => MvPolynomial.aeval (fun i => r (σ i)) φ) ↔
      Function.Injective r := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ i j hij
    by_contra hne
    have hsw : Equiv.swap i j = 1 := by
      apply hφ
      show MvPolynomial.aeval (fun k => r (Equiv.swap i j k)) φ =
        MvPolynomial.aeval (fun k => r ((1 : Equiv.Perm ι) k)) φ
      congr 2
      funext k
      rcases eq_or_ne k i with rfl | hki
      · rw [Equiv.swap_apply_left, ← hij]
        rfl
      · rcases eq_or_ne k j with rfl | hkj
        · rw [Equiv.swap_apply_right, hij]
          rfl
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          rfl
    have h2 := congrArg (fun σ : Equiv.Perm ι => σ i) hsw
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h2
    exact hne h2.symm
  · intro hr
    obtain ⟨c, hc⟩ := exists_lineaire r hr
    refine ⟨∑ i, MvPolynomial.C (c i) * MvPolynomial.X i, fun σ τ h => hc ?_⟩
    simpa [map_sum] using h

/-!
## [memoire.lemme2_exemple] Le choix V = Aa + Bb + Cc + …

*(p. 36)*

> Par exemple, on peut prendre \[ V = Aa + Bb + Cc + \dots, \] $A$, $B$, $C$ étant des nombres entiers convenablement choisis.

**Lean reading.** For distinct roots `r : ι → Ω` (characteristic zero), there are integers
`c : ι → ℤ` such that the `n!` values `∑ᵢ c(i) · r(σ i)` are pairwise distinct. Galois does not
say how to choose the integers; the proof takes `c(i) = tⁱ` for an integer `t` that is not a root of
any of the finitely many nonzero polynomials `∑ᵢ (r(σ i) - r(τ i)) Xⁱ` (`σ ≠ τ`).

**Status.** proved
-/

/-- **`V = Aa + Bb + Cc + ⋯` with integers `A, B, C, …`**: suitable integer coefficients make the
values under all permutations of the (distinct) roots pairwise distinct. -/
theorem lemme2_exemple {Ω : Type*} [Field Ω] [CharZero Ω] {ι : Type*} [Fintype ι] (r : ι → Ω)
    (hr : Function.Injective r) :
    ∃ c : ι → ℤ, Function.Injective fun σ : Equiv.Perm ι => ∑ i, (c i : Ω) * r (σ i) :=
  exists_lineaire r hr

section Racines2

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero K]

attribute [local instance] factSplits isGalois_splittingField

/-!
## [memoire.lemme3] Lemme III. (Principes)

*(p. 36)*

> La fonction $V$ étant choisie comme il est indiqué dans l'article précèdent, elle jouira de cette propriété, que toutes les racines de l'équation proposée s'exprimeront rationnellement en fonction de $V$.

**Lean reading.** `p : K[X]` (characteristic zero, roots in `Ω` algebraically closed), its distinct
roots `p.rootSet Ω`, and a function of the roots `V = φ(roots)` with `φ` a polynomial over `K` whose
values under the permutations of the roots are pairwise distinct (Lemma II). Conclusion: every root
lies in `K⟮V⟯` (`lemme3`); `lemme3_lineaire` is the case of Galois's linear `V = ∑ cᵣ r` with
integer coefficients. The proof is not Galois's elimination argument (the common root of `F(V, X)`
and the proposed equation) but the Galois correspondence in the splitting field: an automorphism
fixing `V` permutes the roots by a permutation `π` with `φ(roots ∘ π) = φ(roots)`, hence `π = 1`.
Galois's argument is correct; it uses the theorem on symmetric functions (to write the product
`∏ [V - φ(a, σ(b), σ(c), …)]` as `F(V, a)`) and the distinctness of the values (so that `a` is the
only common root, and the gcd is linear in `X`).

**Status.** proved
-/

/-- **Lemme III.** If the values of `V = φ(roots)` under all permutations of the roots are
distinct, every root is a rational function of `V`. -/
theorem lemme3 (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K)
    (hφ : Function.Injective fun σ : Equiv.Perm (p.rootSet Ω) =>
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ) :
    ∀ x ∈ p.rootSet Ω, x ∈ K⟮MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ⟯ := by
  intro x hx
  rw [← ι_aeval_lift_one, ← Set.image_singleton,
    show x = ι p Ω (lift (⟨x, hx⟩ : p.rootSet Ω)) from (ι_lift (⟨x, hx⟩ : p.rootSet Ω)).symm, mem_map_ι,
    mem_adjoin_iff_forall_fix]
  suffices key : ∀ g : p.Gal, g (MvPolynomial.aeval (fun r => lift r) φ) =
      MvPolynomial.aeval (fun r => lift r) φ → g (lift ⟨x, hx⟩) = lift ⟨x, hx⟩ from
    fun g hg => key g (hg _ (Set.mem_singleton _))
  intro g hg
  have hg1 : Gal.galActionHom p Ω g = 1 := by
    apply hφ
    simp only
    rw [← ι_aeval_lift, hg, ι_aeval_lift_one]
    rfl
  rw [← smul_eq_iff]
  exact congrArg (fun π : Equiv.Perm (p.rootSet Ω) => π ⟨x, hx⟩) hg1

/-- **Lemme III for Galois's `V = Aa + Bb + Cc + ⋯`.** -/
theorem lemme3_lineaire (p : K[X]) (c : p.rootSet Ω → ℤ)
    (hc : Function.Injective fun σ : Equiv.Perm (p.rootSet Ω) =>
      ∑ r, (c r : Ω) * ((σ r : p.rootSet Ω) : Ω)) :
    ∀ x ∈ p.rootSet Ω, x ∈ K⟮∑ r : p.rootSet Ω, (c r : Ω) * (r : Ω)⟯ := by
  have key : ∀ f : p.rootSet Ω → Ω,
      MvPolynomial.aeval f (∑ r, MvPolynomial.C (c r : K) * MvPolynomial.X r) =
        ∑ r, (c r : Ω) * f r := by
    intro f
    simp [map_sum]
  have h := lemme3 p (∑ r, MvPolynomial.C (c r : K) * MvPolynomial.X r) (by
    intro σ τ hστ
    apply hc
    simp only at hστ ⊢
    rwa [key, key] at hστ)
  simpa only [key] using h

omit [CharZero K] in
/-- The conjugates of `V₀ = φ(roots)` in `Ω` are its images under the group. -/
private lemma exists_gal_of_conj (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) {V' : Ω}
    (hV' : V' ∈ (minpoly K (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ)).rootSet Ω) :
    ∃ g : p.Gal, V' = ι p Ω (g (MvPolynomial.aeval (fun r => lift r) φ)) := by
  set V₀ := MvPolynomial.aeval (fun r => lift r) φ with hV₀
  rw [← ι_aeval_lift_one, minpoly.algHom_eq (ι p Ω) (ι p Ω).injective, mem_rootSet] at hV'
  have hint : IsIntegral K V₀ := Algebra.IsIntegral.isIntegral V₀
  have hsplit := Normal.splits (inferInstance : Normal K p.SplittingField) V₀
  have hroot : (((minpoly K V₀).map (algebraMap K p.SplittingField)).map
      (algebraMap p.SplittingField Ω)).IsRoot V' := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, IsRoot.def, eval_map_algebraMap]
    exact hV'.2
  obtain ⟨W₀, hW₀⟩ :=
    hsplit.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero hint)) hroot
  have hmin : minpoly K W₀ = minpoly K V₀ := by
    have h1 : minpoly K V' = minpoly K V₀ :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hV'.2
        (minpoly.monic hint)).symm
    rw [← h1, ← hW₀]
    exact (minpoly.algHom_eq (ι p Ω) (ι p Ω).injective W₀).symm
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField).mp hmin
  exact ⟨g, by rw [← hW₀, ← hg]; rfl⟩

/-- The values of `V` under the permutations of the roots are rational functions of each other. -/
private lemma mem_adjoin_valeur (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K)
    (hφ : Function.Injective fun σ : Equiv.Perm (p.rootSet Ω) =>
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ)
    (σ τ : Equiv.Perm (p.rootSet Ω)) :
    MvPolynomial.aeval (fun r => ((τ r : p.rootSet Ω) : Ω)) φ ∈
      K⟮MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ⟯ := by
  have e : ∀ ρ : Equiv.Perm (p.rootSet Ω),
      MvPolynomial.aeval (fun r => ((ρ r : p.rootSet Ω) : Ω)) (MvPolynomial.rename σ φ) =
        MvPolynomial.aeval (fun r => (((ρ * σ) r : p.rootSet Ω) : Ω)) φ := by
    intro ρ
    rw [MvPolynomial.aeval_rename]
    rfl
  have hφσ : Function.Injective fun ρ : Equiv.Perm (p.rootSet Ω) =>
      MvPolynomial.aeval (fun r => ((ρ r : p.rootSet Ω) : Ω)) (MvPolynomial.rename σ φ) := by
    intro ρ ρ' h
    simp only [e] at h
    exact mul_right_cancel (hφ h)
  have hroots := lemme3 p (MvPolynomial.rename σ φ) hφσ
  have e1 : MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) (MvPolynomial.rename σ φ) =
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ := by
    rw [MvPolynomial.aeval_rename]
    rfl
  rw [e1] at hroots
  set F := K⟮MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ⟯
  have : MvPolynomial.aeval (fun r => ((τ r : p.rootSet Ω) : Ω)) φ =
      F.val (MvPolynomial.aeval (fun r => (⟨_, hroots _ (τ r).2⟩ : F)) φ) := by
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [this]
  exact Subtype.mem _

/-!
## [memoire.lemme3_preuve] La démonstration du Lemme III: F(V, a) = 0 et la solution commune

*(p. 36–37)*

> Multiplions entre elles toutes les équations semblables, que l'on obtient en permutant dans celles-ci toutes les lettres, la première seulement restant fixe; il viendra une expression suivante: … symétrique en $b$, $c$, $d$, \dots, laquelle pourra, par conséquent, s'écrire en fonction de $a$. Nous aurons donc une équation de la forme \[ F(V, a) = 0. \] Or je dis que de là on peut tirer la valeur de $a$. Il suffit pour cela de chercher la solution commune à cette équation et à la proposée. Cette solution est la seule commune, car on ne peut avoir, par exemple, \[ F(V, b) = 0, \] … sans quoi l'une des fonctions $\phi(a, \dots)$ serait égale à l'une des fonctions $\phi(b, \dots)$; ce qui est contre l'hypothèse.

**Lean reading.** The two results Galois states inside his proof of Lemma III. Fix the first letter
`a₀` among the roots of `p` (characteristic zero, `Ω` algebraically closed). For a root `x`,
`produitF p φ a₀ x` is the product of the `Y - φ(σ(roots))` over the permutations `σ` with
`σ a₀ = x`; for `x = a₀` this is Galois's product over the permutations of the letters other than
the first. (1) "Symétrique en `b, c, d, …`, … s'écrire en fonction de `a`" (`lemme3_F_rationnel`):
there are polynomials `c_k ∈ K[X]`, the same for every root, with `c_k(x)` the coefficient of `Yᵏ`
in the product for `x`. So one polynomial `F(Y, X) = ∑ c_k(X) Yᵏ` with rational coefficients has
the product for `x` as its value at `X = x`, as Galois's notation `F(V, a)`, `F(V, b)` presupposes.
(2) "Cette solution est la seule commune" (`lemme3_seule_commune`): if the values of `V` under all
permutations are distinct, then among the roots `x` of `p`, `F(V, x) = 0` holds only for `x = a₀`,
for the reason Galois gives (otherwise `φ(a, …) = φ(b, …)`). Galois deduces (1) from the theorem on
symmetric functions. The proof here instead interpolates the coefficients at the roots (Lagrange)
and checks that the interpolating polynomials are fixed by the Galois group of the splitting field.
The conclusion "Il suit de là que `a` s'exprime en fonction rationnelle de `V`" (the gcd of
`F(V, X)` and `p` is `X - a`, by (2) and the separability of `p`) is `lemme3`. The garbled phrase
"cette équation ayant un facteur commun avec l'équation semblable" is read as part of the argument
for (2).

**Status.** proved (reading)
-/

omit [CharZero K] in
private lemma lift_smul {p : K[X]} (g : p.Gal) (x : p.rootSet Ω) : g (lift x) = lift (g • x) := by
  exact (ι p Ω).injective ((coe_smul g x).symm.trans (ι_lift (g • x)).symm)

omit [CharZero K] in
private lemma lift_injective {p : K[X]} :
    Function.Injective (fun x : p.rootSet Ω => lift x) := by
  intro x y h
  have := congrArg (ι p Ω) h
  simp only [ι_lift] at this
  exact Subtype.ext this

omit [CharZero K] in
private lemma ι_aeval_perm (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K)
    (σ : Equiv.Perm (p.rootSet Ω)) :
    ι p Ω (MvPolynomial.aeval (fun r => lift (σ r)) φ) =
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [ι_lift]

omit [CharZero K] in
private lemma gal_aeval_perm (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (g : p.Gal)
    (σ : Equiv.Perm (p.rootSet Ω)) :
    g (MvPolynomial.aeval (fun r => lift (σ r)) φ) =
      MvPolynomial.aeval (fun r => lift ((Gal.galActionHom p Ω g * σ) r)) φ := by
  rw [show g (MvPolynomial.aeval (fun r => lift (σ r)) φ) =
      g.toAlgHom (MvPolynomial.aeval (fun r => lift (σ r)) φ) from rfl,
    MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f φ) (funext fun r => lift_smul g (σ r))

/-- A polynomial over the splitting field fixed by the whole group has rational coefficients. -/
private lemma lifts_of_fixed {p : K[X]} (f : p.SplittingField[X])
    (h : ∀ g : p.Gal, f.map (g : p.SplittingField →+* p.SplittingField) = f) :
    ∃ d : K[X], d.map (algebraMap K p.SplittingField) = f := by
  have : f ∈ lifts (algebraMap K p.SplittingField) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [← IntermediateField.mem_bot, IsGalois.mem_bot_iff_fixed]
    intro g
    have := congrArg (fun q => q.coeff n) (h g)
    simp only [coeff_map] at this
    exact this
  exact (mem_lifts f).mp this

open Classical in
/-- Galois's `F(Y, x)`, for a root `x`: the product of the factors `Y - φ(σ(a, b, c, …))` over the
permutations `σ` of the roots that put `x` in the place of the first letter `a₀`. For `x = a₀` it is
the product over the permutations of all the letters but the first, `F(V, a)` in Galois's notation;
for another root `b` it is the "équation semblable" `F(V, b)`. -/
noncomputable def produitF (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (a₀ x : p.rootSet Ω) :
    Polynomial Ω :=
  ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (p.rootSet Ω) => σ a₀ = x),
    (X - C (MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ))

open Classical in
/-- The same product, computed in the splitting field. -/
private noncomputable def produitL (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K)
    (a₀ x : p.rootSet Ω) : p.SplittingField[X] :=
  ∏ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (p.rootSet Ω) => σ a₀ = x),
    (X - C (MvPolynomial.aeval (fun r => lift (σ r)) φ))

omit [CharZero K] in
private lemma map_produitL (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (a₀ x : p.rootSet Ω) :
    (produitL p φ a₀ x).map (ι p Ω : p.SplittingField →+* Ω) = produitF p φ a₀ x := by
  simp only [produitL, produitF, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_congr rfl fun σ _ => ?_
  congr 2
  exact ι_aeval_perm p φ σ

omit [CharZero K] in
private lemma gal_produitL (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (a₀ x : p.rootSet Ω)
    (g : p.Gal) :
    (produitL p φ a₀ x).map (g : p.SplittingField →+* p.SplittingField) =
      produitL p φ a₀ (g • x) := by
  classical
  simp only [produitL, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  set π := Gal.galActionHom p Ω g
  refine Finset.prod_nbij' (fun σ => π * σ) (fun τ => π⁻¹ * τ) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.mul_apply, hσ]
    rfl
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [Equiv.Perm.mul_apply, hτ]
    show π⁻¹ (π x) = x
    exact π.symm_apply_apply x
  · intro σ _
    simp
  · intro τ _
    simp
  · intro σ _
    congr 2
    exact gal_aeval_perm p φ g σ

/-- The coefficients of `F(Y, x)` are polynomials in `x`, the same for every root `x`. -/
private lemma coeff_produitL (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (a₀ : p.rootSet Ω)
    (k : ℕ) : ∃ d : K[X], ∀ x : p.rootSet Ω, aeval (lift x) d = (produitL p φ a₀ x).coeff k := by
  classical
  have hinj : Set.InjOn (fun x : p.rootSet Ω => lift x) (Finset.univ : Finset (p.rootSet Ω)) :=
    fun x _ y _ h => lift_injective h
  set c := Lagrange.interpolate (Finset.univ : Finset (p.rootSet Ω)) (fun x => lift x)
    (fun x => (produitL p φ a₀ x).coeff k) with hc
  have heval : ∀ x : p.rootSet Ω, c.eval (lift x) = (produitL p φ a₀ x).coeff k := fun x =>
    Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ x)
  have hfix : ∀ g : p.Gal, c.map (g : p.SplittingField →+* p.SplittingField) = c := by
    intro g
    conv_rhs => rw [hc]
    apply Lagrange.eq_interpolate_of_eval_eq _ hinj
    · rw [degree_map]
      exact Lagrange.degree_interpolate_lt _ hinj
    · intro x _
      have hx : lift x = (g : p.SplittingField →+* p.SplittingField) (lift (g⁻¹ • x)) := by
        change lift x = g (lift (g⁻¹ • x))
        rw [lift_smul, smul_inv_smul]
      rw [hx, eval_map, eval₂_at_apply, heval, ← coeff_map, gal_produitL, smul_inv_smul]
  obtain ⟨d, hd⟩ := lifts_of_fixed c hfix
  refine ⟨d, fun x => ?_⟩
  rw [aeval_def, ← eval_map, hd, heval]

omit [CharZero K] [IsAlgClosed Ω] in
private lemma eval_produitF (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (a₀ x : p.rootSet Ω)
    (y : Ω) : (produitF p φ a₀ x).eval y = 0 ↔
      ∃ σ : Equiv.Perm (p.rootSet Ω), σ a₀ = x ∧
        y = MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ := by
  classical
  simp only [produitF, eval_prod, eval_sub, eval_X, eval_C]
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]

/-- **`F(V, a)` is a rational function of `a`**: the coefficients of Galois's product for the root
`x` are given by polynomials `c_k ∈ K[X]` evaluated at `x`, the same for every root. -/
theorem lemme3_F_rationnel (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (a₀ : p.rootSet Ω) :
    ∃ c : ℕ → K[X], ∀ (k : ℕ) (x : p.rootSet Ω),
      aeval (x : Ω) (c k) = (produitF p φ a₀ x).coeff k := by
  choose d hd using fun k => coeff_produitL p φ a₀ k
  refine ⟨d, fun k x => ?_⟩
  conv_lhs => rw [← ι_lift x, aeval_algHom_apply, hd]
  rw [← map_produitL, coeff_map]
  rfl

omit [CharZero K] [IsAlgClosed Ω] in
/-- **The only common solution**: if the values of `V` under all permutations are distinct, then
`F(V, x) = 0` for a root `x` of the proposed equation only when `x` is the first letter `a₀`. -/
theorem lemme3_seule_commune (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K)
    (hφ : Function.Injective fun σ : Equiv.Perm (p.rootSet Ω) =>
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ)
    (a₀ x : p.rootSet Ω) :
    (produitF p φ a₀ x).eval (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ) = 0 ↔
      x = a₀ := by
  rw [eval_produitF]
  constructor
  · rintro ⟨σ, hσ, hV⟩
    have h1 : σ = 1 := hφ hV.symm
    rw [← hσ, h1]
    rfl
  · rintro rfl
    exact ⟨1, rfl, rfl⟩

/-!
## [memoire.lemme3_note] Note de Galois: l'équation auxiliaire en V

*(p. 37)*

> Il est remarquable que de cette proposition on peut conclure que toute équation dépend d'une équation auxiliaire telle, que toutes les racines de cette nouvelle équation soient des fonctions rationnelles les unes des autres: car l'équation auxiliaire en $V$ est dans ce cas.

**Lean reading.** The footnote is unsigned, hence Galois's own. "L'équation auxiliaire en `V`" is
read as the irreducible equation of `V`, `minpoly K V` (the one Lemma IV and Proposition I use); "toute
équation dépend" of it means that all roots of `p` are rational functions of `V`. The claim: for
every `p : K[X]` there is such a `V` (`lemme3_note`), all of whose conjugates are rational functions
of each other: `V'' ∈ K⟮V'⟯` for any two roots `V', V''` of `minpoly K V`, i.e. the auxiliary
equation is normal. The same holds for the full resolvent `∏_σ (X - V_σ)`: `lemme3_note_valeurs`
shows `V_τ ∈ K⟮V_σ⟯` for all permutations `σ, τ`. Galois's further remark that this property does
not make an equation easier to solve is an opinion, not formalized.

**Status.** proved (reading)
-/

/-- The values of a Galois resolvent under all permutations are rational functions of each other
(roots of the full resolvent `∏_σ (X - V_σ)`). -/
theorem lemme3_note_valeurs (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K)
    (hφ : Function.Injective fun σ : Equiv.Perm (p.rootSet Ω) =>
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ)
    (σ τ : Equiv.Perm (p.rootSet Ω)) :
    MvPolynomial.aeval (fun r => ((τ r : p.rootSet Ω) : Ω)) φ ∈
      K⟮MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ⟯ :=
  mem_adjoin_valeur p φ hφ σ τ

/-- **Galois's footnote.** Every equation depends on an auxiliary irreducible equation (the one
satisfied by `V`) all of whose roots are rational functions of each other. -/
theorem lemme3_note (p : K[X]) :
    ∃ V : Ω, (∀ x ∈ p.rootSet Ω, x ∈ K⟮V⟯) ∧
      ∀ V' ∈ (minpoly K V).rootSet Ω, ∀ V'' ∈ (minpoly K V).rootSet Ω, V'' ∈ K⟮V'⟯ := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨c, hc⟩ := exists_lineaire (fun r : p.rootSet Ω => (r : Ω)) Subtype.val_injective
  set φ : MvPolynomial (p.rootSet Ω) K := ∑ r, MvPolynomial.C (c r : K) * MvPolynomial.X r
  have key : ∀ f : p.rootSet Ω → Ω, MvPolynomial.aeval f φ = ∑ r, (c r : Ω) * f r := by
    intro f
    simp [φ, map_sum]
  have hφ : Function.Injective fun σ : Equiv.Perm (p.rootSet Ω) =>
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ := by
    intro σ τ h
    apply hc
    simp only at h ⊢
    rwa [key, key] at h
  refine ⟨MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ, lemme3 p φ hφ, ?_⟩
  intro V' hV' V'' hV''
  obtain ⟨g, rfl⟩ := exists_gal_of_conj p φ hV'
  obtain ⟨g', rfl⟩ := exists_gal_of_conj p φ hV''
  rw [ι_aeval_lift, ι_aeval_lift]
  exact mem_adjoin_valeur p φ hφ _ _

/-!
## [memoire.lemme3_note_curieuse] Note de Galois: la remarque est purement curieuse

*(p. 37)*

> Au surplus, cette remarque est purement curieuse. En effet, une équation qui a cette propriété n'est pas, en général, plus facile à résoudre qu'une autre.

**Lean reading.** The second half of Galois's footnote. Read as: the auxiliary equation in `V`,
whose roots are rational functions of each other (previous unit), is exactly as hard to solve by
radicals as the proposed equation. `lemme3_note_curieuse`: for Galois's `V = φ(roots)` (distinct
values under all permutations), `minpoly K V` is soluble par radicaux if and only if `p` is. So the
property of the auxiliary equation brings nothing for solvability. Combined with any equation that is
not soluble par radicaux (e.g. one whose group contains `PSL(2, 𝔽_q)`, `modulaire_non_soluble`), this
gives normal equations that are not soluble, which is what "pas, en général, plus facile" asserts.
No concrete such equation over `ℚ` is constructed here. The proof does not use `Radicaux.lean`:
the roots of `p` lie in `K⟮V⟯`, and every conjugate of `V` is a polynomial in the roots of `p`.

**Status.** proved (reading)
-/

/-- **"Cette remarque est purement curieuse"**: the auxiliary equation in `V`, all of whose roots
are rational functions of each other, is soluble par radicaux exactly when the proposed equation
is. -/
theorem lemme3_note_curieuse (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K)
    (hφ : Function.Injective fun σ : Equiv.Perm (p.rootSet Ω) =>
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ) :
    SolubleParRadicaux (minpoly K (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ)) Ω ↔
      SolubleParRadicaux p Ω := by
  have hint : IsIntegral K (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ) := by
    rw [← ι_aeval_lift_one]
    exact (Algebra.IsIntegral.isIntegral _).map (ι p Ω)
  constructor
  · intro h x hx
    have hV : MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ ∈ solvableByRad K Ω :=
      h _ (by rw [mem_rootSet]; exact ⟨minpoly.ne_zero hint, minpoly.aeval K _⟩)
    exact (IntermediateField.adjoin_simple_le_iff.mpr hV) (lemme3 p φ hφ x hx)
  · intro h V' hV'
    obtain ⟨g, rfl⟩ := exists_gal_of_conj p φ hV'
    rw [ι_aeval_lift]
    have : MvPolynomial.aeval (fun r => ((Gal.galActionHom p Ω g r : p.rootSet Ω) : Ω)) φ =
        (solvableByRad K Ω).val (MvPolynomial.aeval
          (fun r => (⟨_, h _ (Gal.galActionHom p Ω g r).2⟩ : solvableByRad K Ω)) φ) := by
      rw [MvPolynomial.comp_aeval_apply]
      rfl
    rw [this]
    exact Subtype.mem _

end Racines2

/-!
## [memoire.lemme4] Lemme IV (Principes)

*(p. 37)*

> Supposons que l'on ait formé l'équation en $V$, et que l'on ait pris l'un de ses facteurs irréductibles, en sorte que $V$ soit racine d'une équation irréductible. Soient $V$, $V'$, $V”$, \dots\ les racines de cette équation irréductible. Si $a = f(V)$ est une des racines de la proposée, $f(V')$ de même sera une racine de la proposée.

**Lean reading.** `V` is algebraic over `K` (in any field `L ⊇ K`), its irreducible equation is
`minpoly K V`, and `V'` is another root of it. `f` is a rational function, written `g/h` with
`g, h ∈ K[X]` and `h(V) ≠ 0`; `a = g(V)/h(V)` is a root of the proposed equation `P ∈ K[X]`.
Conclusion: `h(V') ≠ 0`, so `f(V')` is defined, and `f(V')` is again a root of `P` (`lemme4`). This
holds for every algebraic `V`, not only for Galois's `V` of Lemma II: the proof is the `K`-embedding
`K⟮V⟯ → L` sending `V` to `V'`. Galois's own proof goes through the special `V` (next two units);
its last step ("de même il résultera … `b = f(V')`") tacitly assumes that the elimination that gave
`a = f(V)` from `F(V, a) = 0` can be repeated verbatim with `V'` (no denominator vanishes at `V'`),
which is precisely what the embedding argument justifies.

**Status.** proved
-/

/-- **Lemme IV.** If `a = f(V)` is a root of `P`, and `V'` is a conjugate of `V`, then `f(V')` is
defined and is again a root of `P`. -/
theorem lemme4 {L : Type*} [Field L] [Algebra K L] {V : L} (hV : IsIntegral K V) {V' : L}
    (hV' : aeval V' (minpoly K V) = 0) (P g h : K[X]) (hh : aeval V h ≠ 0)
    (ha : aeval (aeval V g / aeval V h) P = 0) :
    aeval V' h ≠ 0 ∧ aeval (aeval V' g / aeval V' h) P = 0 := by
  let φ : K⟮V⟯ →ₐ[K] L := (IntermediateField.algHomAdjoinIntegralEquiv K hV).symm
    ⟨V', mem_aroots.mpr ⟨minpoly.ne_zero hV, hV'⟩⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen K V) = V' :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hV _
  let ψ : K⟮V⟯ →ₐ[K] L := (K⟮V⟯).val
  have hψ : ψ (IntermediateField.AdjoinSimple.gen K V) = V := rfl
  set γ := IntermediateField.AdjoinSimple.gen K V
  have hh0 : aeval γ h ≠ 0 := by
    intro h0
    apply hh
    rw [← hψ, aeval_algHom_apply, h0, map_zero]
  have hroot : aeval (aeval γ g / aeval γ h) P = 0 := by
    have : ψ (aeval (aeval γ g / aeval γ h) P) = ψ 0 := by
      rw [map_zero, ← aeval_algHom_apply, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply,
        hψ, ha]
    exact ψ.toRingHom.injective this
  refine ⟨?_, ?_⟩
  · rw [← hφ, aeval_algHom_apply]
    exact (map_ne_zero φ).mpr hh0
  · rw [← hφ, aeval_algHom_apply, aeval_algHom_apply, ← map_div₀, aeval_algHom_apply,
      hroot, map_zero]

section Racines3

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero K]

attribute [local instance] factSplits isGalois_splittingField

/-!
## [memoire.lemme4_conjugues] Les conjuguées de V s'obtiennent en permutant les racines

*(p. 37)*

> En effet, en multipliant entre eux tous les facteurs de la forme $V - \phi (a, b, c, \dots, d)$, où l'on aura opéré sur les lettres toutes les permutations possibles, on aura une équation rationnelle en $V$, laquelle se trouvera nécessairement divisible par l'équation en question; donc $V'$ doit s'obtenir par l'échange des lettres dans la fonction $V$.

**Lean reading.** For `V = φ(roots)` (any polynomial `φ` over `K` in the roots of `p : K[X]`),
every root `V'` of the irreducible equation `minpoly K V` is the value `φ(roots ∘ σ)` for some
permutation `σ` of the roots (`lemme4_conjugues`). The permutation can be taken in the group of the
equation (the proof produces `σ = galActionHom g`). Galois's argument (`minpoly K V` divides
`∏_σ (X - φ(roots ∘ σ))`, which has rational coefficients) is correct; the proof here uses the
splitting field instead. The injectivity of Lemma II is not needed. The intermediate claim "on aura
une équation rationnelle en `V`, laquelle se trouvera nécessairement divisible par l'équation en
question" is `lemme4_resolvante`: the product `∏_σ (X - φ(roots ∘ σ))` over all permutations is the
image of a polynomial `R ∈ K[X]`, and `minpoly K V ∣ R`. (Its rationality is proved by invariance
under the Galois group of the splitting field, not by the theorem on symmetric functions.)

**Status.** proved
-/

omit [CharZero K] in
/-- **The conjugates of `V`** are obtained by permuting the roots in `V = φ(roots)`. -/
theorem lemme4_conjugues (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) {V' : Ω}
    (hV' : V' ∈ (minpoly K (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ)).rootSet Ω) :
    ∃ σ : Equiv.Perm (p.rootSet Ω),
      V' = MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ := by
  obtain ⟨g, rfl⟩ := exists_gal_of_conj p φ hV'
  exact ⟨Gal.galActionHom p Ω g, ι_aeval_lift p φ g⟩

open Classical in
/-- **Galois's resolvent is rational**: the product of the factors `X - φ(σ(roots))` over all the
permutations of the roots has rational coefficients, and the irreducible equation of `V = φ(roots)`
divides it. -/
theorem lemme4_resolvante (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) :
    ∃ R : K[X], R.map (algebraMap K Ω) =
        ∏ σ : Equiv.Perm (p.rootSet Ω),
          (X - C (MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ)) ∧
      minpoly K (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ) ∣ R := by
  set RL : p.SplittingField[X] := ∏ σ : Equiv.Perm (p.rootSet Ω),
    (X - C (MvPolynomial.aeval (fun r => lift (σ r)) φ)) with hRL
  have hfix : ∀ g : p.Gal, RL.map (g : p.SplittingField →+* p.SplittingField) = RL := by
    intro g
    simp only [hRL, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Fintype.prod_equiv (Equiv.mulLeft (Gal.galActionHom p Ω g)) _ _ fun σ => ?_
    congr 2
    exact gal_aeval_perm p φ g σ
  obtain ⟨R, hR⟩ := lifts_of_fixed RL hfix
  have hRΩ : R.map (algebraMap K Ω) = ∏ σ : Equiv.Perm (p.rootSet Ω),
      (X - C (MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ)) := by
    rw [IsScalarTower.algebraMap_eq K p.SplittingField Ω, ← Polynomial.map_map, hR, hRL]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_congr rfl fun σ _ => ?_
    congr 2
    exact ι_aeval_perm p φ σ
  refine ⟨R, hRΩ, minpoly.dvd K _ ?_⟩
  rw [aeval_def, ← eval_map, hRΩ, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by rw [eval_sub, eval_X, eval_C, sub_eq_zero]; rfl)

/-!
## [memoire.lemme4_groupe] Les substitutions a = f(V) ↦ f(V′)

*(p. 37)*

> Soit $F(V, a) = 0$ l'équation qu'on obtient en permutant dans $V$ toutes les lettres, hors la première. On aura donc $F(V', b) = 0$, $b$ pouvant être égal à $a$, mais étant certainement l'une des racines de l'équation proposée; par conséquent, de même que de la proposée et de $F(V, a) = 0$ est résulté $a = f(V)$, de même il résultera de la proposée et de $F(V', b) = 0$ combinées, la suivante $b = f(V')$.

**Lean reading.** By Lemma III each root `r` of `p` is `f_r(V)` for a polynomial `f_r ∈ K[X]`
(`hf`; for algebraic `V`, rational functions of `V` are polynomials in `V`). Galois's conclusion
`b = f(V')` says that replacing `V` by a conjugate `V'` sends roots to roots; Proposition I then
defines the group of the equation as the set of the resulting substitutions `f_r(V) ↦ f_r(V')`. This
is stated at full strength (`lemme4_groupe`): a permutation `π` of the roots lies in the group of
the equation (`groupe p Ω` of `Basic.lean`, the image of `p.Gal`) if and only if there is a root `V'`
of `minpoly K V` with `π(r) = f_r(V')` for every root `r`. The hypothesis on the values of `V` is
not needed once the `f_r` are given; `lemme4_groupe_resolvante` adds, for Galois's `V` (distinct
values), the existence of the `f_r` (Lemma III). So the reading identifies Galois's group, defined through `V`,
with mathlib's Galois group: this is the content of the "groupe de l'équation" convention.

**Status.** proved (reading)
-/

omit [CharZero K] in
/-- **The group of the equation through `V`**: the substitutions `f_r(V) ↦ f_r(V')`, for the
conjugates `V'` of `V`, are exactly the permutations of the roots given by `p.Gal`. -/
theorem lemme4_groupe (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K) (f : p.rootSet Ω → K[X])
    (hf : ∀ r, aeval (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ) (f r) = r)
    (π : Equiv.Perm (p.rootSet Ω)) :
    π ∈ groupe p Ω ↔
      ∃ V' ∈ (minpoly K (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ)).rootSet Ω,
        ∀ r, ((π r : p.rootSet Ω) : Ω) = aeval V' (f r) := by
  set V₀ := MvPolynomial.aeval (fun r => lift r) φ with hV₀
  have hV : MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ = ι p Ω V₀ :=
    (ι_aeval_lift_one p φ).symm
  have hlift : ∀ r, lift r = aeval V₀ (f r) := fun r =>
    (ι p Ω).injective (show ι p Ω (lift r) = ι p Ω (aeval V₀ (f r)) by
      rw [ι_lift, ← aeval_algHom_apply, ← hV, hf])
  have hgr : ∀ (g : p.Gal) r, ((g • r : p.rootSet Ω) : Ω) = aeval (ι p Ω (g V₀)) (f r) := by
    intro g r
    rw [coe_smul, hlift, show g (aeval V₀ (f r)) = g.toAlgHom (aeval V₀ (f r)) from rfl,
      ← aeval_algHom_apply, ← aeval_algHom_apply]
    rfl
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨ι p Ω (g V₀), ?_, fun r => hgr g r⟩
    rw [mem_rootSet, hV, minpoly.algHom_eq _ (ι p Ω).injective]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral V₀), ?_⟩
    rw [show g V₀ = g.toAlgHom V₀ from rfl, aeval_algHom_apply, aeval_algHom_apply,
      minpoly.aeval, map_zero, map_zero]
  · rintro ⟨V', hV', hπ⟩
    obtain ⟨g, rfl⟩ := exists_gal_of_conj p φ hV'
    refine ⟨g, Equiv.ext fun r => Subtype.ext ?_⟩
    rw [hπ r]
    exact hgr g r

/-- **With Galois's `V`**: the rational expressions `r = f_r(V)` of Lemma III exist, and the
substitutions `f_r(V) ↦ f_r(V')` are exactly the group of the equation. -/
theorem lemme4_groupe_resolvante (p : K[X]) (φ : MvPolynomial (p.rootSet Ω) K)
    (hφ : Function.Injective fun σ : Equiv.Perm (p.rootSet Ω) =>
      MvPolynomial.aeval (fun r => ((σ r : p.rootSet Ω) : Ω)) φ) :
    ∃ f : p.rootSet Ω → K[X],
      (∀ r, aeval (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ) (f r) = r) ∧
      ∀ π : Equiv.Perm (p.rootSet Ω), π ∈ groupe p Ω ↔
        ∃ V' ∈ (minpoly K (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ)).rootSet Ω,
          ∀ r, ((π r : p.rootSet Ω) : Ω) = aeval V' (f r) := by
  have hint : IsIntegral K (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ) := by
    rw [← ι_aeval_lift_one]
    exact (Algebra.IsIntegral.isIntegral _).map (ι p Ω)
  have hex : ∀ r : p.rootSet Ω, ∃ f : K[X],
      aeval (MvPolynomial.aeval (fun r : p.rootSet Ω => (r : Ω)) φ) f = r := by
    intro r
    obtain ⟨f, hf⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval'
      ⟨r, lemme3 p φ hφ r r.2⟩
    refine ⟨f, ?_⟩
    have := congrArg (IntermediateField.val _) hf
    rw [← aeval_algHom_apply, IntermediateField.adjoin.powerBasis_gen] at this
    exact this.symm
  choose f hf using hex
  exact ⟨f, hf, lemme4_groupe p φ f hf⟩

end Racines3

end GaloisOeuvres.Memoire.Principes
