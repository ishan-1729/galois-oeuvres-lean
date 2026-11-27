import GaloisOeuvres.Radicaux

/-!
# Lettre à Auguste Chevalier

*Letter to Auguste Chevalier (29 May 1832).* Pages 25–32 of the 1897 edition.

Bibliographic note of the 1846/1897 editors:

> Écrite la veille de la mort de l'auteur. (Insérée en 1832 dans la *Revue encyclopédique*, numéro de septembre, page 568.) (J. Liouville.)

Sections: (opening) (pp. 25–32).
The full text of each section is in `data/oeuvres.json`.

The letter summarizes three memoirs. The first two concern the theory of equations: the
*décomposition propre* (normal subgroups) and the criterion of solvability, primitive equations
and their linear (affine) groups, and the modular equations of elliptic functions, whose group is
`PSL(2, p)` acting on the projective line over `ZMod p`. The third concerns abelian integrals and
has no formalizable content in mathlib; its units are remarks, except where an algebraic core
(the order of a linear group, solvability of an abelian equation) can be stated. The announcement
of 1830 (`AnalyseMemoire.lean`) states several of the same results; the two files state them in
the same way, and since files cannot import each other the shared lemmas are proved in both.
-/

namespace GaloisOeuvres.LettreChevalier

open Polynomial Matrix Projectivization
open scoped LinearAlgebra.Projectivization MatrixGroups

/-! ### Permutation groups: solvable primitive groups -/

section Permutations

open MulAction Subgroup


variable {G X : Type*} [Group G] [MulAction G X]

/-- In a solvable group, a nontrivial subgroup is not perfect. -/
lemma commutator_ne_self_of_solvable [Group.IsSolvable G] {H : Subgroup G} (hH : H ≠ ⊥) :
    ⁅H, H⁆ ≠ H := by
  intro h
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  apply hH
  have key : ∀ k, H ≤ Subgroup.derivedSeries G k := by
    intro k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ, ← h]
      exact Subgroup.commutator_mono ih ih
  exact le_bot_iff.mp (hn ▸ key n)

/-- A minimal normal subgroup of a finite solvable group is abelian of prime exponent. -/
lemma exists_minimal_normal_elementary [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
      ∃ p : ℕ, p.Prime ∧ ∀ n ∈ N, n ^ p = 1 := by
  classical
  let S : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊥}
  have hS : S.Nonempty := ⟨⊤, inferInstance, top_ne_bot⟩
  obtain ⟨N, ⟨hNn, hN⟩, hmin⟩ := WellFounded.has_min wellFounded_lt S hS
  have hmin' : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → M ≤ N → M = N := by
    intro M hMn hM hle
    by_contra hne
    exact hmin M ⟨hMn, hM⟩ (lt_of_le_of_ne hle hne)
  -- abelian
  have hcomm : ⁅N, N⁆ = ⊥ := by
    by_contra hne
    exact commutator_ne_self_of_solvable hN
      (hmin' _ (Subgroup.commutator_normal N N) hne (Subgroup.commutator_le_left N N))
  have hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
    intro a ha b hb
    have := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm) ha
    exact (Subgroup.mem_centralizer_iff.mp this b hb).symm
  refine ⟨N, hNn, hN, hab, ?_⟩
  -- prime exponent
  have hcard : 1 < Nat.card N := by
    rw [Subgroup.one_lt_card_iff_ne_bot]; exact hN
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hcard)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨g, hgN⟩, hg⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpd
  let Np : Subgroup G :=
    { carrier := {x | x ∈ N ∧ x ^ p = 1}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨N.mul_mem ha hb, ?_⟩
        rw [(Commute.mul_pow (hab a ha b hb) p), ha', hb', one_mul]
      one_mem' := ⟨N.one_mem, one_pow p⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨N.inv_mem ha, by rw [inv_pow, ha', inv_one]⟩ }
  have hNpn : Np.Normal := ⟨by
    rintro a ⟨ha, ha'⟩ x
    exact ⟨hNn.conj_mem a ha x, by rw [conj_pow, ha', mul_one, mul_inv_cancel]⟩⟩
  have hNp : Np ≠ ⊥ := by
    intro h
    have hgm : g ∈ Np := ⟨hgN, by
      have := pow_orderOf_eq_one (⟨g, hgN⟩ : N)
      rw [hg] at this
      exact congrArg Subtype.val this⟩
    rw [h, Subgroup.mem_bot] at hgm
    have : orderOf (⟨g, hgN⟩ : N) = 1 := by
      rw [orderOf_eq_one_iff]; exact Subtype.ext hgm
    rw [hg] at this
    exact hp.one_lt.ne' this
  have hNpN := hmin' Np hNpn hNp (fun x hx => hx.1)
  refine ⟨p, hp, fun n hn => ?_⟩
  have : n ∈ Np := hNpN ▸ hn
  exact this.2

/-- **The key structure theorem.** A solvable primitive faithful permutation group has an abelian
normal subgroup of prime exponent acting regularly. -/
theorem exists_regular_normal [Finite G] [Finite X] [FaithfulSMul G X] [IsPreprimitive G X]
    [Nontrivial X] [Group.IsSolvable G] :
    ∃ N : Subgroup G, N.Normal ∧ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
      IsPretransitive N X ∧ (∀ n ∈ N, ∀ x : X, n • x = x → n = 1) ∧
      ∃ p : ℕ, p.Prime ∧ ∀ n ∈ N, n ^ p = 1 := by
  have : Nontrivial G := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    refine ⟨⟨g, 1, fun h => hxy ?_⟩⟩
    rw [← hg, h, one_smul]
  obtain ⟨N, hNn, hN, hab, p, hp, hpN⟩ := exists_minimal_normal_elementary (G := G)
  have htr : IsPretransitive N X := by
    apply IsQuasiPreprimitive.isPretransitive_of_normal
    intro hfix
    apply hN
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    apply eq_of_smul_eq_smul (α := X)
    intro x
    have : x ∈ fixedPoints N X := hfix ▸ Set.mem_univ x
    rw [one_smul]
    exact this ⟨n, hn⟩
  refine ⟨N, hNn, hab, htr, ?_, p, hp, hpN⟩
  intro n hn x hx
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨⟨m, hm⟩, rfl⟩ := exists_smul_eq N x y
  rw [one_smul]
  change n • m • x = m • x
  rw [← mul_smul, hab n hn m hm, mul_smul, hx]

/-- **Galois.** A solvable primitive permutation group has prime power degree. -/
theorem card_eq_prime_pow [Finite G] [Finite X] [FaithfulSMul G X] [IsPreprimitive G X]
    [Group.IsSolvable G] [Nonempty X] : ∃ p ν : ℕ, p.Prime ∧ Nat.card X = p ^ ν := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact ⟨2, 0, Nat.prime_two, by rw [pow_zero]; exact Nat.card_eq_one_iff_unique.mpr ⟨hX, ‹_›⟩⟩
  obtain ⟨N, -, -, htr, hreg, p, hp, hpN⟩ := exists_regular_normal (G := G) (X := X)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hstab : stabilizer N x = ⊥ := by
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    exact Subtype.ext (hreg n n.2 x hn)
  have h1 := index_stabilizer_of_transitive N x
  rw [hstab, Subgroup.index_bot] at h1
  have hpg : IsPGroup p N := fun n => ⟨1, by rw [pow_one]; exact Subtype.ext (by simpa using hpN n n.2)⟩
  obtain ⟨ν, hν⟩ := IsPGroup.iff_card.mp hpg
  exact ⟨p, ν, hp, h1 ▸ hν⟩


/-- Prime degree, solvable ⇒ only the identity fixes two letters. -/
theorem two_point_of_solvable [Finite G] [Finite X] [FaithfulSMul G X] [IsPretransitive G X]
    (hX : (Nat.card X).Prime) [Group.IsSolvable G] :
    ∀ a b : X, a ≠ b → ∀ g : G, g • a = a → g • b = b → g = 1 := by
  have : IsPreprimitive G X := IsPreprimitive.of_prime_card hX
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hX.one_lt
  obtain ⟨N, hNn, hab, htr, hreg, -⟩ := exists_regular_normal (G := G) (X := X)
  intro a b hab' g ha hb
  obtain ⟨⟨n0, hn0⟩, hn0a⟩ := exists_smul_eq N a b
  change n0 • a = b at hn0a
  -- `g` commutes with `n0`
  have hc : g * n0 * g⁻¹ = n0 := by
    have hmem : n0⁻¹ * (g * n0 * g⁻¹) ∈ N :=
      N.mul_mem (N.inv_mem hn0) (hNn.conj_mem n0 hn0 g)
    have hfix : (n0⁻¹ * (g * n0 * g⁻¹)) • a = a := by
      have hga : g⁻¹ • a = a := by rw [inv_smul_eq_iff, ha]
      rw [mul_smul, mul_smul, mul_smul, hga, hn0a, hb, ← hn0a, inv_smul_smul]
    have := hreg _ hmem a hfix
    rw [mul_eq_one_iff_eq_inv] at this
    exact (inv_injective this).symm
  have hcomm : Commute g n0 := by
    rw [Commute, SemiconjBy]
    calc g * n0 = g * n0 * g⁻¹ * g := by group
      _ = n0 * g := by rw [hc]
  -- `N` is generated by `n0`
  have hcardN : Nat.card N = Nat.card X := by
    have h1 := index_stabilizer_of_transitive N a
    have hstab : stabilizer N a = ⊥ := by
      rw [eq_bot_iff]; intro n hn; rw [Subgroup.mem_bot]; exact Subtype.ext (hreg n n.2 a hn)
    rw [hstab, Subgroup.index_bot] at h1
    exact h1
  have : Fact (Nat.card N).Prime := ⟨hcardN ▸ hX⟩
  have hne : (⟨n0, hn0⟩ : N) ≠ 1 := by
    intro h
    apply hab'
    rw [← hn0a, show n0 = 1 from congrArg Subtype.val h, one_smul]
  have htop : Subgroup.zpowers (⟨n0, hn0⟩ : N) = ⊤ :=
    (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left
      (Subgroup.zpowers_ne_bot.mpr hne)
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨⟨m, hm⟩, rfl⟩ := exists_smul_eq N a y
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨m, hm⟩ : N))
  have hm' : m = n0 ^ k := by
    have := congrArg Subtype.val hk; simpa using this.symm
  rw [one_smul]
  change g • m • a = m • a
  rw [← mul_smul, hm', (hcomm.zpow_right k).eq, mul_smul, ha]

/-- Prime degree: if only the identity fixes two letters, the group is solvable. -/
theorem solvable_of_two_point [Finite G] [Finite X] [FaithfulSMul G X] [IsPretransitive G X]
    (hX : (Nat.card X).Prime)
    (h2 : ∀ a b : X, a ≠ b → ∀ g : G, g • a = a → g • b = b → g = 1) :
    Group.IsSolvable G := by
  classical
  set q := Nat.card X with hq
  have : Fact q.Prime := ⟨hX⟩
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hX.one_lt
  have : IsPreprimitive G X := IsPreprimitive.of_prime_card hX
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  -- orders
  have hidx : (stabilizer G a).index = q := index_stabilizer_of_transitive G a
  have hlt : Nat.card (stabilizer G a) < q := by
    have : Fintype X := Fintype.ofFinite X
    have : Fintype (stabilizer G a) := Fintype.ofFinite _
    rw [hq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_of_notMem (fun g : stabilizer G a => (g : G) • b)
      ?_ (b := a) ?_
    · intro g h hgh
      have hfix : ((h : G)⁻¹ * g) • b = b := by
        rw [mul_smul]; simp only at hgh; rw [hgh, inv_smul_smul]
      have hfa : ((h : G)⁻¹ * g) • a = a := by
        rw [mul_smul, mem_stabilizer_iff.mp g.2, inv_smul_eq_iff, mem_stabilizer_iff.mp h.2]
      have := h2 a b hab _ hfa hfix
      rw [inv_mul_eq_one] at this
      exact Subtype.ext this.symm
    · rintro ⟨g, hg⟩
      apply hab
      have h1 : (g : G) • a = a := mem_stabilizer_iff.mp g.2
      simp only at hg
      exact ((smul_left_cancel_iff (g : G)).mp (hg.trans h1.symm)).symm
  have hcardG : Nat.card G = q * Nat.card (stabilizer G a) := by
    rw [← hidx, Subgroup.index_mul_card]
  -- the Sylow `q`-subgroup
  obtain ⟨P⟩ : Nonempty (Sylow q G) := inferInstance
  have hqG : q ∣ Nat.card G := ⟨_, hcardG⟩
  have hpos : 0 < Nat.card (stabilizer G a) := Nat.card_pos
  have hPcard : Nat.card P = q := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp P.isPGroup
    have h1 : q ∣ Nat.card P := P.dvd_card_of_dvd_card hqG
    have h2' : Nat.card P ∣ Nat.card G := P.1.card_subgroup_dvd_card
    rcases m with _ | _ | m
    · rw [hm, pow_zero] at h1; exact absurd (Nat.le_of_dvd one_pos h1) (by have := hX.two_le; omega)
    · rw [hm, pow_one]
    · exfalso
      have : q ^ 2 ∣ Nat.card G := (pow_dvd_pow q (by omega)).trans (hm ▸ h2')
      rw [hcardG, pow_two] at this
      have := Nat.le_of_dvd hpos (Nat.dvd_of_mul_dvd_mul_left hX.pos this)
      omega
  have hPidx : P.index = Nat.card (stabilizer G a) := by
    have := Subgroup.index_mul_card (P : Subgroup G)
    rw [hPcard, hcardG, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left hX.pos this
  have hnq : Nat.card (Sylow q G) = 1 := by
    have h1 := card_sylow_modEq_one q G
    have h2' : Nat.card (Sylow q G) ∣ Nat.card (stabilizer G a) := hPidx ▸ P.card_dvd_index
    have h3 := Nat.le_of_dvd hpos h2'
    rw [Nat.ModEq, Nat.one_mod_eq_one.mpr hX.ne_one, Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hnq).1
  have hPn : (P : Subgroup G).Normal := P.normal_of_subsingleton
  -- `P` is cyclic, hence abelian
  have hPcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  have hPcomm : ∀ x y : P, x * y = y * x := fun x y => by
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := P)
    obtain ⟨i, rfl⟩ := hg x; obtain ⟨j, rfl⟩ := hg y
    rw [← _root_.zpow_add, ← _root_.zpow_add, add_comm]
  have : Group.IsSolvable P := Group.isSolvable_of_comm hPcomm
  have hAut : ∀ f g : MulAut P, f * g = g * f := by
    intro f g
    obtain ⟨m, hm⟩ := MonoidHom.map_cyclic f.toMonoidHom
    obtain ⟨n, hn⟩ := MonoidHom.map_cyclic g.toMonoidHom
    have hm' : ∀ y, f y = y ^ m := hm
    have hn' : ∀ y, g y = y ^ n := hn
    ext x
    simp only [MulAut.mul_apply]
    rw [hm', hn', hm', hn', ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have : Group.IsSolvable (MulAut P) := Group.isSolvable_of_comm hAut
  -- `P` is transitive
  have htrP : IsPretransitive P X := by
    apply IsQuasiPreprimitive.isPretransitive_of_normal
    intro hfix
    have hbot : (P : Subgroup G) = ⊥ := by
      rw [eq_bot_iff]
      intro n hn
      rw [Subgroup.mem_bot]
      apply eq_of_smul_eq_smul (α := X)
      intro x
      have : x ∈ fixedPoints (P : Subgroup G) X := hfix ▸ Set.mem_univ x
      rw [one_smul]
      exact this ⟨n, hn⟩
    have := hPcard; rw [hbot, Subgroup.card_bot] at this
    exact hX.one_lt.ne this
  -- the kernel of the conjugation action lies in `P`
  refine Group.isSolvable_of_ker_le_range (P : Subgroup G).subtype (MulAut.conjNormal (H := (P : Subgroup G))) ?_
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hcg : ∀ n ∈ (P : Subgroup G), g * n * g⁻¹ = n := by
    intro n hn
    have := congrArg (fun f : MulAut P => ((f ⟨n, hn⟩ : P) : G)) hg
    simpa using this
  obtain ⟨⟨n, hn⟩, hna⟩ := exists_smul_eq (P : Subgroup G) (g • a) a
  change n • g • a = a at hna
  have hh : n * g = 1 := by
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨⟨m, hm⟩, rfl⟩ := exists_smul_eq (P : Subgroup G) a y
    change (n * g) • m • a = (1 : G) • m • a
    have hgm : g * m = m * g := by
      have := hcg m hm
      calc g * m = g * m * g⁻¹ * g := by group
        _ = m * g := by rw [this]
    have hnm : n * m = m * n := congrArg Subtype.val (hPcomm ⟨n, hn⟩ ⟨m, hm⟩)
    rw [one_smul, ← mul_smul, mul_assoc, hgm, ← mul_assoc, hnm, mul_assoc, mul_smul, mul_smul,
      hna]
  refine ⟨⟨n⁻¹, (P : Subgroup G).inv_mem hn⟩, ?_⟩
  simp only [Subgroup.coe_subtype]
  exact (eq_inv_of_mul_eq_one_right hh).symm

end Permutations

/-! ### The group of an equation acting on its roots in `Ω` -/

section Racines

open IntermediateField


variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The Galois group acts faithfully on the roots. -/
lemma faithful (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)] :
    FaithfulSMul p.Gal (p.rootSet Ω) :=
  ⟨fun {_ _} h => Gal.galActionHom_injective p Ω (Equiv.ext fun x => h x)⟩

/-- How an element of `p.Gal` acts on a root in `Ω`: through the embedding of the splitting field. -/
lemma smul_coe (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)] (σ : p.Gal) (x : p.rootSet Ω) :
    ((σ • x : p.rootSet Ω) : Ω) =
      IsScalarTower.toAlgHom K p.SplittingField Ω (σ ((Gal.rootsEquivRootsAux p Ω).symm x)) := rfl

lemma coe_eq (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)] (x : p.rootSet Ω) :
    (x : Ω) = IsScalarTower.toAlgHom K p.SplittingField Ω ((Gal.rootsEquivRootsAux p Ω).symm x) := by
  conv_lhs => rw [← (Gal.rootsEquivRootsAux p Ω).apply_symm_apply x]
  rfl

/-- **Rationality and the group.** A root `x` is a rational function of the roots in `S` iff every
element of the group fixing the roots of `S` fixes `x`. -/
theorem mem_adjoin_iff (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)] (hsep : p.Separable)
    (S : Set (p.rootSet Ω)) (x : p.rootSet Ω) :
    (x : Ω) ∈ adjoin K (((↑) : p.rootSet Ω → Ω) '' S) ↔
      ∀ σ : p.Gal, (∀ s ∈ S, σ • s = s) → σ • x = x := by
  classical
  have : IsGalois K p.SplittingField := IsGalois.of_separable_splitting_field hsep
  set ι := IsScalarTower.toAlgHom K p.SplittingField Ω
  set e := Gal.rootsEquivRootsAux p Ω
  set S' : Set p.SplittingField := (fun s => ((e.symm s : p.rootSet p.SplittingField) :
    p.SplittingField)) '' S
  have himg : ((↑) : p.rootSet Ω → Ω) '' S = ι '' S' := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, (coe_eq p s).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, coe_eq p s⟩
  have hfix : ∀ (σ : p.Gal) (y : p.rootSet Ω), σ • y = y ↔
      σ ((e.symm y : p.rootSet p.SplittingField) : p.SplittingField) = e.symm y := by
    intro σ y
    rw [Subtype.ext_iff, smul_coe, coe_eq p y]
    exact ι.toRingHom.injective.eq_iff
  rw [himg, ← adjoin_map, coe_eq p x, mem_map]
  have key : (∃ y ∈ adjoin K S', ι y = ι ((e.symm x : p.rootSet p.SplittingField) :
      p.SplittingField)) ↔ ((e.symm x : p.rootSet p.SplittingField) : p.SplittingField) ∈
      adjoin K S' :=
    ⟨fun ⟨y, hy, h⟩ => (ι.toRingHom.injective h) ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  rw [key]
  constructor
  · intro hx σ hσ
    rw [hfix]
    have hσ' : ∀ y ∈ adjoin K S', σ y = y := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz =>
        obtain ⟨s, hs, rfl⟩ := hz
        exact (hfix σ s).mp (hσ s hs)
      | algebraMap r => exact σ.commutes r
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | inv a _ ha => rw [map_inv₀, ha]
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    exact hσ' _ hx
  · intro h
    rw [← IsGalois.fixedField_fixingSubgroup (adjoin K S')]
    intro ⟨σ, hσ⟩
    have hσ' := (_root_.mem_fixingSubgroup_iff _).mp hσ
    exact (hfix σ x).mp (h σ fun s hs => (hfix σ s).mpr (hσ' _ (subset_adjoin _ _ ⟨s, hs, rfl⟩)))

end Racines

/-! ### Simple groups of order less than 60 -/

section Simples

open Subgroup

section


variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

/-- In a simple group, a Sylow subgroup for a prime `p` with another prime `q ∣ |G|` is not normal,
so there is more than one. -/
lemma card_sylow_ne_one {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (hqp : q ≠ p)
    (hpn : p ∣ Nat.card G) (hqn : q ∣ Nat.card G) : Nat.card (Sylow p G) ≠ 1 := by
  intro h
  have : Subsingleton (Sylow p G) := by
    have := Nat.card_eq_one_iff_unique.mp h; exact this.1
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hn := P.normal_of_subsingleton
  rcases hn.eq_bot_or_eq_top with h1 | h1
  · exact P.ne_bot_of_dvd_card hpn h1
  · obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp P.isPGroup
    rw [h1, Subgroup.card_top] at hm
    rw [hm] at hqn
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp (hq.dvd_of_dvd_pow hqn))

/-- If a simple group has `k ≠ 1` Sylow `p`-subgroups, its order divides `k!`. -/
lemma card_dvd_factorial {p : ℕ} [Fact p.Prime] (hk : Nat.card (Sylow p G) ≠ 1) :
    Nat.card G ∣ (Nat.card (Sylow p G)).factorial := by
  rw [← Nat.card_perm]
  refine Subgroup.card_dvd_of_injective (MulAction.toPermHom G (Sylow p G)) ?_
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases (MonoidHom.normal_ker (MulAction.toPermHom G (Sylow p G))).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    apply hk
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have : Subsingleton (Sylow p G) := ⟨fun Q R => by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
      obtain ⟨g', rfl⟩ := MulAction.exists_smul_eq G P R
      have hg : g ∈ (MulAction.toPermHom G (Sylow p G)).ker := h ▸ Subgroup.mem_top g
      have hg' : g' ∈ (MulAction.toPermHom G (Sylow p G)).ker := h ▸ Subgroup.mem_top g'
      rw [MonoidHom.mem_ker] at hg hg'
      have e1 : g • P = P := by
        have := congrArg (fun f : Equiv.Perm (Sylow p G) => f P) hg; simpa using this
      have e2 : g' • P = P := by
        have := congrArg (fun f : Equiv.Perm (Sylow p G) => f P) hg'; simpa using this
      rw [e1, e2]⟩
    exact Nat.card_unique

/-- A simple `p`-group has order `p`. -/
lemma card_prime_of_card_eq_pow {p k : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ k) :
    (Nat.card G).Prime := by
  have hp : IsPGroup p G := IsPGroup.of_card h
  have := hp.center_nontrivial
  have hc : center G = ⊤ := by
    rcases (center G).normal_of_characteristic.eq_bot_or_eq_top with h1 | h1
    · exfalso
      obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : center G)
      rw [h1, Subgroup.mem_bot] at hx
      exact hx1 (Subtype.ext hx)
    · exact h1
  let : CommGroup G := { (inferInstance : Group G) with
    mul_comm := fun a b => by
      have ha : a ∈ center G := hc ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp ha b).symm }
  exact IsSimpleGroup.prime_card

/-- The basic Sylow constraint used for each order. -/
lemma sylow_kill {n p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime) (hqp : q ≠ p)
    (hG : Nat.card G = n) (hpn : p ∣ n) (hqn : q ∣ n)
    (hcheck : ∀ k ∈ n.divisors, k % p = 1 → k = 1 ∨ ¬ n ∣ k.factorial) : False := by
  set k := Nat.card (Sylow p G) with hk
  have hk1 : k ≠ 1 := card_sylow_ne_one hq hqp (hG ▸ hpn) (hG ▸ hqn)
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hkn : k ∣ n := hG ▸ (P.card_dvd_index.trans (Subgroup.index_dvd_card _))
  have hkp : k % p = 1 := by
    have := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.one_mod_eq_one.mpr hp.out.ne_one] at this
    exact this
  have hn0 : n ≠ 0 := hG ▸ Nat.card_pos.ne'
  rcases hcheck k (Nat.mem_divisors.mpr ⟨hkn, hn0⟩) hkp with h | h
  · exact hk1 h
  · exact h (hG ▸ card_dvd_factorial hk1)



end

section
variable {G : Type*} [Group G] [Finite G]

lemma card_sylow_eq {p n k : ℕ} [Fact p.Prime] (P : Sylow p G) (hG : Nat.card G = n)
    (hk : p ^ k ∣ n) (hk1 : ¬ p ^ (k + 1) ∣ n) : Nat.card P = p ^ k := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp P.isPGroup
  have h1 : p ^ k ∣ p ^ m := hm ▸ P.pow_dvd_card_of_pow_dvd_card (hG ▸ hk)
  have h2 : p ^ m ∣ n := hm ▸ hG ▸ P.1.card_subgroup_dvd_card
  have hp := (Fact.out : p.Prime)
  have hkm : k ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
  have hmk : m ≤ k := by
    by_contra h
    exact hk1 ((Nat.pow_dvd_pow p (by omega)).trans h2)
  rw [hm, le_antisymm hkm hmk]

/-- Distinct Sylow subgroups of prime order meet trivially: there are at least
`#Sylow · (p - 1)` elements of order `p`. -/
lemma card_sylow_mul_le [Fintype G] [DecidableEq G] {p : ℕ} [hp : Fact p.Prime]
    (hP : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card (Sylow p G) * (p - 1) ≤ (Finset.univ.filter (fun g : G => orderOf g = p)).card := by
  classical
  have : Fintype (Sylow p G) := Fintype.ofFinite _
  let T : Sylow p G → Finset G := fun P => (Finset.univ.filter (· ∈ (P : Subgroup G))).erase 1
  have hT : ∀ P, (T P).card = p - 1 := by
    intro P
    have hc : (Finset.univ.filter (· ∈ (P : Subgroup G))).card = p :=
      calc (Finset.univ.filter (· ∈ (P : Subgroup G))).card = Fintype.card P :=
            (Fintype.card_subtype _).symm
        _ = Nat.card P := Nat.card_eq_fintype_card.symm
        _ = p := hP P
    rw [Finset.card_erase_of_mem (by simp [(P : Subgroup G).one_mem]), hc]
  have hord : ∀ P : Sylow p G, ∀ g ∈ T P, orderOf g = p := by
    intro P g hg
    simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have h1 : orderOf g ∣ p := hP P ▸ Subgroup.orderOf_dvd_natCard _ hg.2
    rcases (Nat.dvd_prime hp.out).mp h1 with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hg.1
    · exact h
  have hzp : ∀ P : Sylow p G, ∀ g ∈ T P, Subgroup.zpowers g = (P : Subgroup G) := by
    intro P g hg
    have hgP : g ∈ (P : Subgroup G) := by
      simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact hg.2
    apply Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).mpr hgP)
    rw [Nat.card_zpowers, hord P g hg, hP P]
  have hdisj : ((Finset.univ : Finset (Sylow p G)) : Set (Sylow p G)).PairwiseDisjoint T := by
    intro P _ Q _ hPQ
    rw [Function.onFun, Finset.disjoint_left]
    intro g hgP hgQ
    exact hPQ (Sylow.ext ((hzp P g hgP).symm.trans (hzp Q g hgQ)))
  have hsub : (Finset.univ : Finset (Sylow p G)).biUnion T ⊆
      Finset.univ.filter (fun g : G => orderOf g = p) := by
    intro g hg
    obtain ⟨P, -, hgP⟩ := Finset.mem_biUnion.mp hg
    simpa using hord P g hgP
  calc Nat.card (Sylow p G) * (p - 1) = ∑ P : Sylow p G, (T P).card := by
        simp [hT, Nat.card_eq_fintype_card]
    _ = ((Finset.univ : Finset (Sylow p G)).biUnion T).card := (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma card_sylow_eq_of_divisors {p n m : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = n)
    (hcheck : ∀ k ∈ n.divisors, k % p = 1 → k = 1 ∨ k = m) :
    Nat.card (Sylow p G) = 1 ∨ Nat.card (Sylow p G) = m := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hkn : Nat.card (Sylow p G) ∣ n := hG ▸ (P.card_dvd_index.trans (Subgroup.index_dvd_card _))
  have hkp : Nat.card (Sylow p G) % p = 1 := by
    have := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.one_mod_eq_one.mpr hp.out.ne_one] at this
    exact this
  have hn0 : n ≠ 0 := hG ▸ Nat.card_pos.ne'
  exact hcheck _ (Nat.mem_divisors.mpr ⟨hkn, hn0⟩) hkp

lemma no_simple_30 [IsSimpleGroup G] (hG : Nat.card G = 30) : False := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h5 : Nat.card (Sylow 5 G) = 6 :=
    (card_sylow_eq_of_divisors hG (by decide)).resolve_left
      (card_sylow_ne_one (q := 2) (by norm_num) (by norm_num) (by rw [hG]; norm_num)
        (by rw [hG]; norm_num))
  have h3 : Nat.card (Sylow 3 G) = 10 :=
    (card_sylow_eq_of_divisors hG (by decide)).resolve_left
      (card_sylow_ne_one (q := 2) (by norm_num) (by norm_num) (by rw [hG]; norm_num)
        (by rw [hG]; norm_num))
  have a5 := card_sylow_mul_le (G := G) (p := 5)
    (fun P => by simpa using card_sylow_eq (k := 1) P hG (by norm_num) (by norm_num))
  have a3 := card_sylow_mul_le (G := G) (p := 3)
    (fun P => by simpa using card_sylow_eq (k := 1) P hG (by norm_num) (by norm_num))
  rw [h5] at a5; rw [h3] at a3
  have hdisj : Disjoint (Finset.univ.filter (fun g : G => orderOf g = 5))
      (Finset.univ.filter (fun g : G => orderOf g = 3)) := by
    rw [Finset.disjoint_filter]; intro g _ h; rw [h]; norm_num
  have := Finset.card_le_univ ((Finset.univ.filter (fun g : G => orderOf g = 5)) ∪
      (Finset.univ.filter (fun g : G => orderOf g = 3)))
  rw [Finset.card_union_of_disjoint hdisj, ← Nat.card_eq_fintype_card, hG] at this
  omega

lemma no_simple_56 [IsSimpleGroup G] (hG : Nat.card G = 56) : False := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h7 : Nat.card (Sylow 7 G) = 8 :=
    (card_sylow_eq_of_divisors hG (by decide)).resolve_left
      (card_sylow_ne_one (q := 2) (by norm_num) (by norm_num) (by rw [hG]; norm_num)
        (by rw [hG]; norm_num))
  have h2 : Nat.card (Sylow 2 G) ≠ 1 :=
    card_sylow_ne_one (q := 7) (by norm_num) (by norm_num) (by rw [hG]; norm_num)
      (by rw [hG]; norm_num)
  have a7 := card_sylow_mul_le (G := G) (p := 7)
    (fun P => by simpa using card_sylow_eq (k := 1) P hG (by norm_num) (by norm_num))
  rw [h7] at a7
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  obtain ⟨Q, hQ⟩ : ∃ Q : Sylow 2 G, Q ≠ P := by
    by_contra h
    push Not at h
    have : Subsingleton (Sylow 2 G) := ⟨fun A B => (h A).trans (h B).symm⟩
    exact h2 Nat.card_unique
  have hcP : Nat.card P = 8 := by
    simpa using card_sylow_eq (k := 3) P hG (by norm_num) (by norm_num)
  have hcQ : Nat.card Q = 8 := by
    simpa using card_sylow_eq (k := 3) Q hG (by norm_num) (by norm_num)
  obtain ⟨x, hxQ, hxP⟩ : ∃ x ∈ (Q : Subgroup G), x ∉ (P : Subgroup G) := by
    by_contra h
    push Not at h
    exact hQ (Sylow.ext (Subgroup.eq_of_le_of_card_ge h (by rw [hcP, hcQ])))
  let A := insert x (Finset.univ.filter (· ∈ (P : Subgroup G)))
  have hA : A.card = 9 := by
    have hc : (Finset.univ.filter (· ∈ (P : Subgroup G))).card = 8 :=
      calc (Finset.univ.filter (· ∈ (P : Subgroup G))).card = Fintype.card P :=
            (Fintype.card_subtype _).symm
        _ = Nat.card P := Nat.card_eq_fintype_card.symm
        _ = 8 := hcP
    rw [Finset.card_insert_of_notMem (by simpa using hxP), hc]
  have hdisj : Disjoint A (Finset.univ.filter (fun g : G => orderOf g = 7)) := by
    rw [Finset.disjoint_left]
    intro g hg h7g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h7g
    have hdvd : orderOf g ∣ 8 := by
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hcQ ▸ Subgroup.orderOf_dvd_natCard _ hxQ
      · exact hcP ▸ Subgroup.orderOf_dvd_natCard _ (by simpa using hg)
    rw [h7g] at hdvd; norm_num at hdvd
  have := Finset.card_le_univ (A ∪ Finset.univ.filter (fun g : G => orderOf g = 7))
  rw [Finset.card_union_of_disjoint hdisj, ← Nat.card_eq_fintype_card, hG, hA] at this
  omega

/-- Every simple group of order `< 60` has prime order. -/
theorem simple_card_lt_sixty [IsSimpleGroup G] (h : Nat.card G < 60) : (Nat.card G).Prime := by
  by_contra hnp
  have h2 : 2 ≤ Nat.card G := Finite.one_lt_card
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  generalize hn : Nat.card G = n at *
  interval_cases n
  exact hnp (by norm_num)
  exact hnp (by norm_num)
  exact hnp (hn ▸ card_prime_of_card_eq_pow (G := G) (p := 2) (k := 2) (by rw [hn]; norm_num))
  exact hnp (by norm_num)
  exact sylow_kill (p := 3) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact hnp (hn ▸ card_prime_of_card_eq_pow (G := G) (p := 2) (k := 3) (by rw [hn]; norm_num))
  exact hnp (hn ▸ card_prime_of_card_eq_pow (G := G) (p := 3) (k := 2) (by rw [hn]; norm_num))
  exact sylow_kill (p := 5) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 2) (q := 3) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 7) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 3) (q := 5) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (hn ▸ card_prime_of_card_eq_pow (G := G) (p := 2) (k := 4) (by rw [hn]; norm_num))
  exact hnp (by norm_num)
  exact sylow_kill (p := 3) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 5) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 7) (q := 3) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 11) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 2) (q := 3) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (hn ▸ card_prime_of_card_eq_pow (G := G) (p := 5) (k := 2) (by rw [hn]; norm_num))
  exact sylow_kill (p := 13) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (hn ▸ card_prime_of_card_eq_pow (G := G) (p := 3) (k := 3) (by rw [hn]; norm_num))
  exact sylow_kill (p := 7) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact no_simple_30 hn
  exact hnp (by norm_num)
  exact hnp (hn ▸ card_prime_of_card_eq_pow (G := G) (p := 2) (k := 5) (by rw [hn]; norm_num))
  exact sylow_kill (p := 3) (q := 11) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 17) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 5) (q := 7) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 3) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 19) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 13) (q := 3) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 5) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 7) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 11) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 3) (q := 5) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 23) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 2) (q := 3) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (hn ▸ card_prime_of_card_eq_pow (G := G) (p := 7) (k := 2) (by rw [hn]; norm_num))
  exact sylow_kill (p := 5) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 3) (q := 17) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 13) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)
  exact sylow_kill (p := 3) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 11) (q := 5) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact no_simple_56 hn
  exact sylow_kill (p := 19) (q := 3) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact sylow_kill (p := 29) (q := 2) (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by decide +kernel)
  exact hnp (by norm_num)

end

end Simples

/-! ### The projective line over `ZMod p` -/

section Droite

variable {F : Type*} [Field F]

/-- representative vector of a point of `Option F` (`none` = ∞). -/
def lift : Option F → (Fin 2 → F)
  | none => ![1, 0]
  | some k => ![k, 1]

lemma lift_ne_zero (x : Option F) : lift x ≠ 0 := by
  cases x with
  | none => intro h; have := congrFun h 0; simp [lift] at this
  | some k => intro h; have := congrFun h 1; simp [lift] at this

def pt (x : Option F) : ℙ F (Fin 2 → F) := Projectivization.mk F (lift x) (lift_ne_zero x)

lemma mk_eq_mk_iff_cross {v w : Fin 2 → F} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk F v hv = Projectivization.mk F w hw ↔ v 0 * w 1 = v 1 * w 0 := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro h
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := by
        intro h1; apply hw; ext i; fin_cases i <;> simp [h0, h1]
      have hv0 : v 0 = 0 := by
        have := h; rw [h0, mul_zero] at this
        exact (mul_eq_zero.1 this).resolve_right h1
      refine ⟨v 1 / w 1, ?_⟩
      ext i; fin_cases i
      · simp [h0, hv0]
      · simp [div_mul_cancel₀ _ h1]
    · refine ⟨v 0 / w 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_eq_iff h0]; linear_combination h

lemma pt_injective : Function.Injective (pt (F := F)) := by
  intro x y h
  rw [pt, pt, mk_eq_mk_iff_cross] at h
  cases x <;> cases y <;> simp_all [lift]

lemma pt_surjective : Function.Surjective (pt (F := F)) := by
  intro P
  induction P using Projectivization.ind with
  | h v hv =>
    by_cases h1 : v 1 = 0
    · refine ⟨none, ?_⟩
      rw [pt, mk_eq_mk_iff_cross]; simp [lift, h1]
    · refine ⟨some (v 0 / v 1), ?_⟩
      rw [pt, mk_eq_mk_iff_cross]; simp [lift, div_mul_cancel₀ _ h1]

noncomputable def ptEquiv : Option F ≃ ℙ F (Fin 2 → F) :=
  Equiv.ofBijective pt ⟨pt_injective, pt_surjective⟩

/-- the image vector, written out -/
def img (g : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) : Fin 2 → F :=
  ![g 0 0 * v 0 + g 0 1 * v 1, g 1 0 * v 0 + g 1 1 * v 1]

lemma mulVec_eq_img (g : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) : g *ᵥ v = img g v := by
  ext i; fin_cases i <;> simp [img, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- cross condition, decidable -/
def Cross (g : Matrix (Fin 2) (Fin 2) F) (x y : Option F) : Prop :=
  img g (lift x) 0 * lift y 1 = img g (lift x) 1 * lift y 0

instance [DecidableEq F] (g : Matrix (Fin 2) (Fin 2) F) (x y : Option F) : Decidable (Cross g x y) := by
  unfold Cross; infer_instance

lemma smul_pt_of_cross (g : SL(2, F)) {x y : Option F} (h : Cross (g : Matrix (Fin 2) (Fin 2) F) x y) :
    g • pt x = pt y := by
  rw [pt, Projectivization.smul_mk, pt, mk_eq_mk_iff_cross]
  simpa [Cross, img, Matrix.SpecialLinearGroup.smul_def, mulVec_eq_img] using h



section Orbit
variable {p : ℕ} [Fact p.Prime]

local notation "PSLp" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)

/-- the permutation representation of PSL(2,p) on `Option (ZMod p)` (∞ = none) -/
noncomputable def rho : PSLp →* Equiv.Perm (Option (ZMod p)) :=
  (Equiv.permCongrHom (ptEquiv (F := ZMod p)).symm).toMonoidHom.comp
    (MulAction.toPermHom PSLp (ℙ (ZMod p) (Fin 2 → ZMod p)))

lemma rho_mk_apply (A : SL(2, ZMod p)) (x : Option (ZMod p)) :
    rho (A : PSLp) x = ptEquiv.symm (A • pt x) := rfl

lemma rho_mk_eq_of_cross (A : SL(2, ZMod p)) (f : Option (ZMod p) → Option (ZMod p))
    (h : ∀ x, Cross (A : Matrix (Fin 2) (Fin 2) (ZMod p)) x (f x)) (x : Option (ZMod p)) :
    rho (A : PSLp) x = f x := by
  rw [rho_mk_apply, smul_pt_of_cross A (h x)]
  exact ptEquiv.symm_apply_apply (f x)

/-- conjugation action of PSL on permutations of `Option (ZMod p)` -/
@[reducible] noncomputable def conjAct : MulAction PSLp (Equiv.Perm (Option (ZMod p))) :=
  MulAction.compHom _ (MulAut.conj.comp rho)

lemma conjAct_smul (g : PSLp) (σ : Equiv.Perm (Option (ZMod p))) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ conjAct.toSMul) g σ = rho g * σ * (rho g)⁻¹ := rfl

/-- translation `k ↦ k + j`, `∞ ↦ ∞` -/
def shiftP (j : ZMod p) : Equiv.Perm (Option (ZMod p)) := Equiv.optionCongr (Equiv.addRight j)

def conjShift (τ : Equiv.Perm (Option (ZMod p))) (j : ZMod p) : Equiv.Perm (Option (ZMod p)) :=
  shiftP j * τ * (shiftP j)⁻¹

lemma shiftP_mul (a b : ZMod p) : shiftP a * shiftP b = shiftP (b + a) := by
  ext x; cases x <;> simp [shiftP, add_assoc]

lemma rho_transvection01 (c : ZMod p) :
    rho ((Matrix.SpecialLinearGroup.transvection (zero_ne_one (α := Fin 2)) c : SL(2, ZMod p)) :
      PSLp) = shiftP c := by
  ext1 x
  refine rho_mk_eq_of_cross _ _ (fun x => ?_) x
  cases x <;> simp [Cross, img, lift, shiftP, Matrix.SpecialLinearGroup.transvection_coe]

lemma transvection10_eq_pow (c : ZMod p) :
    (Matrix.SpecialLinearGroup.transvection (one_ne_zero (α := Fin 2)) c : SL(2, ZMod p)) =
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero (α := Fin 2)) 1) ^ c.val := by
  have key : ∀ n : ℕ, (Matrix.SpecialLinearGroup.transvection (one_ne_zero (α := Fin 2))
      (n : ZMod p) : SL(2, ZMod p)) =
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero (α := Fin 2)) 1) ^ n := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, ← ih]
      ext1
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe]
      rw [← Matrix.transvection, ← Matrix.transvection, ← Matrix.transvection,
        Matrix.transvection_mul_transvection_same _ _ (one_ne_zero (α := Fin 2))]
      push_cast; rfl
  simpa using key c.val

theorem index_stabilizer_eq (τ : Equiv.Perm (Option (ZMod p))) (lt : Option (ZMod p) → Option (ZMod p))
    (hL : ∀ x, Cross (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) x (lt x))
    (hclosed : ∀ j : ZMod p, ∃ j' : ZMod p, ∀ x, lt (conjShift τ j x) = conjShift τ j' (lt x))
    (hinj : Function.Injective (conjShift τ)) :
    (@MulAction.stabilizer PSLp _ _ conjAct τ).index = p := by
  let _ := conjAct (p := p)
  rw [MulAction.index_stabilizer]
  let P : SL(2, ZMod p) → Prop := fun A => ∀ σ ∈ Set.range (conjShift τ),
    (A : PSLp) • σ ∈ Set.range (conjShift τ)
  have hPmul : ∀ A B, P A → P B → P (A * B) := by
    intro A B hA hB σ hσ
    have : ((A * B : SL(2, ZMod p)) : PSLp) • σ = (A : PSLp) • ((B : PSLp) • σ) := by
      rw [← mul_smul]; rfl
    rw [this]; exact hA _ (hB σ hσ)
  have hPT : ∀ c, P (Matrix.SpecialLinearGroup.transvection (zero_ne_one (α := Fin 2)) c) := by
    rintro c σ ⟨k, rfl⟩
    refine ⟨k + c, ?_⟩
    rw [conjAct_smul, rho_transvection01]
    simp only [conjShift, ← shiftP_mul, _root_.mul_inv_rev, mul_assoc]
  have hPL : P (Matrix.SpecialLinearGroup.transvection (one_ne_zero (α := Fin 2)) 1) := by
    rintro σ ⟨j, rfl⟩
    obtain ⟨j', hj'⟩ := hclosed j
    refine ⟨j', ?_⟩
    have hco : ((Matrix.SpecialLinearGroup.transvection (one_ne_zero (α := Fin 2)) (1 : ZMod p) :
        SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; 1, 1] := by
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [Matrix.SpecialLinearGroup.transvection_coe]
    have hrho := rho_mk_eq_of_cross
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero (α := Fin 2)) (1 : ZMod p)) lt
      (by rw [hco]; exact hL)
    rw [conjAct_smul, eq_mul_inv_iff_mul_eq]
    ext y
    simp only [Equiv.Perm.mul_apply, hrho, hj']
  have hPpow : ∀ n : ℕ, P ((Matrix.SpecialLinearGroup.transvection (one_ne_zero (α := Fin 2))
      (1 : ZMod p)) ^ n) := by
    intro n
    induction n with
    | zero => intro σ hσ; simpa using hσ
    | succ n ih => rw [pow_succ]; exact hPmul _ _ ih hPL
  have hP : ∀ A, P A := by
    intro A
    induction A using Matrix.SL2.transvection_induction with
    | hmul A B hA hB => exact hPmul A B hA hB
    | htransvec i j hij c =>
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hPT c
      · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]
        rw [transvection10_eq_pow]; exact hPpow _
      · exact absurd rfl hij
  have horb : MulAction.orbit PSLp τ = Set.range (conjShift τ) := by
    ext σ
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
      exact hP A τ ⟨0, by ext x; cases x <;> simp [conjShift, shiftP]⟩
    · rintro ⟨j, rfl⟩
      refine ⟨((Matrix.SpecialLinearGroup.transvection (zero_ne_one (α := Fin 2)) j :
        SL(2, ZMod p)) : PSLp), ?_⟩
      show (_ : PSLp) • τ = _
      rw [conjAct_smul, rho_transvection01]
      rfl
  rw [horb, Set.ncard_range_of_injective hinj, Nat.card_zmod]

end Orbit

end Droite

/-! ### Galois's equations: the group acting on the roots -/

section Equations

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Over an algebraically closed `Ω` every equation splits. -/
lemma splits_fact [IsAlgClosed Ω] (p : K[X]) : Fact ((p.map (algebraMap K Ω)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

/-- An irreducible equation of characteristic zero has `deg p` distinct roots in `Ω`. -/
lemma card_rootSet [CharZero K] (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) : Nat.card (p.rootSet Ω) = p.natDegree := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact card_rootSet_eq_natDegree hp.separable Fact.out

/-- **Solvability by radicals is solvability of the group** (Abel–Ruffini, mathlib, and its
converse, `GaloisOeuvres.mem_solvableByRad_of_isSolvable`). -/
theorem soluble_iff_isSolvable [CharZero K] [IsAlgClosed Ω] {p : K[X]} (hp : Irreducible p) :
    SolubleParRadicaux p Ω ↔ Group.IsSolvable p.Gal := by
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (degree_pos_of_irreducible hp).ne'
    exact isSolvable_gal_of_irreducible (hs x (mem_rootSet.mpr ⟨hp.ne_zero, hx⟩)) hp hx
  · intro hG x hx
    obtain ⟨hp0, hax⟩ := mem_rootSet.mp hx
    have hint : IsIntegral K x := (isAlgebraic_iff_isIntegral).mp ⟨p, hp0, hax⟩
    have : Group.IsSolvable (minpoly K x).Gal :=
      Group.isSolvable_of_surjective (Gal.restrictDvd_surjective (minpoly.dvd K x hax) hp0)
    exact GaloisOeuvres.mem_solvableByRad_of_isSolvable hint this

/-- `RationnellesDeDeux` is the statement that only the identity of the group fixes two roots. -/
theorem rationnellesDeDeux_iff (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hsep : p.Separable) :
    RationnellesDeDeux p Ω ↔ ∀ a b : p.rootSet Ω, a ≠ b → ∀ σ : p.Gal,
      σ • a = a → σ • b = b → σ = 1 := by
  have hF := faithful (Ω := Ω) p
  constructor
  · intro h a b hab σ ha hb
    apply eq_of_smul_eq_smul (α := p.rootSet Ω)
    intro x
    rw [one_smul]
    have hx := h a a.2 b b.2 (fun e => hab (Subtype.ext e)) x x.2
    have : ((↑) : p.rootSet Ω → Ω) '' {a, b} = {(a : Ω), (b : Ω)} := Set.image_pair _ _ _
    rw [← this, mem_adjoin_iff p hsep] at hx
    exact hx σ (by rintro s (rfl | rfl) <;> assumption)
  · intro h a ha b hb hab x hx
    have : ((↑) : p.rootSet Ω → Ω) '' {⟨a, ha⟩, ⟨b, hb⟩} = {a, b} := Set.image_pair _ _ _
    rw [← this]
    change ((⟨x, hx⟩ : p.rootSet Ω) : Ω) ∈ _
    rw [mem_adjoin_iff p hsep]
    intro σ hσ
    rw [h ⟨a, ha⟩ ⟨b, hb⟩ (fun e => hab (congrArg Subtype.val e)) σ (hσ _ (Or.inl rfl))
      (hσ _ (Or.inr rfl)), one_smul]

end Equations

/-! ### Galois's pairings of the letters ("lettres conjointes") for `p = 5, 7, 11` -/

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Galois's pairing for `p = 5`: `∞ ↔ 0, 1 ↔ 4, 2 ↔ 3`. -/
def conjointes5 : Equiv.Perm (Option (ZMod 5)) :=
  Function.Involutive.toPerm (fun x => match x with
    | none => some 0
    | some k => ![none, some 4, some 3, some 2, some 1] k) (by unfold Function.Involutive; decide)

/-- Galois's pairing for `p = 7`: `∞ ↔ 0, 1 ↔ 3, 2 ↔ 6, 4 ↔ 5`. -/
def conjointes7 : Equiv.Perm (Option (ZMod 7)) :=
  Function.Involutive.toPerm (fun x => match x with
    | none => some 0
    | some k => ![none, some 3, some 6, some 1, some 5, some 4, some 2] k)
    (by unfold Function.Involutive; decide)

/-- Galois's pairing for `p = 11`, misprint corrected: `∞ ↔ 0, 1 ↔ 2, 3 ↔ 6, 4 ↔ 8, 5 ↔ 10,
9 ↔ 7`. -/
def conjointes11 : Equiv.Perm (Option (ZMod 11)) :=
  Function.Involutive.toPerm (fun x => match x with
    | none => some 0
    | some k => ![none, some 2, some 1, some 6, some 8, some 10, some 3, some 9, some 4,
        some 7, some 5] k)
    (by unfold Function.Involutive; decide)

lemma index_conjointes5 :
    (@MulAction.stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) _ _ conjAct
      conjointes5).index = 5 :=
  index_stabilizer_eq conjointes5
    (fun x => match x with
      | none => some 1
      | some k => ![some 0, some 3, some 4, some 2, none] k)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma index_conjointes7 :
    (@MulAction.stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) _ _ conjAct
      conjointes7).index = 7 :=
  index_stabilizer_eq conjointes7
    (fun x => match x with
      | none => some 1
      | some k => ![some 0, some 4, some 3, some 6, some 5, some 2, none] k)
    (by decide) (by decide +kernel) (by decide +kernel)

lemma index_conjointes11 :
    (@MulAction.stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) _ _ conjAct
      conjointes11).index = 11 :=
  index_stabilizer_eq conjointes11
    (fun x => match x with
      | none => some 1
      | some k => ![some 0, some 6, some 8, some 9, some 3, some 10, some 4, some 5, some 7,
          some 2, none] k)
    (by decide) (by decide +kernel) (by decide +kernel)

/-!
## [lettre.adjonction] Adjoindre une racine ou les adjoindre toutes
*(p. 25)*
> 1° D'après les propositions II et III du premier Mémoire, on voit une grande différence entre
> adjoindre à une équation une des racines d'une équation auxiliaire ou les adjoindre toutes.
>
> Dans les deux cas, le groupe de l'équation se partage par l'adjonction en groupes tels, que
> l'on passe de l'un à l'autre par une même substitution; mais la condition que ces groupes aient
> les mêmes substitutions n'a lieu certainement que dans le second cas. Cela s'appelle la
> *décomposition propre*.

**Lean reading.** The group of the equation is `Gal(L/K)` for the splitting field `L` (finite
Galois). Adjoining quantities `E ⊇ K` replaces the group by `fixingSubgroup E`, and the group
splits into the cosets of that subgroup ("groupes tels que l'on passe de l'un à l'autre par une
même substitution"); this is Lagrange's partition and needs no statement. The claim is about when
the two coset decompositions coincide (`lettre.decomposition_propre`), i.e. when
`fixingSubgroup E` is normal. `adjonction_toutes` proves that adjoining *all* the roots of an
auxiliary equation (`E = K(roots of q)` for a `q` that splits in `L`) always gives a normal
subgroup, and `decomposition_propre_iff_normal` proves the full characterization: the
decomposition is proper exactly when `E/K` is normal (Galois), which by the primitive element
theorem means that `E` is obtained by adjoining all the roots of one auxiliary equation. Adjoining
one root `E = K(r)` gives a proper decomposition only when `K(r)` happens to contain the other
roots, which is what "certainement que dans le second cas" says.

**Status.** proved
-/

/-- Adjoining all the roots of an auxiliary equation gives a normal subgroup. -/
theorem adjonction_toutes {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (q : K[X]) (hq : (q.map (algebraMap K L)).Splits) :
    (IntermediateField.adjoin K (q.rootSet L)).fixingSubgroup.Normal := by
  have : IsSplittingField K (IntermediateField.adjoin K (q.rootSet L)) q :=
    IntermediateField.adjoin_rootSet_isSplittingField hq
  have : IsGalois K (IntermediateField.adjoin K (q.rootSet L)) :=
    isGalois_iff.mpr ⟨Algebra.isSeparable_tower_bot_of_isSeparable K _ L,
      Normal.of_isSplittingField q⟩
  infer_instance

/-- The decomposition given by adjoining `E` is proper iff `E/K` is normal (Galois). -/
theorem decomposition_propre_iff_normal {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L) :
    E.fixingSubgroup.Normal ↔ IsGalois K E :=
  InfiniteGalois.normal_iff_isGalois E

/-!
## [lettre.decomposition_propre] La décomposition propre
*(p. 25–26)*
> En d'autres termes, quand un groupe $G$ en contient un autre $H$, le groupe $G$ peut se partager
> en groupes, que l'on obtient chacun en opérant sur les permutations de $H$ une même
> substitution; en sorte que \[ G = H + HS + HS' + \dots. \] Et aussi il peut se diviser en
> groupes qui ont tous les mêmes substitutions, en sorte que \[ G = H + TH + T'H + \dots. \]
>
> Ces deux genres de décompositions ne coïncident pas ordinairement. Quand ils coïncident, la
> décomposition est dite *propre*.

**Lean reading.** `DecompositionPropre H` says that the partition of `G` into the classes `H S`
coincides with the partition into the classes `T H`: the set of right cosets equals the set of
left cosets, as sets of subsets of `G`. This is Galois's definition word for word; it is not
normality by definition. `decompositionPropre_iff_normal` proves that it is equivalent to
`H.Normal`, the modern notion that Galois introduces here. The second sentence is
`non_coincidence`: in the symmetric group on three letters, the stabilizer of a letter (a subgroup
of order 2) gives two different partitions, so the two kinds of decomposition do not coincide in
general.

**Status.** definition
-/

/-- **Décomposition propre**: the right cosets `H S` and the left cosets `T H` of `H` form the
same partition of `G`. -/
def DecompositionPropre {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Set.range (fun S : G => (fun h => h * S) '' (H : Set G)) =
    Set.range (fun T : G => (fun h => T * h) '' (H : Set G))

theorem decompositionPropre_iff_normal {G : Type*} [Group G] (H : Subgroup G) :
    DecompositionPropre H ↔ H.Normal := by
  constructor
  · intro h
    refine ⟨fun n hn g => ?_⟩
    -- the right coset `H g` is some left coset `T H`; it contains `g`
    obtain ⟨T, hT⟩ : (fun h => h * g) '' (H : Set G) ∈
        Set.range (fun T : G => (fun h => T * h) '' (H : Set G)) := h ▸ ⟨g, rfl⟩
    have hT' : (fun h => T * h) '' (H : Set G) = (fun h => h * g) '' (H : Set G) := hT
    have hg : g ∈ (fun h => T * h) '' (H : Set G) := by
      rw [hT']; exact ⟨1, H.one_mem, one_mul g⟩
    obtain ⟨h0, hh0, hgT⟩ := hg
    have hgn : g * n ∈ (fun h => h * g) '' (H : Set G) := by
      rw [← hT']
      exact ⟨h0 * n, H.mul_mem hh0 hn, by simp only [← hgT, mul_assoc]⟩
    obtain ⟨m, hm, hmg⟩ := hgn
    have : g * n * g⁻¹ = m := by
      simp only at hmg
      rw [← hmg]; group
    rw [this]; exact hm
  · intro hN
    ext A
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨S, ?_⟩
      show (fun h => S * h) '' (H : Set G) = (fun h => h * S) '' (H : Set G)
      ext x
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨S * h * S⁻¹, hN.conj_mem h hh S, by group⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨S⁻¹ * h * S, by simpa using hN.conj_mem h hh S⁻¹, by group⟩
    · rintro ⟨T, rfl⟩
      refine ⟨T, ?_⟩
      show (fun h => h * T) '' (H : Set G) = (fun h => T * h) '' (H : Set G)
      ext x
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨T⁻¹ * h * T, by simpa using hN.conj_mem h hh T⁻¹, by group⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨T * h * T⁻¹, hN.conj_mem h hh T, by group⟩

/-- The two decompositions do not coincide in general: the stabilizer of a letter in the
symmetric group on three letters. -/
theorem non_coincidence :
    ¬ DecompositionPropre (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) := by
  rw [decompositionPropre_iff_normal]
  intro h
  have h1 : Equiv.swap (0 : Fin 3) 1 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
    rw [MulAction.mem_stabilizer_iff]; decide
  have h2 := h.conj_mem _ h1 (Equiv.swap 1 2)
  rw [MulAction.mem_stabilizer_iff] at h2
  revert h2; decide

/-!
## [lettre.sans_decomposition] Groupe sans décomposition propre
*(p. 26)*
> Il est aisé de voir que, quand le groupe d'une équation n'est susceptible d'aucune
> décomposition propre, on aura beau transformer cette équation, les groupes des équations
> transformées auront toujours le même nombre de permutations.

**Lean reading.** A *transformed equation* is an equation `q` whose roots are rational functions
of the roots of `p`, i.e. `q` splits in the splitting field of `p`. "N'est susceptible d'aucune
décomposition propre" is read literally with `DecompositionPropre`: every proper decomposition
is trivial (`H = ⊥` or `H = ⊤`). `sans_decomposition` proves that the group of `q` then has
either one permutation or as many as the group of `p`: restriction is a surjection
`p.Gal → q.Gal` whose kernel gives a proper decomposition. The first case is the transformed
equation whose roots are all rational, which Galois tacitly excludes. No characteristic
assumption is needed.

**Status.** proved
-/

theorem sans_decomposition {K : Type*} [Field K] (p q : K[X])
    [Fact ((q.map (algebraMap K p.SplittingField)).Splits)]
    (hp : ∀ H : Subgroup p.Gal, DecompositionPropre H → H = ⊥ ∨ H = ⊤) :
    Nat.card q.Gal = 1 ∨ Nat.card q.Gal = Nat.card p.Gal := by
  set f := Gal.restrict q p.SplittingField
  have hf : Function.Surjective f := Gal.restrict_surjective q p.SplittingField
  rcases hp f.ker ((decompositionPropre_iff_normal _).mpr f.normal_ker) with h | h
  · right
    exact (Nat.card_congr (Equiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp h, hf⟩)).symm
  · left
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨1⟩⟩
    obtain ⟨a', rfl⟩ := hf a
    obtain ⟨b', rfl⟩ := hf b
    have ha : a' ∈ f.ker := h ▸ Subgroup.mem_top a'
    have hb : b' ∈ f.ker := h ▸ Subgroup.mem_top b'
    rw [MonoidHom.mem_ker] at ha hb
    change f a' = f b'
    rw [ha, hb]

/-!
## [lettre.deux_equations] Résolution au moyen de deux équations
*(p. 26)*
> Au contraire, quand le groupe d'une équation est susceptible d'une décomposition propre, en
> sorte qu'il se partage en $M$ groupes de $N$ permutations, on pourra résoudre l'équation donnée
> au moyen de deux équations: l'une aura un groupe de $M$ permutations, l'autre un de $N$
> permutations.

**Lean reading.** The group is `Gal(L/K)` (`L/K` finite Galois) and the proper decomposition is a
subgroup `H` with `DecompositionPropre H`, of index `M` and order `N`. The two equations are the
auxiliary equation whose splitting field is `E = fixedField H` and the given equation over `E`.
`deux_equations` proves that `E/K` is Galois with a group of `M = [G : H]` elements and `L/E`
is Galois with a group of `N = |H|` elements, and `|G| = M · N`.

**Status.** proved
-/

theorem deux_equations {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (H : Subgroup Gal(L/K)) (hH : DecompositionPropre H) :
    IsGalois K (IntermediateField.fixedField H) ∧
      Nat.card Gal(IntermediateField.fixedField H/K) = H.index ∧
      IsGalois (IntermediateField.fixedField H) L ∧
      Nat.card Gal(L/IntermediateField.fixedField H) = Nat.card H ∧
      Nat.card Gal(L/K) = H.index * Nat.card H := by
  have : H.Normal := (decompositionPropre_iff_normal H).mp hH
  refine ⟨inferInstance, ?_, inferInstance, ?_, (Subgroup.index_mul_card H).symm⟩
  · rw [← Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv]
    rfl
  · rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_fixedField_eq_card]

/-!
## [lettre.epuisement] Épuiser les décompositions propres; le critère de résolubilité
*(p. 26)*
> Lors donc qu'on aura épuisé sur le groupe d'une équation tout ce qu'il y a de décompositions
> propres possibles sur ce groupe, on arrivera à des groupes qu'on pourra transformer, mais dont
> les permutations seront toujours en même nombre.
>
> Si ces groupes ont chacun un nombre premier de permutations, l'équation sera soluble par
> radicaux; sinon, non.

**Lean reading.** Exhausting the proper decompositions is a chain
`G = G₀ ⊇ G₁ ⊇ … ⊇ Gₙ = 1` in which each `Gᵢ₊₁` gives a proper decomposition of `Gᵢ` and no
proper decomposition of `Gᵢ` lies strictly between (`SuiteDePropres`); the "groups" reached are
the factors, with `[Gᵢ : Gᵢ₊₁]` permutations each (they have no proper decomposition, and by
`lettre.sans_decomposition` keep their number of permutations under any transformation).
`exists_suiteDePropres` proves that every finite group admits such a chain. The criterion is
read with "sinon, non" at full strength: `isSolvable_iff_forall_suite` proves that a finite group
is solvable iff *every* such chain has prime indices, and iff *some* chain has
(`isSolvable_iff_exists_suite`); so the outcome does not depend on the chain, which is also what
"toujours en même nombre" asserts about the factors (Jordan–Hölder, which is not needed here).
`soluble_iff_suite` translates this for an irreducible equation in characteristic zero:
solvable by radicals iff every (or one) chain of proper decompositions of its group has prime
indices. This is Galois's main theorem (Mémoire, Proposition V) in the letter's words.

**Status.** proved
-/

/-- **Suite de décompositions propres épuisée**: `s 0 = ⊤`, `s n = ⊥`, each `s (i+1)` gives a
proper decomposition of `s i`, and none lies strictly between. -/
def SuiteDePropres {G : Type*} [Group G] (n : ℕ) (s : ℕ → Subgroup G) : Prop :=
  s 0 = ⊤ ∧ s n = ⊥ ∧ ∀ i < n, s (i + 1) < s i ∧
    DecompositionPropre ((s (i + 1)).subgroupOf (s i)) ∧
    ∀ K : Subgroup G, s (i + 1) < K → K < s i → ¬ DecompositionPropre (K.subgroupOf (s i))

section Suites

variable {G : Type*} [Group G]

/-- Existence of a chain starting from any subgroup. -/
lemma exists_suite_from [Finite G] (A : Subgroup G) :
    ∃ n : ℕ, ∃ s : ℕ → Subgroup G, s 0 = A ∧ s n = ⊥ ∧ ∀ i < n, s (i + 1) < s i ∧
      DecompositionPropre ((s (i + 1)).subgroupOf (s i)) ∧
      ∀ K : Subgroup G, s (i + 1) < K → K < s i →
        ¬ DecompositionPropre (K.subgroupOf (s i)) := by
  induction h : Nat.card A using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases hA : A = ⊥
    · exact ⟨0, fun _ => A, rfl, hA, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · let S : Set (Subgroup G) :=
        {B | B < A ∧ DecompositionPropre (B.subgroupOf A)}
      have hS : S.Nonempty := ⟨⊥, bot_lt_iff_ne_bot.mpr hA, by
        rw [decompositionPropre_iff_normal, Subgroup.bot_subgroupOf]; infer_instance⟩
      obtain ⟨B, ⟨hBA, hBn⟩, hmax⟩ := WellFounded.has_min wellFounded_gt S hS
      have hcard : Nat.card B < m := h ▸ Subgroup.card_lt_of_lt hBA
      obtain ⟨n, t, ht0, htn, ht⟩ := ih _ hcard B rfl
      refine ⟨n + 1, fun i => Nat.casesOn i A t, rfl, htn, fun i hi => ?_⟩
      rcases i with _ | i
      · simp only [ht0]
        refine ⟨hBA, hBn, fun K hBK hKA hK => hmax K ⟨hKA, hK⟩ hBK⟩
      · exact ht i (by omega)

theorem exists_suiteDePropres [Finite G] : ∃ n s, SuiteDePropres (G := G) n s :=
  exists_suite_from ⊤

/-- A maximal proper decomposition has a simple quotient. -/
lemma isSimpleGroup_quotient {A B : Subgroup G} (hBA : B < A)
    (hBn : (B.subgroupOf A).Normal)
    (hmax : ∀ K : Subgroup G, B < K → K < A → ¬ (K.subgroupOf A).Normal) :
    IsSimpleGroup (A ⧸ B.subgroupOf A) := by
  have hne : B.subgroupOf A ≠ ⊤ := by
    intro h
    rw [Subgroup.subgroupOf_eq_top] at h
    exact (not_le_of_gt hBA) h
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top_of_normal := fun N hN => ?_ }
  · obtain ⟨x, hx⟩ : ∃ x : A, x ∉ B.subgroupOf A := by
      by_contra h; push Not at h
      exact hne (eq_top_iff.mpr fun x _ => h x)
    exact ⟨1, QuotientGroup.mk x, fun e => hx ((QuotientGroup.eq_one_iff x).mp e.symm)⟩
  · set M := N.comap (QuotientGroup.mk' (B.subgroupOf A))
    have hMn : M.Normal := Subgroup.Normal.comap hN _
    have hBM : B.subgroupOf A ≤ M := fun x hx => by
      simp [M, (QuotientGroup.eq_one_iff x).mpr hx, N.one_mem]
    let K := M.map A.subtype
    have hKA : K ≤ A := by
      rintro _ ⟨x, -, rfl⟩; exact x.2
    have hMK : K.subgroupOf A = M := by
      ext x; simp [K, Subgroup.mem_subgroupOf]
    have hBK : B ≤ K := fun x hx => ⟨⟨x, hBA.le hx⟩, hBM hx, rfl⟩
    by_cases h1 : K = B
    · left
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have : x ∈ M := hy
      rw [← hMK, h1] at this
      exact (QuotientGroup.eq_one_iff x).mpr this
    · by_cases h2 : K = A
      · right
        rw [eq_top_iff]
        intro y _
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        have : x ∈ K.subgroupOf A := by rw [h2]; simp
        rw [hMK] at this
        exact this
      · exfalso
        exact hmax K (lt_of_le_of_ne hBK (Ne.symm h1)) (lt_of_le_of_ne hKA h2) (hMK ▸ hMn)

lemma isSolvable_of_mulEquiv {H H' : Type*} [Group H] [Group H'] (e : H ≃* H')
    [Group.IsSolvable H] : Group.IsSolvable H' :=
  Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

/-- Prime indices along a chain ⇒ solvable. -/
theorem isSolvable_of_suite {n : ℕ} {s : ℕ → Subgroup G} (hs : SuiteDePropres n s)
    (hp : ∀ i < n, ((s (i + 1)).relIndex (s i)).Prime) : Group.IsSolvable G := by
  obtain ⟨h0, hn, hstep⟩ := hs
  have key : ∀ k ≤ n, Group.IsSolvable (s (n - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hn]
      infer_instance
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set i := n - (k + 1)
      have hi : i < n := by omega
      have hi1 : n - k = i + 1 := by omega
      rw [hi1] at ih'
      obtain ⟨hlt, hdec, -⟩ := hstep i hi
      set N := (s (i + 1)).subgroupOf (s i)
      have hN : N.Normal := (decompositionPropre_iff_normal _).mp hdec
      have : Group.IsSolvable N :=
        isSolvable_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hlt.le).symm
      have hcard : Nat.card (s i ⧸ N) = ((s (i + 1)).relIndex (s i)) := rfl
      have : Fact (Nat.card (s i ⧸ N)).Prime := ⟨hcard ▸ hp i hi⟩
      have : IsCyclic (s i ⧸ N) := isCyclic_of_prime_card rfl
      have : Group.IsSolvable (s i ⧸ N) := Group.isSolvable_of_comm (fun a b => by
        obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := s i ⧸ N)
        obtain ⟨x, rfl⟩ := hg a; obtain ⟨y, rfl⟩ := hg b
        simp only [← _root_.zpow_add, add_comm])
      exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
        (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  have := key n le_rfl
  rw [Nat.sub_self, h0] at this
  exact isSolvable_of_mulEquiv Subgroup.topEquiv

/-- Solvable ⇒ every chain has prime indices. -/
theorem prime_of_suite [Finite G] [Group.IsSolvable G] {n : ℕ} {s : ℕ → Subgroup G}
    (hs : SuiteDePropres n s) : ∀ i < n, ((s (i + 1)).relIndex (s i)).Prime := by
  intro i hi
  obtain ⟨-, -, hstep⟩ := hs
  obtain ⟨hlt, hdec, hmax⟩ := hstep i hi
  have hN := (decompositionPropre_iff_normal _).mp hdec
  have hS : IsSimpleGroup (s i ⧸ (s (i + 1)).subgroupOf (s i)) :=
    isSimpleGroup_quotient hlt hN (fun K h1 h2 hK =>
      hmax K h1 h2 ((decompositionPropre_iff_normal _).mpr hK))
  have : Group.IsSolvable (s i ⧸ (s (i + 1)).subgroupOf (s i)) := inferInstance
  have hcomm := (IsSimpleGroup.comm_iff_isSolvable).mpr this
  let _ : CommGroup (s i ⧸ (s (i + 1)).subgroupOf (s i)) :=
    { (inferInstance : Group (s i ⧸ (s (i + 1)).subgroupOf (s i))) with mul_comm := hcomm }
  exact IsSimpleGroup.prime_card

theorem isSolvable_iff_forall_suite [Finite G] : Group.IsSolvable G ↔
    ∀ n s, SuiteDePropres (G := G) n s → ∀ i < n, ((s (i + 1)).relIndex (s i)).Prime := by
  constructor
  · intro _ n s hs; exact prime_of_suite hs
  · intro h
    obtain ⟨n, s, hs⟩ := exists_suiteDePropres (G := G)
    exact isSolvable_of_suite hs (h n s hs)

theorem isSolvable_iff_exists_suite [Finite G] : Group.IsSolvable G ↔
    ∃ n s, SuiteDePropres (G := G) n s ∧ ∀ i < n, ((s (i + 1)).relIndex (s i)).Prime := by
  constructor
  · intro _
    obtain ⟨n, s, hs⟩ := exists_suiteDePropres (G := G)
    exact ⟨n, s, hs, prime_of_suite hs⟩
  · rintro ⟨n, s, hs, h⟩
    exact isSolvable_of_suite hs h

end Suites

theorem soluble_iff_suite {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {p : K[X]} (hp : Irreducible p) :
    SolubleParRadicaux p Ω ↔ ∀ n s, SuiteDePropres (G := p.Gal) n s →
      ∀ i < n, ((s (i + 1)).relIndex (s i)).Prime := by
  rw [soluble_iff_isSolvable hp, isSolvable_iff_forall_suite]


/-!
## [lettre.plus_petit_indecomposable] Le plus petit groupe indécomposable non premier
*(p. 26)*
> Le plus petit nombre de permutations que puisse avoir un groupe indécomposable, quand ce
> nombre n'est pas premier, est $5 · 4 · 3$.

**Lean reading.** "Indécomposable" is read with Galois's own notion: a nontrivial group with no
proper decomposition other than the trivial ones (`Indecomposable`), which is
`IsSimpleGroup` (`indecomposable_iff`). The claim is a least element, so both halves are proved
(`plus_petit_indecomposable`, an `IsLeast`): the alternating group on five letters is
indecomposable with `5 · 4 · 3 = 60` permutations (mathlib's `alternatingGroup.isSimpleGroup`),
and every indecomposable group with fewer than 60 permutations has a prime number of them
(`simple_card_lt_sixty`, proved here by Sylow's theorems: for each composite order `n < 60`
a Sylow subgroup is forced to be normal, by Sylow's congruences, by the embedding of a simple
group into the permutations of its Sylow subgroups, or, for `n = 30` and `n = 56`, by counting
elements of prime order; groups of prime-power order have a nontrivial centre). As Galois's
remark is meant to show (equations of degree at most 4 are solvable), every group with fewer than
60 permutations is solvable (`isSolvable_of_card_lt_sixty`).

**Status.** proved
-/

/-- **Groupe indécomposable**: nontrivial, with no proper decomposition except the trivial ones. -/
def Indecomposable (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ H : Subgroup G, DecompositionPropre H → H = ⊥ ∨ H = ⊤

theorem indecomposable_iff (G : Type*) [Group G] : Indecomposable G ↔ IsSimpleGroup G := by
  constructor
  · rintro ⟨hn, h⟩
    exact { eq_bot_or_eq_top_of_normal := fun H hH => h H ((decompositionPropre_iff_normal H).mpr hH) }
  · intro h
    exact ⟨inferInstance, fun H hH =>
      @IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ h H ((decompositionPropre_iff_normal H).mp hH)⟩

theorem plus_petit_indecomposable :
    IsLeast {n : ℕ | ¬ n.Prime ∧ ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Indecomposable G ∧ Nat.card G = n} (5 * 4 * 3) := by
  constructor
  · refine ⟨by norm_num, alternatingGroup (Fin 5), inferInstance, inferInstance,
      (indecomposable_iff _).mpr (alternatingGroup.isSimpleGroup (by simp)), ?_⟩
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  · rintro n ⟨hn, G, _, _, hG, rfl⟩
    have := (indecomposable_iff G).mp hG
    by_contra h
    exact hn (simple_card_lt_sixty (by omega))

/-- Every group with fewer than 60 elements is solvable. -/
theorem isSolvable_of_card_lt_sixty : ∀ (n : ℕ) (G : Type) [Group G] [Finite G],
    Nat.card G = n → n < 60 → Group.IsSolvable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hG hn
    rcases subsingleton_or_nontrivial G with hs | hs
    · infer_instance
    by_cases hsimple : IsSimpleGroup G
    · have hp : (Nat.card G).Prime := simple_card_lt_sixty (by omega)
      have : Fact (Nat.card G).Prime := ⟨hp⟩
      have : IsCyclic G := isCyclic_of_prime_card rfl
      exact Group.isSolvable_of_comm (fun a b => by
        obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := G)
        obtain ⟨x, rfl⟩ := hg a; obtain ⟨y, rfl⟩ := hg b
        simp only [← _root_.zpow_add, add_comm])
    · obtain ⟨N, hN, hbot, htop⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra h
        push Not at h
        apply hsimple
        exact { eq_bot_or_eq_top_of_normal := fun N hN =>
          (em (N = ⊥)).elim Or.inl (fun hb => Or.inr (h N hN hb)) }
      have h1 : Nat.card N < n := by
        have := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr htop)
        rwa [Subgroup.card_top, hG] at this
      have h2 : Nat.card (G ⧸ N) < n := by
        have hidx := Subgroup.index_mul_card N
        have hc : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hbot
        have hpos : 0 < Nat.card G := Nat.card_pos
        change N.index < n
        rw [← hG]
        nlinarith
      have : Group.IsSolvable N := ih _ (by omega) N rfl (by omega)
      have : Group.IsSolvable (G ⧸ N) := ih _ (by omega) (G ⧸ N) rfl (by omega)
      exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
        (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

/-!
## [lettre.methode_de_gauss] Les décompositions de M. Gauss
*(p. 26–27)*
> 2° Les décompositions les plus simples sont celles qui ont lieu par la méthode de M. Gauss.
>
> Comme ces décompositions sont évidentes, même dans la forme actuelle du groupe de l'équation,
> il est inutile de s'arrêter longtemps sur cet objet.

**Lean reading.** Gauss's method splits an equation of degree `mn` into `m` factors of degree
`n` by one auxiliary equation of degree `m`; on the group, the roots fall into `m` blocks of `n`
letters (`lettre.primitives`, and `non_primitive_iff` in `AnalyseMemoire.lean`). "Les plus
simples" and "évidentes" are judgements, not statements; nothing to formalize.

**Status.** remark
-/

/-!
## [lettre.primitives] Équations primitives
*(p. 27)*
> J'ai appelé *primitives* les équations qui ne peuvent se simplifier par la méthode de M. Gauss;
> non que ces équations soient réellement indécomposables, puisqu'elles peuvent même se résoudre
> par radicaux.

**Lean reading.** As in the announcement (`annonce.non_primitives`), an equation is *primitive*
when its group acts primitively on its roots (`EquationPrimitive`): no system of blocks, i.e. no
Gauss decomposition. The second clause says that primitive equations can still be solvable by
radicals, so primitivity is not indecomposability of the group. `cubique_primitive_soluble`
proves that every irreducible cubic (characteristic zero) is primitive (its degree is prime) and
solvable by radicals (its group embeds in the symmetric group on three letters), and
`primitive_soluble_existe` exhibits one: `X³ - 2` over `ℚ`, whose irreducibility is proved from
the 2-adic valuation (`2` is not a cube in `ℚ`). That such an equation is "not really
indecomposable" is `primitive_decomposable`: the group of `X³ - 2` over `ℚ` is the whole symmetric
group on its three roots (mathlib's `galActionHom_bijective_of_prime_degree'`: one real root, two
non-real ones), of order 6, so it is not `Indecomposable` (by `simple_card_lt_sixty`). Solvability
alone would not suffice here: a cyclic cubic is primitive and solvable, and its group of order 3
is indecomposable in Galois's sense.

**Status.** definition
-/

/-- **Équation primitive**: the group of the equation acts primitively on the roots. -/
def EquationPrimitive {K : Type*} [Field K] (p : K[X]) (Ω : Type*) [Field Ω] [Algebra K Ω]
    [Fact ((p.map (algebraMap K Ω)).Splits)] : Prop :=
  MulAction.IsPreprimitive p.Gal (p.rootSet Ω)

theorem cubique_primitive_soluble {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {p : K[X]} (hp : Irreducible p) (h3 : p.natDegree = 3) :
    @EquationPrimitive K _ p Ω _ _ (splits_fact p) ∧ SolubleParRadicaux p Ω := by
  have := splits_fact (Ω := Ω) p
  have hc : Nat.card (p.rootSet Ω) = 3 := (card_rootSet p hp).trans h3
  refine ⟨?_, ?_⟩
  · have := Gal.galAction_isPretransitive p Ω hp
    exact MulAction.IsPreprimitive.of_prime_card (hc ▸ Nat.prime_three)
  · rw [soluble_iff_isSolvable hp]
    have : Group.IsSolvable (Equiv.Perm (p.rootSet Ω)) := Equiv.Perm.isSolvable (by omega)
    exact Group.isSolvable_of_isSolvable_injective (Gal.galActionHom_injective p Ω)

lemma irreducible_X3_sub_2 : Irreducible (X ^ 3 - C 2 : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
  intro b hb
  have h0 : b ≠ 0 := by rintro rfl; norm_num at hb
  have := congrArg (padicValRat 2) hb
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) one_lt_two; simpa using this
  rw [padicValRat.pow, h2] at this
  push_cast at this
  omega

theorem primitive_soluble_existe :
    @EquationPrimitive ℚ _ (X ^ 3 - C 2) (AlgebraicClosure ℚ) _ _ (splits_fact _) ∧
      SolubleParRadicaux (X ^ 3 - C 2 : ℚ[X]) (AlgebraicClosure ℚ) :=
  cubique_primitive_soluble irreducible_X3_sub_2 (natDegree_X_pow_sub_C _)

/-- The primitive solvable equation `X³ - 2` is not indecomposable: its group has 6 elements. -/
theorem primitive_decomposable :
    Nat.card (X ^ 3 - C 2 : ℚ[X]).Gal = 6 ∧ ¬ Indecomposable (X ^ 3 - C 2 : ℚ[X]).Gal := by
  classical
  have hdeg : (X ^ 3 - C 2 : ℚ[X]).natDegree = 3 := natDegree_X_pow_sub_C _
  have hR : Fintype.card ((X ^ 3 - C 2 : ℚ[X]).rootSet ℝ) ≤ 1 := by
    rw [Fintype.card_le_one_iff_subsingleton]
    constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [mem_rootSet] at hx hy
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hx hy
    exact Subtype.ext ((Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective
      (by simp only [hx.2, hy.2]))
  have hC : Fintype.card ((X ^ 3 - C 2 : ℚ[X]).rootSet ℂ) = 3 := by
    have := splits_fact (Ω := ℂ) (X ^ 3 - C 2 : ℚ[X])
    rw [← Nat.card_eq_fintype_card, card_rootSet _ irreducible_X3_sub_2, hdeg]
  have hbij := Gal.galActionHom_bijective_of_prime_degree' irreducible_X3_sub_2
    (by rw [hdeg]; exact Nat.prime_three) (by omega) (by omega)
  have hcard : Nat.card (X ^ 3 - C 2 : ℚ[X]).Gal = 6 := by
    rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_perm, Nat.card_eq_fintype_card, hC]
    rfl
  refine ⟨hcard, fun h => ?_⟩
  have := (indecomposable_iff _).mp h
  have h6 := simple_card_lt_sixty (G := (X ^ 3 - C 2 : ℚ[X]).Gal) (by rw [hcard]; norm_num)
  rw [hcard] at h6
  norm_num at h6

/-!
## [lettre.primitive_degre] Le degré d'une équation primitive soluble
*(p. 27)*
> On trouvera ci-jointe [Note: Galois parle des manuscrits, jusqu'ici inédits, que nous
> publions. \\ (J. Liouville.)] la démonstration des théorèmes suivants:
>
> 1° Pour qu'une équation primitive soit soluble par radicaux, elle doit être du degré
> $p^{\nu}$, $p$ étant premier.

**Lean reading.** The same statement as `annonce.degre_primitif`, proved the same way:
`primitive_degre` for an irreducible primitive equation in characteristic zero, from the
group-theoretic `card_eq_prime_pow` (a solvable primitive permutation group has a regular normal
abelian subgroup of prime exponent, `exists_regular_normal`).

**Status.** proved
-/

theorem primitive_degre {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {p : K[X]} (hp : Irreducible p)
    (hprim : @EquationPrimitive K _ p Ω _ _ (splits_fact p))
    (hs : SolubleParRadicaux p Ω) : ∃ q ν : ℕ, q.Prime ∧ p.natDegree = q ^ ν := by
  have := splits_fact (Ω := Ω) p
  have := faithful (Ω := Ω) p
  have : MulAction.IsPreprimitive p.Gal (p.rootSet Ω) := hprim
  have : Group.IsSolvable p.Gal := (soluble_iff_isSolvable hp).mp hs
  have : Nonempty (p.rootSet Ω) := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (degree_pos_of_irreducible hp).ne'
    exact ⟨⟨x, mem_rootSet.mpr ⟨hp.ne_zero, hx⟩⟩⟩
  obtain ⟨q, ν, hq, h⟩ := card_eq_prime_pow (G := p.Gal) (X := p.rootSet Ω)
  exact ⟨q, ν, hq, (card_rootSet (Ω := Ω) p hp) ▸ h⟩


/-!
## [lettre.forme_lineaire] Les permutations d'une équation primitive soluble
*(p. 27)*
> 2° Toutes les permutations d'une pareille équation sont de la forme
> \[ x_{k, l, m\dots} \mid x_{ak+bl+cm+\dots+h,\: a'k+b'l+c'm+\dots+h',\: a”k+\dots\dots}, \]
> $k$, $l$, $m$, \dots\ étant $\nu$ indices, qui, prenant chacun $p$ valeurs, indiquent toutes les
> racines. Les indices sont pris suivant le module $p$; c'est-à-dire que la racine sera la même
> quand on ajoutera à l'un des indices un multiple de $p$.

**Lean reading.** For a solvable primitive group (faithful, on a finite set of at least two
letters, which is the group of a primitive equation solvable by radicals), `forme_lineaire`
proves the existence of a labelling `e` of the letters by `ν` indices modulo a prime `q` (an
equivalence with `Fin ν → ZMod q`) in which every permutation of the group is an invertible
linear substitution of the indices followed by a translation, `x ↦ A x + h`. The labelling is
Galois's: the regular normal subgroup `N` of `exists_regular_normal` is an elementary abelian
`q`-group, i.e. a vector space over `ZMod q`; letters are labelled by the element of `N` carrying
a base letter to them, and conjugation by `g` is a linear automorphism of `N`.
`forme_lineaire_equation` is Galois's statement for an equation: the roots of an irreducible
primitive equation of degree at least 2, solvable by radicals, in characteristic zero, can be
labelled by `ν` indices modulo a prime `q` so that every permutation of its group is
`x ↦ A x + h` (the group is faithful on the roots by `Gal.galActionHom_injective`).

**Status.** proved
-/

theorem forme_lineaire {G X : Type*} [Group G] [MulAction G X] [Finite G] [Finite X]
    [FaithfulSMul G X] [MulAction.IsPreprimitive G X] [Nontrivial X] [Group.IsSolvable G] :
    ∃ q ν : ℕ, q.Prime ∧ ∃ e : X ≃ (Fin ν → ZMod q), ∀ g : G,
      ∃ A : (Fin ν → ZMod q) ≃ₗ[ZMod q] (Fin ν → ZMod q), ∃ h : Fin ν → ZMod q,
        ∀ x, e (g • e.symm x) = A x + h := by
  obtain ⟨N, hNn, hab, htr, hreg, q, hq, hqN⟩ := exists_regular_normal (G := G) (X := X)
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have : Fact (q + 1).Prime := ⟨hq⟩
  let instC : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun a b => Subtype.ext (hab a a.2 b b.2) }
  let instM : Module (ZMod (q + 1)) (Additive N) := AddCommMonoid.zmodModule (fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact Subtype.ext (by simpa using hqN _ (Additive.toMul x).2))
  let B := Module.finBasis (ZMod (q + 1)) (Additive N)
  obtain ⟨x0⟩ : Nonempty X := inferInstance
  let ev : N → X := fun n => (n : G) • x0
  have hev : Function.Bijective ev := by
    constructor
    · intro n m h
      have h' : ((m : G)⁻¹ * n) • x0 = x0 := by
        simp only [ev] at h
        rw [mul_smul, h, inv_smul_smul]
      have := hreg _ (N.mul_mem (N.inv_mem m.2) n.2) x0 h'
      rw [inv_mul_eq_one] at this
      exact Subtype.ext this.symm
    · intro y
      obtain ⟨n, hn⟩ := htr.exists_smul_eq x0 y
      exact ⟨n, hn⟩
  let E := Equiv.ofBijective ev hev
  let e : X ≃ (Fin (Module.finrank (ZMod (q + 1)) (Additive N)) → ZMod (q + 1)) :=
    E.symm.trans (Additive.ofMul.trans B.equivFun.toEquiv)
  refine ⟨q + 1, _, hq, e, fun g => ?_⟩
  obtain ⟨m, hm⟩ := htr.exists_smul_eq x0 (g • x0)
  let c : Additive N ≃+ Additive N := MulEquiv.toAdditive (MulAut.conjNormal g)
  let cl : Additive N ≃ₗ[ZMod (q + 1)] Additive N := { c with map_smul' := ZMod.map_smul c }
  refine ⟨B.equivFun.symm.trans (cl.trans B.equivFun), B.equivFun (Additive.ofMul m),
    fun x => ?_⟩
  set n : N := Additive.toMul (B.equivFun.symm x) with hn
  have he : e.symm x = ev n := rfl
  have hg : g • ev n = ev (MulAut.conjNormal g n * m) := by
    simp only [ev, MulAut.conjNormal_apply, Subgroup.coe_mul, mul_smul]
    rw [show (m : G) • x0 = g • x0 from hm, inv_smul_smul]
  have he2 : ∀ k : N, e (ev k) = B.equivFun (Additive.ofMul k) := by
    intro k
    change B.equivFun (Additive.ofMul (E.symm (E k))) = _
    rw [Equiv.symm_apply_apply]
  rw [he, hg, he2, ofMul_mul, map_add]
  rfl

theorem forme_lineaire_equation {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    (h2 : 2 ≤ p.natDegree) (hprim : EquationPrimitive p Ω) (hs : SolubleParRadicaux p Ω) :
    ∃ q ν : ℕ, q.Prime ∧ ∃ e : p.rootSet Ω ≃ (Fin ν → ZMod q), ∀ σ : p.Gal,
      ∃ A : (Fin ν → ZMod q) ≃ₗ[ZMod q] (Fin ν → ZMod q), ∃ h : Fin ν → ZMod q,
        ∀ x, e (σ • e.symm x) = A x + h := by
  have := faithful (Ω := Ω) p
  have : MulAction.IsPreprimitive p.Gal (p.rootSet Ω) := hprim
  have : Group.IsSolvable p.Gal := (soluble_iff_isSolvable hp).mp hs
  have : Nontrivial (p.rootSet Ω) := by
    rw [← Finite.one_lt_card_iff_nontrivial, card_rootSet p hp]; omega
  exact forme_lineaire

/-!
## [lettre.ordre_affine] L'ordre du groupe linéaire
*(p. 27)*
> Le groupe qu'on obtient en opérant toutes les substitutions de cette forme linéaire contient,
> en tout, \[ p^{\nu} (p^{\nu} - 1) (p^{\nu} - p) \dots (p^{\nu} - p^{\nu-1}) \text{ permutations.} \]

**Lean reading.** `groupeAffine ν q` is the group of all substitutions `x ↦ A x + h` of
`(ZMod q)^ν`, `A` invertible linear (a subgroup of the permutations of the `q^ν` letters).
`ordre_affine` proves that it has `q^ν ∏_{i<ν} (q^ν - q^i)` elements: a substitution determines
`h` (its value at `0`) and then `A`, and `|GL(ν, q)| = ∏ (q^ν - q^i)` (mathlib's
`Matrix.card_GL_field`). This is the formula Galois writes, with `p` for `q`.

**Status.** proved
-/

/-- The affine group: the substitutions `x ↦ A x + h` of `(ZMod q)^ν`. -/
def groupeAffine (ν q : ℕ) : Subgroup (Equiv.Perm (Fin ν → ZMod q)) where
  carrier := {σ | ∃ A : (Fin ν → ZMod q) ≃ₗ[ZMod q] (Fin ν → ZMod q), ∃ h, ∀ x, σ x = A x + h}
  mul_mem' := by
    rintro σ τ ⟨A, h, hσ⟩ ⟨A', h', hτ⟩
    exact ⟨A'.trans A, A h' + h, fun x => by
      simp only [Equiv.Perm.mul_apply, hσ, hτ, map_add, LinearEquiv.trans_apply, add_assoc]⟩
  one_mem' := ⟨LinearEquiv.refl _ _, 0, fun x => by simp⟩
  inv_mem' := by
    rintro σ ⟨A, h, hσ⟩
    refine ⟨A.symm, -A.symm h, fun y => ?_⟩
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hσ, map_add, map_neg,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    abel

theorem ordre_affine (ν q : ℕ) [Fact q.Prime] :
    Nat.card (groupeAffine ν q) = q ^ ν * ∏ i : Fin ν, (q ^ ν - q ^ (i : ℕ)) := by
  classical
  let V := Fin ν → ZMod q
  let f : (V ≃ₗ[ZMod q] V) × V → groupeAffine ν q := fun Ah =>
    ⟨(Ah.1.toEquiv).trans (Equiv.addRight Ah.2), Ah.1, Ah.2, fun x => rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨A, h⟩ ⟨A', h'⟩ heq
      have e := fun x => congrArg (fun σ : groupeAffine ν q => (σ : Equiv.Perm V) x) heq
      simp only [f, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight] at e
      have hh : h = h' := by simpa using e 0
      subst hh
      refine Prod.ext (LinearEquiv.ext fun x => by simpa using e x) rfl
    · rintro ⟨σ, A, h, hσ⟩
      exact ⟨(A, h), Subtype.ext (Equiv.ext fun x => (hσ x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, mul_comm]
  congr 1
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [← Nat.card_congr ((Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)).toEquiv), Matrix.card_GL_field,
      ZMod.card]

/-!
## [lettre.pas_tous_solubles] Le groupe linéaire n'est pas soluble en général
*(p. 27)*
> Il s'en faut que, dans cette généralité, les équations qui lui répondent soient solubles par
> radicaux.

**Lean reading.** Read on the group: the full group of linear substitutions is not solvable in
general (an equation with this group is then not solvable by radicals, `soluble_iff_isSolvable`).
`pas_tous_solubles` proves that the affine group of the plane over `ZMod 5` (25 letters) is not
solvable: it contains a faithful copy of `SL(2, 5)`, whose quotient `PSL(2, 5)` is simple (mathlib's
`rank_two_simple`) and not commutative (two explicit substitutions of the projective line, `k ↦ k + 1`
and `k ↦ 4k`, do not commute), hence not solvable.

**Status.** proved
-/

/-- `k ↦ k + 1` on the projective line over `ZMod 5`. -/
def matT5 : SL(2, ZMod 5) := ⟨!![1, 1; 0, 1], by decide⟩
/-- `k ↦ 4k` on the projective line over `ZMod 5`. -/
def matD5 : SL(2, ZMod 5) := ⟨!![2, 0; 0, 3], by decide⟩

lemma not_comm_T5_D5 : Option.map (fun k : ZMod 5 => k + 1) (Option.map (fun k => 4 * k) (some 0)) ≠
    Option.map (fun k => 4 * k) (Option.map (fun k => k + 1) (some 0)) := by decide

theorem pas_tous_solubles : ¬ Group.IsSolvable (groupeAffine 2 5) := by
  intro hS
  let φ : SL(2, ZMod 5) →* groupeAffine 2 5 :=
    (MulAction.toPermHom SL(2, ZMod 5) (Fin 2 → ZMod 5)).codRestrict _ (fun A =>
      ⟨Matrix.SpecialLinearGroup.toLin' A, 0, fun x => by
        simp [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.SpecialLinearGroup.smul_def]⟩)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro A hA
    have hA' : ∀ v : Fin 2 → ZMod 5, A • v = v := fun v => by
      have := congrArg (fun σ : groupeAffine 2 5 => (σ : Equiv.Perm (Fin 2 → ZMod 5)) v) hA
      exact this
    ext i j
    have h1 : (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) *ᵥ Pi.single j 1 = Pi.single j 1 := hA' _
    rw [Matrix.mulVec_single_one] at h1
    have := congrFun h1 i
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have : Group.IsSolvable SL(2, ZMod 5) := Group.isSolvable_of_isSolvable_injective hφ
  have hsimple := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod 5)
    (by rw [Nat.card_zmod]; norm_num)
  have hcomm := (IsSimpleGroup.comm_iff_isSolvable).mpr
    (inferInstance : Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)))
  have hT : ∀ x : Option (ZMod 5), matT5 • pt x = pt (Option.map (fun k => k + 1) x) :=
    fun x => smul_pt_of_cross matT5 (by revert x; decide)
  have hD : ∀ x : Option (ZMod 5), matD5 • pt x = pt (Option.map (fun k => 4 * k) x) :=
    fun x => smul_pt_of_cross matD5 (by revert x; decide)
  have key := congrArg (fun g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) =>
    g • pt (some (0 : ZMod 5))) (hcomm (QuotientGroup.mk matT5) (QuotientGroup.mk matD5))
  simp only [mul_smul, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] at key
  rw [hD, hT, hT, hD] at key
  exact not_comm_T5_D5 (pt_injective key)

/-!
## [lettre.condition_trop_restreinte] La condition du *Bulletin* est trop restreinte
*(p. 27)*
> La condition que j'ai indiquée dans le *Bulletin de Férussac* pour que l'équation soit soluble
> par radicaux est trop restreinte; il y a peu d'exceptions, mais il y en a.

**Lean reading.** Galois withdraws the rule 3° of the announcement (`annonce.regle_deux_racines`):
a solvable primitive equation of degree `p^ν`, outside the listed exceptional degrees, would have
every root a rational function of any two. The rule is stated here as in `AnalyseMemoire.lean`,
on permutation groups (`RegleDuBulletin`, with the exceptional degrees `ExceptionDuBulletin`), and
Galois's correction is `regle_du_bulletin_faux : ¬ RegleDuBulletin`: the semilinear group
`AΓL(1, 8)` of the maps `x ↦ a·x^(2^k) + b` of the field with 8 elements is solvable, 2-transitive
(hence primitive), of the non-exceptional degree `2^3`, and the Frobenius `x ↦ x²` fixes `0` and
`1` without being the identity. As in the announcement file, the refutation is on permutation
groups; realizing `AΓL(1, 8)` as the group of an equation (Artin's theorem on a field of rational
functions) is not formalized. "Il y a peu d'exceptions" is not a mathematical statement and is
not formalized.

**Status.** proved
-/

/-- The exceptional degrees of the announcement. -/
def ExceptionDuBulletin (p ν : ℕ) : Prop :=
  p ^ ν = 9 ∨ p ^ ν = 25 ∨ p ^ ν = 4 ∨
    ∃ a α : ℕ, a.Prime ∧ 1 ≤ α ∧ a ^ α ∣ (p ^ ν - 1) / (p - 1) ∧
      (p ^ ν - 1) / (a ^ α * (p - 1)) * ν % a ^ α = p % a ^ α

/-- **The rule of the announcement**, read on permutation groups: a solvable primitive group of
non-exceptional degree `p ^ ν` has trivial two-point stabilizers. False
(`regle_du_bulletin_faux`). -/
def RegleDuBulletin : Prop :=
  ∀ (G X : Type) [Group G] [MulAction G X] [Finite G] [Finite X] [FaithfulSMul G X]
    [MulAction.IsPreprimitive G X], Group.IsSolvable G →
    ∀ p ν : ℕ, p.Prime → Nat.card X = p ^ ν → ¬ ExceptionDuBulletin p ν →
      ∀ a b : X, a ≠ b → ∀ g : G, g • a = a → g • b = b → g = 1

noncomputable section AGammaL

open Classical in

/-- The field with 8 elements. -/
abbrev F8 := GaloisField 2 3

lemma card_F8 : Nat.card F8 = 8 := by
  rw [GaloisField.card 2 3 (by norm_num)]; norm_num

lemma frob_add (x y : F8) (k : ℕ) : (x + y) ^ 2 ^ k = x ^ 2 ^ k + y ^ 2 ^ k :=
  add_pow_char_pow x y 2 k

/-- The maps `x ↦ a * x ^ (2 ^ k) + b`, `a ≠ 0`. -/
def IsSemiAffine (σ : Equiv.Perm F8) : Prop :=
  ∃ a : F8, a ≠ 0 ∧ ∃ k : ℕ, ∃ b : F8, ∀ x, σ x = a * x ^ 2 ^ k + b

lemma isSemiAffine_mul {σ τ : Equiv.Perm F8} (hσ : IsSemiAffine σ) (hτ : IsSemiAffine τ) :
    IsSemiAffine (σ * τ) := by
  obtain ⟨a, ha, k, b, hσ⟩ := hσ
  obtain ⟨a', ha', k', b', hτ⟩ := hτ
  refine ⟨a * a' ^ 2 ^ k, mul_ne_zero ha (pow_ne_zero _ ha'), k' + k,
    a * b' ^ 2 ^ k + b, fun x => ?_⟩
  rw [Equiv.Perm.mul_apply, hσ, hτ, frob_add, mul_pow, ← pow_mul, ← pow_add]
  ring

lemma isSemiAffine_pow {σ : Equiv.Perm F8} (hσ : IsSemiAffine σ) (n : ℕ) :
    IsSemiAffine (σ ^ n) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, 0, 0, fun x => by simp⟩
  | succ n ih => rw [pow_succ]; exact isSemiAffine_mul ih hσ

/-- **`AΓL(1, 8)`**, the group of semi-affine permutations of the field with 8 elements. -/
def agammal : Subgroup (Equiv.Perm F8) where
  carrier := {σ | IsSemiAffine σ}
  mul_mem' := isSemiAffine_mul
  one_mem' := ⟨1, one_ne_zero, 0, 0, fun x => by simp⟩
  inv_mem' := by
    intro σ hσ
    have h := pow_orderOf_eq_one σ
    have hpos := orderOf_pos σ
    have : σ⁻¹ = σ ^ (orderOf σ - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, h]
    rw [this]
    exact isSemiAffine_pow hσ _

/-- An affine permutation `x ↦ a x + b`. -/
def affine (a b : F8) (ha : a ≠ 0) : Equiv.Perm F8 :=
  (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)

lemma affine_mem (a b : F8) (ha : a ≠ 0) : affine a b ha ∈ agammal :=
  ⟨a, ha, 0, b, fun x => by simp [affine]⟩

lemma agammal_two_transitive : MulAction.IsMultiplyPretransitive agammal F8 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  have h1 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h2 : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
  set s := (d - c) / (b - a)
  have hs : s ≠ 0 := div_ne_zero h2 h1
  refine ⟨⟨affine s (c - s * a) hs, affine_mem _ _ _⟩, ?_, ?_⟩
  · change affine s (c - s * a) hs a = c
    simp [affine]
  · change affine s (c - s * a) hs b = d
    simp only [affine, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight, s]
    field_simp
    ring

/-- The Frobenius `x ↦ x²`. -/
def frobPerm : Equiv.Perm F8 :=
  Equiv.ofBijective (fun x => x ^ 2) (Finite.injective_iff_bijective.mp
    (fun x y h => by
      have := (frobenius_inj F8 2) h
      exact this))

lemma frobPerm_mem : frobPerm ∈ agammal :=
  ⟨1, one_ne_zero, 1, 0, fun x => by simp [frobPerm]⟩

lemma frobPerm_ne_one : frobPerm ≠ 1 := by
  classical
  intro h
  have hx : ∀ x : F8, x = 0 ∨ x = 1 := by
    intro x
    have : x ^ 2 = x := by
      have := congrArg (fun σ : Equiv.Perm F8 => σ x) h
      simpa [frobPerm] using this
    have : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, this, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have : Nat.card F8 ≤ 2 := by
    have : Fintype F8 := Fintype.ofFinite F8
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    calc Finset.univ.card ≤ ({0, 1} : Finset F8).card :=
          Finset.card_le_card fun x _ => by rcases hx x with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two
  rw [card_F8] at this
  omega

/-- Solvability: translations, then the linear part, then the Frobenius part. -/
lemma agammal_solvable : Group.IsSolvable agammal := by
  -- the linear part `x ↦ σ x - σ 0`
  have hadd : ∀ σ ∈ agammal, ∀ u v : F8, σ (u + v) - σ 0 = (σ u - σ 0) + (σ v - σ 0) := by
    rintro σ ⟨a, -, k, b, hσ⟩ u v
    simp only [hσ, frob_add, zero_pow (pow_ne_zero k two_ne_zero)]
    ring
  have hsub : ∀ σ ∈ agammal, ∀ u v : F8, σ (u - v) - σ 0 = (σ u - σ 0) - (σ v - σ 0) := by
    intro σ hσ u v
    have := hadd σ hσ (u - v) v
    rw [sub_add_cancel] at this
    linear_combination -this
  let g : agammal →* Equiv.Perm F8 :=
    { toFun := fun σ => (σ : Equiv.Perm F8).trans (Equiv.addRight (-(σ : Equiv.Perm F8) 0))
      map_one' := by ext x; simp
      map_mul' := by
        intro σ τ
        ext x
        simp only [Subgroup.coe_mul, Equiv.trans_apply, Equiv.Perm.mul_apply,
          Equiv.coe_addRight, ← sub_eq_add_neg]
        rw [hsub σ σ.2]
        ring }
  -- the kernel of `g` is the translation group, abelian
  have hker : ∀ σ ∈ g.ker, ∀ x, (σ : Equiv.Perm F8) x = x + (σ : Equiv.Perm F8) 0 := by
    intro σ hσ x
    have := congrArg (fun f : Equiv.Perm F8 => f x) (MonoidHom.mem_ker.mp hσ)
    simp only [g, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply, Equiv.coe_addRight,
      Equiv.Perm.coe_one, id_eq] at this
    linear_combination this
  have hkerc : ∀ σ τ : g.ker, σ * τ = τ * σ := by
    intro σ τ
    ext x
    change (σ.1 : Equiv.Perm F8) ((τ.1 : Equiv.Perm F8) x) =
      (τ.1 : Equiv.Perm F8) ((σ.1 : Equiv.Perm F8) x)
    rw [hker σ.1 σ.2 ((τ.1 : Equiv.Perm F8) x), hker τ.1 τ.2 x,
      hker τ.1 τ.2 ((σ.1 : Equiv.Perm F8) x), hker σ.1 σ.2 x]
    ring
  have : Group.IsSolvable g.ker := Group.isSolvable_of_comm hkerc
  -- the image of `g`: the maps `x ↦ a x ^ (2 ^ k)`
  have himg : ∀ τ ∈ g.range, ∃ a : F8, a ≠ 0 ∧ ∃ k : ℕ, ∀ x, τ x = a * x ^ 2 ^ k := by
    rintro τ ⟨σ, rfl⟩
    obtain ⟨a, ha, k, b, hσ⟩ := σ.2
    refine ⟨a, ha, k, fun x => ?_⟩
    simp only [g, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply, Equiv.coe_addRight, hσ,
      zero_pow (pow_ne_zero k two_ne_zero)]
    ring
  have hτ1 : ∀ τ ∈ g.range, τ 1 ≠ 0 := by
    intro τ hτ
    obtain ⟨a, ha, k, h⟩ := himg τ hτ
    rw [h]; simpa using ha
  let h : g.range →* Equiv.Perm F8 :=
    { toFun := fun τ => (τ : Equiv.Perm F8).trans (Equiv.mulLeft₀ _ (inv_ne_zero (hτ1 τ τ.2)))
      map_one' := by ext x; simp
      map_mul' := by
        intro τ τ'
        ext x
        obtain ⟨a, ha, k, hk⟩ := himg τ τ.2
        obtain ⟨a', ha', k', hk'⟩ := himg τ' τ'.2
        simp only [Subgroup.coe_mul, Equiv.trans_apply, Equiv.Perm.mul_apply,
          Equiv.mulLeft₀_apply, hk, hk', one_pow, mul_one]
        rw [mul_pow, mul_pow, ← pow_mul, inv_pow]
        field_simp
        rw [mul_pow, ← pow_mul] }
  have hhker : ∀ τ ∈ h.ker, ∀ x, (τ : Equiv.Perm F8) x = (τ : Equiv.Perm F8) 1 * x := by
    intro τ hτ x
    have := congrArg (fun f : Equiv.Perm F8 => f x) (MonoidHom.mem_ker.mp hτ)
    simp only [h, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply, Equiv.mulLeft₀_apply,
      Equiv.Perm.coe_one, id_eq] at this
    have h1 := hτ1 _ τ.2
    calc (τ : Equiv.Perm F8) x
        = (τ : Equiv.Perm F8) 1 * ((τ : Equiv.Perm F8) 1)⁻¹ * (τ : Equiv.Perm F8) x := by
          rw [mul_inv_cancel₀ h1, one_mul]
      _ = (τ : Equiv.Perm F8) 1 * x := by rw [mul_assoc, this]
  have hhkerc : ∀ σ τ : h.ker, σ * τ = τ * σ := by
    intro σ τ
    ext x
    change ((σ.1 : g.range) : Equiv.Perm F8) (((τ.1 : g.range) : Equiv.Perm F8) x) =
      ((τ.1 : g.range) : Equiv.Perm F8) (((σ.1 : g.range) : Equiv.Perm F8) x)
    rw [hhker σ.1 σ.2 (((τ.1 : g.range) : Equiv.Perm F8) x), hhker τ.1 τ.2 x,
      hhker τ.1 τ.2 (((σ.1 : g.range) : Equiv.Perm F8) x), hhker σ.1 σ.2 x]
    ring
  have : Group.IsSolvable h.ker := Group.isSolvable_of_comm hhkerc
  have hrange : ∀ σ τ : h.range, σ * τ = τ * σ := by
    rintro ⟨_, ⟨σ, rfl⟩⟩ ⟨_, ⟨τ, rfl⟩⟩
    obtain ⟨a, ha, k, hk⟩ := himg σ σ.2
    obtain ⟨a', ha', k', hk'⟩ := himg τ τ.2
    ext x
    simp only [h, MonoidHom.coe_mk, OneHom.coe_mk, MulMemClass.mk_mul_mk,
      Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.mulLeft₀_apply, hk, hk', one_pow, mul_one]
    simp only [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha', ← pow_mul]
    rw [mul_comm (2 ^ k') (2 ^ k)]
  have : Group.IsSolvable h.range := Group.isSolvable_of_comm hrange
  have : Group.IsSolvable g.range :=
    Group.isSolvable_of_ker_le_range h.ker.subtype h.rangeRestrict
      (by rw [MonoidHom.ker_rangeRestrict, Subgroup.range_subtype])
  exact Group.isSolvable_of_ker_le_range g.ker.subtype g.rangeRestrict
    (by rw [MonoidHom.ker_rangeRestrict, Subgroup.range_subtype])

lemma not_exception_two_three : ¬ ExceptionDuBulletin 2 3 := by
  rintro (h | h | h | ⟨a, α, ha, hα, hdvd, hmod⟩)
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at hdvd hmod
    have h7 : a ^ α = 7 := by
      rcases (Nat.dvd_prime (by norm_num)).mp hdvd with h | h
      · exact absurd h (Nat.one_lt_pow (by omega) ha.one_lt).ne'
      · exact h
    rw [h7] at hmod
    norm_num at hmod

theorem regle_du_bulletin_faux : ¬ RegleDuBulletin := by
  intro h
  have : MulAction.IsPreprimitive agammal F8 :=
    MulAction.isPreprimitive_of_is_two_pretransitive agammal_two_transitive
  have := h agammal F8 agammal_solvable 2 3 Nat.prime_two (by rw [card_F8]; norm_num)
    not_exception_two_three 0 1 zero_ne_one ⟨frobPerm, frobPerm_mem⟩
    (by change frobPerm 0 = 0; simp [frobPerm]) (by change frobPerm 1 = 1; simp [frobPerm])
  exact frobPerm_ne_one (congrArg Subtype.val this)

end AGammaL


/-!
## [lettre.groupe_division] Le groupe de la division des périodes
*(p. 27)*
> On sait que le groupe de l'équation qui a pour racines les sinus de l'amplitude des $p^{2} - 1$
> divisions d'une période est celui-ci: \[ x_{k, l}, \quad x_{ak+bl,\: ck+dl}; \]

**Lean reading.** The roots are indexed by the `p² - 1` nonzero pairs `(k, l)` modulo `p` (the
`p`-division points of the elliptic function, minus the origin), and the group is that of all
invertible linear substitutions of the indices, `GL(2, p)`. That this is the group of the
division equation (for a generic modulus, after adjoining the `p`-th roots of unity it would be
`SL(2, p)`) is a theorem about elliptic functions that mathlib cannot state. Its algebraic core is
formalized in `groupe_division`: there are `p² - 1` nonzero index pairs, and `GL(2, p)` acts on
them faithfully, so it is a group of `|GL(2, p)|` permutations of the roots.

**Status.** proved (reading)
-/

theorem groupe_division (p : ℕ) [Fact p.Prime] :
    Nat.card {v : Fin 2 → ZMod p // v ≠ 0} = p ^ 2 - 1 ∧
      ∀ g : GL (Fin 2) (ZMod p), (∀ v : Fin 2 → ZMod p, v ≠ 0 → g • v = v) → g = 1 := by
  classical
  refine ⟨?_, fun g hg => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · apply Units.ext
    ext i j
    have hne : (Pi.single j 1 : Fin 2 → ZMod p) ≠ 0 := fun h => by
      simpa using congrFun h j
    have h1 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ Pi.single j 1 = Pi.single j 1 :=
      hg _ hne
    rw [Matrix.mulVec_single_one] at h1
    have := congrFun h1 i
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

/-!
## [lettre.groupe_modulaire] Le groupe de l'équation modulaire
*(p. 27–28)*
> par conséquent l'équation modulaire correspondante aura pour groupe
> \[ x_{\efrac{k}{l}}, \quad x_{\efrac{ak+bl}{ck+dl}}, \]
> dans laquelle $\dfrac{k}{l}$ peut avoir les $p + 1$ valeurs
> \[ \infty,\ 0,\ 1,\ 2,\ \dots,\ p - 1. \] Ainsi, en convenant que $k$ peut être infini, on
> peut écrire simplement \[ x_{k},\quad x_{\efrac{ak+b}{ck+d}}. \]
>
> En donnant à $a$, $b$, $c$, $d$ toutes les valeurs, on obtient
> \[ (p+1) p (p-1) \text{ permutations}. \]

**Lean reading.** The roots of the modular equation are indexed by the ratios `k/l`, i.e. by the
points of the projective line `ℙ¹(ZMod p)`, and the group is the group of permutations induced by
`GL(2, p)` on it. `groupe_modulaire` proves the three facts Galois uses: the map
`Option (ZMod p) → ℙ¹` sending `∞ = none ↦ [1 : 0]` and `k ↦ [k : 1]` is a bijection (so the
`p + 1` values `∞, 0, 1, …, p - 1`, and `[k : l] ↦ [ak + bl : ck + dl]` is `k ↦ (ak + b)/(ck + d)`),
`ℙ¹(ZMod p)` has `p + 1` points, and the permutation group induced by `GL(2, p)` has exactly
`(p + 1) p (p - 1)` elements. The last point needs the kernel of the action: a matrix fixing the
three points `∞, 0, 1` is scalar (`PGL_faithful`), so the induced group is `PGL(2, p)`, of order
`|GL(2, p)| / (p - 1)`. That this is the group of the modular equation (the "par conséquent") is
again elliptic-function theory and is not formalized.

**Status.** proved (reading)
-/

section Modulaire

variable (p : ℕ) [Fact p.Prime]

lemma card_GL2 : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
  simp

lemma card_center_GL2 : Nat.card (Subgroup.center (GL (Fin 2) (ZMod p))) = p - 1 := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  have hinj : Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) :
      (ZMod p)ˣ →* GL (Fin 2) (ZMod p)) := by
    intro u v h
    have := congrArg (fun g : GL (Fin 2) (ZMod p) => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0) h
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq] at this
    exact Units.ext this
  rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units]

lemma card_PGL2 : Nat.card PGL(2, ZMod p) = (p + 1) * p * (p - 1) := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (GL (Fin 2) (ZMod p)))
  rw [card_GL2, card_center_GL2] at h
  have hp := (Fact.out : p.Prime).two_le
  have hpos : 0 < p - 1 := by omega
  have key : (p ^ 2 - 1) * (p ^ 2 - p) = (p + 1) * p * (p - 1) * (p - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
    have e1 : (r + 2) ^ 2 - 1 = (r + 3) * (r + 1) := by
      rw [show (r + 2) ^ 2 = (r + 3) * (r + 1) + 1 by ring]; omega
    have e2 : (r + 2) ^ 2 - (r + 2) = (r + 2) * (r + 1) := by
      rw [show (r + 2) ^ 2 = (r + 2) * (r + 1) + (r + 2) by ring]; omega
    rw [e1, e2, show r + 2 - 1 = r + 1 by omega]
    ring
  rw [key] at h
  exact (Nat.eq_of_mul_eq_mul_right hpos h).symm

lemma smul_pt_GL (g : GL (Fin 2) (ZMod p)) (x : Option (ZMod p)) :
    g • pt x = Projectivization.mk (ZMod p) (img (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (lift x))
      (by rw [← mulVec_eq_img]; exact (smul_ne_zero_iff_ne g).mpr (lift_ne_zero x)) := by
  rw [pt, Projectivization.smul_mk]
  congr 1
  exact mulVec_eq_img _ _

/-- A matrix fixing the three points `∞, 0, 1` of the line is scalar: `PGL(2, p)` acts
faithfully. -/
theorem PGL_faithful :
    Function.Injective (MulAction.toPermHom PGL(2, ZMod p) (ℙ (ZMod p) (Fin 2 → ZMod p))) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    have hfix : ∀ x, g • pt x = pt x := fun x => by
      have := congrArg (fun σ : Equiv.Perm (ℙ (ZMod p) (Fin 2 → ZMod p)) => σ (pt x)) hg
      exact this
    have h0 := hfix none
    have h1 := hfix (some 0)
    have h2 := hfix (some 1)
    rw [smul_pt_GL, pt, mk_eq_mk_iff_cross] at h0 h1 h2
    simp only [img, lift, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1 h2
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, Matrix.diagonal] <;> grind

theorem groupe_modulaire :
    Function.Bijective (pt : Option (ZMod p) → ℙ (ZMod p) (Fin 2 → ZMod p)) ∧
      Nat.card (ℙ (ZMod p) (Fin 2 → ZMod p)) = p + 1 ∧
      Nat.card (MulAction.toPermHom (GL (Fin 2) (ZMod p))
        (ℙ (ZMod p) (Fin 2 → ZMod p))).range = (p + 1) * p * (p - 1) := by
  refine ⟨⟨pt_injective, pt_surjective⟩, ?_, ?_⟩
  · rw [Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod]
  · have hrange : (MulAction.toPermHom (GL (Fin 2) (ZMod p)) (ℙ (ZMod p) (Fin 2 → ZMod p))).range =
        (MulAction.toPermHom PGL(2, ZMod p) (ℙ (ZMod p) (Fin 2 → ZMod p))).range := by
      ext σ
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨Matrix.ProjGenLinGroup.mk g, rfl⟩
      · rintro ⟨g, rfl⟩
        induction g using Matrix.ProjGenLinGroup.induction_on with
        | mk g => exact ⟨g, rfl⟩
    rw [hrange, ← Nat.card_congr (MonoidHom.ofInjective (PGL_faithful p)).toEquiv, card_PGL2]

end Modulaire

/-!
## [lettre.decomposition_PSL] La décomposition propre du groupe modulaire
*(p. 28)*
> Or ce groupe se décompose *proprement* en deux groupes, dont les substitutions sont
> \[ x_{k},\quad x_{\efrac{ak+b}{ck+d}} , \] $ad - bc$ étant un résidu quadratique de $p$.
>
> Le groupe ainsi simplifié est de \[ (p + 1) p\, \frac{p - 1}{2} \text{ permutations}. \]

**Lean reading.** For an odd prime `p` (for `p = 2` every unit is a square and there is nothing to
decompose), the substitutions with `ad - bc` a square form the image `H` of
`PSL(2, p) → PGL(2, p)`. `decomposition_PSL` proves: `H` gives a proper decomposition
(`DecompositionPropre`), into two classes (`H.index = 2`); a class `[g]` lies in `H` iff
`det g` is a quadratic residue (a non-trivial point: `g` need not have determinant 1, only
`det g = u²`, and then `u⁻¹ g` does); and `H` has `(p + 1) p (p - 1)/2` elements. The proof uses
the character `g ↦ (det g / p)` (`quadraticChar`), trivial on scalars, whose kernel is `H`.

**Status.** proved
-/

section DecompositionPSL

variable (p : ℕ) [Fact p.Prime]

/-- `g ↦` the Legendre symbol of `det g`. -/
noncomputable def chiGL : GL (Fin 2) (ZMod p) →* ℤˣ :=
  (quadraticChar (ZMod p)).toUnitHom.comp Matrix.GeneralLinearGroup.det

lemma chiGL_apply (g : GL (Fin 2) (ZMod p)) :
    ((chiGL p g : ℤˣ) : ℤ) = quadraticChar (ZMod p) (g.det : ZMod p) := rfl

lemma chiGL_scalar : (chiGL p).comp (Matrix.GeneralLinearGroup.scalar (Fin 2)) = 1 := by
  ext u
  simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.one_apply, Units.val_one]
  rw [chiGL_apply, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val]
  exact quadraticChar_sq_one' u.ne_zero

/-- The character on `PGL(2, p)`. -/
noncomputable def chiPGL : PGL(2, ZMod p) →* ℤˣ :=
  Matrix.ProjGenLinGroup.lift (chiGL p) (chiGL_scalar p)

/-- The image of `PSL(2, p)` in `PGL(2, p)`: the substitutions with `ad - bc = 1`, up to scalars. -/
def imagePSL : Subgroup PGL(2, ZMod p) :=
  (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod p)).range

lemma mem_imagePSL_iff (g : GL (Fin 2) (ZMod p)) :
    Matrix.ProjGenLinGroup.mk g ∈ imagePSL p ↔ IsSquare (g.det : ZMod p) := by
  constructor
  · rintro ⟨y, hy⟩
    induction y using QuotientGroup.induction_on with
    | H A =>
      rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hy
      obtain ⟨u, hu⟩ := hy
      have := congrArg (fun h : GL (Fin 2) (ZMod p) => (h.det : ZMod p)) hu
      simp only [map_mul, Units.val_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
        Units.val_pow_eq_pow_val] at this
      have hA : ((Matrix.SpecialLinearGroup.toGL A).det : ZMod p) = 1 := by
        simp
      rw [hA, one_mul] at this
      exact ⟨u, by rw [← this, sq]⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact (Matrix.GeneralLinearGroup.det g).ne_zero (by rw [hr, mul_zero])
    set u : (ZMod p)ˣ := Units.mk0 r hr0
    set g' := Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ * g
    have hdet : (g' : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
      have : (g'.det : ZMod p) = 1 := by
        simp only [g', map_mul, Units.val_mul, Matrix.GeneralLinearGroup.det_scalar,
          Fintype.card_fin, Units.val_pow_eq_pow_val, hr, u, Units.val_inv_eq_inv_val,
          Units.val_mk0]
        field_simp
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
    let A : SL(2, ZMod p) := ⟨g'.1, hdet⟩
    refine ⟨(QuotientGroup.mk A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)), ?_⟩
    rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff']
    have hz : Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨u, rfl⟩
    refine ⟨_, hz, ?_⟩
    have hA : Matrix.SpecialLinearGroup.toGL A = g' := Units.ext rfl
    rw [hA]
    show Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ * g * Matrix.GeneralLinearGroup.scalar (Fin 2) u = g
    rw [mul_assoc, (Subgroup.mem_center_iff.mp hz g), ← mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, one_mul]

lemma ker_chiPGL : (chiPGL p).ker = imagePSL p := by
  ext x
  induction x using Matrix.ProjGenLinGroup.induction_on with
  | mk g =>
    rw [MonoidHom.mem_ker, chiPGL, Matrix.ProjGenLinGroup.lift_mk, mem_imagePSL_iff, Units.ext_iff,
      chiGL_apply, Units.val_one]
    exact quadraticChar_one_iff_isSquare g.det.ne_zero

lemma chiPGL_surjective (hp2 : p ≠ 2) : Function.Surjective (chiPGL p) := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hc
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨A, hA⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) (Units.mk0 a ha0)
    refine ⟨Matrix.ProjGenLinGroup.mk A, ?_⟩
    rw [chiPGL, Matrix.ProjGenLinGroup.lift_mk, Units.ext_iff, chiGL_apply, hA]
    simpa using ha

theorem decomposition_PSL (hp2 : p ≠ 2) :
    DecompositionPropre (imagePSL p) ∧ (imagePSL p).index = 2 ∧
      (∀ g : GL (Fin 2) (ZMod p), Matrix.ProjGenLinGroup.mk g ∈ imagePSL p ↔
        IsSquare (g.det : ZMod p)) ∧
      Nat.card (imagePSL p) = (p + 1) * p * (p - 1) / 2 := by
  have hidx : (imagePSL p).index = 2 := by
    rw [← ker_chiPGL, Subgroup.index_ker, MonoidHom.range_eq_top.mpr (chiPGL_surjective p hp2),
      Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int]
  refine ⟨(decompositionPropre_iff_normal _).mpr (ker_chiPGL p ▸ (chiPGL p).normal_ker),
    hidx, mem_imagePSL_iff p, ?_⟩
  have h := Subgroup.index_mul_card (imagePSL p)
  rw [hidx, card_PGL2] at h
  omega

/-- `|PSL(2, p)| = (p + 1) p (p - 1) / 2` for odd `p`. -/
theorem card_PSL (hp2 : p ≠ 2) :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) = (p + 1) * p * (p - 1) / 2 := by
  rw [← (decomposition_PSL p hp2).2.2.2]
  exact Nat.card_congr (Equiv.ofInjective _ Matrix.ProjectiveSpecialLinearGroup.toPGL_injective)

end DecompositionPSL

/-!
## [lettre.PSL_simple] Le groupe simplifié n'est plus décomposable
*(p. 28)*
> Mais il est aisé de voir qu'il n'est plus décomposable proprement, à moins que $p = 2$, ou
> $p = 3$.

**Lean reading.** The simplified group is `PSL(2, p)` (`lettre.decomposition_PSL`, through the
injective `toPGL`). `indecomposable_PSL_iff` proves the claim as an iff: `PSL(2, p)` is
indecomposable (`Indecomposable`, no nontrivial proper decomposition) exactly when `p ≠ 2, 3`.
For `p ≥ 5` this is mathlib's `rank_two_simple` (the field has at least 4 elements); "il est aisé
de voir" is optimistic, as the simplicity of `PSL(2, p)` is a real theorem (Jordan, 1870). For
`p = 2` and `p = 3` the group has 6 and 12 elements, which are not prime, so by
`simple_card_lt_sixty` it is decomposable.

**Status.** proved
-/

lemma card_PSL_two : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  have hc : Subgroup.center (SL(2, ZMod 2)) = ⊥ := by
    rw [eq_bot_iff]
    intro A hA
    rw [Matrix.SpecialLinearGroup.mem_center_iff] at hA
    obtain ⟨r, hr, hA⟩ := hA
    have key : ∀ r : ZMod 2, r ^ 2 = 1 → r = 1 := by decide
    have : r = 1 := key r (by simpa using hr)
    subst this
    rw [Subgroup.mem_bot]
    ext i j
    rw [← hA]
    simp [Matrix.scalar_apply]
  have hc1 : Nat.card (Subgroup.center (SL(2, ZMod 2))) = 1 := by rw [hc, Subgroup.card_bot]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(2, ZMod 2)))
  rw [hc1, mul_one] at h
  rw [← h, Matrix.card_SL_field, ZMod.card]
  decide

theorem indecomposable_PSL_iff (p : ℕ) [Fact p.Prime] :
    Indecomposable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) ↔ p ≠ 2 ∧ p ≠ 3 := by
  rw [indecomposable_iff]
  constructor
  · intro h
    refine ⟨fun h2 => ?_, fun h3 => ?_⟩
    · subst h2
      have := simple_card_lt_sixty (G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 2))
        (by rw [card_PSL_two]; norm_num)
      rw [card_PSL_two] at this; norm_num at this
    · subst h3
      have h12 : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)) = 12 := by
        rw [card_PSL 3 (by norm_num)]
      have := simple_card_lt_sixty (G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3))
        (by rw [h12]; norm_num)
      rw [h12] at this; norm_num at this
  · rintro ⟨h2, h3⟩
    apply Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
    rw [Nat.card_zmod]
    have := (Fact.out : p.Prime).two_le
    by_contra h
    interval_cases p <;> simp_all

/-!
## [lettre.meme_nombre] Le nombre de permutations est invariant
*(p. 28)*
> Ainsi, de quelle manière que l'on transforme l'équation, son groupe aura toujours le même
> nombre de permutations.

**Lean reading.** The consequence of `lettre.PSL_simple` and `lettre.sans_decomposition`:
`meme_nombre` proves that for an equation whose group is (isomorphic to) `PSL(2, ℓ)`, `ℓ ≥ 5`
prime, every transformed equation (one that splits in its splitting field) has a group with
either one permutation (all its roots rational, the case Galois ignores) or `|PSL(2, ℓ)|`.

**Status.** proved
-/

theorem meme_nombre {K : Type*} [Field K] (f q : K[X])
    [Fact ((q.map (algebraMap K f.SplittingField)).Splits)] (ℓ : ℕ) [Fact ℓ.Prime]
    (h5 : ℓ ≠ 2 ∧ ℓ ≠ 3) (e : f.Gal ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod ℓ)) :
    Nat.card q.Gal = 1 ∨ Nat.card q.Gal = Nat.card f.Gal := by
  have hs := (indecomposable_iff _).mp ((indecomposable_PSL_iff ℓ).mpr h5)
  have : IsSimpleGroup f.Gal := (MulEquiv.isSimpleGroup_congr e).mpr hs
  exact sans_decomposition f q fun H hH =>
    @IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ this H ((decompositionPropre_iff_normal H).mp hH)

/-!
## [lettre.pas_moins_que_p] Le degré ne peut s'abaisser au-dessous de $p$
*(p. 28)*
> Mais il est curieux de savoir si le degré peut s'abaisser.
>
> Et d'abord il ne peut s'abaisser plus bas que $p$, puisqu'une équation de degré moindre que $p$
> ne peut avoir $p$ pour facteur dans le nombre des permutations de son groupe.

**Lean reading.** Galois's reason is `facteur_premier`: a group of permutations of fewer than `p`
letters has order dividing `m!`, which `p` does not divide. The claim itself is
`index_ge`: for `ℓ ≥ 5` every proper subgroup of `PSL(2, ℓ)` has index at least `ℓ`, so no
rational function of the roots takes fewer than `ℓ` values (lowering the degree to `m` is a
subgroup of index `m`, `lettre.abaissement`). The tacit step, that the group of the lowered
equation is still the whole group, is the simplicity of `PSL(2, ℓ)`: the action on the cosets is
faithful, and `ℓ` divides `|PSL(2, ℓ)|` (the translation `k ↦ k + 1` has order `ℓ`).

**Status.** proved
-/

theorem facteur_premier {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]
    [FaithfulSMul G X] {ℓ : ℕ} (hℓ : ℓ.Prime) (hX : Nat.card X < ℓ) : ¬ ℓ ∣ Nat.card G := by
  intro h
  have h1 : Nat.card G ∣ (Nat.card X).factorial := by
    rw [← Nat.card_perm]
    exact Subgroup.card_dvd_of_injective (MulAction.toPermHom G X) fun a b hab =>
      eq_of_smul_eq_smul fun x => congrArg (fun σ : Equiv.Perm X => σ x) hab
  exact absurd ((hℓ.dvd_factorial).mp (h.trans h1)) (by omega)

lemma shiftP_pow {ℓ : ℕ} [Fact ℓ.Prime] (a : ZMod ℓ) (n : ℕ) : shiftP a ^ n = shiftP (n • a) := by
  induction n with
  | zero => ext x; cases x <;> simp [shiftP]
  | succ n ih => rw [pow_succ, ih, shiftP_mul, succ_nsmul, add_comm]

lemma rho_injective {ℓ : ℕ} [Fact ℓ.Prime] :
    Function.Injective (rho : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod ℓ) →* _) := by
  intro a b h
  apply eq_of_smul_eq_smul (α := ℙ (ZMod ℓ) (Fin 2 → ZMod ℓ))
  intro x
  have := congrArg (fun σ : Equiv.Perm (Option (ZMod ℓ)) => σ (ptEquiv.symm x)) h
  change ptEquiv.symm (a • ptEquiv (ptEquiv.symm x)) =
    ptEquiv.symm (b • ptEquiv (ptEquiv.symm x)) at this
  rw [Equiv.apply_symm_apply] at this
  exact ptEquiv.symm.injective this

theorem prime_dvd_card_PSL (ℓ : ℕ) [Fact ℓ.Prime] :
    ℓ ∣ Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod ℓ)) := by
  set u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod ℓ) :=
    QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (zero_ne_one (α := Fin 2)) 1)
  have hu : rho u = shiftP 1 := rho_transvection01 1
  have h1 : u ^ ℓ = 1 := rho_injective (by
    rw [map_pow, hu, shiftP_pow, map_one, nsmul_eq_mul, mul_one, ZMod.natCast_self]
    ext x; cases x <;> simp [shiftP])
  have h2 : u ≠ 1 := fun h => by
    have := congrArg (fun σ : Equiv.Perm (Option (ZMod ℓ)) => σ (some 0)) (hu.symm.trans
      (congrArg rho h |>.trans (map_one _)))
    simp [shiftP] at this
  exact (dvd_of_eq (orderOf_eq_prime h1 h2).symm).trans (orderOf_dvd_natCard u)

theorem index_ge (ℓ : ℕ) [Fact ℓ.Prime] (h5 : ℓ ≠ 2 ∧ ℓ ≠ 3)
    (K : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod ℓ))) (hK : K ≠ ⊤) :
    ℓ ≤ K.index := by
  set G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod ℓ)
  have hs : IsSimpleGroup G := (indecomposable_iff _).mp ((indecomposable_PSL_iff ℓ).mpr h5)
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ K)) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases (MonoidHom.normal_ker (MulAction.toPermHom G (G ⧸ K))).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hK
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ (MulAction.toPermHom G (G ⧸ K)).ker := h ▸ Subgroup.mem_top g
      rw [MonoidHom.mem_ker] at hg
      have := congrArg (fun σ : Equiv.Perm (G ⧸ K) => σ (QuotientGroup.mk (1 : G))) hg
      change g • (QuotientGroup.mk 1 : G ⧸ K) = QuotientGroup.mk 1 at this
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one] at this
      exact K.inv_mem_iff.mp this
  have h1 : Nat.card G ∣ (Nat.card (G ⧸ K)).factorial := by
    rw [← Nat.card_perm]; exact Subgroup.card_dvd_of_injective _ hinj
  exact (Fact.out : ℓ.Prime).dvd_factorial.mp ((prime_dvd_card_PSL ℓ).trans h1)


/-!
## [lettre.abaissement] Abaisser le degré: un sous-groupe d'indice $p$
*(p. 28)*
> Voyons donc si l'équation de degré $p + 1$, dont les racines $x_{k}$ s'indiquent en donnant à
> $k$ toutes les valeurs, y compris l'infini, et dont le groupe a pour substitutions
> \[ x_{k},\quad x_{\efrac{ak+b}{ck+d}}, \] $ad - bc$ étant un carré, peut s'abaisser au
> degré $p$.
>
> Or il faut pour cela que le groupe se décompose (improprement, s'entend) en $p$ groupes de
> $(p + 1)\dfrac{p - 1}{2}$ permutations chacun.

**Lean reading.** Lowering the degree to `m` means finding an equation of degree `m` whose roots
are rational functions of the roots, i.e. an intermediate field of degree `m` of the splitting
field (the field generated by one root of the lowered equation). `abaissement_iff` proves, for a
finite Galois extension `L/K`, that such a field exists iff the group has a subgroup of index `m`
(Galois correspondence, `fixingSubgroup` and `fixedField`); the subgroup need not give a proper
decomposition ("improprement, s'entend"). For the modular group of order `(p + 1) p (p - 1)/2`
(`card_PSL`), a subgroup of index `p` has `(p + 1)(p - 1)/2` permutations, as Galois says
(`lettre.abaissement_5_7_11`).

**Status.** proved
-/

theorem abaissement_iff {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (m : ℕ) :
    (∃ E : IntermediateField K L, Module.finrank K E = m) ↔
      ∃ H : Subgroup Gal(L/K), H.index = m := by
  constructor
  · rintro ⟨E, rfl⟩
    refine ⟨E.fixingSubgroup, ?_⟩
    have h1 := Subgroup.index_mul_card E.fixingSubgroup
    rw [IsGalois.card_fixingSubgroup_eq_finrank, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank K E L] at h1
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1
  · rintro ⟨H, rfl⟩
    refine ⟨IntermediateField.fixedField H, ?_⟩
    have h1 := Subgroup.index_mul_card H
    rw [← IntermediateField.finrank_fixedField_eq_card, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank K (IntermediateField.fixedField H) L] at h1
    exact (Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1).symm

/-!
## [lettre.stabilisateur] Les substitutions qui fixent deux lettres conjointes
*(p. 29)*
> Soient $0$ et $\infty$ deux lettres conjointes dans l'un de ces groupes. Les substitutions qui ne
> font pas changer $0$ et $\infty$ de place seront de la forme \[ x_{k},\quad x_{m^{2} k}. \]

**Lean reading.** `stabilisateur`: an element of `SL(2, F)` fixes the points `0` and `∞` of the
projective line iff it acts as `k ↦ m² k` for some `m ≠ 0` (it is diagonal, `diag(m, m⁻¹)`). So
the substitutions of the modular group (`ad - bc` a square) that do not move `0` and `∞` are the
`k ↦ m² k`, whatever subgroup they are taken in. This is the beginning of Galois's search for the
subgroups of index `p`, through the pairing of the letters into "conjoint" pairs that such a
subgroup preserves (`lettre.conjointe_carre`, `lettre.cinq_seulement`). The search is only
sketched: it treats the case where the partner `M` of `1` is a square, which gives only `p = 5`;
the cases `p = 7, 11` that he then exhibits come from `M` a non-square, which the letter does not
discuss, and the impossibility for `p > 11` is not argued (`lettre.impossible_au_dela`).

**Status.** proved
-/

theorem stabilisateur {F : Type*} [Field F] (A : SL(2, F)) :
    (A • pt (some (0 : F)) = pt (some 0) ∧ A • pt (none : Option F) = pt none) ↔
      ∃ m : F, m ≠ 0 ∧ ∀ x : Option F, A • pt x = pt (Option.map (fun k => m ^ 2 * k) x) := by
  constructor
  · rintro ⟨h0, hinf⟩
    simp only [pt, Projectivization.smul_mk] at h0 hinf
    rw [mk_eq_mk_iff_cross] at h0 hinf
    simp only [Matrix.SpecialLinearGroup.smul_def, lift, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero] at h0 hinf
    have hdet := A.2
    rw [Matrix.det_fin_two] at hdet
    have hb : (A : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by simpa using h0
    have hc : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by simpa using hinf.symm
    rw [hb, hc, mul_zero, sub_zero] at hdet
    have ha : (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    refine ⟨(A : Matrix (Fin 2) (Fin 2) F) 0 0, ha, fun x => ?_⟩
    apply smul_pt_of_cross
    cases x with
    | none => simp [Cross, img, lift, hc]
    | some k =>
      simp only [Cross, img, lift, Option.map_some, Matrix.cons_val_zero, Matrix.cons_val_one,
        hb, hc, mul_one, add_zero]
      linear_combination (-(A : Matrix (Fin 2) (Fin 2) F) 0 0 * k) * hdet
  · rintro ⟨m, -, hm⟩
    exact ⟨by rw [hm (some 0)]; simp, by rw [hm none]; rfl⟩

/-!
## [lettre.conjointe_carre] La lettre conjointe de $1$; le cas où elle est un carré
*(p. 29)*
> Donc si $M$ est la lettre conjointe de $1$, la lettre conjointe de $m^{2}$ sera $m^{2} M$.
> Quand $M$ est un carré, on aura donc $M^{2} = 1$.

**Lean reading.** The setting is a pairing of the `p + 1` letters into conjoint pairs (an
involution `τ` of `Option (ZMod p)` without fixed points, with `∞ ↔ 0`), preserved by the
substitutions `k ↦ m² k` of the group (Galois's step: the substitutions of the index-`p` subgroup
that fix `0` and `∞` are these, `lettre.stabilisateur`, and he uses that all of them belong to it;
this is taken as the hypothesis `hT`, that `τ` commutes with each `k ↦ m² k`). `conjointe_carre`
proves both claims: if `M` is the partner of `1`, the partner of `m²` is `m² M` for every `m ≠ 0`;
and if `M` is a square then `M² = 1` (writing `M = r²`, the partner of `M` is `M · M`, while it is
`1` since `τ` is an involution).

**Status.** proved
-/

theorem conjointe_carre {p : ℕ} [Fact p.Prime] (τ : Equiv.Perm (Option (ZMod p)))
    (hinv : ∀ x, τ (τ x) = x) (hinf : τ none = some 0)
    (hT : ∀ m : ZMod p, m ≠ 0 → ∀ x, τ (Option.map (fun k => m ^ 2 * k) x) =
      Option.map (fun k => m ^ 2 * k) (τ x))
    (M : ZMod p) (hM : τ (some 1) = some M) :
    (∀ m : ZMod p, m ≠ 0 → τ (some (m ^ 2)) = some (m ^ 2 * M)) ∧ (IsSquare M → M ^ 2 = 1) := by
  have h1 : ∀ m : ZMod p, m ≠ 0 → τ (some (m ^ 2)) = some (m ^ 2 * M) := by
    intro m hm
    have := hT m hm (some 1)
    simpa [hM] using this
  refine ⟨h1, ?_⟩
  rintro ⟨r, rfl⟩
  have hr : r ≠ 0 := by
    rintro rfl
    have : τ (some 1) = τ none := by rw [hM, hinf]; simp
    exact absurd (τ.injective this) (by simp)
  have h2 := h1 r hr
  have h3 : τ (some (r * r)) = some 1 := by rw [← hM, hinv]
  rw [sq, h3] at h2
  have h4 := Option.some_injective _ h2
  rw [sq]; exact h4.symm

/-!
## [lettre.cinq_seulement] Le cas d'un carré n'a lieu que pour $p = 5$
*(p. 29)*
> Mais cette simplification ne peut avoir lieu que pour $p = 5$.

**Lean reading.** Read with the setting of `lettre.conjointe_carre`: a pairing `τ` (fixed-point-free
involution, `∞ ↔ 0`) preserved by the substitutions `k ↦ m² k`, whose stabilizer in `PSL(2, p)`
(acting by conjugation through the action on the line) has index `p`, i.e. the subgroup of index
`p` that lowers the modular equation; if the partner `M` of `1` is a square, then `p = 5`.
`cinq_seulement` proves this for every prime `p`. Galois gives no argument beyond `M² = 1`; the
proof here completes it: `M = -1` (as `M ≠ 1`), so `-1` is a square and `p ≠ 2, 3`; then
`τ (k) = -k` for every `k ≠ 0` (for squares from `lettre.conjointe_carre`; for a non-square `k`
the partner `N` is a non-square, `N = μ² k`, and `τ` being an involution forces `μ⁴ = 1`, so
`N = -k`). The orbit of `τ` has `p` elements and contains its `p` translates by `k ↦ k + j`, so it
consists of them; hence `k ↦ k/(k + 1)` carries `τ` to a translate, and evaluating at `∞` and at
`2` gives `2 j = 1` and `2 = 1 - 2/3`, i.e. `5 = 0` in `ZMod p`. The hypothesis is not vacuous:
`cinq_seulement_atteint` checks that Galois's pairing for `p = 5` satisfies it (with `M = 4`).

**Status.** proved
-/

lemma zmod2_neg_one : (-1 : ZMod 2) = 1 := by decide

lemma zmod3_neg_one : ∀ r : ZMod 3, (-1 : ZMod 3) ≠ r * r := by decide

theorem cinq_seulement {p : ℕ} [Fact p.Prime] (τ : Equiv.Perm (Option (ZMod p)))
    (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) (hinf : τ none = some 0)
    (hT : ∀ m : ZMod p, m ≠ 0 → ∀ x, τ (Option.map (fun k => m ^ 2 * k) x) =
      Option.map (fun k => m ^ 2 * k) (τ x))
    (hidx : (@MulAction.stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) _ _
      conjAct τ).index = p)
    (M : ZMod p) (hM : τ (some 1) = some M) (hsq : IsSquare M) : p = 5 := by
  obtain ⟨h1, h2⟩ := conjointe_carre τ hinv hinf hT M hM
  have hM2 := h2 hsq
  have hM1 : M ≠ 1 := fun h => hfree (some 1) (by rw [hM, h])
  have hMm : M = -1 := by
    have : (M - 1) * (M + 1) = 0 := by linear_combination hM2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hM1
    · exact eq_neg_of_add_eq_zero_left h
  obtain ⟨r, hr⟩ := hsq
  rw [hMm] at hr
  have hp2 : p ≠ 2 := by
    rintro rfl; exact hM1 (hMm.trans zmod2_neg_one)
  have hp3 : p ≠ 3 := by
    rintro rfl; exact zmod3_neg_one r hr
  have h0 : τ (some 0) = none := by rw [← hinf, hinv]
  have hsqcase : ∀ m : ZMod p, m ≠ 0 → τ (some (m ^ 2)) = some (-(m ^ 2)) := fun m hm => by
    rw [h1 m hm, hMm]; ring_nf
  have hall : ∀ k : ZMod p, k ≠ 0 → τ (some k) = some (-k) := by
    intro k hk
    by_cases hks : IsSquare k
    · obtain ⟨m, rfl⟩ := hks
      have hm : m ≠ 0 := by rintro rfl; simp at hk
      simpa [sq] using hsqcase m hm
    · obtain ⟨N, hN⟩ : ∃ N, τ (some k) = some N := by
        rcases h : τ (some k) with _ | N
        · exfalso; rw [← h0] at h; exact hk (Option.some_injective _ (τ.injective h))
        · exact ⟨N, rfl⟩
      have hN0 : N ≠ 0 := by
        rintro rfl; rw [← hinf] at hN; exact absurd (τ.injective hN) (by simp)
      have hNk : τ (some N) = some k := by rw [← hN, hinv]
      have hNs : ¬ IsSquare N := by
        rintro ⟨s, rfl⟩
        have hs : s ≠ 0 := by rintro rfl; simp at hN0
        have := hsqcase s hs
        rw [sq, hNk] at this
        apply hks
        refine ⟨r * s, ?_⟩
        rw [Option.some_injective _ this]
        linear_combination (s * s) * hr
      -- `N * k` is a square
      have hNkq : IsSquare (N * k) := by
        rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hN0 hk), map_mul,
          quadraticChar_neg_one_iff_not_isSquare.mpr hNs,
          quadraticChar_neg_one_iff_not_isSquare.mpr hks]
        norm_num
      obtain ⟨t, ht⟩ := hNkq
      set μ := t / k with hμ
      have hμN : μ ^ 2 * k = N := by
        rw [hμ, div_pow]; field_simp; rw [sq]; linear_combination -ht
      have hμ0 : μ ≠ 0 := by
        rintro h; rw [h] at hμN; simp at hμN; exact hN0 hμN.symm
      have := hT μ hμ0 (some k)
      simp only [Option.map_some, hμN, hNk, hN, Option.some.injEq] at this
      -- `k = μ ^ 2 * N = μ ^ 4 * k`
      have hμ4 : (μ ^ 2 - 1) * (μ ^ 2 + 1) = 0 := by
        have hk' : (μ ^ 2 - 1) * (μ ^ 2 + 1) * k = 0 := by
          rw [← hμN] at this; linear_combination -this
        exact (mul_eq_zero.mp hk').resolve_right hk
      rcases mul_eq_zero.mp hμ4 with h | h
      · exfalso
        have : N = k := by rw [← hμN, sub_eq_zero.mp h, one_mul]
        exact hfree (some k) (by rw [hN, this])
      · rw [hN, ← hμN, eq_neg_of_add_eq_zero_left h]; ring_nf
  -- the orbit of `τ` consists of its translates
  let _ := conjAct (p := p)
  have hinjS : Function.Injective (conjShift τ) := by
    intro i j h
    have := congrArg (fun σ : Equiv.Perm (Option (ZMod p)) => σ none) h
    simpa [conjShift, shiftP, hinf, Equiv.Perm.inv_def, ← Equiv.optionCongr_symm] using this
  have hsub : Set.range (conjShift τ) ⊆
      MulAction.orbit (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) τ := by
    rintro _ ⟨j, rfl⟩
    refine ⟨((Matrix.SpecialLinearGroup.transvection (zero_ne_one (α := Fin 2)) j :
      SL(2, ZMod p)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)), ?_⟩
    show (_ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) • τ = _
    rw [conjAct_smul, rho_transvection01]
    rfl
  have heq : Set.range (conjShift τ) =
      MulAction.orbit (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) τ := by
    apply Set.eq_of_subset_of_ncard_le hsub
    rw [← MulAction.index_stabilizer, hidx, Set.ncard_range_of_injective hinjS, Nat.card_zmod]
  let Lm : SL(2, ZMod p) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  obtain ⟨j, hj⟩ : ((Lm : SL(2, ZMod p)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) • τ
      ∈ Set.range (conjShift τ) := heq ▸ MulAction.mem_orbit τ _
  let lt : Option (ZMod p) → Option (ZMod p) := fun x => match x with
    | none => some 1
    | some k => if k + 1 = 0 then none else some (k / (k + 1))
  have hL : ∀ x, rho ((Lm : SL(2, ZMod p)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) x = lt x := by
    refine rho_mk_eq_of_cross Lm lt (fun x => ?_)
    cases x with
    | none => simp [Cross, img, lift, lt, Lm]
    | some k =>
      by_cases hk : k + 1 = 0
      · simp [Cross, img, lift, lt, Lm, hk]
      · simp only [Cross, img, lift, lt, Lm, hk, ite_false]
        simp
        field_simp
  have key : ∀ x, lt (τ x) = conjShift τ j (lt x) := by
    intro x
    rw [conjAct_smul] at hj
    have := congrArg (fun σ : Equiv.Perm (Option (ZMod p)) =>
      σ (rho ((Lm : SL(2, ZMod p)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) x)) hj
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
    rw [← hL, ← hL, this]
  have hshift : ∀ k : ZMod p, conjShift τ j (some k) = Option.map (· + j) (τ (some (k - j))) := by
    intro k
    simp [conjShift, shiftP, sub_eq_add_neg, Equiv.Perm.inv_def, ← Equiv.optionCongr_symm]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_three).mp this)
  -- evaluation at `∞`
  have hj2 : 2 * j = 1 := by
    have e := key none
    rw [hinf] at e
    simp only [lt, zero_add, one_ne_zero, ite_false, zero_div] at e
    rw [hshift] at e
    by_cases h : (1 : ZMod p) - j = 0
    · rw [h, h0] at e; simp at e
    · rw [hall _ h] at e
      simp only [Option.map_some, Option.some.injEq] at e
      linear_combination -e
  -- evaluation at `2`
  have e := key (some 2)
  rw [hall 2 h2ne] at e
  have hm1 : (-2 : ZMod p) + 1 ≠ 0 := by
    intro h; apply one_ne_zero (α := ZMod p); linear_combination -h
  have h21 : (2 : ZMod p) + 1 ≠ 0 := by
    intro h; apply h3ne; linear_combination h
  simp only [lt, hm1, h21, ite_false] at e
  rw [hshift] at e
  by_cases h : (2 : ZMod p) / (2 + 1) - j = 0
  · rw [h, h0] at e; simp at e
  · rw [hall _ h] at e
    simp only [Option.map_some, Option.some.injEq] at e
    have h5 : ((5 : ℕ) : ZMod p) = 0 := by
      field_simp at e
      push_cast
      linear_combination -e + 3 * hj2
    have := (ZMod.natCast_eq_zero_iff 5 p).mp h5
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out) (by norm_num)).mp this)

/-- The hypotheses of `cinq_seulement` are met for `p = 5` by Galois's pairing
`∞ ↔ 0, 1 ↔ 4, 2 ↔ 3`, whose partner of `1` is the square `4 = 2²`. -/
theorem cinq_seulement_atteint :
    (∀ x, conjointes5 (conjointes5 x) = x) ∧ (∀ x, conjointes5 x ≠ x) ∧
      conjointes5 none = some 0 ∧
      (∀ m : ZMod 5, m ≠ 0 → ∀ x, conjointes5 (Option.map (fun k => m ^ 2 * k) x) =
        Option.map (fun k => m ^ 2 * k) (conjointes5 x)) ∧
      (@MulAction.stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) _ _ conjAct
        conjointes5).index = 5 ∧
      conjointes5 (some 1) = some 4 ∧ IsSquare (4 : ZMod 5) :=
  ⟨by decide, by decide, rfl, by decide, index_conjointes5, rfl, ⟨2, by decide⟩⟩

/-!
## [lettre.abaissement_5_7_11] L'abaissement pour $p = 5, 7, 11$
*(p. 29)*
> Pour $p = 7$ on trouve un groupe de $(p + 1)\dfrac{p - 1}{2}$ permutations, où
> \[ \infty,\ 1,\ 2,\ 4 \] ont respectivement pour lettres conjointes \[ 0,\ 3,\ 6,\ 5. \]
>
> … Pour $p = 11$, les mêmes substitutions auront lieu avec les mêmes notations,
> \[ \infty,\ 1,\ 3,\ 5,\ 5,\ 9 \] ayant respectivement pour conjointes
> \[ 0,\ 2,\ 6,\ 8,\ 10,\ 7. \]
>
> Ainsi, pour le cas de $p = 5$, $7$, $11$, l'équation modulaire s'abaisse au degré $p$.

**Lean reading.** For each `p ∈ {5, 7, 11}` the subgroup is the stabilizer in `PSL(2, p)` of
Galois's pairing of the `p + 1` letters into conjoint pairs: `∞ ↔ 0, 1 ↔ 4, 2 ↔ 3` for `p = 5`
(the partner of `1` is the square `M = 4` with `M² = 1`); `∞ ↔ 0, 1 ↔ 3, 2 ↔ 6, 4 ↔ 5` for
`p = 7`, as printed; and for `p = 11` the printed list is impossible (the letter `5` appears twice
and `4` not at all). A computer search shows that the only pairing containing
`∞ ↔ 0, 1 ↔ 2, 3 ↔ 6, 9 ↔ 7` with an orbit of 11 pairings is `∞ ↔ 0, 1 ↔ 2, 3 ↔ 6, 4 ↔ 8,
5 ↔ 10, 9 ↔ 7`, i.e. the first `5` of the list should read `4`; this corrected pairing is used.
`abaissement_5_7_11` proves that each stabilizer has index `p` and `(p + 1)(p - 1)/2`
elements (12, 24, 60), so the modular equation lowers to degree `p`
(`lettre.abaissement`). The index is the size of the orbit of the pairing, which consists of its
`p` translates `k ↦ k + j`; closure of these `p` pairings under the group is checked on the two
generating transvections (`index_stabilizer_eq`, by `decide`). Galois's explicit description
`k ↦ a (k - b)/(k - c)` of the substitutions of these subgroups is `lettre.forme_substitutions`.

**Status.** proved (corrected)
-/

lemma card_of_index {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) (hH : H.index = p) :
    Nat.card H = (p + 1) * p * (p - 1) / 2 / p := by
  have h := Subgroup.index_mul_card H
  rw [hH, card_PSL p hp2] at h
  rw [← h, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

theorem abaissement_5_7_11 :
    (∃ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)),
      H.index = 5 ∧ Nat.card H = 12) ∧
    (∃ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)),
      H.index = 7 ∧ Nat.card H = 24) ∧
    (∃ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)),
      H.index = 11 ∧ Nat.card H = 60) := by
  have h5 := index_conjointes5
  have h7 := index_conjointes7
  have h11 := index_conjointes11
  exact ⟨⟨_, h5, card_of_index (by norm_num) _ h5⟩, ⟨_, h7, card_of_index (by norm_num) _ h7⟩,
    ⟨_, h11, card_of_index (by norm_num) _ h11⟩⟩

/-!
## [lettre.forme_substitutions] Les substitutions des groupes d'indice $p$ pour $p = 7, 11$
*(p. 29)*
> Ce groupe a ses substitutions de la forme \[ x_{k}, \quad x_{a\efrac{k - b}{k - c}}, \] $b$ étant
> la lettre conjointe de $c$, et $a$ une lettre qui est résidu ou non résidu en même temps que $c$.
>
> Pour $p = 11$, les mêmes substitutions auront lieu avec les mêmes notations, …

**Lean reading.** "Ce groupe" is the subgroup of `PSL(2, 7)` of index 7 (the stabilizer of
Galois's pairing `conjointes7`), and for `p = 11` the subgroup of index 11 (the stabilizer of the
corrected pairing `conjointes11`, `lettre.abaissement_5_7_11`). `substGalois a b c` is the
substitution `k ↦ a (k - b)/(k - c)` of the line, with `∞ ↦ a` and `c ↦ ∞`. Galois's formula is
read for a finite `c ≠ 0`, whose partner `b` is then finite; the two remaining values of `c`, where
the formula degenerates, are made explicit: `c = ∞` (then `b = 0`, and the substitution is
`k ↦ a k`, `a` a residue) and `c = 0` (then `b = ∞`, and it is `k ↦ a/k`, `a` a non-residue).
`substitutions_sept` and `substitutions_onze` prove that an element of `PSL(2, p)` lies in the
subgroup iff its substitution is of one of these forms, with `a` a residue exactly when `c` is;
so Galois's description is exact, with the stated conventions at `0` and `∞`. Proof: each listed
substitution comes from an explicit matrix of determinant 1 and preserves the pairing (checked by
`decide`), the listed substitutions are distinct, and there are 24 (resp. 60) of them, the order of
the subgroup (`card_of_index`).

**Status.** proved
-/

section Substitutions

variable {p : ℕ} [Fact p.Prime]

/-- Galois's substitution `k ↦ a (k - b)/(k - c)` of the projective line (`∞ = none`). -/
def substGalois (a b c : ZMod p) : Option (ZMod p) → Option (ZMod p)
  | none => some a
  | some k => if k = c then none else some (a * (k - b) / (k - c))

/-- The substitution `k ↦ a / k` of the projective line. -/
def substInv (a : ZMod p) : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some k => if k = 0 then none else some (a / k)

/-- `substGalois` with division replaced by a table of inverses (for `decide`). -/
def substGaloisT (t : ZMod p → ZMod p) (a b c : ZMod p) : Option (ZMod p) → Option (ZMod p)
  | none => some a
  | some k => if k = c then none else some (a * (k - b) * t (k - c))

/-- `substInv` with a table of inverses. -/
def substInvT (t : ZMod p → ZMod p) (a : ZMod p) : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some k => if k = 0 then none else some (a * t k)

lemma substGalois_eq (t : ZMod p → ZMod p) (ht : ∀ x : ZMod p, x ≠ 0 → x * t x = 1)
    (a b c : ZMod p) : substGalois a b c = substGaloisT t a b c := by
  funext x
  cases x with
  | none => rfl
  | some k =>
    simp only [substGalois, substGaloisT]
    split_ifs with h
    · rfl
    · rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right (ht _ (sub_ne_zero.mpr h))]

lemma substInv_eq (t : ZMod p → ZMod p) (ht : ∀ x : ZMod p, x ≠ 0 → x * t x = 1)
    (a : ZMod p) : substInv a = substInvT t a := by
  funext x
  cases x with
  | none => rfl
  | some k =>
    simp only [substInv, substInvT]
    split_ifs with h
    · rfl
    · rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right (ht _ h)]

/-- The candidate substitutions, indexed by `(a, c)`: `c = ∞` gives `k ↦ a k`, `c = 0` gives
`k ↦ a / k`, other `c` give `k ↦ a (k - b)/(k - c)` with `b` the partner of `c` (table `cj`). -/
def substT (t cj : ZMod p → ZMod p) : ZMod p × Option (ZMod p) → Option (ZMod p) → Option (ZMod p)
  | (a, none) => Option.map (a * ·)
  | (a, some c) => if c = 0 then substInvT t a else substGaloisT t a (cj c) c

/-- The conditions on `(a, c)`: `a` is a residue exactly when `c` is (`c = ∞` counting as a
residue, `c = 0` as a non-residue). -/
def condT [NeZero p] (u : ZMod p × Option (ZMod p)) : Bool :=
  match u with
  | (a, none) => decide (a ≠ 0 ∧ IsSquare a)
  | (a, some c) => if c = 0 then decide (¬ IsSquare a) else decide (a ≠ 0 ∧ (IsSquare a ↔ IsSquare c))

/-- A matrix of determinant one for each candidate (`s` a table of inverse square roots). -/
def matT (s cj : ZMod p → ZMod p) : ZMod p × Option (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p)
  | (a, none) => !![s a * a, 0; 0, s a]
  | (a, some c) => if c = 0 then !![0, s (-a) * a; s (-a), 0] else
      !![s (a * (cj c - c)) * a, -(s (a * (cj c - c)) * a * cj c);
        s (a * (cj c - c)), -(s (a * (cj c - c)) * c)]

/-- The membership criterion in the stabilizer of a pairing, from a table of candidates. -/
lemma stabilizer_iff_of_table {ι : Type*} [Fintype ι] (τ : Equiv.Perm (Option (ZMod p)))
    (cond : ι → Bool) (F : ι → Option (ZMod p) → Option (ZMod p))
    (B : ι → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hdet : ∀ i, cond i = true → B i 0 0 * B i 1 1 - B i 0 1 * B i 1 0 = 1)
    (hcross : ∀ i, cond i = true → ∀ x, Cross (B i) x (F i x))
    (hcomm : ∀ i, cond i = true → ∀ x, F i (τ x) = τ (F i x))
    (hinj : ∀ i j, cond i = true → cond j = true → F i = F j → i = j)
    (hcard : Nat.card (@MulAction.stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))
      _ _ conjAct τ) ≤ Nat.card {i // cond i = true}) :
    ∀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p),
      g ∈ @MulAction.stabilizer _ _ _ conjAct τ ↔ ∃ i, cond i = true ∧ ⇑(rho g) = F i := by
  let _ := conjAct (p := p)
  let A : {i // cond i = true} → SL(2, ZMod p) := fun i =>
    ⟨B i.1, by rw [Matrix.det_fin_two]; exact hdet i.1 i.2⟩
  have hrho : ∀ i : {i // cond i = true},
      ⇑(rho ((A i : SL(2, ZMod p)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) =
        F i.1 :=
    fun i => funext (rho_mk_eq_of_cross (A i) (F i.1) (hcross i.1 i.2))
  have hmem : ∀ i : {i // cond i = true},
      ((A i : SL(2, ZMod p)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) ∈
        MulAction.stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) τ := by
    intro i
    rw [MulAction.mem_stabilizer_iff, conjAct_smul]
    ext x
    obtain ⟨y, rfl⟩ := (rho ((A i : SL(2, ZMod p)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))).surjective x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hrho i, hcomm i.1 i.2 y]
  let Ψ : {i // cond i = true} →
      MulAction.stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) τ :=
    fun i => ⟨_, hmem i⟩
  have hΨ : Function.Injective Ψ := by
    intro i j h
    have := congrArg (fun g : MulAction.stabilizer
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) τ => ⇑(rho (g :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)))) h
    simp only [Ψ, hrho] at this
    exact Subtype.ext (hinj i.1 j.1 i.2 j.2 this)
  have hbij : Function.Bijective Ψ := hΨ.bijective_of_nat_card_le hcard
  intro g
  constructor
  · intro hg
    obtain ⟨i, hi⟩ := hbij.2 ⟨g, hg⟩
    refine ⟨i.1, i.2, ?_⟩
    have := congrArg (fun g : MulAction.stabilizer
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) τ => ⇑(rho (g :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)))) hi
    simp only [Ψ, hrho] at this
    exact this.symm
  · rintro ⟨i, hi, hgi⟩
    have : g = ((A ⟨i, hi⟩ : SL(2, ZMod p)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) :=
      rho_injective (Equiv.ext fun x => by rw [hrho ⟨i, hi⟩]; exact congrFun hgi x)
    rw [this]; exact hmem ⟨i, hi⟩

/-- From the table criterion to Galois's description. -/
lemma substitutions_of_table [NeZero p] (τ : Equiv.Perm (Option (ZMod p))) (t cj : ZMod p → ZMod p)
    (ht : ∀ x : ZMod p, x ≠ 0 → x * t x = 1)
    (hcj : ∀ c : ZMod p, c ≠ 0 → τ (some c) = some (cj c))
    (hcrit : ∀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p),
      g ∈ @MulAction.stabilizer _ _ _ conjAct τ ↔ ∃ i, condT i = true ∧ ⇑(rho g) = substT t cj i)
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) :
    g ∈ @MulAction.stabilizer _ _ _ conjAct τ ↔
      (∃ c b a : ZMod p, c ≠ 0 ∧ τ (some c) = some b ∧ a ≠ 0 ∧ (IsSquare a ↔ IsSquare c) ∧
          ⇑(rho g) = substGalois a b c) ∨
        (∃ a : ZMod p, a ≠ 0 ∧ IsSquare a ∧ ⇑(rho g) = Option.map (a * ·)) ∨
        (∃ a : ZMod p, ¬ IsSquare a ∧ ⇑(rho g) = substInv a) := by
  rw [hcrit g]
  constructor
  · rintro ⟨⟨a, c⟩, hc, hg⟩
    cases c with
    | none =>
      simp only [condT, decide_eq_true_eq] at hc
      exact Or.inr (Or.inl ⟨a, hc.1, hc.2, hg⟩)
    | some c =>
      by_cases h0 : c = 0
      · simp only [condT, h0, ite_true, decide_eq_true_eq] at hc
        simp only [substT, h0, ite_true] at hg
        exact Or.inr (Or.inr ⟨a, hc, hg.trans (substInv_eq t ht a).symm⟩)
      · simp only [condT, h0, ite_false, decide_eq_true_eq] at hc
        simp only [substT, h0, ite_false] at hg
        exact Or.inl ⟨c, cj c, a, h0, hcj c h0, hc.1, hc.2,
          hg.trans (substGalois_eq t ht a (cj c) c).symm⟩
  · rintro (⟨c, b, a, h0, hb, ha, hac, hg⟩ | ⟨a, ha, hsq, hg⟩ | ⟨a, hsq, hg⟩)
    · have hbc : b = cj c := Option.some_injective _ (hb.symm.trans (hcj c h0))
      refine ⟨(a, some c), ?_, ?_⟩
      · simp only [condT, h0, ite_false, decide_eq_true_eq]; exact ⟨ha, hac⟩
      · simp only [substT, h0, ite_false]; rw [hg, hbc, substGalois_eq t ht]
    · exact ⟨(a, none), by simp only [condT, decide_eq_true_eq]; exact ⟨ha, hsq⟩, hg⟩
    · refine ⟨(a, some 0), ?_, ?_⟩
      · simp only [condT, ite_true, decide_eq_true_eq]; exact hsq
      · simp only [substT, ite_true]; rw [hg, substInv_eq t ht]

end Substitutions

/-- Inverses in `ZMod 7`. -/
def inv7 : ZMod 7 → ZMod 7 := ![0, 1, 4, 5, 2, 3, 6]
/-- Inverse square roots of the residues of `ZMod 7`. -/
def sqi7 : ZMod 7 → ZMod 7 := ![0, 1, 2, 0, 3, 0, 0]
/-- Partners in Galois's pairing for `p = 7`. -/
def cj7 : ZMod 7 → ZMod 7 := ![0, 3, 6, 1, 5, 4, 2]

theorem substitutions_sept (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) :
    g ∈ @MulAction.stabilizer _ _ _ conjAct conjointes7 ↔
      (∃ c b a : ZMod 7, c ≠ 0 ∧ conjointes7 (some c) = some b ∧ a ≠ 0 ∧
          (IsSquare a ↔ IsSquare c) ∧ ⇑(rho g) = substGalois a b c) ∨
        (∃ a : ZMod 7, a ≠ 0 ∧ IsSquare a ∧ ⇑(rho g) = Option.map (a * ·)) ∨
        (∃ a : ZMod 7, ¬ IsSquare a ∧ ⇑(rho g) = substInv a) := by
  refine substitutions_of_table conjointes7 inv7 cj7 (by decide) (by decide) ?_ g
  refine stabilizer_iff_of_table conjointes7 condT (substT inv7 cj7) (matT sqi7 cj7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [card_of_index (by norm_num) _ index_conjointes7, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  decide +kernel

/-- Inverses in `ZMod 11`. -/
def inv11 : ZMod 11 → ZMod 11 := ![0, 1, 6, 4, 3, 9, 2, 8, 7, 5, 10]
/-- Inverse square roots of the residues of `ZMod 11`. -/
def sqi11 : ZMod 11 → ZMod 11 := ![0, 1, 0, 2, 5, 3, 0, 0, 0, 4, 0]
/-- Partners in the (corrected) pairing for `p = 11`. -/
def cj11 : ZMod 11 → ZMod 11 := ![0, 2, 1, 6, 8, 10, 3, 9, 4, 7, 5]

theorem substitutions_onze (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) :
    g ∈ @MulAction.stabilizer _ _ _ conjAct conjointes11 ↔
      (∃ c b a : ZMod 11, c ≠ 0 ∧ conjointes11 (some c) = some b ∧ a ≠ 0 ∧
          (IsSquare a ↔ IsSquare c) ∧ ⇑(rho g) = substGalois a b c) ∨
        (∃ a : ZMod 11, a ≠ 0 ∧ IsSquare a ∧ ⇑(rho g) = Option.map (a * ·)) ∨
        (∃ a : ZMod 11, ¬ IsSquare a ∧ ⇑(rho g) = substInv a) := by
  refine substitutions_of_table conjointes11 inv11 cj11 (by decide) (by decide) ?_ g
  refine stabilizer_iff_of_table conjointes11 condT (substT inv11 cj11) (matT sqi11 cj11)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [card_of_index (by norm_num) _ index_conjointes11, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  decide +kernel

/-!
## [lettre.impossible_au_dela] L'impossibilité pour $p > 11$
*(p. 29)*
> En toute rigueur, cette équation n'est pas possible dans les cas plus élevés.

**Lean reading.** "Cette équation" is the lowered equation of degree `p`: for a prime `p > 11`,
`PSL(2, p)` has no subgroup of index `p` (`AbaissementImpossible`). This is proved as
`GaloisOeuvres.LettreChevalier.abaissement_impossible : AbaissementImpossible`, in
`LettreChevalierClose.lean` (with `LettreChevalierCloseAux1.lean` to `…Aux3.lean`), by a counting
argument that does not use Dickson's classification of the subgroups of `PSL(2, q)`. If `H` has
index `p`, its order `h = (p + 1)(p - 1)/2` is prime to `p` and greater than 60, so no non-central
element of its preimage `K` in `SL(2, p)` has trace `±2`; the centralizers of these elements then
partition `K` minus the center, each has index at most 2 in its normalizer, and counting the
elements of `K` over their conjugacy classes gives an equation in natural numbers that has no
solution when `h > 60` (`no_class_equation`, `no_subgroup_index_p`); for `p = 5, 7, 11` the order
`h` is `12, 24, 60`. Related results: every proper subgroup of `PSL(2, p)` has index at least `p`
for `p ≥ 5` (`index_ge`, `lettre.pas_moins_que_p`); the subgroups of index `p` exist for
`p = 5, 7, 11` (`lettre.abaissement_5_7_11`), so the bound 11 cannot be lowered; and in the case
Galois treats (the stabilizer of a pairing containing the substitutions `k ↦ m² k`, with the
partner of `1` a square) the index `p` forces `p = 5` (`lettre.cinq_seulement`). Galois's own
argument in the letter does not treat the other case (`lettre.stabilisateur`).

**Status.** proved
-/

/-- **Galois's impossibility claim**: for a prime `p > 11`, the modular group `PSL(2, p)` has no
subgroup of index `p`, so the modular equation of degree `p + 1` cannot be lowered to degree `p`.
Proved in `LettreChevalierClose.lean` (`abaissement_impossible`). -/
def AbaissementImpossible : Prop :=
  ∀ p : ℕ, ∀ _ : Fact p.Prime, 11 < p →
    ∀ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)), H.index ≠ p


/-!
## [lettre.somme_elliptique] Addition des fonctions elliptiques
*(p. 29)*
> Le troisième Mémoire concerne les intégrales.
>
> On sait qu'une somme de termes d'une même fonction elliptique se réduit toujours à un seul
> terme, plus des quantités algébriques ou logarithmiques.
>
> Il n'y a pas d'autres fonctions pour lesquelles cette propriété ait lieu.
>
> Mais des propriétés absolument semblables y suppléent dans toutes les intégrales de fonctions
> algébriques.

**Lean reading.** Euler's and Legendre's addition theorem for elliptic integrals (a sum of
integrals `∫^{x_i}` reduces to one integral plus algebraic and logarithmic terms), the claim that
among integrals of algebraic functions only the elliptic ones (genus 1, besides the elementary
ones of genus 0, whose integrals are themselves logarithmic) have this property, and Abel's
theorem for general abelian integrals. Abelian integrals on algebraic curves are not available in
mathlib, and these statements have no algebraic core that could be stated without them.

**Status.** remark
-/

/-!
## [lettre.periodes_paires] Le nombre des périodes est pair
*(p. 30)*
> On traite à la fois toutes les intégrales dont la différentielle est une fonction de la variable
> et d'une même fonction irrationnelle de la variable, que cette irrationnelle soit ou ne soit
> pas un radical, qu'elle s'exprime ou ne s'exprime pas par des radicaux.
>
> On trouve que le nombre des périodes distinctes de l'intégrale la plus générale relative à une
> irrationnelle donnée est toujours un nombre pair.
>
> Soit $2n$ ce nombre, on aura le théorème suivant:
>
> Une somme quelconque de termes se réduit à $n$ termes, plus des quantités algébriques et
> logarithmiques.

**Lean reading.** For the Riemann surface of the irrationality (an algebraic function of `x`),
the periods of abelian integrals form a lattice of rank `2n`, `n` the genus (the first homology of
a compact orientable surface has even rank), and Abel's theorem with the Jacobi inversion reduces
any sum to `n` terms. Riemann surfaces, their homology and abelian integrals are not in mathlib;
remark.

**Status.** remark
-/

/-!
## [lettre.trois_especes] Les fonctions de première, seconde et troisième espèce
*(p. 30)*
> Les fonctions de première espèce sont celles pour lesquelles la partie algébrique et
> logarithmique est nulle.
>
> Il y en a $n$ distinctes.
>
> Les fonctions de seconde espèce sont celles pour lesquelles la partie complémentaire est
> purement algébrique.
>
> Il y en a $n$ distinctes.
>
> On peut supposer que les différentielles des autres fonctions ne soient jamais infinies qu'une
> fois pour $x = a$, et, de plus, que leur partie complémentaire se réduise à un seul logarithme,
> $\log P$, $P$ étant une quantité algébrique. En désignant par $\prod(x, a)$ ces fonctions, on
> aura le théorème \[ \textstyle \prod(x, a) - \prod(a, x) = \sum \phi a · \psi x, \] $\phi a$ et
> $\psi x$ étant des fonctions de première et de seconde espèce.

**Lean reading.** The dimension count of differentials of the first kind (`n`, the genus) and of
the second kind modulo exact differentials and those of the first kind (`n` more), and the law of
interchange of argument and parameter for normalized integrals of the third kind. These are
theorems on algebraic curves (Riemann–Roch, residues) that mathlib does not have; remark.

**Status.** remark
-/

/-!
## [lettre.periodes_troisieme] Périodes de troisième espèce; relation de Legendre
*(p. 30)*
> On en déduit, en appelant $\prod(a)$ et $\psi$ les périodes de $\prod(x, a)$ et $\psi x$ relatives à
> une même révolution de $x$, \[ \textstyle \prod(a) = \sum \psi × \phi a. \] Ainsi les périodes
> des fonctions de troisième espèce s'expriment toujours en fonction de première et de seconde
> espèce.
>
> On peut en déduire aussi des théorèmes analogues au théorème de Legendre
> \[ FE' + EF' - FF' = \frac{\pi}{2}. \]
>
> La réduction des fonctions de troisième espèce à des intégrales définies, qui est la plus belle
> découverte de M. Jacobi, n'est pas praticable, hors le cas des fonctions elliptiques.

**Lean reading.** The periods of the third kind are bilinear in those of the first and second
kind; generalizations of Legendre's relation between the complete elliptic integrals `F, E` and
their complements (the Riemann bilinear relations); and a negative claim about Jacobi's reduction
of the third kind. Complete elliptic integrals and periods of abelian integrals are not in
mathlib; remark.

**Status.** remark
-/

/-!
## [lettre.multiplication] Multiplication des fonctions intégrales
*(p. 30–31)*
> La multiplication des fonctions intégrales par un nombre entier est toujours possible, comme
> l'addition, au moyen d'une équation de degré $n$ dont les racines sont les valeurs à substituer
> dans l'intégrale pour avoir les termes réduits.

**Lean reading.** Multiplication by an integer on the Jacobian of a curve of genus `n`, computed
by an equation of degree `n` (Jacobi inversion). Not formalizable with mathlib's present tools;
remark.

**Status.** remark
-/

/-!
## [lettre.division_periodes] L'équation de la division des périodes
*(p. 31)*
> L'équation qui donne la division des périodes en $p$ parties égales est du degré
> $p^{2n} - 1$. Son groupe a en tout
> \[ (p^{2n} - 1)(p^{2n} - p) \dots (p^{2n} - p^{2n-1}) \text{ permutations}. \]

**Lean reading.** The roots are the `p`-division points other than the origin, indexed by the
`p^{2n} - 1` nonzero vectors of `(ZMod p)^{2n}` (the period lattice modulo `p`), and the group
Galois describes is that of all invertible linear substitutions of the `2n` indices,
`GL(2n, p)`. `division_periodes` proves the arithmetic Galois states: there are `p^{2n} - 1`
nonzero index vectors, and `GL(2n, p)` has exactly `(p^{2n} - 1)(p^{2n} - p) ⋯ (p^{2n} - p^{2n-1})`
elements (mathlib's `Matrix.card_GL_field`). The claim that the group of the division equation
has that many permutations is false for `n ≥ 2`: the Weil pairing (Riemann's bilinear relations)
gives a nondegenerate alternating form on the `p`-division points that every element of the group
preserves up to a scalar, so the group lies in the group of symplectic similitudes `GSp(2n, p)`.
That step is a statement about abelian integrals and is not formalized. Its algebraic half is
`division_periodes_similitudes`: for `n ≥ 2`, `GSp(2n, p)` is a proper subgroup of `GL(2n, p)` (the
transvection `e_{n+1} ↦ e_{n+1} + e_2` takes two vectors orthogonal for the standard alternating
form to two vectors with product 1), so the group has strictly fewer than Galois's
`|GL(2n, p)|` permutations. For `n = 1`, `GSp(2, p) = GL(2, p)` and Galois's count is right
(`lettre.groupe_division`).

**Status.** proved (corrected)
-/

/-- The standard alternating form on `(ZMod p)^{2n}`, the indices split as `Fin n ⊕ Fin n`. -/
def formeAlternee {n p : ℕ} (v w : Fin n ⊕ Fin n → ZMod p) : ZMod p :=
  ∑ i, (v (Sum.inl i) * w (Sum.inr i) - v (Sum.inr i) * w (Sum.inl i))

theorem division_periodes (n p : ℕ) [Fact p.Prime] :
    Nat.card {v : Fin (2 * n) → ZMod p // v ≠ 0} = p ^ (2 * n) - 1 ∧
      Nat.card (GL (Fin (2 * n)) (ZMod p)) = ∏ i : Fin (2 * n), (p ^ (2 * n) - p ^ (i : ℕ)) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · rw [Matrix.card_GL_field, ZMod.card]

/-- For `n ≥ 2` not every invertible linear substitution of `(ZMod p)^{2n}` is a similitude of
the standard alternating form. -/
theorem division_periodes_similitudes (n p : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    ∃ A : GL (Fin n ⊕ Fin n) (ZMod p), ¬ ∃ c : ZMod p, ∀ v w : Fin n ⊕ Fin n → ZMod p,
      formeAlternee ((A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)) *ᵥ v)
        ((A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)) *ᵥ w) =
        c * formeAlternee v w := by
  classical
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inr i := Sum.inl_ne_inr
  refine ⟨Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hne 1), ?_⟩
  rintro ⟨c, hc⟩
  have hA : ∀ v : Fin n ⊕ Fin n → ZMod p,
      ((Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hne 1) :
        GL (Fin n ⊕ Fin n) (ZMod p)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod p)) *ᵥ v =
        v + Pi.single (Sum.inl j) (v (Sum.inr i)) := by
    intro v
    ext k
    simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.single_mulVec,
      Pi.single_apply, Function.update_apply]
  have h := hc (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inr j) 1)
  rw [hA, hA] at h
  simp [formeAlternee, Pi.single_apply, hij, Finset.sum_ite_eq'] at h

/-!
## [lettre.division_somme] La division d'une somme de $n$ termes
*(p. 31)*
> L'équation qui donne la division d'une somme de $n$ termes en $p$ parties égales est du degré
> $p^{2n}$. Elle est soluble par radicaux.

**Lean reading.** Once the division of the periods is effected (its roots adjoined), the `p^{2n}`
solutions differ by the `p`-division points, so the group of this equation is a group of
translations of `(ZMod p)^{2n}`, in particular abelian. The elliptic-function part is not
formalized; the algebraic core, an equation whose group is abelian is solvable by radicals, is
`division_somme` (irreducible equation, characteristic zero), from `Radicaux.lean`.

**Status.** proved (reading)
-/

theorem division_somme {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {f : K[X]} (hf : Irreducible f) (hab : ∀ σ τ : f.Gal, σ * τ = τ * σ) :
    SolubleParRadicaux f Ω :=
  (soluble_iff_isSolvable hf).mpr (Group.isSolvable_of_comm hab)

/-!
## [lettre.transformation] De la transformation des intégrales
*(p. 31)*
> **De la transformation.** On peut d'abord, en suivant des raisonnements analogues à ceux
> qu'Abel a consignés dans son dernier Mémoire, démontrer que si, dans une même relation entre
> des intégrales, on a les deux fonctions \[ \int \Phi(x, X)\, dx, \quad \int \Psi(y, Y)\, dy, \]
> la dernière intégrale ayant $2n$ périodes, il sera permis de supposer que $y$ et $Y$
> s'expriment moyennant une seule équation de degré $n$ en fonction de $x$ et de $X$.
>
> … Ainsi nous n'avons à comparer que des intégrales qui aient toutes deux le même nombre de
> périodes.
>
> On démontrera que le plus petit degré d'irrationnalité de deux pareilles intégrales ne peut
> être plus grand pour l'une que pour l'autre.
>
> On fera voir ensuite qu'on peut toujours transformer une intégrale donnée en une autre dans
> laquelle une période de la première soit divisée par le nombre premier $p$, et les $2n - 1$
> autres restent les mêmes.
>
> Il ne restera donc à comparer que des intégrales où les périodes seront les mêmes de part et
> d'autre, et telles, par conséquent, que $n$ termes de l'une s'expriment sans autre équation
> qu'une seule du degré $n$, au moyen de ceux de l'autre, et réciproquement. Ici nous ne savons
> rien.

**Lean reading.** The reduction of transformations of abelian integrals to correspondences
between curves of the same genus, and the existence of transformations dividing one period by a
prime `p` (isogenies of degree `p`), leaving only the comparison of integrals with the same
periods, about which Galois says he knows nothing. These belong to the theory of abelian
varieties and are not formalizable here; remark.

**Status.** remark
-/

/-!
## [lettre.ambiguite] La théorie de l'ambiguïté
*(p. 32)*
> Mes principales méditations, depuis quelque temps étaient dirigées sur l'application à
> l'analyse transcendante de la théorie de l'ambiguïté. Il s'agissait de voir *a priori*, dans
> une relation entre des quantités ou fonctions transcendantes, quels échanges on pouvait faire,
> quelles quantités on pouvait substituer aux quantités données, sans que la relation pût cesser
> d'avoir lieu. Cela fait reconnaître de suite l'impossibilité de beaucoup d'expressions que l'on
> pourrait chercher.

**Lean reading.** A research programme (a Galois theory of transcendental relations, later
realized in part by differential Galois theory), not a statement; remark.

**Status.** remark
-/

end GaloisOeuvres.LettreChevalier
