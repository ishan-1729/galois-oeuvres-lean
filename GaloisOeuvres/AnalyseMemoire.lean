import GaloisOeuvres.Radicaux

/-!
# Analyse d'un mémoire sur la résolution algébrique des équations

*Analysis of a memoir on the algebraic solution of equations (1830).* Pages 11–12 of the 1897
edition.

Bibliographic note of the 1846/1897 editors:

> *Bulletin des Sciences mathématiques* de M. Férussac, t. XIII, p. 271 (année 1830, cahier d'avril). (J. Liouville.)

Sections: (opening) (pp. 11–12).
The full text of each section is in `data/oeuvres.json`.

Galois announces, without proofs, results on *primitive* equations (whose group acts primitively
on the roots): the criterion for equations of prime degree, the prime-power degree of solvable
primitive equations, a rule with exceptions for degree `p^ν`, and two claims on the modular
equations of elliptic functions. "Toutes ces propositions ont été déduites de la théorie des
permutations": the proofs below are, accordingly, permutation-group arguments, translated into
statements about equations through the Galois correspondence. The same material reappears in
the letter to Auguste Chevalier (`LettreChevalier.lean`), where Galois corrects two of these
claims; the two files state the shared results in the same way. Files cannot import each other,
so the group-theoretic lemmas used by both are proved in both.
-/

namespace GaloisOeuvres.AnalyseMemoire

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

/-!
## [annonce.non_primitives] Équations non primitives et primitives
*(p. 11)*
> On appelle équations non primitives les équations qui, étant, par exemple, du degré $mn$,
> se décomposent en $m$ facteurs du degré $n$, au moyen d'une seule équation du degré $m$. Ce
> sont les équations de M. Gauss. Les équations primitives sont celles qui ne jouissent pas
> d'une pareille simplification.

**Lean reading.** Galois's own definition is about the equation: a non-primitive equation of
degree `mn` splits into `m` factors of degree `n` once one root of an auxiliary equation of degree
`m` is adjoined (the factors being permuted by the `m` conjugate adjunctions), as in Gauss's
treatment of `x^n - 1`. On the roots, the `m` factors are a partition of the roots into `m`
sets of `n` roots that the group of the equation permutes as wholes: a *system of blocks*. So
an (irreducible) equation is read as primitive when its group acts *primitively* on its roots
(`MulAction.IsPreprimitive`), which is the reading used throughout the 1830s pieces and in
the letter. `non_primitive_iff` proves the content of the definition at the level of the group:
for an irreducible equation of characteristic zero, failing to be primitive is exactly having a
block of `n` roots, `1 < n < deg p`, whose `m` translates partition the roots, with
`deg p = m · n`. Irreducibility is Galois's tacit assumption. The field-theoretic form of Gauss's
simplification (the auxiliary equation of degree `m`) is the Galois correspondence applied to the
stabilizer of a block; it is not formalized here.

**Status.** definition
-/

/-- **Équation primitive**: the group of the equation acts primitively on the roots. -/
def EquationPrimitive {K : Type*} [Field K] (p : K[X]) (Ω : Type*) [Field Ω] [Algebra K Ω]
    [Fact ((p.map (algebraMap K Ω)).Splits)] : Prop :=
  MulAction.IsPreprimitive p.Gal (p.rootSet Ω)

open scoped Pointwise in
/-- An irreducible equation is non-primitive iff its roots fall into `m` blocks of `n` roots,
`1 < n < deg p`, permuted by the group, with `deg p = m · n`. -/
theorem non_primitive_iff {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p) :
    ¬ EquationPrimitive p Ω ↔ ∃ B : Set (p.rootSet Ω), MulAction.IsBlock p.Gal B ∧
      1 < B.ncard ∧ B.ncard < p.natDegree ∧
      B.ncard * (MulAction.orbit p.Gal B).ncard = p.natDegree := by
  have htr := Gal.galAction_isPretransitive p Ω hp
  have hcard := card_rootSet (Ω := Ω) p hp
  constructor
  · intro h
    unfold EquationPrimitive at h
    by_contra hB
    apply h
    refine ⟨fun {B} hBb => ?_⟩
    by_contra hBt
    unfold MulAction.IsTrivialBlock at hBt
    push Not at hBt
    obtain ⟨hns, hnu⟩ := hBt
    have h1 : 1 < B.ncard := (Set.one_lt_ncard_iff_nontrivial).mpr hns
    have h2 : B.ncard < p.natDegree := hcard ▸ Set.ncard_lt_card hnu
    have hne : B.Nonempty := hns.nonempty
    exact hB ⟨B, hBb, h1, h2, hcard ▸ hBb.ncard_block_mul_ncard_orbit_eq hne⟩
  · rintro ⟨B, hBb, h1, h2, -⟩ h
    unfold EquationPrimitive at h
    rcases h.isTrivialBlock_of_isBlock hBb with hs | hu
    · exact absurd h1 (not_lt.mpr (Set.ncard_le_one_iff_subsingleton.mpr hs))
    · rw [hu, Set.ncard_univ, hcard] at h2; exact lt_irrefl _ h2

/-!
## [annonce.degre_premier] Équations de degré premier
*(p. 11)*
> 1° Pour qu'une équation de degré premier soit résoluble par radicaux, il faut et il suffit
> que, deux quelconques de ses racines étant connues, les autres s'en déduisent rationnellement.

**Lean reading.** An iff, as Galois says ("il faut et il suffit"). The equation is an irreducible
`p : K[X]` of prime degree over a field of characteristic zero (Galois's tacit assumptions: an
equation of prime degree with a rational factor would not be the object of the statement, and
characteristic zero is the setting of Basic.lean); its roots live in an algebraically closed `Ω`.
`degre_premier` proves `SolubleParRadicaux p Ω ↔ RationnellesDeDeux p Ω`. The proof goes through
the group: `solvable_iff_two_point` proves that a transitive permutation group of prime degree is
solvable iff only the identity fixes two letters (`two_point_of_solvable` via the regular normal
subgroup of a solvable primitive group, `exists_regular_normal`; `solvable_of_two_point` via
Sylow's theorems: the Sylow `q`-subgroup is normal, cyclic, and self-centralizing).
`soluble_iff_isSolvable` (mathlib's Abel–Ruffini plus the converse proved in `Radicaux.lean`) and
`rationnellesDeDeux_iff` (the Galois correspondence) translate this into Galois's terms. This is
Proposition VII of the Mémoire (and its corollary) in the announcement's words; the Mémoire's own
proof is not reused here.

**Status.** proved
-/

theorem solvable_iff_two_point {G X : Type*} [Group G] [MulAction G X] [Finite G] [Finite X]
    [FaithfulSMul G X] [MulAction.IsPretransitive G X] (hX : (Nat.card X).Prime) :
    Group.IsSolvable G ↔ ∀ a b : X, a ≠ b → ∀ g : G, g • a = a → g • b = b → g = 1 :=
  ⟨fun _ => two_point_of_solvable hX, solvable_of_two_point hX⟩

theorem degre_premier {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {p : K[X]} (hp : Irreducible p) (hdeg : p.natDegree.Prime) :
    SolubleParRadicaux p Ω ↔ RationnellesDeDeux p Ω := by
  have := splits_fact (Ω := Ω) p
  have := faithful (Ω := Ω) p
  have := Gal.galAction_isPretransitive p Ω hp
  rw [soluble_iff_isSolvable hp, rationnellesDeDeux_iff p hp.separable]
  exact solvable_iff_two_point ((card_rootSet (Ω := Ω) p hp).symm ▸ hdeg)

/-!
## [annonce.degre_primitif] Le degré d'une équation primitive soluble
*(p. 11)*
> 2° Pour qu'une équation primitive du degré $m$ soit résoluble par radicaux, il faut que
> $m = p^{\nu}$, $p$ étant un nombre premier.

**Lean reading.** A necessary condition, as stated. "Primitive" is `EquationPrimitive` (the group
acts primitively on the roots); the equation is irreducible, in characteristic zero, with roots in
an algebraically closed `Ω`. `degre_primitif` proves that if such an equation is solvable by
radicals then `deg p = q ^ ν` for a prime `q`. The group-theoretic core is `card_eq_prime_pow`:
a solvable primitive permutation group has prime-power degree, because a minimal normal subgroup
of a solvable group is abelian of prime exponent (`exists_minimal_normal_elementary`), a nontrivial
normal subgroup of a primitive group is transitive, and an abelian transitive group acts
regularly, so the degree is the order of a `q`-group. The same theorem is stated in the letter to
Chevalier (`lettre.primitive_degre`).

**Status.** proved
-/

theorem degre_primitif {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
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
## [annonce.regle_deux_racines] La règle pour le degré $p^{\nu}$ et ses exceptions
*(p. 11)*
> 3° A part les cas mentionnés ci-dessous, pour qu'une équation primitive du degré $p^{\nu}$ soit
> résoluble par radicaux, il faut que, deux quelconques de ses racines étant connues, les autres
> s'en déduisent rationnellement. A la règle précédente échappent les cas très particuliers qui
> suivent:
>
> 1° Le cas de $m = p^{\nu} = 9$, $= 25$;
>
> 2° Le cas de $m = p^{\nu} = 4$ et généralement celui où, $a^{\alpha}$ étant un diviseur de
> $\dfrac{p^{\nu} - 1}{p - 1}$, on aurait $a$ premier, et
> \[ \frac{p^{\nu} - 1}{a^{\alpha} (p - 1)} \nu = p\ (\mod a^{\alpha}). \]
> Ces cas s'écartent toutefois fort peu de la règle générale.

**Lean reading.** Galois says these results were "déduites de la théorie des permutations", so the
rule is read on permutation groups: every solvable primitive (faithful) permutation group of degree
`p^ν`, outside the listed exceptions, has trivial two-point stabilizers (only the identity fixes two
letters, which is `RationnellesDeDeux` through `rationnellesDeDeux_iff`). The exceptions are
`ExceptionDuBulletin p ν`: `p^ν ∈ {4, 9, 25}`, or some prime power `a^α`, `α ≥ 1`, divides
`(p^ν - 1)/(p - 1)` with `((p^ν - 1)/(a^α (p - 1))) · ν ≡ p (mod a^α)`. The rule is
`RegleDuBulletin`, and it is false: Galois himself withdraws it in the letter to Chevalier ("La
condition que j'ai indiquée dans le *Bulletin de Férussac* … est trop restreinte; il y a peu
d'exceptions, mais il y en a", `lettre.condition_trop_restreinte`). `regle_du_bulletin_faux`
proves `¬ RegleDuBulletin` with the semilinear affine group `AΓL(1, 8)`, the maps
`x ↦ a·x^(2^k) + b` of the field with 8 elements (`GaloisField 2 3`): it is solvable
(translations, then scalings, then the Frobenius automorphisms, each layer abelian:
`agammal_solvable`), 2-transitive and so primitive, of degree `8 = 2^3`, which is not exceptional
(`(8 - 1)/(2 - 1) = 7`, and `1 · 3 ≢ 2 (mod 7)`), and the Frobenius `x ↦ x²` fixes `0` and `1`
without being the identity. For degree `p` (`ν = 1`) the rule is true (`annonce.degre_premier`).
The refutation is on permutation groups. Turning it into an equation that breaks the rule needs an
equation whose group, acting on its 8 roots, is `AΓL(1, 8)` (for instance the generic equation
over the field of rational functions in 8 variables fixed by `AΓL(1, 8)`, by Artin's theorem); that
realization step is standard but is not formalized here. The exceptional degrees are read as
printed: in the second case `α ≥ 1` (with `α = 0` every degree would be exceptional). The correct
list of exceptions (solvable primitive groups with nontrivial two-point stabilizers) was settled
only in the 20th century; it is not formalized here.

**Status.** proved (corrected)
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
## [annonce.exceptions] Les cas exceptionnels
*(p. 11–12)*
> Quand $m = 9$, $= 25$, l'équation devra être du genre de celles qui déterminent la trisection
> et la quintisection des fonctions elliptiques.
>
> Dans le second cas, il faudra toujours que, deux des racines étant connues, les autres s'en
> déduisent, du moins au moyen d'un nombre de radicaux, du degré $p$, égal au nombre des
> diviseurs $a^{\alpha}$ de $\dfrac{p^{\nu} - 1}{p - 1}$, qui sont tels que
> \[ \frac{p^{\nu} - 1}{a^{\alpha}(p - 1)} \nu = p\ (\mod a^{\alpha}), \quad\text{$\alpha$ premier}. \]

**Lean reading.** Two descriptions of the exceptional equations of `annonce.regle_deux_racines`.
The first identifies the equations of degree 9 and 25 with the division equations of elliptic
functions by 3 and 5 (whose groups, after the periods are divided, are the affine groups of the
plane over `ZMod 3` and `ZMod 5`); "du genre de" has no precise content to formalize. The second
gives a quantitative weakening of the two-root property (the two-point stabilizer is solvable by a
prescribed number of radicals of degree `p`); as printed the condition is garbled ("$\alpha$
premier" where the first statement says "$a$ premier"), and since the rule it qualifies is false
anyway (Galois retracts it in the letter), nothing here is formalized.

**Status.** remark
-/

/-!
## [annonce.modulaire_resolubilite] La règle pour les équations modulaires
*(p. 12)*
> 1° Soit $k$ le module d'une fonction elliptique, $p$ un nombre premier donné $> 3$; pour que
> l'équation du degré $p + 1$, qui donne les divers modules des fonctions transformées
> relativement au nombre $p$, soit résoluble par radicaux, *il faut* de deux choses l'une: ou
> bien qu'une des racines soit rationnellement connue, ou bien que toutes soient des fonctions
> rationnelles les unes des autres.

**Lean reading.** For a particular modulus `k` the group of the modular equation is a subgroup `H`
of the modular group, which acts on the `p + 1` roots as `PSL(2, p)` (or `PGL(2, p)`) acts on the
projective line over `ZMod p` (`lettre.groupe_modulaire`). Galois's rule then says: a *solvable*
subgroup `H` either fixes a point of the line ("une des racines rationnellement connue") or has
trivial point stabilizers (each root is fixed only by the identity, i.e. every root is a rational
function of any other). This is `RegleModulaire p`. Which subgroups occur for special values of
`k` is arithmetic that cannot be formalized; the group-theoretic rule is false. `regle_modulaire_faux`
proves `¬ RegleModulaire 13`: in `PSL(2, 13)` the Klein four-group generated by `k ↦ -k` and
`k ↦ 1/k` is abelian (hence solvable), fixes no point of the line (the first fixes only `0, ∞`,
the second swaps them), and `k ↦ -k` is a nontrivial element fixing `0`. The same group exists for
every `p ≡ 1 (mod 4)`; for `p ≡ 3 (mod 4)` the dihedral normalizer of the diagonal torus gives a
counterexample of the same kind (neither is formalized here). Galois himself excluded `p = 5` (`annonce.modulaire_exception_cinq`), and Liouville's note
(`annonce.modulaire_superieur`) says the announcement is "pas tout à fait exacte". The
counterexample is within `PSL`, so it also refutes the reading with `PGL`. What is refuted is the
group-theoretic rule: whether this Klein four-group actually occurs as the group of the modular
equation for some particular modulus `k` is arithmetic of elliptic functions and is not addressed,
so the Lean statement is a correction of the rule as a consequence of the group theory, which is
how Galois derives it.

**Status.** proved (corrected)
-/

/-- **Galois's rule for the modular equation**, read on the group: every solvable subgroup of
`PSL(2, p)` acting on the `p + 1` points of the projective line either fixes a point or acts with
trivial point stabilizers. False (`regle_modulaire_faux`). -/
def RegleModulaire (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)), Group.IsSolvable H →
    (∃ x : ℙ (ZMod p) (Fin 2 → ZMod p), ∀ h ∈ H, h • x = x) ∨
    (∀ h ∈ H, ∀ x : ℙ (ZMod p) (Fin 2 → ZMod p), h • x = x → h = 1)

instance fact_prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- `k ↦ -k` (`5² = -1` in `ZMod 13`). -/
def matU : SL(2, ZMod 13) := ⟨!![5, 0; 0, 8], by decide⟩
/-- `k ↦ 1/k`. -/
def matW : SL(2, ZMod 13) := ⟨!![0, 5; 5, 0], by decide⟩

/-- The action of `matW` on `Option (ZMod 13)` (`∞ = none`): `k ↦ 1/k`. -/
def tabW : Option (ZMod 13) → Option (ZMod 13)
  | none => some 0
  | some k => ![none, some 1, some 7, some 9, some 10, some 8, some 11, some 2, some 5,
      some 3, some 4, some 6, some 12] k

theorem regle_modulaire_faux : ¬ RegleModulaire 13 := by
  intro h
  set u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 13) := QuotientGroup.mk matU
  set w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 13) := QuotientGroup.mk matW
  let s : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 13)) := {u, w}
  have huw : u * w = w * u := by
    change (QuotientGroup.mk (matU * matW) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 13)) =
      QuotientGroup.mk (matW * matU)
    rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨-1, by norm_num, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, matU, matW,
        Matrix.mul_apply, Fin.sum_univ_two] <;> decide
  have hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl) <;> first | rfl | exact huw | exact huw.symm
  set H := Subgroup.closure s
  have h1 : H ≤ Subgroup.centralizer s := (Subgroup.closure_le _).mpr fun a ha =>
    Subgroup.mem_centralizer_iff.mpr fun b hb => hs b hb a ha
  have h2 : H ≤ Subgroup.centralizer H := (Subgroup.closure_le _).mpr fun a ha =>
    Subgroup.mem_centralizer_iff.mpr fun b hb =>
      (Subgroup.mem_centralizer_iff.mp (h1 hb) a ha).symm
  have hcomm : ∀ a b : H, a * b = b * a := fun a b =>
    Subtype.ext (Subgroup.mem_centralizer_iff.mp (h2 b.2) a a.2)
  have hu : u ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hw : w ∈ H := Subgroup.subset_closure (Or.inr rfl)
  -- the actions on the line, as tables
  have hU : ∀ x : Option (ZMod 13), u • pt x = pt (Option.map (fun k : ZMod 13 => -k) x) :=
    fun x =>
    smul_pt_of_cross matU (by revert x; decide)
  have hW : ∀ x : Option (ZMod 13), w • pt x = pt (tabW x) := fun x =>
    smul_pt_of_cross matW (by revert x; decide +kernel)
  rcases h H (Group.isSolvable_of_comm hcomm) with ⟨x, hx⟩ | hreg
  · obtain ⟨y, rfl⟩ := pt_surjective x
    have e1 := (hU y).symm.trans (hx u hu)
    have e2 := (hW y).symm.trans (hx w hw)
    have key : ∀ y : Option (ZMod 13), Option.map (fun k : ZMod 13 => -k) y = y → tabW y = y →
        False := by decide
    exact key y (pt_injective e1) (pt_injective e2)
  · have hfix : u • pt (some (0 : ZMod 13)) = pt (some 0) := by rw [hU]; rfl
    have hu1 := hreg u hu _ hfix
    have : u • pt (some (1 : ZMod 13)) = pt (some 1) := by rw [hu1, one_smul]
    rw [hU] at this
    exact absurd (pt_injective this) (by decide)

/-!
## [annonce.modulaire_general] L'équation modulaire générale n'est pas résoluble
*(p. 12)*
> Il ne s'agit ici, bien entendu, que des valeurs particulières du module $k$. Il est évident que
> la chose n'a pas lieu en général.

**Lean reading.** For a general modulus `k` the group of the modular equation of degree `p + 1` is
the whole modular group, `PGL(2, p)` acting on the projective line (`lettre.groupe_modulaire`), or
`PSL(2, p)` after a square root is adjoined (`lettre.decomposition_PSL`); that this is the group is
elliptic-function theory and is not formalized. The group-theoretic content of "la chose n'a pas
lieu en général" (the general modular equation is not solvable by radicals, for `p > 3`) is
`modulaire_non_soluble`: neither `PSL(2, p)` nor `PGL(2, p)` is solvable. `PSL(2, p)` is simple
(mathlib's `rank_two_simple`, the field having at least 4 elements) and not commutative (the
substitutions `k ↦ k + 1` and `k ↦ k/(k + 1)` do not commute: applied to `∞` in the two orders they
give `2` and `1`), hence not solvable; `PGL(2, p)` contains it. Galois's "évident" covers the
simplicity of `PSL(2, p)`, a real theorem.

**Status.** proved (reading)
-/

theorem modulaire_non_soluble (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) ∧
      ¬ Group.IsSolvable PGL(2, ZMod p) := by
  have hPSL : ¬ Group.IsSolvable (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
    intro hS
    have hsimple := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (F := ZMod p)
      (by rw [Nat.card_zmod]; omega)
    have hcomm := (IsSimpleGroup.comm_iff_isSolvable).mpr hS
    let T : SL(2, ZMod p) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
    let L : SL(2, ZMod p) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
    have hT0 : T • pt (none : Option (ZMod p)) = pt none :=
      smul_pt_of_cross T (by simp [Cross, img, lift, T])
    have hT1 : T • pt (some (1 : ZMod p)) = pt (some 2) :=
      smul_pt_of_cross T (by simp [Cross, img, lift, T]; norm_num)
    have hL0 : L • pt (none : Option (ZMod p)) = pt (some 1) :=
      smul_pt_of_cross L (by simp [Cross, img, lift, L])
    have key := congrArg (fun g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p) =>
      g • pt (none : Option (ZMod p))) (hcomm (QuotientGroup.mk T) (QuotientGroup.mk L))
    simp only [mul_smul, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] at key
    rw [hL0, hT1, hT0, hL0] at key
    have h21 : (2 : ZMod p) = 1 := Option.some_injective _ (pt_injective key)
    have : (1 : ZMod p) = 0 := by linear_combination h21
    exact one_ne_zero this
  refine ⟨hPSL, fun hS => hPSL ?_⟩
  exact Group.isSolvable_of_isSolvable_injective
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective

/-!
## [annonce.modulaire_exception_cinq] La règle n'a pas lieu pour $p = 5$
*(p. 12)*
> Cette règle n'a pas lieu pour $p = 5$.

**Lean reading.** Galois's own exception to the rule `RegleModulaire` of
`annonce.modulaire_resolubilite`, read in the same way. It is true: `regle_modulaire_cinq_faux`
proves `¬ RegleModulaire 5` by the same kind of group as for `p = 13`: in `PSL(2, 5)` the Klein
four-group generated by `k ↦ -k` (the matrix `diag(2, 3)`, as `2² = -1` in `ZMod 5`) and `k ↦ 1/k`
is abelian, fixes no point of the line (the first fixes only `0, ∞`, the second only `1, 4`), and
`k ↦ -k` is a nontrivial element fixing `0`, so neither alternative of the rule holds. (Galois's
exception is narrower than the truth: the rule fails for other `p` as well,
`regle_modulaire_faux`.)

**Status.** proved
-/

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `k ↦ -k` over `ZMod 5`. -/
def matU5 : SL(2, ZMod 5) := ⟨!![2, 0; 0, 3], by decide⟩
/-- `k ↦ 1/k` over `ZMod 5`. -/
def matW5 : SL(2, ZMod 5) := ⟨!![0, 2; 2, 0], by decide⟩

/-- The action of `matW5` on `Option (ZMod 5)`: `k ↦ 1/k`. -/
def tabW5 : Option (ZMod 5) → Option (ZMod 5)
  | none => some 0
  | some k => ![none, some 1, some 3, some 2, some 4] k

theorem regle_modulaire_cinq_faux : ¬ RegleModulaire 5 := by
  intro h
  set u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) := QuotientGroup.mk matU5
  set w : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) := QuotientGroup.mk matW5
  let s : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) := {u, w}
  have huw : u * w = w * u := by
    change (QuotientGroup.mk (matU5 * matW5) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)) = QuotientGroup.mk (matW5 * matU5)
    rw [QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨-1, by norm_num, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, matU5, matW5,
        Matrix.mul_apply, Fin.sum_univ_two] <;> decide
  have hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro a (rfl | rfl) b (rfl | rfl) <;> first | rfl | exact huw | exact huw.symm
  set H := Subgroup.closure s
  have h1 : H ≤ Subgroup.centralizer s := (Subgroup.closure_le _).mpr fun a ha =>
    Subgroup.mem_centralizer_iff.mpr fun b hb => hs b hb a ha
  have h2 : H ≤ Subgroup.centralizer H := (Subgroup.closure_le _).mpr fun a ha =>
    Subgroup.mem_centralizer_iff.mpr fun b hb =>
      (Subgroup.mem_centralizer_iff.mp (h1 hb) a ha).symm
  have hcomm : ∀ a b : H, a * b = b * a := fun a b =>
    Subtype.ext (Subgroup.mem_centralizer_iff.mp (h2 b.2) a a.2)
  have hu : u ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hw : w ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have hU : ∀ x : Option (ZMod 5), u • pt x = pt (Option.map (fun k : ZMod 5 => -k) x) :=
    fun x => smul_pt_of_cross matU5 (by revert x; decide)
  have hW : ∀ x : Option (ZMod 5), w • pt x = pt (tabW5 x) := fun x =>
    smul_pt_of_cross matW5 (by revert x; decide +kernel)
  rcases h H (Group.isSolvable_of_comm hcomm) with ⟨x, hx⟩ | hreg
  · obtain ⟨y, rfl⟩ := pt_surjective x
    have e1 := (hU y).symm.trans (hx u hu)
    have e2 := (hW y).symm.trans (hx w hw)
    have key : ∀ y : Option (ZMod 5), Option.map (fun k : ZMod 5 => -k) y = y → tabW5 y = y →
        False := by decide
    exact key y (pt_injective e1) (pt_injective e2)
  · have hfix : u • pt (some (0 : ZMod 5)) = pt (some 0) := by rw [hU]; rfl
    have hu1 := hreg u hu _ hfix
    have : u • pt (some (1 : ZMod 5)) = pt (some 1) := by rw [hu1, one_smul]
    rw [hU] at this
    exact absurd (pt_injective this) (by decide)

/-!
## [annonce.modulaire_cinq] L'équation modulaire du sixième degré
*(p. 12)*
> 2° Il est remarquable que l'équation modulaire générale du sixième degré, correspondant au
> nombre 5, peut s'abaisser à une du cinquième degré dont elle est la réduite.

**Lean reading.** Lowering the degree of an equation from `p + 1` to `p` means finding a rational
function of the roots taking exactly `p` values under the group, i.e. a subgroup of index `p` of
the group (the stabilizer of that function; Galois correspondence, cf. `lettre.abaissement`). The
group of the modular equation of degree 6 is read as `PSL(2, 5)` acting on the 6 points of the
projective line over `ZMod 5`: the group of the letter, after the square root of `±5` is adjoined
(`lettre.decomposition_PSL`). `abaissement_cinq` proves that `PSL(2, 5)` has a subgroup of index 5:
the stabilizer of Galois's pairing of the six points `∞ ↔ 0, 1 ↔ 4, 2 ↔ 3` ("lettres conjointes",
described in the letter), whose orbit under the group consists of exactly the 5 translates of the
pairing (`index_stabilizer_eq`, checked on the two generating transvections). "Générale" could
also mean the group before that adjunction, `PGL(2, 5)`; the claim holds in that reading too
(the substitutions `k ↦ 2k`, outside `PSL(2, 5)`, also preserve the pairing, so its stabilizer in
`PGL(2, 5)` has index 5 as well), but this version is not formalized. That the group of the
modular equation is this group is elliptic-function theory and is not formalized.

**Status.** proved (reading)
-/

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Galois's pairing for `p = 5`: `∞ ↔ 0, 1 ↔ 4, 2 ↔ 3`. -/
def conjointes5 : Equiv.Perm (Option (ZMod 5)) :=
  Function.Involutive.toPerm (fun x => match x with
    | none => some 0
    | some k => ![none, some 4, some 3, some 2, some 1] k) (by unfold Function.Involutive; decide)

theorem abaissement_cinq :
    ∃ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)), H.index = 5 :=
  ⟨_, index_stabilizer_eq conjointes5
    (fun x => match x with
      | none => some 1
      | some k => ![some 0, some 3, some 4, some 2, none] k)
    (by decide) (by decide +kernel) (by decide +kernel)⟩

/-!
## [annonce.modulaire_superieur] Les degrés supérieurs
*(p. 12)*
> Au contraire, pour des degrés supérieurs, les équations modulaires ne peuvent s'abaisser
> [Note: Cette assertion n'est pas tout à fait exacte, comme Galois en avertit lui-même dans
> sa Lettre à M. Auguste Chevalier, qu'on trouve plus bas. … Quant aux équations modulaires en
> particulier, il déclare l'abaissement du degré $p + 1$ au degré $p$ possible, non seulement
> pour $p = 5$, mais encore pour $p = 7$ et $p = 11$; mais il en maintient l'impossibilité pour
> $p > 11$. (J. Liouville.)].

**Lean reading.** Read as above, with the group `PSL(2, p)` of the letter: for no prime `p > 5`
does `PSL(2, p)` have a subgroup of index `p`. This is false, as Liouville's note (the editor's,
quoting the letter) says:
`abaissement_superieur_faux` proves that `PSL(2, 7)` and `PSL(2, 11)` have subgroups of index 7
and 11, the stabilizers of Galois's pairings of the letter (`∞ ↔ 0, 1 ↔ 3, 2 ↔ 6, 4 ↔ 5` for
`p = 7`; `∞ ↔ 0, 1 ↔ 2, 3 ↔ 6, 4 ↔ 8, 5 ↔ 10, 9 ↔ 7` for `p = 11`, correcting a misprint of the
letter, see `lettre.abaissement_5_7_11`). The corrected statement, that the reduction is possible
exactly for `p = 5, 7, 11`, is the letter's claim: its existence half is proved here and in the
letter, its impossibility half (`p > 11`) is `lettre.impossible_au_dela` (proved in
`LettreChevalierClose.lean`, `abaissement_impossible`). The
correction depends on the reading: if the group of the "general" modular equation is taken to be
`PGL(2, p)` (no square root adjoined), then `PGL(2, 7)` has no subgroup of index 7, and the
announcement's claim may well be right as stated; that reading is not formalized. Galois himself,
in the letter, works with `PSL(2, p)` and retracts the claim, which is the reading adopted here.

**Status.** proved (corrected)
-/

/-- Galois's pairing for `p = 7`. -/
def conjointes7 : Equiv.Perm (Option (ZMod 7)) :=
  Function.Involutive.toPerm (fun x => match x with
    | none => some 0
    | some k => ![none, some 3, some 6, some 1, some 5, some 4, some 2] k)
    (by unfold Function.Involutive; decide)

/-- Galois's pairing for `p = 11` (misprint corrected). -/
def conjointes11 : Equiv.Perm (Option (ZMod 11)) :=
  Function.Involutive.toPerm (fun x => match x with
    | none => some 0
    | some k => ![none, some 2, some 1, some 6, some 8, some 10, some 3, some 9, some 4,
        some 7, some 5] k)
    (by unfold Function.Involutive; decide)

theorem abaissement_superieur_faux :
    (∃ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)), H.index = 7) ∧
    (∃ H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)), H.index = 11) :=
  ⟨⟨_, index_stabilizer_eq conjointes7
      (fun x => match x with
        | none => some 1
        | some k => ![some 0, some 4, some 3, some 6, some 5, some 2, none] k)
      (by decide) (by decide +kernel) (by decide +kernel)⟩,
    ⟨_, index_stabilizer_eq conjointes11
      (fun x => match x with
        | none => some 1
        | some k => ![some 0, some 6, some 8, some 9, some 3, some 10, some 4, some 5, some 7,
            some 2, none] k)
      (by decide) (by decide +kernel) (by decide +kernel)⟩⟩

end GaloisOeuvres.AnalyseMemoire
