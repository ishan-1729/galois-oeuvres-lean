import Mathlib

/-!
# Lettre à Auguste Chevalier, `lettre.impossible_au_dela`: a counting theorem for finite groups

Auxiliary file for `GaloisOeuvres.LettreChevalierClose`.

* `sum_eq_sum_orbits`: the class formula with a weight that is constant on orbits.
* `sum_subgroups_eq`: the same for the conjugation action on subgroups (stabilizer = normalizer).
* `card_normalizer`: a subgroup `D` containing an element `x` whose conjugates inside `D` are `x`
  and `x⁻¹` only, and which contains the centralizer of `x`, has index at most 2 in its normalizer.
* `partition_count`: if the complement of a subgroup `Z` of a finite group is partitioned by the
  subgroups `D x` (minus `Z`), compatibly with conjugation, then
  `|Γ| - |Z| = ∑ i, |Γ| / (e i * |D (x i)|) * (|D (x i)| - |Z|)` with `e i ∈ {1, 2}`.
-/

open scoped Pointwise

namespace GaloisOeuvres.LettreChevalierClose

universe u

/-- **Weighted class formula.** For a weight `f` constant on the orbits of `G`, the sum of `f`
over `β` is the sum over the orbits of the length `|G| / |stabilizer|` of the orbit times the value
of `f` at a representative. -/
theorem sum_eq_sum_orbits {G β : Type*} [Group G] [Finite G] [MulAction G β] [Fintype β]
    [Fintype (MulAction.orbitRel.Quotient G β)]
    (f : β → ℕ) (hf : ∀ (g : G) (b : β), f (g • b) = f b) :
    ∑ b, f b = ∑ ω : MulAction.orbitRel.Quotient G β,
      Nat.card G / Nat.card (MulAction.stabilizer G ω.out) * f ω.out := by
  classical
  have key : ∀ ω : MulAction.orbitRel.Quotient G β,
      ∑ b ∈ Finset.univ.filter
        (fun b : β => (Quotient.mk'' b : MulAction.orbitRel.Quotient G β) = ω), f b =
        Nat.card G / Nat.card (MulAction.stabilizer G ω.out) * f ω.out := by
    intro ω
    have hmem : ∀ b : β, (Quotient.mk'' b : MulAction.orbitRel.Quotient G β) = ω ↔
        b ∈ MulAction.orbit G ω.out := by
      intro b
      rw [← MulAction.orbitRel_apply, ← Quotient.eq'', Quotient.out_eq']
    have h1 : ∀ b ∈ Finset.univ.filter
        (fun b : β => (Quotient.mk'' b : MulAction.orbitRel.Quotient G β) = ω),
        f b = f ω.out := by
      intro b hb
      rw [Finset.mem_filter, hmem] at hb
      obtain ⟨g, rfl⟩ := hb.2
      exact hf g _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    congr 1
    have h2 : (Finset.univ.filter
        (fun b : β => (Quotient.mk'' b : MulAction.orbitRel.Quotient G β) = ω)).card =
        (MulAction.orbit G ω.out).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext b
      simp [hmem]
    rw [h2, ← MulAction.index_stabilizer]
    have h3 := Subgroup.index_mul_card (MulAction.stabilizer G ω.out)
    exact (Nat.div_eq_of_eq_mul_left Nat.card_pos h3.symm).symm
  rw [← Finset.sum_fiberwise (s := Finset.univ)
    (g := fun b : β => (Quotient.mk'' b : MulAction.orbitRel.Quotient G β)) (f := f)]
  exact Finset.sum_congr rfl fun ω _ => key ω

/-- **Weighted class formula for subgroups**: `sum_eq_sum_orbits` for the action of `Γ` by
conjugation on its subgroups, where the stabilizer of a subgroup is its normalizer. -/
theorem sum_subgroups_eq {Γ : Type*} [Group Γ] [Finite Γ] [Fintype (Subgroup Γ)]
    [Fintype (MulAction.orbitRel.Quotient (ConjAct Γ) (Subgroup Γ))]
    (w : Subgroup Γ → ℕ) (hw : ∀ (k : Γ) (C : Subgroup Γ), w (ConjAct.toConjAct k • C) = w C) :
    ∑ C, w C = ∑ ω : MulAction.orbitRel.Quotient (ConjAct Γ) (Subgroup Γ),
      Nat.card Γ / Nat.card (Subgroup.normalizer (ω.out : Set Γ)) * w ω.out := by
  have : Finite (ConjAct Γ) := Finite.of_equiv Γ ConjAct.toConjAct.toEquiv
  have h := sum_eq_sum_orbits (G := ConjAct Γ) w (fun g C => by
    simpa using hw (ConjAct.ofConjAct g) C)
  rw [h]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h1 : Nat.card (ConjAct Γ) = Nat.card Γ := rfl
  have h2 : Nat.card (MulAction.stabilizer (ConjAct Γ) ω.out) =
      Nat.card (Subgroup.normalizer (ω.out : Set Γ)) := by
    refine Nat.card_congr (Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv fun g => ?_)
    rw [MulAction.mem_stabilizer_iff, ← Subgroup.conjAct_pointwise_smul_iff]
    simp
  rw [h1, h2]

/-- The number of elements of `Γ` that lie in the subgroup `C` is `Nat.card C`. -/
theorem card_filter_mem {Γ : Type*} [Group Γ] [Fintype Γ] (C : Subgroup Γ)
    [DecidablePred (· ∈ C)] :
    (Finset.univ.filter fun x : Γ => x ∈ C).card = Nat.card C := by
  rw [← Set.ncard_coe_finset]
  show _ = (C : Set Γ).ncard
  congr 1
  ext x
  simp

/-- If `D` contains `x` and the centralizer of `x`, and the only conjugates of `x` lying in `D`
are `x` and `x⁻¹`, then `D` has index `1` or `2` in its normalizer. -/
theorem card_normalizer {Γ : Type*} [Group Γ] [Finite Γ] (D : Subgroup Γ) (x : Γ) (hx : x ∈ D)
    (hinv : ∀ n : Γ, n * x * n⁻¹ ∈ D → n * x * n⁻¹ = x ∨ n * x * n⁻¹ = x⁻¹)
    (hcen : ∀ n : Γ, n * x * n⁻¹ = x → n ∈ D) :
    Nat.card (Subgroup.normalizer (D : Set Γ)) = Nat.card D ∨
      Nat.card (Subgroup.normalizer (D : Set Γ)) = 2 * Nat.card D := by
  set N := Subgroup.normalizer (D : Set Γ) with hN
  have hDN : D ≤ N := Subgroup.le_normalizer
  have hdvd : Nat.card D ∣ Nat.card N := Subgroup.card_dvd_of_le hDN
  have hkey : ∀ n ∈ N, n ∉ D → n * x * n⁻¹ = x⁻¹ := by
    intro n hn hnD
    have h1 : n * x * n⁻¹ ∈ D := (Subgroup.mem_normalizer_iff.mp hn x).mp hx
    rcases hinv n h1 with h | h
    · exact absurd (hcen n h) hnD
    · exact h
  have hle : Nat.card N ≤ 2 * Nat.card D := by
    by_cases hex : ∃ n₀ ∈ N, n₀ ∉ D
    · obtain ⟨n₀, hn₀, hn₀D⟩ := hex
      have hsub : (N : Set Γ) ⊆ (D : Set Γ) ∪ (fun d => n₀ * d) '' (D : Set Γ) := by
        intro n hn
        by_cases hnD : n ∈ D
        · exact Or.inl hnD
        · right
          refine ⟨n₀⁻¹ * n, ?_, by group⟩
          apply hcen
          have e1 := hkey n hn hnD
          have e0 := hkey n₀ hn₀ hn₀D
          have e2 : n₀⁻¹ * x⁻¹ * n₀ = x := by
            rw [← e0]; group
          calc n₀⁻¹ * n * x * (n₀⁻¹ * n)⁻¹ = n₀⁻¹ * (n * x * n⁻¹) * n₀ := by group
            _ = x := by rw [e1, e2]
      calc Nat.card N = (N : Set Γ).ncard := rfl
        _ ≤ ((D : Set Γ) ∪ (fun d => n₀ * d) '' (D : Set Γ)).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (D : Set Γ).ncard + ((fun d => n₀ * d) '' (D : Set Γ)).ncard := Set.ncard_union_le _ _
        _ ≤ (D : Set Γ).ncard + (D : Set Γ).ncard :=
            Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _
        _ = 2 * Nat.card D := by rw [two_mul]; rfl
    · push Not at hex
      have h1 : N ≤ D := fun n hn => hex n hn
      have h2 := Subgroup.card_le_of_le h1
      omega
  obtain ⟨m, hm⟩ := hdvd
  have hpos : 0 < Nat.card D := Nat.card_pos
  have hNpos : 0 < Nat.card N := Nat.card_pos
  rw [hm] at hle hNpos ⊢
  have hm2 : m = 1 ∨ m = 2 := by
    have h1 : 0 < m := Nat.pos_of_mul_pos_left hNpos
    have h2 : m ≤ 2 := by
      by_contra h3
      have : Nat.card D * 3 ≤ Nat.card D * m := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  rcases hm2 with rfl | rfl
  · left; ring
  · right; ring

/-- **Counting by a partition.** Suppose that the elements outside a subgroup `Z` are partitioned
by the subgroups `D x` (minus `Z`), compatibly with conjugation, and that `D x` contains the
centralizer of `x` and no conjugate of `x` other than `x` and `x⁻¹`. Then, `x i` running over
representatives of the conjugacy classes of the subgroups `D x` and `e i ∈ {1, 2}` being the index
of `D (x i)` in its normalizer, `|Γ| - |Z| = ∑ i, |Γ| / (e i * |D (x i)|) * (|D (x i)| - |Z|)`. -/
theorem partition_count {Γ : Type u} [Group Γ] [Finite Γ] (Z : Subgroup Γ) (D : Γ → Subgroup Γ)
    (hmem : ∀ x, x ∉ Z → x ∈ D x)
    (hZ : ∀ x, x ∉ Z → Z ≤ D x)
    (heq : ∀ x y, x ∉ Z → y ∉ Z → y ∈ D x → D y = D x)
    (hZconj : ∀ k x, x ∉ Z → k * x * k⁻¹ ∉ Z)
    (hconj : ∀ k x y, y ∈ D x → k * y * k⁻¹ ∈ D (k * x * k⁻¹))
    (hinv : ∀ x n, x ∉ Z → n * x * n⁻¹ ∈ D x → n * x * n⁻¹ = x ∨ n * x * n⁻¹ = x⁻¹)
    (hcen : ∀ x n, x ∉ Z → n * x * n⁻¹ = x → n ∈ D x) :
    ∃ (ι : Type u) (_ : Fintype ι) (x : ι → Γ) (e : ι → ℕ),
      (∀ i, x i ∉ Z) ∧ (∀ i, e i = 1 ∨ e i = 2) ∧
      (∀ i, e i * Nat.card (D (x i)) ∣ Nat.card Γ) ∧
      ∑ i, Nat.card Γ / (e i * Nat.card (D (x i))) * (Nat.card (D (x i)) - Nat.card Z) =
        Nat.card Γ - Nat.card Z := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  have : Fintype (Subgroup Γ) := Fintype.ofFinite _
  have : Fintype (MulAction.orbitRel.Quotient (ConjAct Γ) (Subgroup Γ)) := Fintype.ofFinite _
  have hDconj : ∀ (k x : Γ), x ∉ Z → D (k * x * k⁻¹) = ConjAct.toConjAct k • D x := by
    intro k x hx
    ext y
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv]
    constructor
    · intro hy
      have h1 : k⁻¹ * (k * x * k⁻¹) * k⁻¹⁻¹ = x := by group
      have h2 := hconj k⁻¹ (k * x * k⁻¹) y hy
      rw [h1, inv_inv] at h2
      exact h2
    · intro hy
      have h1 : k * (k⁻¹ * y * k) * k⁻¹ = y := by group
      have h2 := hconj k x _ hy
      rwa [h1] at h2
  let w : Subgroup Γ → ℕ := fun C => (Finset.univ.filter fun x : Γ => x ∉ Z ∧ D x = C).card
  have hwle : ∀ (k : Γ) (C : Subgroup Γ), w C ≤ w (ConjAct.toConjAct k • C) := by
    intro k C
    refine Finset.card_le_card_of_injOn (fun x => k * x * k⁻¹) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hZconj k x hx.2.1, by rw [hDconj k x hx.2.1, hx.2.2]⟩
    · intro a _ b _ hab
      simpa using hab
  have hw : ∀ (k : Γ) (C : Subgroup Γ), w (ConjAct.toConjAct k • C) = w C := by
    intro k C
    refine le_antisymm ?_ (hwle k C)
    have := hwle k⁻¹ (ConjAct.toConjAct k • C)
    rwa [ConjAct.toConjAct_inv, inv_smul_smul] at this
  have htotal : ∑ C, w C = Nat.card Γ - Nat.card Z := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := D)
      (s := Finset.univ.filter fun x : Γ => x ∉ Z) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    have h2 : ∀ C, (Finset.filter (fun a => D a = C)
        (Finset.univ.filter fun x : Γ => x ∉ Z)).card = w C := by
      intro C
      simp only [w, Finset.filter_filter]
    simp only [h2] at h1
    rw [← h1, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, card_filter_mem, Nat.card_eq_fintype_card (α := Γ)]
  have hwval : ∀ x₀ : Γ, x₀ ∉ Z → w (D x₀) = Nat.card (D x₀) - Nat.card Z := by
    intro x₀ hx₀
    have h1 : (Finset.univ.filter fun x : Γ => x ∉ Z ∧ D x = D x₀) =
        (Finset.univ.filter fun x : Γ => x ∈ D x₀) \ (Finset.univ.filter fun x : Γ => x ∈ Z) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxZ, hxD⟩
        exact ⟨hxD ▸ hmem x hxZ, hxZ⟩
      · rintro ⟨hxD, hxZ⟩
        exact ⟨hxZ, heq x₀ x hx₀ hxZ hxD⟩
    have h2 : (Finset.univ.filter fun x : Γ => x ∈ Z) ⊆
        (Finset.univ.filter fun x : Γ => x ∈ D x₀) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hZ x₀ hx₀ hx.2⟩
    show (Finset.univ.filter fun x : Γ => x ∉ Z ∧ D x = D x₀).card = _
    rw [h1, Finset.card_sdiff_of_subset h2, card_filter_mem, card_filter_mem]
  have hnorm : ∀ x₀ : Γ, x₀ ∉ Z →
      Nat.card (Subgroup.normalizer (D x₀ : Set Γ)) = Nat.card (D x₀) ∨
      Nat.card (Subgroup.normalizer (D x₀ : Set Γ)) = 2 * Nat.card (D x₀) := fun x₀ hx₀ =>
    card_normalizer (D x₀) x₀ (hmem x₀ hx₀) (fun n => hinv x₀ n hx₀) (fun n => hcen x₀ n hx₀)
  have horb := sum_subgroups_eq w hw
  have hrep : ∀ ω : {ω : MulAction.orbitRel.Quotient (ConjAct Γ) (Subgroup Γ) // w ω.out ≠ 0},
      ∃ x : Γ, x ∉ Z ∧ D x = ω.1.out := by
    rintro ⟨ω, hω⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hω)
    rw [Finset.mem_filter] at hx
    exact ⟨x, hx.2⟩
  choose x hxZ hxD using hrep
  refine ⟨{ω : MulAction.orbitRel.Quotient (ConjAct Γ) (Subgroup Γ) // w ω.out ≠ 0},
    inferInstance, x,
    fun i => Nat.card (Subgroup.normalizer (D (x i) : Set Γ)) / Nat.card (D (x i)), hxZ, ?_, ?_, ?_⟩
  · intro i
    have hpos : 0 < Nat.card (D (x i)) := Nat.card_pos
    show Nat.card (Subgroup.normalizer (D (x i) : Set Γ)) / Nat.card (D (x i)) = 1 ∨
      Nat.card (Subgroup.normalizer (D (x i) : Set Γ)) / Nat.card (D (x i)) = 2
    rcases hnorm (x i) (hxZ i) with h | h
    · left; rw [h, Nat.div_self hpos]
    · right; rw [h, Nat.mul_div_cancel _ hpos]
  · intro i
    show Nat.card (Subgroup.normalizer (D (x i) : Set Γ)) / Nat.card (D (x i)) *
      Nat.card (D (x i)) ∣ Nat.card Γ
    rw [Nat.div_mul_cancel (Subgroup.card_dvd_of_le Subgroup.le_normalizer)]
    exact Subgroup.card_subgroup_dvd_card _
  · have h1 : (∑ ω : MulAction.orbitRel.Quotient (ConjAct Γ) (Subgroup Γ),
        Nat.card Γ / Nat.card (Subgroup.normalizer (ω.out : Set Γ)) * w ω.out) =
        ∑ i : {ω : MulAction.orbitRel.Quotient (ConjAct Γ) (Subgroup Γ) // w ω.out ≠ 0},
          Nat.card Γ / Nat.card (Subgroup.normalizer ((i.1.out : Subgroup Γ) : Set Γ)) *
            w i.1.out := by
      rw [← Finset.sum_filter_of_ne
        (p := fun ω : MulAction.orbitRel.Quotient (ConjAct Γ) (Subgroup Γ) => w ω.out ≠ 0)
        (fun ω _ h => right_ne_zero_of_mul h)]
      exact Finset.sum_subtype _ (by simp) _
    rw [← htotal, horb, h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    show Nat.card Γ / (Nat.card (Subgroup.normalizer (D (x i) : Set Γ)) / Nat.card (D (x i)) *
      Nat.card (D (x i))) * (Nat.card (D (x i)) - Nat.card Z) = _
    rw [Nat.div_mul_cancel (Subgroup.card_dvd_of_le Subgroup.le_normalizer), ← hxD i,
      hwval (x i) (hxZ i)]

end GaloisOeuvres.LettreChevalierClose
