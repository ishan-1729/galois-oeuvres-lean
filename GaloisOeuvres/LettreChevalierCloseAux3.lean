import Mathlib

/-!
# Lettre à Auguste Chevalier, `lettre.impossible_au_dela`: centralizers in `SL(2, F)`

Auxiliary file for `GaloisOeuvres.LettreChevalierClose`. Elementary facts on 2×2 matrices over a
field: the commutant of a non-scalar matrix `g` is `F + F g` (`commutant_entries`), hence
commutative; two commuting non-central elements of `SL(2, F)` have the same centralizer
(`centralizer_eq_of_mem`); a conjugate of `A` commuting with `A` is `A` or `A⁻¹` when
`(tr A)² ≠ 4` (`conj_eq_or_eq_inv`); a centralizer of a non-central element has at most `2 |F|`
elements (`card_centralizer_le`); and `A ^ p` is central when `(tr A)² = 4` in characteristic `p`
(`pow_char_mem_center`).
-/

open Matrix
open scoped MatrixGroups

namespace GaloisOeuvres.LettreChevalierClose

variable {F : Type*} [Field F]

/-- **The commutant of a non-scalar 2×2 matrix.** A matrix `x` commuting with a non-scalar
matrix `g` is `α + β g` for some `α, β ∈ F`. -/
theorem commutant_entries (g x : Matrix (Fin 2) (Fin 2) F)
    (hg : g 0 1 ≠ 0 ∨ g 1 0 ≠ 0 ∨ g 0 0 ≠ g 1 1) (hx : x * g = g * x) :
    ∃ α β : F, x 0 0 = α + β * g 0 0 ∧ x 0 1 = β * g 0 1 ∧ x 1 0 = β * g 1 0 ∧
      x 1 1 = α + β * g 1 1 := by
  have e00 := congrFun (congrFun hx 0) 0
  have e01 := congrFun (congrFun hx 0) 1
  have e10 := congrFun (congrFun hx 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
  by_cases hb : g 0 1 = 0
  swap
  · have hβ : x 0 1 / g 0 1 * g 0 1 = x 0 1 := div_mul_cancel₀ _ hb
    refine ⟨x 0 0 - x 0 1 / g 0 1 * g 0 0, x 0 1 / g 0 1, by ring, hβ.symm, ?_, ?_⟩
    · apply mul_left_cancel₀ hb
      linear_combination -e00 - g 1 0 * hβ
    · apply mul_left_cancel₀ hb
      linear_combination -e01 + (g 0 0 - g 1 1) * hβ
  by_cases hc : g 1 0 = 0
  swap
  · have hβ : x 1 0 / g 1 0 * g 1 0 = x 1 0 := div_mul_cancel₀ _ hc
    refine ⟨x 0 0 - x 1 0 / g 1 0 * g 0 0, x 1 0 / g 1 0, by ring, ?_, hβ.symm, ?_⟩
    · apply mul_left_cancel₀ hc
      linear_combination e00 - g 0 1 * hβ
    · apply mul_left_cancel₀ hc
      linear_combination e10 + (g 0 0 - g 1 1) * hβ
  have had : g 0 0 - g 1 1 ≠ 0 := by
    rcases hg with h | h | h
    · exact absurd hb h
    · exact absurd hc h
    · exact sub_ne_zero.mpr h
  have h01 : x 0 1 = 0 := by
    have : (g 0 0 - g 1 1) * x 0 1 = 0 := by rw [hb] at e01; linear_combination -e01
    exact (mul_eq_zero.mp this).resolve_left had
  have h10 : x 1 0 = 0 := by
    have : (g 0 0 - g 1 1) * x 1 0 = 0 := by rw [hc] at e10; linear_combination e10
    exact (mul_eq_zero.mp this).resolve_left had
  have hβ : (x 0 0 - x 1 1) / (g 0 0 - g 1 1) * (g 0 0 - g 1 1) = x 0 0 - x 1 1 :=
    div_mul_cancel₀ _ had
  refine ⟨x 0 0 - (x 0 0 - x 1 1) / (g 0 0 - g 1 1) * g 0 0, (x 0 0 - x 1 1) / (g 0 0 - g 1 1),
    by ring, by rw [h01, hb, mul_zero], by rw [h10, hc, mul_zero], ?_⟩
  linear_combination hβ

/-- Two matrices commuting with the same non-scalar 2×2 matrix commute with each other. -/
theorem commute_of_commutant (g x y : Matrix (Fin 2) (Fin 2) F)
    (hg : g 0 1 ≠ 0 ∨ g 1 0 ≠ 0 ∨ g 0 0 ≠ g 1 1) (hx : x * g = g * x) (hy : y * g = g * y) :
    x * y = y * x := by
  obtain ⟨α, β, h00, h01, h10, h11⟩ := commutant_entries g x hg hx
  obtain ⟨α', β', k00, k01, k10, k11⟩ := commutant_entries g y hg hy
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11, k00, k01, k10, k11] <;> ring

/-- A scalar element of `SL(2, F)` is central. -/
theorem mem_center_of_scalar (A : SL(2, F)) (h01 : A 0 1 = 0) (h10 : A 1 0 = 0)
    (h : A 0 0 = A 1 1) : A ∈ Subgroup.center SL(2, F) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, h] <;>
    ring

/-- **Rigidity.** In characteristic other than `2`, if `B ∈ SL(2, F)` commutes with a non-scalar
`A` with `(tr A)² ≠ 4` and has the same trace as `A`, then `B = A` or `B = A⁻¹`. -/
theorem eq_or_eq_inv_of_commute (h2 : (2 : F) ≠ 0) (A B : SL(2, F))
    (hA : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1)
    (hdisc : (A 0 0 + A 1 1) ^ 2 ≠ 4)
    (htr : B 0 0 + B 1 1 = A 0 0 + A 1 1) (hcomm : B * A = A * B) : B = A ∨ B = A⁻¹ := by
  have hx : (B : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) =
      (A : Matrix (Fin 2) (Fin 2) F) * (B : Matrix (Fin 2) (Fin 2) F) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, hcomm, Matrix.SpecialLinearGroup.coe_mul]
  obtain ⟨α, β, h00, h01, h10, h11⟩ := commutant_entries _ _ hA hx
  have hdA := A.det_coe
  have hdB := B.det_coe
  rw [Matrix.det_fin_two] at hdA hdB
  rw [h00, h01, h10, h11] at hdB
  rw [h00, h11] at htr
  have E1 : α ^ 2 + α * β * (A 0 0 + A 1 1) + β ^ 2 - 1 = 0 := by
    linear_combination hdB - β ^ 2 * hdA
  have E2 : 2 * α + β * (A 0 0 + A 1 1) - (A 0 0 + A 1 1) = 0 := by
    linear_combination htr
  have key : (1 - β) * ((1 + β) * ((A 0 0 + A 1 1) ^ 2 - 4)) = 0 := by
    linear_combination 4 * E1 - (2 * α + (A 0 0 + A 1 1) + β * (A 0 0 + A 1 1)) * E2
  rcases mul_eq_zero.mp key with hβ | hβ
  · left
    have hβ1 : β = 1 := by linear_combination -hβ
    have hα : α = 0 := by
      have : 2 * α = 0 := by rw [hβ1] at E2; linear_combination E2
      exact (mul_eq_zero.mp this).resolve_left h2
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hβ1, hα]
  · right
    rcases mul_eq_zero.mp hβ with hβ' | hβ'
    swap
    · exact absurd (sub_eq_zero.mp hβ') hdisc
    have hβ1 : β = -1 := by linear_combination hβ'
    have hα : α = A 0 0 + A 1 1 := by
      have : 2 * (α - (A 0 0 + A 1 1)) = 0 := by rw [hβ1] at E2; linear_combination E2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hβ1, hα]

/-- The powers of a 2×2 matrix `M` with `M² = 2 s M - 1` and `s² = 1`:
`M ^ (n + 1) = s ^ n (n + 1) M - s ^ (n + 1) n`. -/
theorem matrix_pow_succ_of_sq (M : Matrix (Fin 2) (Fin 2) F) (s : F) (hs2 : s * s = 1)
    (hCH : M * M = (2 * s) • M - 1) (n : ℕ) :
    M ^ (n + 1) = (s ^ n * ((n : F) + 1)) • M -
      (s ^ (n + 1) * (n : F)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : s ^ (n + 1 + 1) = s ^ n := by rw [pow_succ, pow_succ, mul_assoc, hs2, mul_one]
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hCH, hpow]
    push_cast
    module

/-- In characteristic `p`, with `2 ≠ 0`: if `A ∈ SL(2, F)` has `(tr A)² = 4`, then `A ^ p` is a
scalar matrix. -/
theorem pow_char_scalar (p : ℕ) [CharP F p] (hp : 0 < p) (h2 : (2 : F) ≠ 0) (A : SL(2, F))
    (ht : (A 0 0 + A 1 1) ^ 2 = 4) :
    (A ^ p) 0 1 = 0 ∧ (A ^ p) 1 0 = 0 ∧ (A ^ p) 0 0 = (A ^ p) 1 1 := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hts : A 0 0 + A 1 1 = 2 * ((A 0 0 + A 1 1) / 2) := by field_simp
  have hs2 : (A 0 0 + A 1 1) / 2 * ((A 0 0 + A 1 1) / 2) = 1 := by
    field_simp
    linear_combination ht
  have hCH : (A : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) =
      (2 * ((A 0 0 + A 1 1) / 2)) • (A : Matrix (Fin 2) (Fin 2) F) - 1 := by
    rw [← hts]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | ring1
      | linear_combination -hdet
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hp0 : ((m : F) + 1) = 0 := by
    have := CharP.cast_eq_zero F (m + 1)
    push_cast at this
    exact this
  have hMp := matrix_pow_succ_of_sq (A : Matrix (Fin 2) (Fin 2) F) _ hs2 hCH m
  rw [hp0, mul_zero, zero_smul, zero_sub] at hMp
  have e : ∀ i j, (A ^ (m + 1)) i j =
      (-((((A 0 0 + A 1 1) / 2) ^ (m + 1) * (m : F)) • (1 : Matrix (Fin 2) (Fin 2) F))) i j := by
    intro i j
    rw [← hMp, ← Matrix.SpecialLinearGroup.coe_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; simp
  · rw [e]; simp
  · rw [e, e]; simp

/-- A quadratic equation `α² + u α + v = 0` has at most two solutions in `F`. -/
theorem card_quadratic_le_two [Fintype F] [DecidableEq F] (u v : F) :
    (Finset.univ.filter fun α : F => α * α + u * α + v = 0).card ≤ 2 := by
  rcases (Finset.univ.filter fun α : F => α * α + u * α + v = 0).eq_empty_or_nonempty with
    h | ⟨α₀, h₀⟩
  · simp [h]
  · rw [Finset.mem_filter] at h₀
    refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := α₀) (b := -u - α₀))
    intro α hα
    rw [Finset.mem_filter] at hα
    have h1 : (α - α₀) * (α - (-u - α₀)) = 0 := by linear_combination hα.2 - h₀.2
    rcases mul_eq_zero.mp h1 with h | h
    · simp [sub_eq_zero.mp h]
    · simp [sub_eq_zero.mp h]

/-- **The centralizer of a non-scalar element `A` of `SL(2, F)` has at most `2 |F|` elements**:
its elements are the matrices `α + β A` of determinant `1`, and for each `β` this condition is a
quadratic equation in `α`. -/
theorem card_centralizer_le [Fintype F] (A : SL(2, F))
    (hA : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1) :
    Nat.card (Subgroup.centralizer ({A} : Set SL(2, F))) ≤ 2 * Fintype.card F := by
  classical
  let Q : Finset (F × F) := Finset.univ.filter fun q =>
    q.1 * q.1 + ((A 0 0 + A 1 1) * q.2) * q.1 + (q.2 * q.2 - 1) = 0
  have hQ : Q.card ≤ 2 * Fintype.card F := by
    refine le_trans (Finset.card_le_mul_card_image (f := Prod.snd) Q 2 (fun β _ => ?_))
      (Nat.mul_le_mul_left 2 (Finset.card_le_univ _))
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_)
      (card_quadratic_le_two ((A 0 0 + A 1 1) * β) (β * β - 1))
    · intro q hq
      have hq' : q ∈ Q ∧ q.2 = β := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      have hq1 : q.1 * q.1 + ((A 0 0 + A 1 1) * q.2) * q.1 + (q.2 * q.2 - 1) = 0 :=
        (Finset.mem_filter.mp hq'.1).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hq'.2]
      exact hq1
    · intro q hq q' hq' h
      have h1 : q ∈ Q ∧ q.2 = β := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      have h2 : q' ∈ Q ∧ q'.2 = β := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      exact Prod.ext h (h1.2.trans h2.2.symm)
  have hdA := A.det_coe
  rw [Matrix.det_fin_two] at hdA
  have hex : ∀ x : Subgroup.centralizer ({A} : Set SL(2, F)), ∃ q : F × F, q ∈ Q ∧
      (x : SL(2, F)) 0 0 = q.1 + q.2 * A 0 0 ∧ (x : SL(2, F)) 0 1 = q.2 * A 0 1 ∧
      (x : SL(2, F)) 1 0 = q.2 * A 1 0 ∧ (x : SL(2, F)) 1 1 = q.1 + q.2 * A 1 1 := by
    intro x
    have hx := Subgroup.mem_centralizer_iff.mp x.2 A rfl
    have hx' : ((x : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F) =
        (A : Matrix (Fin 2) (Fin 2) F) * ((x : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hx]
    obtain ⟨α, β, h00, h01, h10, h11⟩ := commutant_entries _ _ hA hx'
    refine ⟨(α, β), ?_, h00, h01, h10, h11⟩
    have hdx := (x : SL(2, F)).det_coe
    rw [Matrix.det_fin_two, h00, h01, h10, h11] at hdx
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    linear_combination hdx - β ^ 2 * hdA
  choose f hfQ hf00 hf01 hf10 hf11 using hex
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hf00, hf01, hf10, hf11, hxy]
  calc Nat.card (Subgroup.centralizer ({A} : Set SL(2, F)))
      = Fintype.card (Subgroup.centralizer ({A} : Set SL(2, F))) := Nat.card_eq_fintype_card
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ Q.card := Finset.card_le_card (by
        intro q hq
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hq
        exact hfQ x)
    _ ≤ _ := hQ

/-- Conjugate elements of `SL(2, F)` have the same trace. -/
theorem trace_conj (n A : SL(2, F)) :
    (n * A * n⁻¹) 0 0 + (n * A * n⁻¹) 1 1 = A 0 0 + A 1 1 := by
  have h := Matrix.trace_mul_comm ((n * A : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)
    ((n⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)
  rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left, Matrix.trace_fin_two, Matrix.trace_fin_two] at h
  exact h

/-- A non-central element of `SL(2, F)` is a non-scalar matrix. -/
theorem nonscalar_of_not_mem_center (A : SL(2, F)) (hA : A ∉ Subgroup.center SL(2, F)) :
    A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1 := by
  by_contra h
  push Not at h
  exact hA (mem_center_of_scalar A h.1 h.2.1 h.2.2)

/-- The centralizer of a non-central element of `SL(2, F)` is commutative. -/
theorem commute_of_mem_centralizer (A : SL(2, F)) (hA : A ∉ Subgroup.center SL(2, F))
    {X Y : SL(2, F)} (hX : X ∈ Subgroup.centralizer ({A} : Set SL(2, F)))
    (hY : Y ∈ Subgroup.centralizer ({A} : Set SL(2, F))) : X * Y = Y * X := by
  have hX' := Subgroup.mem_centralizer_iff.mp hX A (Set.mem_singleton A)
  have hY' := Subgroup.mem_centralizer_iff.mp hY A (Set.mem_singleton A)
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  apply commute_of_commutant (A : Matrix (Fin 2) (Fin 2) F) _ _ (nonscalar_of_not_mem_center A hA)
  · rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hX']
  · rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, hY']

/-- Two commuting non-central elements of `SL(2, F)` have the same centralizer. -/
theorem centralizer_eq_of_mem (A B : SL(2, F)) (hA : A ∉ Subgroup.center SL(2, F))
    (hB : B ∉ Subgroup.center SL(2, F)) (hBA : B ∈ Subgroup.centralizer ({A} : Set SL(2, F))) :
    Subgroup.centralizer ({B} : Set SL(2, F)) = Subgroup.centralizer ({A} : Set SL(2, F)) := by
  have hAB : A ∈ Subgroup.centralizer ({B} : Set SL(2, F)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact (Subgroup.mem_centralizer_iff.mp hBA A (Set.mem_singleton A)).symm
  ext Y
  constructor
  · intro hY
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact commute_of_mem_centralizer B hB hAB hY
  · intro hY
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact commute_of_mem_centralizer A hA hBA hY

/-- In characteristic other than `2`, a conjugate of a non-central `A ∈ SL(2, F)` with
`(tr A)² ≠ 4` that commutes with `A` is `A` or `A⁻¹`. -/
theorem conj_eq_or_eq_inv (h2 : (2 : F) ≠ 0) (A n : SL(2, F))
    (hA : A ∉ Subgroup.center SL(2, F)) (hdisc : (A 0 0 + A 1 1) ^ 2 ≠ 4)
    (hn : n * A * n⁻¹ ∈ Subgroup.centralizer ({A} : Set SL(2, F))) :
    n * A * n⁻¹ = A ∨ n * A * n⁻¹ = A⁻¹ :=
  eq_or_eq_inv_of_commute h2 A (n * A * n⁻¹) (nonscalar_of_not_mem_center A hA) hdisc
    (trace_conj n A) (Subgroup.mem_centralizer_iff.mp hn A (Set.mem_singleton A)).symm

/-- `2 ≠ 0` in `ZMod p` for a prime `p ≠ 2`. -/
theorem two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)

/-- The centralizer of a non-central element of `SL(2, p)` has at most `2 p` elements. -/
theorem card_centralizer_le_zmod (p : ℕ) [Fact p.Prime] (A : SL(2, ZMod p))
    (hA : A ∉ Subgroup.center SL(2, ZMod p)) :
    Nat.card (Subgroup.centralizer ({A} : Set SL(2, ZMod p))) ≤ 2 * p := by
  have := card_centralizer_le A (nonscalar_of_not_mem_center A hA)
  rwa [ZMod.card] at this

/-- For a prime `p ≠ 2`, if `A ∈ SL(2, p)` has `(tr A)² = 4`, then `A ^ p` is central. -/
theorem pow_char_mem_center (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (A : SL(2, ZMod p))
    (ht : (A 0 0 + A 1 1) ^ 2 = 4) : A ^ p ∈ Subgroup.center SL(2, ZMod p) := by
  obtain ⟨h1, h2, h3⟩ := pow_char_scalar p (Fact.out : p.Prime).pos (two_ne_zero_zmod p hp2) A ht
  exact mem_center_of_scalar _ h1 h2 h3

end GaloisOeuvres.LettreChevalierClose
