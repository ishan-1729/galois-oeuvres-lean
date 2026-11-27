import Mathlib

/-!
# Lettre à Auguste Chevalier, `lettre.impossible_au_dela`: the arithmetic

Auxiliary file for `GaloisOeuvres.LettreChevalierClose`. It proves that the "class equation"
`∑ i, q i * (c i - 1) + 1 = h` has no solution when `h > 60`, `h = q i * e i * c i`,
`e i ∈ {1, 2}`, `2 ≤ c i` and `2 * c i < h` (`no_class_equation`). For `h = 12, 24, 60` there are
solutions (the subgroups of index `p` of `PSL(2, p)` for `p = 5, 7, 11`).
-/

namespace GaloisOeuvres.LettreChevalierClose

/-- The class equation with one term, `q (c - 1) + 1 = h`, has no solution when `h > 60`. -/
theorem one_term {h c q e : ℕ} (h60 : 60 < h) (he : e = 1 ∨ e = 2) (hc : 2 ≤ c)
    (hcb : 2 * c < h) (hq : h = q * e * c) : q * (c - 1) + 1 ≠ h := by
  rw [Nat.mul_sub_one]
  have a : q * 2 ≤ q * c := Nat.mul_le_mul_left q hc
  have b : h = e * (q * c) := hq.trans (by ring)
  intro H
  rcases he with rfl | rfl
  · have hq1 : q = 1 := by omega
    subst hq1
    omega
  · omega

/-- The case `e₁ = 1`, `e₂ = 2` of `two_terms`. -/
theorem two_terms_aux {h c₁ q₁ c₂ q₂ : ℕ} (h60 : 60 < h) (hc₁ : 2 ≤ c₁) (hc₂ : 2 ≤ c₂)
    (hcb₂ : 2 * c₂ < h) (hq₁ : h = 1 * (q₁ * c₁)) (hq₂ : h = 2 * (q₂ * c₂)) :
    q₁ * c₁ - q₁ + (q₂ * c₂ - q₂) + 1 ≠ h := by
  intro H
  have a₁ : q₁ * 2 ≤ q₁ * c₁ := Nat.mul_le_mul_left q₁ hc₁
  have a₂ : q₂ * 2 ≤ q₂ * c₂ := Nat.mul_le_mul_left q₂ hc₂
  rcases (by omega : c₁ = 2 ∨ c₁ = 3 ∨ 4 ≤ c₁) with rfl | rfl | h4
  · have h1 : q₂ = 1 := by omega
    subst h1
    omega
  · rcases (by omega : c₂ = 2 ∨ 3 ≤ c₂) with rfl | h3
    · omega
    · have := Nat.mul_le_mul_left q₂ h3
      omega
  · have := Nat.mul_le_mul_left q₁ h4
    omega

/-- The class equation with two terms has no solution when `h > 60`. -/
theorem two_terms {h c₁ q₁ e₁ c₂ q₂ e₂ : ℕ} (h60 : 60 < h)
    (he₁ : e₁ = 1 ∨ e₁ = 2) (he₂ : e₂ = 1 ∨ e₂ = 2) (hc₁ : 2 ≤ c₁) (hc₂ : 2 ≤ c₂)
    (hcb₁ : 2 * c₁ < h) (hcb₂ : 2 * c₂ < h) (hq₁ : h = q₁ * e₁ * c₁) (hq₂ : h = q₂ * e₂ * c₂) :
    q₁ * (c₁ - 1) + q₂ * (c₂ - 1) + 1 ≠ h := by
  rw [Nat.mul_sub_one, Nat.mul_sub_one]
  have a₁ : q₁ * 2 ≤ q₁ * c₁ := Nat.mul_le_mul_left q₁ hc₁
  have a₂ : q₂ * 2 ≤ q₂ * c₂ := Nat.mul_le_mul_left q₂ hc₂
  have b₁ : h = e₁ * (q₁ * c₁) := hq₁.trans (by ring)
  have b₂ : h = e₂ * (q₂ * c₂) := hq₂.trans (by ring)
  have p₁ : 0 < q₁ := by
    rcases Nat.eq_zero_or_pos q₁ with h0 | h0
    · rw [h0] at b₁; simp at b₁; omega
    · exact h0
  have p₂ : 0 < q₂ := by
    rcases Nat.eq_zero_or_pos q₂ with h0 | h0
    · rw [h0] at b₂; simp at b₂; omega
    · exact h0
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · omega
  · exact two_terms_aux h60 hc₁ hc₂ hcb₂ b₁ b₂
  · intro H
    exact two_terms_aux h60 hc₂ hc₁ hcb₁ b₂ b₁ (by omega)
  · omega

/-- The case of `three_terms` where the three multipliers `e i` are `2` and `c₁ = 2`. -/
theorem three_terms_aux {h q₁ c₂ q₂ c₃ q₃ : ℕ} (h60 : 60 < h)
    (hc₂ : 2 ≤ c₂) (hc₃ : 2 ≤ c₃) (hcb₂ : 2 * c₂ < h) (hcb₃ : 2 * c₃ < h)
    (hq₁ : h = 2 * (q₁ * 2)) (hq₂ : h = 2 * (q₂ * c₂)) (hq₃ : h = 2 * (q₃ * c₃))
    (H : q₁ * 2 - q₁ + (q₂ * c₂ - q₂) + (q₃ * c₃ - q₃) + 1 = h) : False := by
  have a₂ : q₂ * 2 ≤ q₂ * c₂ := Nat.mul_le_mul_left q₂ hc₂
  have a₃ : q₃ * 2 ≤ q₃ * c₃ := Nat.mul_le_mul_left q₃ hc₃
  rcases (by omega : c₂ = 2 ∨ c₂ = 3 ∨ c₂ = 4 ∨ c₂ = 5 ∨ 6 ≤ c₂) with rfl | rfl | rfl | rfl | h2
  · have h1 : q₃ = 1 := by omega
    subst h1
    omega
  all_goals
    rcases (by omega : c₃ = 2 ∨ c₃ = 3 ∨ c₃ = 4 ∨ c₃ = 5 ∨ 6 ≤ c₃) with rfl | rfl | rfl | rfl | h3
    · have h1 : q₂ = 1 := by omega
      subst h1
      omega
    all_goals
      first
      | omega
      | (have := Nat.mul_le_mul_left q₃ h3; omega)
      | (have := Nat.mul_le_mul_left q₂ h2; omega)
      | (have := Nat.mul_le_mul_left q₂ h2; have := Nat.mul_le_mul_left q₃ h3; omega)

/-- The class equation with three terms has no solution when `h > 60`. -/
theorem three_terms {h c₁ q₁ e₁ c₂ q₂ e₂ c₃ q₃ e₃ : ℕ} (h60 : 60 < h)
    (he₁ : e₁ = 1 ∨ e₁ = 2) (he₂ : e₂ = 1 ∨ e₂ = 2) (he₃ : e₃ = 1 ∨ e₃ = 2)
    (hc₁ : 2 ≤ c₁) (hc₂ : 2 ≤ c₂) (hc₃ : 2 ≤ c₃)
    (hcb₁ : 2 * c₁ < h) (hcb₂ : 2 * c₂ < h) (hcb₃ : 2 * c₃ < h)
    (hq₁ : h = q₁ * e₁ * c₁) (hq₂ : h = q₂ * e₂ * c₂) (hq₃ : h = q₃ * e₃ * c₃) :
    q₁ * (c₁ - 1) + q₂ * (c₂ - 1) + q₃ * (c₃ - 1) + 1 ≠ h := by
  rw [Nat.mul_sub_one, Nat.mul_sub_one, Nat.mul_sub_one]
  have a₁ : q₁ * 2 ≤ q₁ * c₁ := Nat.mul_le_mul_left q₁ hc₁
  have a₂ : q₂ * 2 ≤ q₂ * c₂ := Nat.mul_le_mul_left q₂ hc₂
  have a₃ : q₃ * 2 ≤ q₃ * c₃ := Nat.mul_le_mul_left q₃ hc₃
  have b₁ : h = e₁ * (q₁ * c₁) := hq₁.trans (by ring)
  have b₂ : h = e₂ * (q₂ * c₂) := hq₂.trans (by ring)
  have b₃ : h = e₃ * (q₃ * c₃) := hq₃.trans (by ring)
  intro H
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl <;>
    try omega
  rcases (by omega : c₁ = 2 ∨ c₂ = 2 ∨ c₃ = 2 ∨ (3 ≤ c₁ ∧ 3 ≤ c₂ ∧ 3 ≤ c₃)) with
    rfl | rfl | rfl | ⟨h1, h2, h3⟩
  · exact three_terms_aux h60 hc₂ hc₃ hcb₂ hcb₃ b₁ b₂ b₃ H
  · exact three_terms_aux h60 hc₁ hc₃ hcb₁ hcb₃ b₂ b₁ b₃ (by omega)
  · exact three_terms_aux h60 hc₁ hc₂ hcb₁ hcb₂ b₃ b₁ b₂ (by omega)
  · have := Nat.mul_le_mul_left q₁ h1
    have := Nat.mul_le_mul_left q₂ h2
    have := Nat.mul_le_mul_left q₃ h3
    omega

/-- **The class equation has no solution for `h > 60`.** If `h = q i * e i * c i` with
`e i ∈ {1, 2}`, `2 ≤ c i` and `2 * c i < h` for every `i ∈ s`, then
`∑ i ∈ s, q i * (c i - 1) + 1 ≠ h`. Each term is at least `h / 4`, so there are at most three
terms, and these cases are treated one by one. -/
theorem no_class_equation {ι : Type*} (s : Finset ι) (h : ℕ) (c q e : ι → ℕ)
    (h60 : 60 < h) (he : ∀ i ∈ s, e i = 1 ∨ e i = 2) (hc : ∀ i ∈ s, 2 ≤ c i)
    (hcb : ∀ i ∈ s, 2 * c i < h) (hq : ∀ i ∈ s, h = q i * e i * c i) :
    ∑ i ∈ s, q i * (c i - 1) + 1 ≠ h := by
  classical
  intro H
  have hterm : ∀ i ∈ s, h ≤ 4 * (q i * (c i - 1)) := by
    intro i hi
    have h2 := hc i hi
    rw [Nat.mul_sub_one]
    have a : q i * 2 ≤ q i * c i := Nat.mul_le_mul_left _ h2
    have b : h = e i * (q i * c i) := (hq i hi).trans (by ring)
    rcases he i hi with h3 | h3 <;> rw [h3] at b <;> omega
  have hcard : s.card * h ≤ 4 * ∑ i ∈ s, q i * (c i - 1) := by
    rw [Finset.mul_sum]
    simpa using Finset.card_nsmul_le_sum s (fun i => 4 * (q i * (c i - 1))) h hterm
  have hlt : s.card < 4 := by
    by_contra hge
    have : 4 * h ≤ s.card * h := Nat.mul_le_mul_right h (by omega)
    omega
  interval_cases hs : s.card
  · rw [Finset.card_eq_zero] at hs
    subst hs
    simp at H
    omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
    rw [Finset.sum_singleton] at H
    exact one_term h60 (he a (by simp)) (hc a (by simp)) (hcb a (by simp)) (hq a (by simp)) H
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    rw [Finset.sum_pair hab] at H
    exact two_terms h60 (he a (by simp)) (he b (by simp)) (hc a (by simp)) (hc b (by simp))
      (hcb a (by simp)) (hcb b (by simp)) (hq a (by simp)) (hq b (by simp)) H
  · obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hs
    rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd] at H
    exact three_terms h60 (he a (by simp)) (he b (by simp)) (he d (by simp))
      (hc a (by simp)) (hc b (by simp)) (hc d (by simp))
      (hcb a (by simp)) (hcb b (by simp)) (hcb d (by simp))
      (hq a (by simp)) (hq b (by simp)) (hq d (by simp)) (by omega)

end GaloisOeuvres.LettreChevalierClose
