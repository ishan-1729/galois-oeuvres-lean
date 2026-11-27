import GaloisOeuvres.LettreChevalier
import GaloisOeuvres.LettreChevalierCloseAux1
import GaloisOeuvres.LettreChevalierCloseAux2
import GaloisOeuvres.LettreChevalierCloseAux3

/-!
# Lettre à Auguste Chevalier: l'impossibilité pour `p > 11`

Proof of the unit `lettre.impossible_au_dela` of `GaloisOeuvres.LettreChevalier`: for a prime
`p > 11`, `PSL(2, p)` has no subgroup of index `p` (`abaissement_impossible`).

The proof does not use Dickson's classification. Let `H` be a subgroup of index `p` and `K` its
preimage in `SL(2, p)`. The order of `H` is prime to `p`, so no non-central element of `K` has
trace `±2`. The centralizers of the non-central elements of `K` partition `K` minus the center, and
each of them has index at most 2 in its normalizer in `K`; counting the elements of `K` over the
conjugacy classes of these subgroups gives an equation in natural numbers
(`partition_count`), which has no solution when `|H| > 60` (`no_class_equation`).
-/

open Matrix
open scoped MatrixGroups

namespace GaloisOeuvres.LettreChevalierClose

/-- Conjugation preserves commuting pairs. -/
theorem conj_comm {G : Type*} [Group G] (a b c : G) (h : b * c = c * b) :
    (a * b * a⁻¹) * (a * c * a⁻¹) = (a * c * a⁻¹) * (a * b * a⁻¹) := by
  have e1 : (a * b * a⁻¹) * (a * c * a⁻¹) = a * (b * c) * a⁻¹ := by group
  have e2 : (a * c * a⁻¹) * (a * b * a⁻¹) = a * (c * b) * a⁻¹ := by group
  rw [e1, e2, h]

/-- For a prime `p > 11`, if `p h = (p + 1) p (p - 1) / 2` (the order of `PSL(2, p)`), then
`h > 60`, `4 p < h`, and `h` is prime to `p`. -/
theorem numerics {p h : ℕ} (hp : p.Prime) (h11 : 11 < p)
    (hh : p * h = (p + 1) * p * (p - 1) / 2) : 60 < h ∧ 4 * p < h ∧ Nat.Coprime p h := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · omega
    · exact h2
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have e1 : (2 * m + 1 + 1) * (2 * m + 1) * (2 * m + 1 - 1) / 2 =
      (2 * m + 1) * (2 * m * (m + 1)) := by
    have e2 : (2 * m + 1 + 1) * (2 * m + 1) * (2 * m + 1 - 1) =
        2 * ((2 * m + 1) * (2 * m * (m + 1))) := by
      rw [Nat.add_sub_cancel]; ring
    rw [e2, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e1] at hh
  have hh' : h = 2 * m * (m + 1) := Nat.eq_of_mul_eq_mul_left hp.pos hh
  have hm : 6 ≤ m := by omega
  have hmm : 6 * m ≤ m * m := Nat.mul_le_mul_right m hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hh']; nlinarith
  · rw [hh']; nlinarith
  · rw [hh', Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    all_goals
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega

/-- Let `H ≤ PSL(2, p)` have order prime to `p`. A non-central element `x` of `SL(2, p)` whose
image lies in `H` has `(tr x)² ≠ 4`: otherwise `x ^ p` is central, and the image of `x`, whose
order divides both `p` and `|H|`, is trivial. -/
theorem trace_sq_ne_four (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)))
    (hcop : Nat.Coprime p (Nat.card H)) (x : SL(2, ZMod p))
    (hx : (QuotientGroup.mk' (Subgroup.center SL(2, ZMod p)) x) ∈ H)
    (hxc : x ∉ Subgroup.center SL(2, ZMod p)) : (x 0 0 + x 1 1) ^ 2 ≠ 4 := by
  intro ht
  apply hxc
  have h1 : (QuotientGroup.mk' (Subgroup.center SL(2, ZMod p)) x) ^ p = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (pow_char_mem_center p hp2 x ht)
  have h2 : (QuotientGroup.mk' (Subgroup.center SL(2, ZMod p)) x) ^ Nat.card H = 1 := by
    have h3 := pow_card_eq_one' (G := H) (x := ⟨_, hx⟩)
    exact congrArg Subtype.val h3
  have h3 := (pow_eq_one_iff_of_coprime hcop).mp ⟨h1, h2⟩
  exact (QuotientGroup.eq_one_iff x).mp h3

/-- **`PSL(2, p)` has no subgroup of index `p`** for a prime `p > 11`. For such a subgroup `H`,
with preimage `K` in `SL(2, p)`, the centralizers in `K` of the non-central elements of `K` satisfy
the hypotheses of `partition_count`, and the resulting equation contradicts
`no_class_equation`. -/
theorem no_subgroup_index_p (p : ℕ) [Fact p.Prime] (hp : 11 < p)
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) (hH : H.index = p) :
    False := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp2
  let π : SL(2, ZMod p) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p) :=
    QuotientGroup.mk' (Subgroup.center SL(2, ZMod p))
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  set K : Subgroup SL(2, ZMod p) := H.comap π with hK
  have hidx : K.index = p := by
    rw [hK, Subgroup.index_comap_of_surjective H hπ, hH]
  have hcK : Subgroup.center SL(2, ZMod p) ≤ K := fun x hx => by
    rw [hK, Subgroup.mem_comap]
    have : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [this]; exact H.one_mem
  have hcardH : p * Nat.card H = (p + 1) * p * (p - 1) / 2 := by
    rw [← GaloisOeuvres.LettreChevalier.card_PSL p hp2, ← Subgroup.index_mul_card H, hH]
  have hcardK : Nat.card K = Nat.card H * Nat.card (Subgroup.center SL(2, ZMod p)) := by
    have h1 := Subgroup.index_mul_card K
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center SL(2, ZMod p))
    have h3 := Subgroup.index_mul_card H
    rw [hidx] at h1
    rw [hH] at h3
    have h4 : p * Nat.card K = p * (Nat.card H * Nat.card (Subgroup.center SL(2, ZMod p))) := by
      rw [h1, h2, ← h3]; ring
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h4
  obtain ⟨h60, h4p, hcop⟩ := numerics (Fact.out : p.Prime) hp hcardH
  let Z : Subgroup K := (Subgroup.center SL(2, ZMod p)).subgroupOf K
  let D : K → Subgroup K := fun x =>
    (Subgroup.centralizer ({(x : SL(2, ZMod p))} : Set SL(2, ZMod p))).subgroupOf K
  have hcardZ : Nat.card Z = Nat.card (Subgroup.center SL(2, ZMod p)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hcK).toEquiv
  have hmemZ : ∀ x : K, x ∈ Z ↔ (x : SL(2, ZMod p)) ∈ Subgroup.center SL(2, ZMod p) :=
    fun x => Subgroup.mem_subgroupOf
  have hmemD' : ∀ x y : K, y ∈ D x ↔ (y : SL(2, ZMod p)) ∈
      Subgroup.centralizer ({(x : SL(2, ZMod p))} : Set SL(2, ZMod p)) := fun x y =>
    Subgroup.mem_subgroupOf
  have hmemD : ∀ x y : K, y ∈ D x ↔ (x : SL(2, ZMod p)) * y = y * x := fun x y => by
    rw [hmemD', Subgroup.mem_centralizer_iff]
    constructor
    · intro h; exact h _ (Set.mem_singleton _)
    · intro h z hz; rw [Set.mem_singleton_iff.mp hz]; exact h
  have hB1 : ∀ x : K, x ∉ Z → x ∈ D x := fun x _ => (hmemD x x).mpr rfl
  have hB2 : ∀ x : K, x ∉ Z → Z ≤ D x := fun x _ y hy => by
    rw [hmemD]
    exact Subgroup.mem_center_iff.mp ((hmemZ y).mp hy) _
  have hB3 : ∀ x y : K, x ∉ Z → y ∉ Z → y ∈ D x → D y = D x := fun x y hx hy hyx => by
    rw [hmemZ] at hx hy
    rw [hmemD'] at hyx
    show (Subgroup.centralizer _).subgroupOf K = (Subgroup.centralizer _).subgroupOf K
    rw [centralizer_eq_of_mem _ _ hx hy hyx]
  have hB4 : ∀ k x : K, x ∉ Z → k * x * k⁻¹ ∉ Z := fun k x hx h => by
    rw [hmemZ] at hx h
    apply hx
    have e : ((k⁻¹ : K) : SL(2, ZMod p)) * ((k * x * k⁻¹ : K) : SL(2, ZMod p)) *
        ((k⁻¹ : K) : SL(2, ZMod p))⁻¹ = (x : SL(2, ZMod p)) := by
      push_cast
      group
    rw [← e]
    exact (inferInstance : (Subgroup.center SL(2, ZMod p)).Normal).conj_mem _ h _
  have hB5 : ∀ k x y : K, y ∈ D x → k * y * k⁻¹ ∈ D (k * x * k⁻¹) := fun k x y hy => by
    rw [hmemD] at hy ⊢
    have := conj_comm (k : SL(2, ZMod p)) x y hy
    exact_mod_cast this
  have hB6 : ∀ x n : K, x ∉ Z → n * x * n⁻¹ ∈ D x → n * x * n⁻¹ = x ∨ n * x * n⁻¹ = x⁻¹ :=
    fun x n hx hn => by
    rw [hmemZ] at hx
    rw [hmemD'] at hn
    have hn' : (n : SL(2, ZMod p)) * x * (n : SL(2, ZMod p))⁻¹ ∈
        Subgroup.centralizer ({(x : SL(2, ZMod p))} : Set SL(2, ZMod p)) := by
      exact_mod_cast hn
    have hd := trace_sq_ne_four p hp2 H hcop (x : SL(2, ZMod p)) x.2 hx
    rcases conj_eq_or_eq_inv h2 (x : SL(2, ZMod p)) (n : SL(2, ZMod p)) hx hd hn' with h | h
    · left
      apply Subtype.ext
      push_cast
      exact h
    · right
      apply Subtype.ext
      push_cast
      exact h
  have hB7 : ∀ x n : K, x ∉ Z → n * x * n⁻¹ = x → n ∈ D x := fun x n _ h => by
    rw [hmemD]
    exact_mod_cast (mul_inv_eq_iff_eq_mul.mp h).symm
  obtain ⟨ι, _, x, e, hx, he, hdiv, hsum⟩ := partition_count Z D hB1 hB2 hB3 hB4 hB5 hB6 hB7
  have hbound : ∀ i, Nat.card (D (x i)) ≤ 2 * p := by
    intro i
    have h1 : ((x i : K) : SL(2, ZMod p)) ∉ Subgroup.center SL(2, ZMod p) := fun h =>
      hx i ((hmemZ _).mpr h)
    refine le_trans ?_ (card_centralizer_le_zmod p _ h1)
    exact Nat.card_le_card_of_injective
      (fun y : D (x i) => (⟨((y : K) : SL(2, ZMod p)), (hmemD' _ _).mp y.2⟩ :
        Subgroup.centralizer ({((x i : K) : SL(2, ZMod p))} : Set SL(2, ZMod p))))
      (fun a b hab => by
        apply Subtype.ext
        apply Subtype.ext
        have h := congrArg Subtype.val hab
        exact h)
  have hzpos : 0 < Nat.card Z := Nat.card_pos
  have hKz : Nat.card K = Nat.card H * Nat.card Z := by rw [hcardK, ← hcardZ]
  have ha_dvd : ∀ i, Nat.card Z ∣ Nat.card (D (x i)) := fun i =>
    Subgroup.card_dvd_of_le (hB2 (x i) (hx i))
  choose c hc using ha_dvd
  have hc2 : ∀ i, 2 ≤ c i := by
    intro i
    have hpos : 0 < Nat.card (D (x i)) := Nat.card_pos
    rw [hc i] at hpos
    have hc0 : c i ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have hc1 : c i ≠ 1 := by
      intro h1
      have hcard : Nat.card (D (x i)) ≤ Nat.card Z := by rw [hc i, h1, mul_one]
      have h3 := Subgroup.eq_of_le_of_card_ge (hB2 (x i) (hx i)) hcard
      exact hx i (h3 ▸ hB1 (x i) (hx i))
    omega
  have hcle : ∀ i, c i ≤ 2 * p := by
    intro i
    have h1 := hbound i
    rw [hc i] at h1
    exact le_trans (Nat.le_mul_of_pos_left _ hzpos) h1
  have hei : ∀ i, 0 < e i := fun i => by rcases he i with h1 | h1 <;> omega
  have hecd : ∀ i, e i * c i ∣ Nat.card H := by
    intro i
    have h1 := hdiv i
    rw [hc i, hKz, show e i * (Nat.card Z * c i) = e i * c i * Nat.card Z by ring] at h1
    exact Nat.dvd_of_mul_dvd_mul_right hzpos h1
  choose q hq using hecd
  have hq' : ∀ i, Nat.card H = q i * e i * c i := fun i => by rw [hq i]; ring
  have hterm : ∀ i, Nat.card K / (e i * Nat.card (D (x i))) *
      (Nat.card (D (x i)) - Nat.card Z) = Nat.card Z * (q i * (c i - 1)) := by
    intro i
    have hci : 0 < c i := by have := hc2 i; omega
    have hepos : 0 < e i * (Nat.card Z * c i) := Nat.mul_pos (hei i) (Nat.mul_pos hzpos hci)
    have e1 : Nat.card K / (e i * Nat.card (D (x i))) = q i := by
      rw [hc i, hKz]
      apply Nat.div_eq_of_eq_mul_left hepos
      rw [hq i]; ring
    rw [e1, hc i, ← Nat.mul_sub_one]
    ring
  have hS : Nat.card Z * ∑ i, q i * (c i - 1) = Nat.card Z * (Nat.card H - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun i _ => hterm i), hsum, hKz, Nat.mul_sub_one,
      Nat.mul_comm]
  have hfinal : ∑ i, q i * (c i - 1) + 1 = Nat.card H := by
    have h1 := Nat.eq_of_mul_eq_mul_left hzpos hS
    omega
  exact no_class_equation Finset.univ (Nat.card H) c q e h60 (fun i _ => he i) (fun i _ => hc2 i)
    (fun i _ => by have := hcle i; omega) (fun i _ => hq' i) hfinal

end GaloisOeuvres.LettreChevalierClose

namespace GaloisOeuvres.LettreChevalier

/-- **Galois's impossibility claim** (`lettre.impossible_au_dela`): for a prime `p > 11`, the
modular group `PSL(2, p)` has no subgroup of index `p`. -/
theorem abaissement_impossible : AbaissementImpossible := by
  intro p hp h11 H hH
  have := hp
  exact LettreChevalierClose.no_subgroup_index_p p h11 H hH

end GaloisOeuvres.LettreChevalier
