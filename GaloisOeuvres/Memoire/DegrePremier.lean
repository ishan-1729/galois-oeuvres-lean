import GaloisOeuvres.Radicaux

/-!
# Mémoire sur les conditions de résolubilité des équations par radicaux

*Mémoire: equations of prime degree, Propositions VI–VIII.* Pages 46–50 of the 1897 edition.

Sections: Application aux équations irréductibles de degré premier (p. 46), Proposition VI (p. 46), Proposition VII (p. 46), Proposition VIII (p. 49), Exemple du théorème VII (p. 50).
The full text of each section is in `data/oeuvres.json`.

## How Galois's notation is read

Galois numbers the roots of an irreducible equation of prime degree `n` as `x₀, x₁, …, x_{n-1}`,
with indices taken modulo `n` ("faisons, en général, `x_n = x_0`, `x_{n+1} = x_1`, …"). A
*numbering* of the roots is therefore an equivalence `e : ZMod n ≃ p.rootSet Ω`, with `x_k = e k`.
The *substitution* `x_k, x_{ak+b}` is the permutation `σ` of the roots with `σ (e k) = e (a * k + b)`
for all `k`; it is a permutation exactly when `a ≠ 0`. For a given numbering these substitutions
form the group `affineSub e` (the affine group `AGL(1, n)` transported by `e`).

The group-theoretic part of Galois's argument is stated for an arbitrary finite set `X` of prime
cardinality `n` and a subgroup `G` of `Equiv.Perm X`; it is applied to `X = p.rootSet Ω` and
`G = groupe p Ω`, which acts transitively when `p` is irreducible (`groupe_transitive`).
Galois's "chain of decompositions" (Proposition V: adjoining successively radicals of prime index
replaces the group by a normal subgroup of prime index, until it is reduced to the identity) is
modelled by a sequence `H : ℕ → Subgroup (Perm X)` with `H 0 = G`, `H (i+1)` normal in `H i`,
`H i / H (i+1)` abelian (true for a quotient of prime order), and `H m = ⊥` for some `m`.

The preliminaries below collect the machinery; each unit then states Galois's claim and proves it
from them.
-/

namespace GaloisOeuvres.Memoire.DegrePremier

open Polynomial Equiv IntermediateField

variable {n : ℕ} {X : Type*}

/-! ### Preliminaries: the affine group, numberings by an `n`-cycle -/

/-- The group of the substitutions `x_k, x_{ak+b}` (`a ≠ 0`) of the letters `x_k = e k`, i.e. the
affine group `AGL(1, n)` transported to `X` by the numbering `e`. -/
def affineSub [Fact n.Prime] (e : ZMod n ≃ X) : Subgroup (Perm X) where
  carrier := {g | ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b)}
  one_mem' := ⟨1, 0, one_ne_zero, fun k => by simp⟩
  mul_mem' := by
    rintro g h ⟨a, b, ha, hg⟩ ⟨c, d, hc, hh⟩
    refine ⟨a * c, a * d + b, mul_ne_zero ha hc, fun k => ?_⟩
    simp only [Perm.coe_mul, Function.comp_apply, hh, hg]
    congr 1; ring
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun k => ?_⟩
    rw [Perm.inv_eq_iff_eq, hg]
    congr 1; field_simp; ring

theorem mem_affineSub [Fact n.Prime] (e : ZMod n ≃ X) (g : Perm X) :
    g ∈ affineSub e ↔ ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) := Iff.rfl

/-- If `f (k + 1) = f k + C` for all `k`, then `f k = C k + f 0`. -/
theorem eq_of_add_one [NeZero n] (f : ZMod n → ZMod n) (C : ZMod n)
    (h : ∀ k, f (k + 1) = f k + C) (k : ZMod n) : f k = C * k + f 0 := by
  rw [← ZMod.natCast_zmod_val k]
  induction k.val with
  | zero => simp
  | succ m ih => push_cast; rw [h, ih]; ring

/-- A numbering `e` with `e (k + 1) = σ (e k)` satisfies `e (k + m) = σ^m (e k)`. -/
theorem add_nat_of_succ {σ : Perm X} {e : ZMod n ≃ X} (he : ∀ k, e (k + 1) = σ (e k))
    (k : ZMod n) (m : ℕ) : e (k + m) = (σ ^ m) (e k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, he, ih, pow_succ', Perm.mul_apply]

section cycle
variable [Fintype X]

/-- `k ↦ σ^k x₀`. -/
noncomputable def lab (σ : Perm X) (x₀ : X) (k : ZMod n) : X := (σ ^ k.val) x₀

omit [Fintype X] in
theorem lab_natCast {σ : Perm X} (hσ : orderOf σ = n) (x₀ : X) (m : ℕ) :
    lab σ x₀ (m : ZMod n) = (σ ^ m) x₀ := by
  unfold lab
  rw [ZMod.val_natCast, ← hσ, pow_mod_orderOf]

/-- An element of order `n = |X|` (prime) is an `n`-cycle: a cycle moving every point. -/
theorem support_eq_univ [DecidableEq X] (hn : n.Prime) (hX : Fintype.card X = n) {σ : Perm X}
    (hσ : orderOf σ = n) : σ.IsCycle ∧ σ.support = Finset.univ := by
  have hc : σ.IsCycle := Perm.isCycle_of_prime_order'' (hX ▸ hn) (hσ.trans hX.symm)
  refine ⟨hc, Finset.eq_univ_of_card _ ?_⟩
  rw [← hc.orderOf, hσ, hX]

theorem fixedPoint_free (hn : n.Prime) (hX : Fintype.card X = n) {σ : Perm X}
    (hσ : orderOf σ = n) (x : X) : σ x ≠ x := by
  classical
  exact Perm.mem_support.1 ((support_eq_univ hn hX hσ).2 ▸ Finset.mem_univ x)

theorem lab_bijective (hn : n.Prime) (hX : Fintype.card X = n) {σ : Perm X}
    (hσ : orderOf σ = n) (x₀ : X) : Function.Bijective (lab (n := n) σ x₀) := by
  classical
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨hc, hs⟩ := support_eq_univ hn hX hσ
  have hsurj : Function.Surjective (lab (n := n) σ x₀) := by
    intro y
    have hx : σ x₀ ≠ x₀ := Perm.mem_support.1 (hs ▸ Finset.mem_univ _)
    have hy : σ y ≠ y := Perm.mem_support.1 (hs ▸ Finset.mem_univ _)
    obtain ⟨i, hi⟩ := hc.exists_pow_eq hx hy
    exact ⟨i, by rw [lab_natCast hσ, hi]⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨hsurj, by rw [ZMod.card, hX]⟩

/-- The numbering `x_k = σ^k x₀` of the letters by an `n`-cycle `σ`. -/
noncomputable def labEquiv (hn : n.Prime) (hX : Fintype.card X = n) {σ : Perm X}
    (hσ : orderOf σ = n) (x₀ : X) : ZMod n ≃ X :=
  Equiv.ofBijective _ (lab_bijective hn hX hσ x₀)

theorem labEquiv_zero (hn : n.Prime) (hX : Fintype.card X = n) {σ : Perm X}
    (hσ : orderOf σ = n) (x₀ : X) : labEquiv hn hX hσ x₀ 0 = x₀ := by
  show (σ ^ (0 : ZMod n).val) x₀ = x₀
  rw [ZMod.val_zero, pow_zero, Perm.one_apply]

theorem labEquiv_add_one (hn : n.Prime) (hX : Fintype.card X = n) {σ : Perm X}
    (hσ : orderOf σ = n) (x₀ : X) (k : ZMod n) :
    labEquiv hn hX hσ x₀ (k + 1) = σ (labEquiv hn hX hσ x₀ k) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have h : k + 1 = ((k.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
  show lab σ x₀ (k + 1) = σ (lab σ x₀ k)
  rw [h, lab_natCast hσ, pow_succ', Perm.mul_apply]; rfl

/-- **Galois's key computation.** If `g` normalizes the cyclic group generated by `σ`, and the
letters are numbered so that `σ` is `x_k ↦ x_{k+1}`, then `g` is a substitution `x_k, x_{ak+b}`. -/
theorem affine_of_conj (hn : n.Prime) {σ g : Perm X} (e : ZMod n ≃ X)
    (he : ∀ k, e (k + 1) = σ (e k)) (hg : g * σ * g⁻¹ ∈ Subgroup.zpowers σ) :
    ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) := by
  have : Fact n.Prime := ⟨hn⟩
  rw [← mem_powers_iff_mem_zpowers] at hg
  obtain ⟨c, hc⟩ := hg
  have hgσ : ∀ y, g (σ y) = (σ ^ c) (g y) := by
    intro y
    have := congrArg (fun τ : Perm X => τ (g y)) hc
    simpa using this.symm
  set f : ZMod n → ZMod n := fun k => e.symm (g (e k))
  have hf : ∀ k, f (k + 1) = f k + c := by
    intro k
    simp only [f]
    rw [Equiv.symm_apply_eq, he, hgσ, add_nat_of_succ he, Equiv.apply_symm_apply]
  have hfa := eq_of_add_one f c hf
  refine ⟨c, f 0, ?_, fun k => ?_⟩
  · intro h0
    have h1 := hfa 1
    rw [h0, zero_mul, zero_add] at h1
    have : (1 : ZMod n) = 0 := by
      have := congrArg e h1
      simp only [f, Equiv.apply_symm_apply] at this
      exact e.injective (g.injective this)
    exact one_ne_zero this
  · rw [← hfa k]; simp [f]

omit [Fintype X] in
/-- A substitution `x_k, x_{ak+b}` moving every letter is a power of `σ : x_k ↦ x_{k+1}`. -/
theorem mem_zpowers_of_affine (hn : n.Prime) {σ g : Perm X} (e : ZMod n ≃ X)
    (he : ∀ k, e (k + 1) = σ (e k))
    (hg : ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b))
    (hfix : ∀ x, g x ≠ x) : g ∈ Subgroup.zpowers σ := by
  have : Fact n.Prime := ⟨hn⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨a, b, -, hab⟩ := hg
  have ha : a = 1 := by
    by_contra ha
    have h1 : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
    apply hfix (e (b / (1 - a)))
    rw [hab]; congr 1; field_simp; ring
  subst ha
  refine Subgroup.mem_zpowers_iff.2 ⟨(b.val : ℤ), ?_⟩
  ext x
  obtain ⟨k, rfl⟩ := e.surjective x
  rw [zpow_natCast, hab, one_mul, ← add_nat_of_succ he, ZMod.natCast_zmod_val]

end cycle

/-! ### Preliminaries: transitive groups of prime degree -/

section groups
variable [Fintype X]

/-- A nontrivial normal subgroup of a transitive group of prime degree is transitive. -/
theorem transitive_of_normal (hn : n.Prime) (hX : Fintype.card X = n) {G N : Subgroup (Perm X)}
    (htr : ∀ x y, ∃ g ∈ G, g x = y) (hNG : N ≤ G)
    (hnorm : ∀ g ∈ G, ∀ h ∈ N, g * h * g⁻¹ ∈ N) (hN : N ≠ ⊥) :
    ∀ x y, ∃ h ∈ N, h x = y := by
  classical
  have : MulAction.IsPretransitive G X :=
    ⟨fun x y => by obtain ⟨g, hg, h⟩ := htr x y; exact ⟨⟨g, hg⟩, h⟩⟩
  have : MulAction.IsPreprimitive G X :=
    MulAction.IsPreprimitive.of_prime_card (by rwa [Nat.card_eq_fintype_card, hX])
  let N' := N.subgroupOf G
  have : N'.Normal := ⟨fun h hh g => by
    simp only [N', Subgroup.mem_subgroupOf] at hh ⊢
    exact hnorm g g.2 h hh⟩
  have hfix : MulAction.fixedPoints N' X ≠ Set.univ := by
    obtain ⟨⟨h, hhN⟩, hh1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
    have : ∃ x, h x ≠ x := by
      by_contra hc
      push Not at hc
      exact hh1 (Subtype.ext (Equiv.ext hc))
    obtain ⟨x, hx⟩ := this
    intro hu
    have hxu : x ∈ MulAction.fixedPoints N' X := hu ▸ Set.mem_univ x
    exact hx (hxu ⟨⟨h, hNG hhN⟩, by simpa [N', Subgroup.mem_subgroupOf] using hhN⟩)
  have := MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfix
  intro x y
  obtain ⟨⟨⟨h, hG⟩, hN'⟩, hxy⟩ := MulAction.exists_smul_eq N' x y
  exact ⟨h, by simpa [N', Subgroup.mem_subgroupOf] using hN', hxy⟩

/-- A transitive abelian group of permutations of `n` letters has exactly `n` elements. -/
theorem card_of_abelian_transitive (hn : n.Prime) (hX : Fintype.card X = n)
    {P : Subgroup (Perm X)}
    (htr : ∀ x y, ∃ h ∈ P, h x = y) (hab : ∀ g ∈ P, ∀ h ∈ P, g * h = h * g) :
    Nat.card P = n := by
  have : Nonempty X := Fintype.card_pos_iff.1 (hX ▸ hn.pos)
  obtain ⟨x₀⟩ := this
  have hbij : Function.Bijective (fun h : P => (h : Perm X) x₀) := by
    constructor
    · rintro ⟨h, hh⟩ ⟨h', hh'⟩ hxy
      simp only at hxy
      have hu : ∀ y, (h'⁻¹ * h) y = y := by
        intro y
        obtain ⟨w, hw, rfl⟩ := htr x₀ y
        have hc : (h'⁻¹ * h) * w = w * (h'⁻¹ * h) :=
          hab _ (P.mul_mem (P.inv_mem hh') hh) w hw
        rw [← Perm.mul_apply, hc, Perm.mul_apply, Perm.mul_apply, hxy]; simp
      have : h'⁻¹ * h = 1 := Equiv.ext hu
      exact Subtype.ext (inv_mul_eq_one.1 this).symm
    · intro y
      obtain ⟨h, hh, rfl⟩ := htr x₀ y
      exact ⟨⟨h, hh⟩, rfl⟩
  rw [Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, hX]

/-- In Galois's chain of decompositions, the last nontrivial group is generated by an element of
order `n`. -/
theorem chain_last (hn : n.Prime) (hX : Fintype.card X = n) (G : Subgroup (Perm X))
    (htr : ∀ x y, ∃ g ∈ G, g x = y) (H : ℕ → Subgroup (Perm X)) (h0 : H 0 = G)
    (hle : ∀ i, H (i + 1) ≤ H i)
    (hnorm : ∀ i, ∀ g ∈ H i, ∀ h ∈ H (i + 1), g * h * g⁻¹ ∈ H (i + 1))
    (hab : ∀ i, ∀ g ∈ H i, ∀ h ∈ H i, g * h * g⁻¹ * h⁻¹ ∈ H (i + 1)) (hbot : ∃ m, H m = ⊥) :
    ∃ j σ, H j = Subgroup.zpowers σ ∧ orderOf σ = n ∧ H (j + 1) = ⊥ := by
  classical
  have htrans : ∀ i, H i ≠ ⊥ → ∀ x y, ∃ g ∈ H i, g x = y := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact htr
    | succ i ih =>
      intro hi
      have hi' : H i ≠ ⊥ := fun h => hi (le_bot_iff.1 (h ▸ hle i))
      exact transitive_of_normal hn hX (ih hi') (hle i) (hnorm i) hi
  have hG : H 0 ≠ ⊥ := by
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (hX ▸ hn.one_lt)
    obtain ⟨g, hg, hgx⟩ := htr x y
    intro hb
    rw [← h0, hb, Subgroup.mem_bot] at hg
    subst hg; exact hxy hgx
  set m0 := Nat.find hbot with hm0
  have hm0ne : m0 ≠ 0 := by
    intro h; apply hG; rw [← h]; exact Nat.find_spec hbot
  refine ⟨m0 - 1, ?_⟩
  have hj1 : H (m0 - 1 + 1) = ⊥ := by
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0ne)]; exact Nat.find_spec hbot
  have hj : H (m0 - 1) ≠ ⊥ := Nat.find_min hbot (by omega)
  have hcomm : ∀ g ∈ H (m0 - 1), ∀ h ∈ H (m0 - 1), g * h = h * g := by
    intro g hg h hh
    have := hab _ g hg h hh
    rw [hj1, Subgroup.mem_bot] at this
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this)
  have hcard := card_of_abelian_transitive hn hX (htrans _ hj) hcomm
  obtain ⟨⟨σ, hσH⟩, hσ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hj
  have hord : orderOf σ = n := by
    have hd : orderOf σ ∣ n := by
      rw [← hcard, ← Subgroup.orderOf_mk σ hσH]; exact orderOf_dvd_natCard _
    rcases hn.eq_one_or_self_of_dvd _ hd with h | h
    · exact absurd (Subtype.ext (orderOf_eq_one_iff.1 h)) hσ1
    · exact h
  refine ⟨σ, ?_, hord, hj1⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hσH)
  rw [hcard, Nat.card_zpowers, hord]

/-- Galois's induction along the chain of decompositions. -/
theorem affine_of_chain (hn : n.Prime) (hX : Fintype.card X = n) (G : Subgroup (Perm X))
    (htr : ∀ x y, ∃ g ∈ G, g x = y) (H : ℕ → Subgroup (Perm X)) (h0 : H 0 = G)
    (hle : ∀ i, H (i + 1) ≤ H i)
    (hnorm : ∀ i, ∀ g ∈ H i, ∀ h ∈ H (i + 1), g * h * g⁻¹ ∈ H (i + 1))
    (hab : ∀ i, ∀ g ∈ H i, ∀ h ∈ H i, g * h * g⁻¹ * h⁻¹ ∈ H (i + 1)) (hbot : ∃ m, H m = ⊥) :
    ∃ e : ZMod n ≃ X, ∀ g ∈ G, ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) := by
  classical
  obtain ⟨j, σ, hj, hσ, -⟩ := chain_last hn hX G htr H h0 hle hnorm hab hbot
  have : Nonempty X := Fintype.card_pos_iff.1 (hX ▸ hn.pos)
  obtain ⟨x₀⟩ := this
  have he := labEquiv_add_one hn hX hσ x₀
  refine ⟨labEquiv hn hX hσ x₀, ?_⟩
  have hanti : Antitone H := antitone_nat_of_succ_le hle
  have key : ∀ d ≤ j, ∀ g ∈ H (j - d), g * σ * g⁻¹ ∈ Subgroup.zpowers σ := by
    intro d
    induction d with
    | zero =>
      intro _ g hg
      rw [Nat.sub_zero, hj] at hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      rw [(Commute.zpow_left (Commute.refl σ) k).eq, mul_inv_cancel_right]
      exact Subgroup.mem_zpowers σ
    | succ d ih =>
      intro hd g hg
      have hi : j - (d + 1) + 1 = j - d := by omega
      have hσi : σ ∈ H (j - d) := hanti (Nat.sub_le j d) (hj ▸ Subgroup.mem_zpowers σ)
      have hτ : g * σ * g⁻¹ ∈ H (j - d) := hi ▸ hnorm _ g hg σ (hi ▸ hσi)
      apply mem_zpowers_of_affine hn _ he (affine_of_conj hn _ he (ih (by omega) _ hτ))
      intro x hx
      apply fixedPoint_free hn hX hσ (g⁻¹ x)
      have := congrArg (⇑g⁻¹) hx
      simpa [Perm.mul_apply] using this
  intro g hg
  exact affine_of_conj hn _ he (key j le_rfl g (by rw [Nat.sub_self, h0]; exact hg))

/-- A transitive solvable group of permutations of a prime number of letters consists of
substitutions `x_k, x_{ak+b}` for a suitable numbering. -/
theorem affine_of_isSolvable (hn : n.Prime) (hX : Fintype.card X = n) (G : Subgroup (Perm X))
    (htr : ∀ x y, ∃ g ∈ G, g x = y) (hG : Group.IsSolvable G) :
    ∃ e : ZMod n ≃ X, ∀ g ∈ G, ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) := by
  obtain ⟨m, hm⟩ := (Group.isSolvable_def G).1 hG
  refine affine_of_chain hn hX G htr (fun i => (Subgroup.derivedSeries G i).map G.subtype)
    ?_ ?_ ?_ ?_ ⟨m, by simp only [hm, Subgroup.map_bot]⟩
  · simp only [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · intro i
    exact Subgroup.map_mono (Subgroup.derivedSeries_antitone G (Nat.le_succ i))
  · rintro i _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    exact ⟨g * h * g⁻¹, (Subgroup.derivedSeries_normal G (i + 1)).conj_mem h hh g, by simp⟩
  · rintro i _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨g * h * g⁻¹ * h⁻¹, ?_, by simp⟩
    rw [Subgroup.derivedSeries_succ]
    have := Subgroup.commutator_mem_commutator hg hh
    rwa [commutatorElement_def] at this

/-- If no non-identity element fixes two letters, the group has at most `n (n - 1)` elements. -/
theorem card_le_of_two_fixed (hn : n.Prime) (hX : Fintype.card X = n) {G : Subgroup (Perm X)}
    (h2 : ∀ g ∈ G, ∀ x y, x ≠ y → g x = x → g y = y → g = 1) : Nat.card G ≤ n * (n - 1) := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (hX ▸ hn.one_lt)
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Nat.mul_sub_one, ← hX, ← Finset.card_univ,
    ← Finset.offDiag_card]
  refine Finset.card_le_card_of_injOn (fun g : G => ((g : Perm X) x, (g : Perm X) y)) ?_ ?_
  · intro g _
    simp only [Finset.coe_offDiag, Finset.coe_univ, Set.mem_offDiag, Set.mem_univ, true_and]
    exact fun h => hxy ((g : Perm X).injective h)
  · rintro g - h - hgh
    simp only [Prod.mk.injEq] at hgh
    have h1 := h2 _ (G.mul_mem (G.inv_mem h.2) g.2) x y hxy
      (by rw [Perm.mul_apply, hgh.1]; simp) (by rw [Perm.mul_apply, hgh.2]; simp)
    exact Subtype.ext (inv_mul_eq_one.1 h1).symm

/-- In a group with fewer than `n²` elements, two subgroups of prime order `n` coincide (otherwise
their products would give `n²` distinct elements). -/
theorem eq_of_card_prime {M : Type*} [Group M] [Finite M] (hn : n.Prime) {G P Q : Subgroup M}
    (hP : P ≤ G) (hQ : Q ≤ G) (cP : Nat.card P = n) (cQ : Nat.card Q = n)
    (hG : Nat.card G < n * n) : P = Q := by
  by_contra hne
  have hinf : P ⊓ Q = ⊥ := by
    have hd : Nat.card ↥(P ⊓ Q) ∣ n := cP ▸ Subgroup.card_dvd_of_le inf_le_left
    rcases hn.eq_one_or_self_of_dvd _ hd with h | h
    · exact Subgroup.eq_bot_of_card_eq _ h
    · exfalso; apply hne
      have h1 : P ⊓ Q = P := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, cP])
      have h2 : P ⊓ Q = Q := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h, cQ])
      rw [← h1, h2]
  let φ : P × Q → G := fun u => ⟨u.1 * u.2, G.mul_mem (hP u.1.2) (hQ u.2.2)⟩
  have hφ : Function.Injective φ := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ huv
    have h : (u : M) * v = u' * v' := congrArg Subtype.val huv
    have hm : (u' : M)⁻¹ * u = v' * (v : M)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    have hmem : (u' : M)⁻¹ * u ∈ P ⊓ Q :=
      ⟨P.mul_mem (P.inv_mem u'.2) u.2, hm ▸ Q.mul_mem v'.2 (Q.inv_mem v.2)⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    have hu : u = u' := Subtype.ext (inv_mul_eq_one.1 hmem).symm
    rw [hmem] at hm
    have hv : v = v' := Subtype.ext (mul_inv_eq_one.1 hm.symm).symm
    rw [hu, hv]
  have := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_prod, cP, cQ] at this
  omega

/-- A transitive group of prime degree in which no non-identity element fixes two letters
consists of substitutions `x_k, x_{ak+b}` for a suitable numbering. -/
theorem affine_of_two_fixed (hn : n.Prime) (hX : Fintype.card X = n) (G : Subgroup (Perm X))
    (htr : ∀ x y, ∃ g ∈ G, g x = y)
    (h2 : ∀ g ∈ G, ∀ x y, x ≠ y → g x = x → g y = y → g = 1) :
    ∃ e : ZMod n ≃ X, ∀ g ∈ G, ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) := by
  classical
  have : Fact n.Prime := ⟨hn⟩
  have hcard := card_le_of_two_fixed hn hX h2
  have hlt : Nat.card G < n * n := by
    have := hn.pos
    calc Nat.card G ≤ n * (n - 1) := hcard
      _ < n * n := Nat.mul_lt_mul_of_pos_left (by omega) this
  have : MulAction.IsPretransitive G X :=
    ⟨fun x y => by obtain ⟨g, hg, h⟩ := htr x y; exact ⟨⟨g, hg⟩, h⟩⟩
  have : Nonempty X := Fintype.card_pos_iff.1 (hX ▸ hn.pos)
  obtain ⟨x₀⟩ := this
  have hdvd : n ∣ Nat.card G := by
    have := MulAction.index_stabilizer_of_transitive G x₀
    rw [Nat.card_eq_fintype_card, hX] at this
    exact this ▸ Subgroup.index_dvd_card _
  obtain ⟨σ', hσ'⟩ := exists_prime_orderOf_dvd_card' n hdvd
  set σ : Perm X := (σ' : Perm X)
  have hσ : orderOf σ = n := by rw [Subgroup.orderOf_coe, hσ']
  refine ⟨labEquiv hn hX hσ x₀, fun g hg => affine_of_conj hn _ (labEquiv_add_one hn hX hσ x₀) ?_⟩
  have hconj : orderOf (g * σ * g⁻¹) = n := by
    rw [← hσ, ← MulAut.conj_apply]
    exact orderOf_injective (MulAut.conj g).toMonoidHom (MulEquiv.injective _) σ
  have hmemG : g * σ * g⁻¹ ∈ G := G.mul_mem (G.mul_mem hg σ'.2) (G.inv_mem hg)
  have := eq_of_card_prime hn (Subgroup.zpowers_le.2 hmemG) (Subgroup.zpowers_le.2 σ'.2)
    (by rw [Nat.card_zpowers, hconj]) (by rw [Nat.card_zpowers, hσ]) hlt
  exact this ▸ Subgroup.mem_zpowers _

end groups

/-! ### Preliminaries: the affine group is solvable; its order and index -/

section affineGroup
variable [Fact n.Prime] (e : ZMod n ≃ X)

/-- The coefficient `a` of a substitution `x_k, x_{ak+b}`. -/
def coef (g : Perm X) : ZMod n := e.symm (g (e 1)) - e.symm (g (e 0))

theorem coef_eq {g : Perm X} {a b : ZMod n} (hg : ∀ k, g (e k) = e (a * k + b)) :
    coef e g = a := by
  simp [coef, hg]

/-- `x_k, x_{ak+b} ↦ a`, a homomorphism onto `(ZMod n)ˣ` whose kernel is the cyclic group
`x_k, x_{k+b}`. -/
noncomputable def multHom : affineSub e →* (ZMod n)ˣ where
  toFun g := Units.mk0 (coef e g) (by
    obtain ⟨a, b, ha, h⟩ := g.2; rw [coef_eq e h]; exact ha)
  map_one' := by ext; simp [coef]
  map_mul' g h := by
    obtain ⟨a, b, ha, hg⟩ := g.2
    obtain ⟨c, d, hc, hh⟩ := h.2
    ext
    simp only [Units.val_mk0, Units.val_mul, Subgroup.coe_mul]
    have : ∀ k, ((g : Perm X) * h) (e k) = e ((a * c) * k + (a * d + b)) := fun k => by
      rw [Perm.mul_apply, hh, hg]; congr 1; ring
    rw [coef_eq e this, coef_eq e hg, coef_eq e hh]

theorem isSolvable_affineSub : Group.IsSolvable (affineSub e) := by
  have hker : ∀ g : affineSub e, multHom e g = 1 → ∃ b, ∀ k, (g : Perm X) (e k) = e (k + b) := by
    intro g hg
    obtain ⟨a, b, ha, h⟩ := g.2
    have : coef e g = 1 := congrArg Units.val hg
    rw [coef_eq e h] at this
    exact ⟨b, fun k => by rw [h, this, one_mul]⟩
  have : Group.IsSolvable (multHom e).ker := Group.isSolvable_of_comm (fun g h => by
    obtain ⟨b, hb⟩ := hker g g.2
    obtain ⟨d, hd⟩ := hker h h.2
    apply Subtype.ext; apply Subtype.ext
    ext x
    obtain ⟨k, rfl⟩ := e.surjective x
    simp only [Subgroup.coe_mul, Perm.mul_apply, hb, hd]
    congr 1; ring)
  exact Group.isSolvable_of_ker_le_range (multHom e).ker.subtype (multHom e)
    (by rw [Subgroup.range_subtype])

theorem isSolvable_of_le_affineSub {H : Subgroup (Perm X)} (hH : H ≤ affineSub e) :
    Group.IsSolvable H :=
  have := isSolvable_affineSub e
  Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hH)

/-- A substitution `x_k, x_{ak+b}` fixing two distinct letters is the identity. -/
theorem eq_one_of_two_fixed {g : Perm X} (hg : g ∈ affineSub e) {x y : X} (hxy : x ≠ y)
    (hx : g x = x) (hy : g y = y) : g = 1 := by
  obtain ⟨a, b, ha, h⟩ := hg
  obtain ⟨i, rfl⟩ := e.surjective x
  obtain ⟨j, rfl⟩ := e.surjective y
  rw [h] at hx hy
  have hi := e.injective hx
  have hj := e.injective hy
  have hij : i - j ≠ 0 := sub_ne_zero.2 (fun h => hxy (h ▸ rfl))
  have ha1 : a = 1 := by
    have : a * (i - j) = 1 * (i - j) := by linear_combination hi - hj
    exact mul_right_cancel₀ hij this
  subst ha1
  have hb : b = 0 := by linear_combination hi
  ext z
  obtain ⟨k, rfl⟩ := e.surjective z
  simp [h, hb]

/-- The affine permutation `k ↦ a k + b` of `ZMod n`. -/
def affinePerm (a : (ZMod n)ˣ) (b : ZMod n) : Perm (ZMod n) where
  toFun k := a * k + b
  invFun k := a⁻¹ * (k - b)
  left_inv k := by
    show (↑a⁻¹ : ZMod n) * ((a * k + b) - b) = k
    rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv k := by
    show (a : ZMod n) * (↑a⁻¹ * (k - b)) + b = k
    rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

theorem card_affineSub : Nat.card (affineSub e) = n * (n - 1) := by
  have hn : n.Prime := Fact.out
  have : NeZero n := ⟨hn.ne_zero⟩
  let Φ : affineSub e → (ZMod n)ˣ × ZMod n := fun g =>
    (Units.mk0 (coef e g) (by obtain ⟨a, b, ha, h⟩ := g.2; rw [coef_eq e h]; exact ha),
      e.symm ((g : Perm X) (e 0)))
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨g, a, b, ha, hg⟩ ⟨h, c, d, hc, hh⟩ hgh
      simp only [Φ, Prod.mk.injEq, Units.ext_iff, Units.val_mk0] at hgh
      rw [coef_eq e hg, coef_eq e hh, hg, hh] at hgh
      simp only [mul_zero, zero_add, Equiv.symm_apply_apply] at hgh
      obtain ⟨rfl, rfl⟩ := hgh
      apply Subtype.ext
      ext x
      obtain ⟨k, rfl⟩ := e.surjective x
      rw [hg, hh]
    · rintro ⟨a, b⟩
      let g : Perm X := (e.symm.trans (affinePerm a b)).trans e
      have hg : ∀ k, g (e k) = e (a * k + b) := fun k => by
        show e (affinePerm a b (e.symm (e k))) = _
        rw [e.symm_apply_apply]; rfl
      refine ⟨⟨g, a, b, a.ne_zero, hg⟩, ?_⟩
      simp only [Φ, Prod.mk.injEq]
      refine ⟨Units.ext ?_, ?_⟩
      · simp only [Units.val_mk0]; exact coef_eq e hg
      · rw [hg]; simp
  rw [Nat.card_eq_of_bijective Φ hΦ, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units,
    Nat.card_zmod, mul_comm]

theorem index_affineSub [Fintype X] [DecidableEq X] :
    (affineSub e).index = (n - 2).factorial := by
  have hn : n.Prime := Fact.out
  have hX : Fintype.card X = n := by rw [← Fintype.card_congr e, ZMod.card]
  have h := (affineSub e).index_mul_card
  rw [card_affineSub, Nat.card_perm, Nat.card_eq_fintype_card, hX] at h
  have h2 := hn.two_le
  have hfac : n.factorial = (n - 2).factorial * (n * (n - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp [Nat.factorial_succ]; ring
  rw [hfac] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hn.pos (by omega)) h

/-- Renumbering the letters by `τ` conjugates the affine group by `τ`. -/
theorem mem_affineSub_trans (τ g : Perm X) :
    g ∈ affineSub (e.trans τ) ↔ τ⁻¹ * g * τ ∈ affineSub e := by
  constructor
  · rintro ⟨a, b, ha, h⟩
    refine ⟨a, b, ha, fun k => ?_⟩
    have := h k
    simp only [Equiv.trans_apply] at this
    simp [Perm.mul_apply, this]
  · rintro ⟨a, b, ha, h⟩
    refine ⟨a, b, ha, fun k => ?_⟩
    have := congrArg τ (h k)
    simpa [Perm.mul_apply] using this

end affineGroup

/-! ### Preliminaries: the cyclic group `x_k ↦ x_{k+c}` of `ZMod n` and its normalizer -/

section translations
variable [Fact n.Prime]

theorem addRight_one_pow (m : ℕ) :
    (Equiv.addRight (1 : ZMod n)) ^ m = Equiv.addRight (m : ZMod n) := by
  induction m with
  | zero => ext; simp
  | succ m ih =>
    rw [pow_succ', ih]; ext x; simp [add_assoc]

theorem mem_zpowers_addRight {h : Perm (ZMod n)} :
    h ∈ Subgroup.zpowers (Equiv.addRight (1 : ZMod n)) ↔ ∃ c, h = Equiv.addRight c := by
  constructor
  · intro hh
    rw [← mem_powers_iff_mem_zpowers] at hh
    obtain ⟨m, rfl⟩ := hh
    exact ⟨m, addRight_one_pow m⟩
  · rintro ⟨c, rfl⟩
    rw [← mem_powers_iff_mem_zpowers]
    exact ⟨c.val, show Equiv.addRight 1 ^ c.val = _ by
      rw [addRight_one_pow, ZMod.natCast_zmod_val]⟩

theorem conj_addRight {g : Perm (ZMod n)} {a b : ZMod n} (hg : ∀ k, g k = a * k + b)
    (c : ZMod n) : g * Equiv.addRight c * g⁻¹ = Equiv.addRight (a * c) := by
  ext x
  have hx := hg (g⁻¹ x)
  rw [← Perm.mul_apply g g⁻¹, mul_inv_cancel, Perm.one_apply] at hx
  simp only [Perm.mul_apply, Equiv.coe_addRight, hg]
  linear_combination -hx

end translations

/-! ### Preliminaries: the field side -/

section field
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- An irreducible polynomial of prime degree `n` stays irreducible over any finite extension
(inside an algebraically closed field) whose degree is not divisible by `n`. -/
theorem irreducible_map_of_not_dvd [IsAlgClosed Ω] {p : K[X]} (hp : Irreducible p)
    (hn : p.natDegree.Prime) (L : IntermediateField K Ω)
    (hL : ¬ p.natDegree ∣ Module.finrank K L) : Irreducible (p.map (algebraMap K L)) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p
    (by rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast hn.ne_zero)
  have hαK : IsIntegral K α := (IsAlgebraic.isIntegral ⟨p, hp.ne_zero, hα⟩)
  have hαL : IsIntegral L α := hαK.tower_top
  set E := IntermediateField.adjoin L {α}
  have hmap0 : p.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hp.ne_zero
  have hmin : minpoly L α ∣ p.map (algebraMap K L) :=
    minpoly.dvd L α (by rw [aeval_map_algebraMap]; exact hα)
  have hdeg_le : (minpoly L α).natDegree ≤ p.natDegree := by
    have := natDegree_le_of_dvd hmin hmap0; rwa [natDegree_map] at this
  have hfinE : Module.finrank L E = (minpoly L α).natDegree := IntermediateField.adjoin.finrank hαL
  have : Module.Free L E := Module.Free.of_divisionRing L E
  have htower : Module.finrank K L * Module.finrank L E = Module.finrank K E :=
    Module.finrank_mul_finrank K L E
  have hKα : Module.finrank K K⟮α⟯ = p.natDegree := by
    rw [IntermediateField.adjoin.finrank hαK, ← minpoly.eq_of_irreducible hp hα,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hp.ne_zero))]
  have hle : K⟮α⟯ ≤ E.restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self L α
  have hdvd : p.natDegree ∣ Module.finrank K E := by
    have := IntermediateField.finrank_dvd_of_le_right hle
    rw [hKα] at this
    exact this
  rw [← htower, hfinE] at hdvd
  have hd : p.natDegree ∣ (minpoly L α).natDegree := (hn.dvd_mul.1 hdvd).resolve_left hL
  have hpos := minpoly.natDegree_pos hαL
  have heq : (minpoly L α).natDegree = p.natDegree :=
    le_antisymm hdeg_le (Nat.le_of_dvd hpos hd)
  have := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hαL) hmin
    (by rw [natDegree_map, heq])
  rw [this, irreducible_isUnit_mul (isUnit_C.2 (isUnit_iff_ne_zero.2
    (leadingCoeff_ne_zero.2 hmap0)))]
  exact minpoly.irreducible hαL

/-- The group of an irreducible equation acts transitively on its roots. -/
theorem groupe_transitive {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) : ∀ x y : p.rootSet Ω, ∃ g ∈ groupe p Ω, g x = y := by
  have := Gal.galAction_isPretransitive p Ω hp
  intro x y
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq p.Gal x y
  exact ⟨Gal.galActionHom p Ω σ, ⟨σ, rfl⟩, hσ⟩

theorem card_rootSet_eq [CharZero K] {p : K[X]} [h : Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) : Fintype.card (p.rootSet Ω) = p.natDegree :=
  card_rootSet_eq_natDegree hp.separable h.out

theorem isSolvable_groupe_iff {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] :
    Group.IsSolvable (groupe p Ω) ↔ Group.IsSolvable p.Gal := by
  unfold groupe
  constructor
  · intro h
    exact Group.isSolvable_of_isSolvable_injective (f := (Gal.galActionHom p Ω).rangeRestrict)
      (MonoidHom.rangeRestrict_injective_iff.2 (Gal.galActionHom_injective p Ω))
  · intro h
    exact Group.isSolvable_of_surjective (Gal.galActionHom p Ω).rangeRestrict_surjective

/-- Solvable group ⇒ solvable by radicals (via `GaloisOeuvres.mem_solvableByRad_of_isSolvable`). -/
theorem soluble_of_isSolvable_gal [CharZero K] [IsAlgClosed Ω] {p : K[X]} (hp : Irreducible p)
    (h : Group.IsSolvable p.Gal) : SolubleParRadicaux p Ω := by
  intro x hx
  have hx' : aeval x p = 0 := (mem_rootSet.1 hx).2
  have hint : IsIntegral K x := IsAlgebraic.isIntegral ⟨p, hp.ne_zero, hx'⟩
  apply mem_solvableByRad_of_isSolvable hint
  exact Group.isSolvable_of_surjective
    (Gal.restrictDvd_surjective (minpoly.dvd K x hx') hp.ne_zero)

/-- Solvable by radicals ⇒ solvable group (mathlib's Abel–Ruffini direction). -/
theorem isSolvable_gal_of_soluble [CharZero K] {p : K[X]}
    [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) (hpos : 0 < p.natDegree) (h : SolubleParRadicaux p Ω) :
    Group.IsSolvable p.Gal := by
  have : Nonempty (p.rootSet Ω) :=
    Fintype.card_pos_iff.1 (by rw [card_rootSet_eq hp]; exact hpos)
  obtain ⟨⟨x, hx⟩⟩ := this
  exact isSolvable_gal_of_irreducible (h x hx) hp (mem_rootSet.1 hx).2

theorem galActionHom_aux {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (σ : p.Gal)
    (r : p.rootSet p.SplittingField) :
    Gal.galActionHom p Ω σ (Gal.rootsEquivRootsAux p Ω r) =
      Gal.rootsEquivRootsAux p Ω (σ • r) := by
  change Gal.rootsEquivRootsAux p Ω (σ • (Gal.rootsEquivRootsAux p Ω).symm
    (Gal.rootsEquivRootsAux p Ω r)) = _
  rw [Equiv.symm_apply_apply]

theorem coe_rootsEquivRootsAux {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)]
    (r : p.rootSet p.SplittingField) :
    (Gal.rootsEquivRootsAux p Ω r : Ω) = IsScalarTower.toAlgHom K p.SplittingField Ω r := rfl

theorem coe_smul_root {p : K[X]} (σ : p.Gal) (r : p.rootSet p.SplittingField) :
    ((σ • r : p.rootSet p.SplittingField) : p.SplittingField) = σ r := rfl

theorem fixes_adjoin {L : Type*} [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) {S : Set L}
    (hS : ∀ s ∈ S, σ s = s) {y : L} (hy : y ∈ IntermediateField.adjoin K S) : σ y = y := by
  have hle : IntermediateField.adjoin K S ≤
      IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) s :=
      Subgroup.zpowers_le.2 (by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hS s hs)
    have := this hf
    rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hy) σ (Subgroup.mem_zpowers σ)

/-- **Adjoining two roots** (Prop. IV applied to two roots): all roots are rational functions of
any two of them iff no element of the group other than the identity fixes two roots. -/
theorem rationnellesDeDeux_iff [CharZero K] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) :
    RationnellesDeDeux p Ω ↔
      ∀ g ∈ groupe p Ω, ∀ a b : p.rootSet Ω, a ≠ b → g a = a → g b = b → g = 1 := by
  have : IsGalois K p.SplittingField := IsGalois.of_separable_splitting_field hp.separable
  set R := Gal.rootsEquivRootsAux p Ω
  set ψ := IsScalarTower.toAlgHom K p.SplittingField Ω
  have hmap : ∀ a' b' : p.rootSet p.SplittingField,
      (IntermediateField.adjoin K ({a'.1, b'.1} : Set p.SplittingField)).map ψ =
        IntermediateField.adjoin K ({(R a').1, (R b').1} : Set Ω) := by
    intro a' b'
    rw [IntermediateField.adjoin_map, Set.image_pair]; rfl
  constructor
  · rintro h _ ⟨σ, rfl⟩ a b hab ha hb
    obtain ⟨a', rfl⟩ := R.surjective a
    obtain ⟨b', rfl⟩ := R.surjective b
    rw [galActionHom_aux] at ha hb
    have ha' : σ (a' : p.SplittingField) = a' := congrArg Subtype.val (R.injective ha)
    have hb' : σ (b' : p.SplittingField) = b' := congrArg Subtype.val (R.injective hb)
    ext r
    obtain ⟨r', rfl⟩ := R.surjective r
    rw [galActionHom_aux]
    show ((R (σ • r')) : Ω) = (R r' : Ω)
    rw [coe_rootsEquivRootsAux, coe_rootsEquivRootsAux, coe_smul_root]
    congr 1
    have hr := h _ (R a').2 _ (R b').2 (fun e => hab (Subtype.ext e)) _ (R r').2
    rw [← hmap] at hr
    obtain ⟨y, hy, hyr⟩ := hr
    have : y = r' := by
      apply ψ.toRingHom.injective
      exact hyr.trans (coe_rootsEquivRootsAux r')
    subst this
    refine fixes_adjoin σ ?_ hy
    rintro s (rfl | rfl)
    · exact ha'
    · exact hb'
  · intro h a ha b hb hab x hx
    set a' := R.symm ⟨a, ha⟩
    set b' := R.symm ⟨b, hb⟩
    set x' := R.symm ⟨x, hx⟩
    set F := IntermediateField.adjoin K ({a'.1, b'.1} : Set p.SplittingField)
    have hx' : (x' : p.SplittingField) ∈ F := by
      rw [← IsGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      intro σ' hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      let σ : p.Gal := σ'
      have hfix : ∀ c' : p.rootSet p.SplittingField, (c' : p.SplittingField) ∈ F →
          Gal.galActionHom p Ω σ (R c') = R c' := by
        intro c' hc
        rw [galActionHom_aux]; congr 1; apply Subtype.ext
        rw [coe_smul_root]; exact hσ _ hc
      have h1 := h _ ⟨σ, rfl⟩ (R a') (R b') (by simpa [a', b'] using hab)
        (hfix a' (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)))
        (hfix b' (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)))
      have h2 := congrArg (fun g : Equiv.Perm (p.rootSet Ω) => g (R x')) h1
      simp only [Equiv.Perm.one_apply] at h2
      rw [galActionHom_aux] at h2
      show σ x'.1 = x'.1
      rw [← coe_smul_root, R.injective h2]
    have hmem := (IntermediateField.mem_map F (f := ψ)).2 ⟨_, hx', rfl⟩
    have e1 : ((R a' : p.rootSet Ω) : Ω) = a := by simp [a']
    have e2 : ((R b' : p.rootSet Ω) : Ω) = b := by simp [b']
    have e3 : ψ x'.1 = x :=
      (coe_rootsEquivRootsAux x').symm.trans (congrArg Subtype.val (R.apply_symm_apply ⟨x, hx⟩))
    rw [hmap, e1, e2, e3] at hmem
    exact hmem

/-- Every element of the splitting field invariant under the elements of the group lying in `H` is
rational iff the group is contained in `H` (Galois correspondence). -/
theorem fixed_criterion [CharZero K] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) (H : Subgroup (Equiv.Perm (p.rootSet Ω))) :
    (∀ y : p.SplittingField, (∀ σ : p.Gal, Gal.galActionHom p Ω σ ∈ H → σ y = y) →
      y ∈ (⊥ : IntermediateField K p.SplittingField)) ↔ groupe p Ω ≤ H := by
  have : IsGalois K p.SplittingField := IsGalois.of_separable_splitting_field hp.separable
  constructor
  · intro h
    set H' := H.comap (Gal.galActionHom p Ω)
    have hbot : IntermediateField.fixedField H' = ⊥ := by
      refine le_antisymm (fun y hy => h y fun σ hσ => ?_) bot_le
      exact (IntermediateField.mem_fixedField_iff _ _).1 hy σ hσ
    have htop : H' = ⊤ := by
      rw [← IntermediateField.fixingSubgroup_fixedField H', hbot,
        IntermediateField.fixingSubgroup_bot]
      rfl
    rintro _ ⟨σ, rfl⟩
    have : σ ∈ H' := htop ▸ Subgroup.mem_top σ
    exact this
  · intro h y hy
    rw [IsGalois.mem_bot_iff_fixed]
    exact fun σ => hy σ (h ⟨σ, rfl⟩)

/-- Necessity in Prop. VII, field form. -/
theorem affine_of_soluble [CharZero K] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) (hn : p.natDegree.Prime) (hsol : SolubleParRadicaux p Ω) :
    ∃ e : ZMod p.natDegree ≃ p.rootSet Ω, ∀ σ ∈ groupe p Ω,
      ∃ a b : ZMod p.natDegree, a ≠ 0 ∧ ∀ k, σ (e k) = e (a * k + b) :=
  affine_of_isSolvable hn (card_rootSet_eq hp) (groupe p Ω) (groupe_transitive hp)
    (isSolvable_groupe_iff.2 (isSolvable_gal_of_soluble hp hn.pos hsol))

/-- Sufficiency in Prop. VII, field form. -/
theorem soluble_of_affine [CharZero K] [IsAlgClosed Ω] {p : K[X]}
    [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p) (hn : p.natDegree.Prime)
    (e : ZMod p.natDegree ≃ p.rootSet Ω)
    (he : ∀ σ ∈ groupe p Ω, ∃ a b : ZMod p.natDegree, a ≠ 0 ∧ ∀ k, σ (e k) = e (a * k + b)) :
    SolubleParRadicaux p Ω := by
  have : Fact p.natDegree.Prime := ⟨hn⟩
  exact soluble_of_isSolvable_gal hp
    (isSolvable_groupe_iff.1 (isSolvable_of_le_affineSub e (fun σ hσ => he σ hσ)))

end field


/-! ### Preliminaries: functions of the roots invariant under the substitutions `x_k, x_{ak+b}` -/

section invariants
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- A value `φ(x₀, …, x_{n-1})` of a polynomial function of the roots is rational iff every element
of the group of the equation leaves it unchanged (Galois correspondence in the splitting field). -/
theorem aeval_mem_bot_iff [CharZero K] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) {ι : Type*} (u : ι → p.rootSet Ω) (φ : MvPolynomial ι K) :
    MvPolynomial.aeval (fun i => (u i : Ω)) φ ∈ (⊥ : IntermediateField K Ω) ↔
      ∀ σ : p.Gal, MvPolynomial.aeval (fun i => (Gal.galActionHom p Ω σ (u i) : Ω)) φ =
        MvPolynomial.aeval (fun i => (u i : Ω)) φ := by
  have : IsGalois K p.SplittingField := IsGalois.of_separable_splitting_field hp.separable
  set R := Gal.rootsEquivRootsAux p Ω
  set ψ := IsScalarTower.toAlgHom K p.SplittingField Ω
  set z := MvPolynomial.aeval (fun i => ((R.symm (u i) : p.rootSet p.SplittingField) :
    p.SplittingField)) φ
  have h1 : MvPolynomial.aeval (fun i => (u i : Ω)) φ = ψ z := by
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun f => MvPolynomial.aeval f φ) (funext fun i => ?_)
    rw [← coe_rootsEquivRootsAux, Equiv.apply_symm_apply]
  have h2 : ∀ σ : p.SplittingField ≃ₐ[K] p.SplittingField,
      MvPolynomial.aeval (fun i => (Gal.galActionHom p Ω σ (u i) : Ω)) φ = ψ (σ z) := by
    intro σ
    have : (σ z) = MvPolynomial.aeval (fun i => σ ((R.symm (u i) : p.rootSet p.SplittingField) :
        p.SplittingField)) φ := MvPolynomial.comp_aeval_apply
          (f := fun i => ((R.symm (u i) : p.rootSet p.SplittingField) : p.SplittingField))
          σ.toAlgHom φ
    rw [this, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun f => MvPolynomial.aeval f φ) (funext fun i => ?_)
    have h := galActionHom_aux (Ω := Ω) (σ : p.Gal) (R.symm (u i))
    rw [R.apply_symm_apply] at h
    rw [h, coe_rootsEquivRootsAux]
    rfl
  have hψ : ∀ w : p.SplittingField, ψ w ∈ (⊥ : IntermediateField K Ω) ↔
      w ∈ (⊥ : IntermediateField K p.SplittingField) := by
    intro w
    simp only [IntermediateField.mem_bot, Set.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, (ψ : p.SplittingField →+* Ω).injective ?_⟩
      change ψ (algebraMap K p.SplittingField c) = ψ w
      rw [ψ.commutes, hc]
    · rintro ⟨c, rfl⟩
      exact ⟨c, (ψ.commutes c).symm⟩
  rw [h1, hψ, IsGalois.mem_bot_iff_fixed]
  constructor
  · intro h σ
    rw [h2 σ, h σ]
  · intro h σ
    have := h σ
    rw [h2 σ] at this
    exact (ψ : p.SplittingField →+* Ω).injective this

variable [Fact n.Prime]

/-- The finite set of the maps `k ↦ a k + b`, `a ≠ 0`, of `ZMod n`. -/
noncomputable def affFin : Finset (ZMod n → ZMod n) :=
  (Finset.univ.filter fun ab : ZMod n × ZMod n => ab.1 ≠ 0).image fun ab k => ab.1 * k + ab.2

theorem mem_affFin {f : ZMod n → ZMod n} :
    f ∈ affFin ↔ ∃ a b : ZMod n, a ≠ 0 ∧ f = fun k => a * k + b := by
  simp only [affFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨a, b, ha, h⟩ => ⟨a, b, ha, h.symm⟩, fun ⟨a, b, ha, h⟩ => ⟨a, b, ha, h.symm⟩⟩

theorem id_mem_affFin : (id : ZMod n → ZMod n) ∈ affFin :=
  mem_affFin.2 ⟨1, 0, one_ne_zero, by funext k; simp⟩

theorem image_comp_affFin {a b : ZMod n} (ha : a ≠ 0) :
    affFin.image (fun f => (fun k => a * k + b) ∘ f) = affFin := by
  have hinj : Function.Injective (fun f : ZMod n → ZMod n => (fun k => a * k + b) ∘ f) := by
    intro f g h
    funext k
    have := congrFun h k
    simp only [Function.comp_apply, add_left_inj] at this
    exact mul_left_cancel₀ ha this
  apply Finset.eq_of_subset_of_card_le
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨c, d, hc, rfl⟩ := mem_affFin.1 hg
    exact mem_affFin.2 ⟨a * c, a * d + b, mul_ne_zero ha hc, by funext k; simp; ring⟩
  · rw [Finset.card_image_of_injective _ hinj]

/-- The linear form `ℓ_t = ∑ t^k x_k`. -/
noncomputable def formeLin (t : K) : MvPolynomial (ZMod n) K :=
  ∑ k : ZMod n, MvPolynomial.C (t ^ k.val) * MvPolynomial.X k

/-- The function `θ_{t,X} = ∏ (X − ℓ_t(x_{ak+b}))`, the product over the `n (n − 1)` substitutions
`x_k, x_{ak+b}` of the values of the linear form `ℓ_t`: it is invariant under these substitutions,
and plays the role of Galois's `(X₁ − X)(X_a − X)(X_{a²} − X) …`. -/
noncomputable def fonctionResolvante (t X₀ : K) : MvPolynomial (ZMod n) K :=
  ∏ f ∈ affFin, (MvPolynomial.C X₀ - MvPolynomial.rename f (formeLin t))

theorem fonctionResolvante_invariante (t X₀ : K) {a b : ZMod n} (ha : a ≠ 0) :
    MvPolynomial.rename (fun k => a * k + b) (fonctionResolvante t X₀) =
      fonctionResolvante t X₀ := by
  unfold fonctionResolvante
  rw [map_prod]
  simp only [map_sub, MvPolynomial.rename_C, MvPolynomial.rename_rename]
  conv_rhs => rw [← image_comp_affFin (b := b) ha]
  rw [Finset.prod_image]
  intro f _ g _ h
  funext k
  have := congrFun h k
  simp only [Function.comp_apply, add_left_inj] at this
  exact mul_left_cancel₀ ha this

/-- The value of `ℓ_t` at `y`. -/
noncomputable def valLin (t : K) (y : ZMod n → Ω) : Ω := MvPolynomial.aeval y (formeLin t)

theorem valLin_eq (t : K) (y : ZMod n → Ω) :
      valLin t y = ∑ k : ZMod n, algebraMap K Ω t ^ k.val * y k := by
  simp [valLin, formeLin, map_sum]

/-- `∏ (Y − ℓ_t(y ∘ f))` over the substitutions `f`, a polynomial in `Y`. -/
noncomputable def polRes (t : K) (y : ZMod n → Ω) : Polynomial Ω :=
  ∏ f ∈ affFin, (Polynomial.X - Polynomial.C (valLin t (y ∘ f)))

theorem eval_polRes (t X₀ : K) (y : ZMod n → Ω) :
    (polRes t y).eval (algebraMap K Ω X₀) = MvPolynomial.aeval y (fonctionResolvante t X₀) := by
  unfold polRes fonctionResolvante
  rw [eval_prod, map_prod]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [eval_sub, eval_X, eval_C, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_rename]
  rfl

/-- Over an infinite field, finitely many nonzero polynomials have a common non-root in `K`. -/
theorem exists_eval_ne_zero [Infinite K] (s : Finset (Polynomial Ω)) (hs : ∀ P ∈ s, P ≠ 0) :
    ∃ t : K, ∀ P ∈ s, P.eval (algebraMap K Ω t) ≠ 0 := by
  by_contra h
  push Not at h
  have hE : ∏ P ∈ s, P ≠ 0 := Finset.prod_ne_zero_iff.2 hs
  apply hE
  apply eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (algebraMap K Ω).injective)
  rintro _ ⟨t, rfl⟩
  obtain ⟨P, hP, h0⟩ := h t
  simp only [IsRoot.def, eval_prod]
  exact Finset.prod_eq_zero hP h0

/-- For distinct roots `x_k`, a suitable `t ∈ K` makes the values `ℓ_t(x ∘ f)` distinct for distinct
maps `f`. -/
theorem exists_valLin_injective [Infinite K] {x : ZMod n → Ω} (hx : Function.Injective x) :
    ∃ t : K, ∀ f g : ZMod n → ZMod n, f ≠ g → valLin t (x ∘ f) ≠ valLin t (x ∘ g) := by
  classical
  let D : (ZMod n → ZMod n) × (ZMod n → ZMod n) → Polynomial Ω := fun fg =>
    ∑ k : ZMod n, C (x (fg.1 k) - x (fg.2 k)) * X ^ k.val
  have hD : ∀ f g : ZMod n → ZMod n, ∀ t : K,
      (D (f, g)).eval (algebraMap K Ω t) = valLin t (x ∘ f) - valLin t (x ∘ g) := by
    intro f g t
    simp only [D, valLin_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      Function.comp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hD0 : ∀ f g : ZMod n → ZMod n, f ≠ g → D (f, g) ≠ 0 := by
    intro f g hfg h
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hfg
    have := congrArg (fun P => P.coeff k₀.val) h
    simp only [D, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single k₀ (fun k _ hk => by
      simp [show k₀.val ≠ k.val from fun e => hk (ZMod.val_injective n e).symm]) (by simp)] at this
    simp only [↓reduceIte] at this
    exact hk₀ (hx (sub_eq_zero.1 this))
  obtain ⟨t, ht⟩ := exists_eval_ne_zero (K := K)
    ((Finset.univ.filter fun fg : (ZMod n → ZMod n) × (ZMod n → ZMod n) => fg.1 ≠ fg.2).image D)
    (by
      intro P hP
      obtain ⟨⟨f, g⟩, hfg, rfl⟩ := Finset.mem_image.1 hP
      exact hD0 f g (Finset.mem_filter.1 hfg).2)
  refine ⟨t, fun f g hfg h => ?_⟩
  have := ht (D (f, g)) (Finset.mem_image.2 ⟨(f, g), by simp [hfg], rfl⟩)
  rw [hD, h, sub_self] at this
  exact this rfl

/-- For a given `t`, a suitable `X₀ ∈ K` separates the distinct polynomials `polRes t (x ∘ f)`. -/
theorem exists_sep_X [Infinite K] (t : K) (x : ZMod n → Ω) :
    ∃ X₀ : K, ∀ f g : ZMod n → ZMod n, polRes t (x ∘ f) ≠ polRes t (x ∘ g) →
      (polRes t (x ∘ f)).eval (algebraMap K Ω X₀) ≠ (polRes t (x ∘ g)).eval (algebraMap K Ω X₀) := by
  classical
  obtain ⟨X₀, hX₀⟩ := exists_eval_ne_zero (K := K)
    (((Finset.univ : Finset ((ZMod n → ZMod n) × (ZMod n → ZMod n))).filter fun fg =>
      polRes t (x ∘ fg.1) ≠ polRes t (x ∘ fg.2)).image fun fg =>
        polRes t (x ∘ fg.1) - polRes t (x ∘ fg.2))
    (by
      intro P hP
      obtain ⟨⟨f, g⟩, hfg, rfl⟩ := Finset.mem_image.1 hP
      exact sub_ne_zero.2 (Finset.mem_filter.1 hfg).2)
  refine ⟨X₀, fun f g hfg h => ?_⟩
  have := hX₀ _ (Finset.mem_image.2 ⟨(f, g), by simp [hfg], rfl⟩)
  rw [eval_sub, h, sub_self] at this
  exact this rfl

/-- For a separating `t`, equal polynomials `polRes t (x ∘ π) = polRes t (x ∘ π')` force
`π' = π ∘ f` for a substitution `f : k ↦ ak + b`. -/
theorem eq_comp_of_polRes_eq {t : K} {x : ZMod n → Ω}
    (ht : ∀ f g : ZMod n → ZMod n, f ≠ g → valLin t (x ∘ f) ≠ valLin t (x ∘ g))
    {π π' : ZMod n → ZMod n} (h : polRes t (x ∘ π) = polRes t (x ∘ π')) :
    ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, π' k = π (a * k + b) := by
  have h0 : (polRes t (x ∘ π')).eval (valLin t (x ∘ π')) = 0 := by
    rw [polRes, eval_prod]
    exact Finset.prod_eq_zero id_mem_affFin (by simp)
  rw [← h, polRes, eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨f, hf, hf0⟩ := h0
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hf0
  have : π' = π ∘ f := by
    by_contra hne
    exact ht _ _ hne hf0
  obtain ⟨a, b, ha, rfl⟩ := mem_affFin.1 hf
  exact ⟨a, b, ha, fun k => by rw [this]; rfl⟩

/-- If `G ≤ AGL` for the numbering `e`, every polynomial function of the roots invariant under the
substitutions `x_k, x_{ak+b}` has a rational value. -/
theorem aeval_mem_bot_of_affine [CharZero K] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)]
    (hp : Irreducible p) [Fact p.natDegree.Prime] (e : ZMod p.natDegree ≃ p.rootSet Ω)
    (he : ∀ σ ∈ groupe p Ω, ∃ a b : ZMod p.natDegree, a ≠ 0 ∧ ∀ k, σ (e k) = e (a * k + b))
    (φ : MvPolynomial (ZMod p.natDegree) K)
    (hφ : ∀ a b : ZMod p.natDegree, a ≠ 0 → MvPolynomial.rename (fun k => a * k + b) φ = φ) :
    MvPolynomial.aeval (fun k => (e k : Ω)) φ ∈ (⊥ : IntermediateField K Ω) := by
  rw [aeval_mem_bot_iff hp e φ]
  intro σ
  obtain ⟨a, b, ha, hab⟩ := he _ ⟨σ, rfl⟩
  conv_rhs => rw [← hφ a b ha, MvPolynomial.aeval_rename]
  refine congrArg (fun f => MvPolynomial.aeval f φ) (funext fun k => ?_)
  simp [hab]

/-- Conversely, if every invariant function has a rational value, then the group consists of
substitutions `x_k, x_{ak+b}`. Only the functions `θ_{t,X}` are needed. -/
theorem affine_of_resolvante_mem_bot [CharZero K] {p : K[X]}
    [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p) [Fact p.natDegree.Prime]
    (e₀ : ZMod p.natDegree ≃ p.rootSet Ω)
    (h : ∀ t X₀ : K, ∃ π : Perm (ZMod p.natDegree),
      MvPolynomial.aeval (fun k => (e₀ (π k) : Ω)) (fonctionResolvante t X₀) ∈
        (⊥ : IntermediateField K Ω)) :
    ∃ π : Perm (ZMod p.natDegree), ∀ σ ∈ groupe p Ω, ∃ a b : ZMod p.natDegree, a ≠ 0 ∧
      ∀ k, σ (e₀ (π k)) = e₀ (π (a * k + b)) := by
  set x : ZMod p.natDegree → Ω := fun k => (e₀ k : Ω)
  have hx : Function.Injective x := fun i j hij => e₀.injective (Subtype.ext hij)
  obtain ⟨t, ht⟩ := exists_valLin_injective (K := K) hx
  obtain ⟨X₀, hX₀⟩ := exists_sep_X t x
  obtain ⟨π, hπ⟩ := h t X₀
  refine ⟨π, ?_⟩
  rintro _ ⟨σ, rfl⟩
  have h1 := (aeval_mem_bot_iff hp (fun k => e₀ (π k)) _).1 hπ σ
  set τ : ZMod p.natDegree → ZMod p.natDegree := fun k => e₀.symm (Gal.galActionHom p Ω σ (e₀ k))
  have h2 : (fun k => (Gal.galActionHom p Ω σ (e₀ (π k)) : Ω)) = x ∘ (τ ∘ π) := by
    funext k; simp [x, τ]
  rw [h2, ← eval_polRes, ← eval_polRes] at h1
  have h3 : polRes t (x ∘ π) = polRes t (x ∘ (τ ∘ π)) := by
    by_contra hne
    exact hX₀ _ _ hne h1.symm
  obtain ⟨a, b, ha, hab⟩ := eq_comp_of_polRes_eq ht h3
  refine ⟨a, b, ha, fun k => ?_⟩
  have := congrArg e₀ (hab k)
  simpa [τ] using this

end invariants

/-! ### Preliminaries: Galois's auxiliary equation -/

section auxiliaire
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Fact n.Prime]

theorem rename_affine_fonctionResolvante (t X₀ : K) {h : Perm (ZMod n)}
    (hh : h ∈ affineSub (Equiv.refl (ZMod n))) :
    MvPolynomial.rename ⇑h (fonctionResolvante t X₀) = fonctionResolvante t X₀ := by
  obtain ⟨a, b, ha, hab⟩ := hh
  have : (⇑h) = fun k => a * k + b := funext hab
  rw [this]
  exact fonctionResolvante_invariante t X₀ ha

/-- The transform of `θ_{t,X}` by a permutation `π` depends only on the coset `π · AGL(1, n)`. -/
theorem rename_out_fonctionResolvante (t X₀ : K) (π : Perm (ZMod n)) :
    MvPolynomial.rename
        ⇑(QuotientGroup.mk π : Perm (ZMod n) ⧸ affineSub (Equiv.refl (ZMod n))).out
        (fonctionResolvante t X₀) =
      MvPolynomial.rename ⇑π (fonctionResolvante t X₀) := by
  obtain ⟨⟨h, hh⟩, he⟩ := QuotientGroup.mk_out_eq_mul (affineSub (Equiv.refl (ZMod n))) π
  rw [he, Perm.coe_mul, ← MvPolynomial.rename_rename, rename_affine_fonctionResolvante t X₀ hh]

open Classical in
/-- **Galois's auxiliary equation** `∏ (Y − θ_{t,X}(x_{π 0}, …, x_{π (n-1)}))`, one factor for each
of the `(n − 2)!` cosets `π · AGL(1, n)`. -/
noncomputable def equationAuxiliaire (t X₀ : K) (y : ZMod n → Ω) : Polynomial Ω :=
  ∏ c : Perm (ZMod n) ⧸ affineSub (Equiv.refl (ZMod n)),
    (Polynomial.X - Polynomial.C (MvPolynomial.aeval (y ∘ ⇑c.out) (fonctionResolvante t X₀)))

/-- Its roots are the values of `θ_{t,X}` at the permuted roots. -/
theorem isRoot_equationAuxiliaire_iff (t X₀ : K) (y : ZMod n → Ω) (z : Ω) :
    (equationAuxiliaire t X₀ y).IsRoot z ↔
      ∃ π : Perm (ZMod n), z = MvPolynomial.aeval (y ∘ ⇑π) (fonctionResolvante t X₀) := by
  classical
  unfold equationAuxiliaire
  rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨c, -, hc⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hc
    exact ⟨c.out, hc⟩
  · rintro ⟨π, rfl⟩
    refine ⟨QuotientGroup.mk π, Finset.mem_univ _, ?_⟩
    rw [eval_sub, eval_X, eval_C, ← MvPolynomial.aeval_rename, ← MvPolynomial.aeval_rename,
      rename_out_fonctionResolvante, sub_self]

/-- Its degree is `1 · 2 · 3 ⋯ (n − 2)`. -/
theorem natDegree_equationAuxiliaire (t X₀ : K) (y : ZMod n → Ω) :
    (equationAuxiliaire t X₀ y).natDegree = (n - 2).factorial := by
  classical
  unfold equationAuxiliaire
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Subgroup.index, index_affineSub]

/-- Its coefficients are rational when the proposed equation has rational coefficients. -/
theorem coeff_equationAuxiliaire_mem_bot [CharZero K] {p : K[X]}
    [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p) [Fact p.natDegree.Prime]
    (e₀ : ZMod p.natDegree ≃ p.rootSet Ω) (t X₀ : K) (j : ℕ) :
    (equationAuxiliaire t X₀ (fun k => (e₀ k : Ω))).coeff j ∈ (⊥ : IntermediateField K Ω) := by
  classical
  set θ := fonctionResolvante (n := p.natDegree) t X₀
  set Q := Perm (ZMod p.natDegree) ⧸ affineSub (Equiv.refl (ZMod p.natDegree))
  set P : Polynomial (MvPolynomial (ZMod p.natDegree) K) :=
    ∏ c : Q, (Polynomial.X - Polynomial.C (MvPolynomial.rename ⇑c.out θ))
  set x₀ : ZMod p.natDegree → Ω := fun k => (e₀ k : Ω)
  have hmap : equationAuxiliaire t X₀ x₀ =
      P.map (MvPolynomial.aeval x₀ : MvPolynomial (ZMod p.natDegree) K →ₐ[K] Ω).toRingHom := by
    unfold equationAuxiliaire
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simp [θ, MvPolynomial.aeval_rename]
  have hinv : ∀ τ : Perm (ZMod p.natDegree),
      P.map (MvPolynomial.rename ⇑τ : MvPolynomial _ K →ₐ[K] MvPolynomial _ K).toRingHom = P := by
    intro τ
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    refine Fintype.prod_bijective (fun c : Q => τ • c) (MulAction.bijective τ) _ _ fun c => ?_
    have : τ • c = QuotientGroup.mk (τ * c.out) := by
      rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul]
    rw [this, rename_out_fonctionResolvante, Perm.coe_mul]
  rw [hmap, Polynomial.coeff_map]
  change MvPolynomial.aeval (fun k => (e₀ k : Ω)) (P.coeff j) ∈ _
  rw [aeval_mem_bot_iff hp e₀]
  intro σ
  set τ : Perm (ZMod p.natDegree) := (e₀.trans (Gal.galActionHom p Ω σ)).trans e₀.symm
  have hτ : (fun k => (Gal.galActionHom p Ω σ (e₀ k) : Ω)) = x₀ ∘ ⇑τ := by
    funext k; simp [x₀, τ]
  rw [hτ, ← MvPolynomial.aeval_rename]
  congr 1
  have := congrArg (fun P' => P'.coeff j) (hinv τ)
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this

end auxiliaire

/-! ### Preliminaries: Kummer extensions; Lagrange resolvents -/

section lagrange

/-- If `b ^ q = c` in a field `F` containing a primitive `q`-th root of unity, every `r` with
`r ^ q = c` lies in `F`. -/
theorem mem_range_of_pow_eq {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {q : ℕ} (hq : 0 < q)
    {ζ : F} (hζ : IsPrimitiveRoot ζ q) {b : F} {r : Ω} (hr : r ^ q = algebraMap F Ω (b ^ q)) :
    r ∈ (algebraMap F Ω).range := by
  have : NeZero q := ⟨hq.ne'⟩
  by_cases hb : b = 0
  · subst hb
    rw [zero_pow hq.ne', map_zero] at hr
    exact ⟨0, by rw [map_zero, eq_comm]; exact pow_eq_zero_iff hq.ne' |>.1 hr⟩
  · have hb' : algebraMap F Ω b ≠ 0 := by simpa using hb
    have h1 : (r / algebraMap F Ω b) ^ q = 1 := by
      rw [div_pow, hr, map_pow, div_self (pow_ne_zero _ hb')]
    obtain ⟨i, -, hi⟩ :=
      (hζ.map_of_injective (algebraMap F Ω).injective).eq_pow_of_pow_eq_one h1
    refine ⟨b * ζ ^ i, ?_⟩
    rw [map_mul, map_pow, hi, mul_div_cancel₀ _ hb']

/-- `α ^ k` for `k ∈ ZMod n`, well defined when `α ^ n = 1`. -/
theorem pow_val_add [NeZero n] {R : Type*} [Monoid R] {α : R} (hα : α ^ n = 1) (i j : ZMod n) :
    α ^ (i + j).val = α ^ i.val * α ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) n, pow_add, pow_mul, hα, one_pow, mul_one]

/-- Galois's resolvent `X_c = (x₀ + α x_c + α² x_{2c} + … + α^{n-1} x_{(n-1)c})^n`. -/
noncomputable def resolvanteLagrange [NeZero n] {R : Type*} [CommRing R] (α : R) (c : ZMod n) :
    MvPolynomial (ZMod n) R :=
  (∑ j : ZMod n, MvPolynomial.C (α ^ j.val) * MvPolynomial.X (j * c)) ^ n

end lagrange

/-!
## [memoire.prop6] Lemme (Proposition VI)

*(p. 46)*

> Une équation irréductible de degré premier ne peut devenir réductible par l'adjonction d'un radical dont l'indice serait autre que le degré même de l'équation.

**Lean reading.** `p : K[X]` irreducible of prime degree `n`; the "radical of index `q`" is an
`r ∈ Ω` with `r ^ q ∈ K`; "réductible" means that `p` factors over `K⟮r⟯`. As stated, the lemma is
false: `prop6_contre_exemple` takes `p = x² + x + 1` over `ℚ` (irreducible, degree 2) and adjoins a
cube root of unity `r` (`r³ = 1`, index 3 ≠ 2); then `p` has the root `r` in `ℚ⟮r⟯`. It also fails
for composite indices (adjoining a `2n`-th root `r` adjoins the `n`-th root `r²`). Galois's proof
("si `r, r', r'', …` sont les diverses valeurs du radical … `Fx` se partageât en facteurs
`f(x,r) × f(x,r') × …`, tous de même degré") tacitly assumes what holds in the setting of his
Proposition V: the index `q` is prime and the `q`-th roots of unity have been adjoined beforehand,
so that the values `r ζ^i` are conjugate and permute the factors. With exactly these hypotheses
(`q` prime, `q ≠ n`, `K` contains a primitive `q`-th root of unity) `prop6` proves the claim; the
proof is a degree count: `[K⟮r⟯ : K] ∈ {1, q}` (Kummer: `X^q - c` is irreducible or has a root in
`K`), and `p` stays irreducible over any finite extension of degree prime to `n`
(`irreducible_map_of_not_dvd`). `prop6_of_lt` shows that for an index `q < n` no roots of unity are
needed.

**Status.** proved (corrected)
-/

/-- **Prop. VI** (corrected): with the `q`-th roots of unity in `K` and `q` a prime different from
the prime degree of `p`, adjoining an element `r` with `r ^ q ∈ K` leaves `p` irreducible. -/
theorem prop6 {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {p : K[X]} (hp : Irreducible p) (hn : p.natDegree.Prime) {q : ℕ} (hq : q.Prime)
    (hqn : q ≠ p.natDegree) {ζ : K} (hζ : IsPrimitiveRoot ζ q) {r : Ω} {c : K}
    (hr : r ^ q = algebraMap K Ω c) : Irreducible (p.map (algebraMap K K⟮r⟯)) := by
  apply irreducible_map_of_not_dvd hp hn
  have : NeZero q := ⟨hq.ne_zero⟩
  by_cases hc : ∃ b : K, b ^ q = c
  · obtain ⟨b, rfl⟩ := hc
    have hmem : r ∈ (⊥ : IntermediateField K Ω) := by
      rw [IntermediateField.mem_bot]
      by_cases hb : b = 0
      · subst hb
        refine ⟨0, ?_⟩
        rw [zero_pow hq.ne_zero, map_zero] at hr
        rw [map_zero, eq_comm]; exact pow_eq_zero_iff hq.ne_zero |>.1 hr
      · have hb' : algebraMap K Ω b ≠ 0 := by simpa using hb
        have h1 : (r / algebraMap K Ω b) ^ q = 1 := by
          rw [div_pow, hr, map_pow, div_self (pow_ne_zero _ hb')]
        obtain ⟨i, -, hi⟩ :=
          (hζ.map_of_injective (algebraMap K Ω).injective).eq_pow_of_pow_eq_one h1
        refine ⟨b * ζ ^ i, ?_⟩
        rw [map_mul, map_pow, hi, mul_div_cancel₀ _ hb']
    rw [← IntermediateField.adjoin_simple_eq_bot_iff] at hmem
    rw [hmem, IntermediateField.finrank_bot]
    exact hn.not_dvd_one
  · push Not at hc
    have hirr : Irreducible (X ^ q - C c) := irreducible_X_pow_sub_C_of_prime hq hc
    have hroot : aeval r (X ^ q - C c) = 0 := by simp [hr]
    have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C c hq.ne_zero)
    have hint : IsIntegral K r := ⟨_, monic_X_pow_sub_C c hq.ne_zero, by
      rw [← aeval_def]; exact hroot⟩
    rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]
    intro h
    exact hqn ((Nat.prime_dvd_prime_iff_eq hn hq).1 h).symm

/-- **Prop. VI** for an index smaller than the degree: no roots of unity are needed. -/
theorem prop6_of_lt {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {p : K[X]} (hp : Irreducible p) (hn : p.natDegree.Prime) {q : ℕ} (hq0 : 0 < q)
    (hqn : q < p.natDegree) {r : Ω} {c : K}
    (hr : r ^ q = algebraMap K Ω c) : Irreducible (p.map (algebraMap K K⟮r⟯)) := by
  apply irreducible_map_of_not_dvd hp hn
  have hroot : aeval r (X ^ q - C c) = 0 := by simp [hr]
  have hint : IsIntegral K r := ⟨_, monic_X_pow_sub_C c hq0.ne', by
      rw [← aeval_def]; exact hroot⟩
  rw [IntermediateField.adjoin.finrank hint]
  intro h
  have h1 := Nat.le_of_dvd (minpoly.natDegree_pos hint) h
  have h2 : (minpoly K r).natDegree ≤ q := by
    have := natDegree_le_of_dvd (minpoly.dvd K r hroot) (X_pow_sub_C_ne_zero hq0 c)
    rwa [natDegree_X_pow_sub_C] at this
  omega

/-- **Prop. VI is false without roots of unity**: `x² + x + 1` is irreducible over `ℚ`, of prime
degree 2, and becomes reducible after adjoining a cube root of unity, a radical of index 3. -/
theorem prop6_contre_exemple :
    ∃ (p : ℚ[X]) (r : AlgebraicClosure ℚ) (c : ℚ), Irreducible p ∧ p.natDegree = 2 ∧
      r ^ 3 = algebraMap ℚ _ c ∧ ¬ Irreducible (p.map (algebraMap ℚ ℚ⟮r⟯)) := by
  have hirr : Irreducible (cyclotomic 3 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hdeg : (cyclotomic 3 ℚ).natDegree = 2 := by
    rw [natDegree_cyclotomic, Nat.totient_prime Nat.prime_three]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) (cyclotomic 3 ℚ)
    (by rw [degree_eq_natDegree hirr.ne_zero, hdeg]; norm_num)
  have hprim : IsPrimitiveRoot r 3 := by
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic 3 (algebraMap ℚ (AlgebraicClosure ℚ)),
      IsRoot.def, eval_map_algebraMap]
    exact hr
  refine ⟨cyclotomic 3 ℚ, r, 1, hirr, hdeg, by rw [map_one]; exact hprim.pow_eq_one, ?_⟩
  intro h
  have hroot : IsRoot ((cyclotomic 3 ℚ).map (algebraMap ℚ ℚ⟮r⟯))
      ⟨r, IntermediateField.mem_adjoin_simple_self ℚ r⟩ := by
    rw [IsRoot.def, eval_map_algebraMap]
    apply Subtype.ext
    rw [← IntermediateField.aeval_coe]
    exact hr
  have := degree_eq_one_of_irreducible_of_root h hroot
  rw [degree_map, degree_eq_natDegree hirr.ne_zero, hdeg] at this
  norm_num at this

/-!
## [memoire.prop6.premier_degre] The factors can only be of the first degree

*(p. 46)*

> Car si $r$, $r'$, $r”$, \dots\ sont les diverses valeurs du radical, et $Fx = 0$ l'équation proposée, il faudrait que $Fx$ se partageât en facteurs \[ f(x,r) × f(x,r') × \dots, \] tous de même degré, ce qui ne se peut, à moins que $f(x, r)$ ne soit du premier degré en $x$.

**Lean reading.** The claim inside Galois's proof: if adjoining the radical `r` makes `Fx = p`
reducible, its factors `f(x, r), f(x, r'), …` (conjugate under the values `r, r', …` of the
radical) have the same degree, which forces them to be of the first degree. In the corrected
setting of `prop6` (`q` prime, a primitive `q`-th root of unity in `K`, `r ^ q = c ∈ K`),
`prop6_premier_degre` proves: either `p` stays irreducible over `K⟮r⟯`, or `q = n` and every root
of `p` lies in `K⟮r⟯`, i.e. `p` splits into factors of the first degree. The proof is a degree
count instead of Galois's conjugation argument: `[K⟮r⟯ : K] = n` and `d = [K⟮r, α⟯ : K⟮r⟯] < n`;
the same field has degree `d` over `K⟮α⟯`, where `X^n − c` is irreducible or has a root (Kummer),
so `d = 1`, `r ∈ K⟮α⟯` and `K⟮r⟯ = K⟮α⟯`. Without the roots of unity the claim fails: `x³ − 2`
becomes reducible over `ℚ(∛2)` (radical of index `3 = n`) but only splits off one linear factor,
the other two roots being non-real (`prop6_premier_degre_contre_exemple`). Galois's "à moins que
`f(x, r)` ne soit du premier degré" also tacitly contains `q = n`, which the statement records.

**Status.** proved (corrected)
-/

/-- **Prop. VI, the factors are of the first degree** (with the `q`-th roots of unity in `K`): if
adjoining `r` with `r ^ q ∈ K` makes `p` reducible, then `q = n` and every root of `p` lies in
`K⟮r⟯`: `p` splits into factors of the first degree, and its group over `K⟮r⟯` is trivial. -/
theorem prop6_premier_degre {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {p : K[X]} (hp : Irreducible p) (hn : p.natDegree.Prime) {q : ℕ} (hq : q.Prime)
    {ζ : K} (hζ : IsPrimitiveRoot ζ q) {r : Ω} {c : K}
    (hr : r ^ q = algebraMap K Ω c) :
    Irreducible (p.map (algebraMap K K⟮r⟯)) ∨
      (q = p.natDegree ∧ ∀ x ∈ p.rootSet Ω, x ∈ K⟮r⟯) := by
  by_cases hirr : Irreducible (p.map (algebraMap K K⟮r⟯))
  · exact Or.inl hirr
  right
  have hqn : q = p.natDegree := by
    by_contra hqn
    exact hirr (prop6 hp hn hq hqn hζ hr)
  refine ⟨hqn, fun α hα => ?_⟩
  set L := K⟮r⟯
  have hα0 : aeval α p = 0 := (mem_rootSet.1 hα).2
  have hroot : aeval r (X ^ q - C c) = 0 := by simp [hr]
  have hrK : IsIntegral K r := ⟨_, monic_X_pow_sub_C c hq.ne_zero, by
    rw [← aeval_def]; exact hroot⟩
  have hαK : IsIntegral K α := IsAlgebraic.isIntegral ⟨p, hp.ne_zero, hα0⟩
  -- `[K⟮r⟯ : K] = n`
  have hLdvd : p.natDegree ∣ Module.finrank K L := by
    by_contra h
    exact hirr (irreducible_map_of_not_dvd hp hn L h)
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hrK
  have hLle : Module.finrank K L ≤ q := by
    rw [IntermediateField.adjoin.finrank hrK]
    have := natDegree_le_of_dvd (minpoly.dvd K r hroot) (X_pow_sub_C_ne_zero hq.pos c)
    rwa [natDegree_X_pow_sub_C] at this
  have hL : Module.finrank K L = p.natDegree :=
    le_antisymm (hqn ▸ hLle) (Nat.le_of_dvd Module.finrank_pos hLdvd)
  -- `[K⟮α⟯ : K] = n`
  have hKα : Module.finrank K K⟮α⟯ = p.natDegree := by
    rw [IntermediateField.adjoin.finrank hαK, ← minpoly.eq_of_irreducible hp hα0,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hp.ne_zero))]
  -- the degree `d` of `α` over `K⟮r⟯` is `< n`
  have hαL : IsIntegral L α := hαK.tower_top
  have hmap0 : p.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hp.ne_zero
  have hmin : minpoly L α ∣ p.map (algebraMap K L) :=
    minpoly.dvd L α (by rw [aeval_map_algebraMap]; exact hα0)
  have hd_lt : (minpoly L α).natDegree < p.natDegree := by
    have hle : (minpoly L α).natDegree ≤ p.natDegree := by
      have := natDegree_le_of_dvd hmin hmap0; rwa [natDegree_map] at this
    refine lt_of_le_of_ne hle fun heq => hirr ?_
    have := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hαL) hmin
      (by rw [natDegree_map, heq])
    rw [this, irreducible_isUnit_mul (isUnit_C.2 (isUnit_iff_ne_zero.2
      (leadingCoeff_ne_zero.2 hmap0)))]
    exact minpoly.irreducible hαL
  -- the two towers `K ⊆ K⟮r⟯ ⊆ K⟮r⟯⟮α⟯` and `K ⊆ K⟮α⟯ ⊆ K⟮α⟯⟮r⟯`
  set L' := K⟮α⟯
  have hrL' : IsIntegral L' r := hrK.tower_top
  set E := IntermediateField.adjoin L {α}
  set E' := IntermediateField.adjoin L' {r}
  have : Module.Free L E := Module.Free.of_divisionRing L E
  have : Module.Free L' E' := Module.Free.of_divisionRing L' E'
  have h1 : Module.finrank K L * Module.finrank L E = Module.finrank K E :=
    Module.finrank_mul_finrank K L E
  have h2 : Module.finrank K L' * Module.finrank L' E' = Module.finrank K E' :=
    Module.finrank_mul_finrank K L' E'
  have hEE : Module.finrank K E = Module.finrank K E' := by
    have h := IntermediateField.adjoin_simple_comm (F := K) r α
    show Module.finrank K (E.restrictScalars K) = Module.finrank K (E'.restrictScalars K)
    rw [h]
  rw [IntermediateField.adjoin.finrank hαL, hL] at h1
  rw [IntermediateField.adjoin.finrank hrL', hKα] at h2
  have hd' : (minpoly L' r).natDegree < q := by
    have := hn.pos
    rw [hqn]
    have : p.natDegree * (minpoly L' r).natDegree = p.natDegree * (minpoly L α).natDegree := by
      rw [h1, h2, hEE]
    rw [Nat.eq_of_mul_eq_mul_left hn.pos this]
    exact hd_lt
  -- hence `r ∈ K⟮α⟯`: otherwise `X^q − c` would be irreducible over `K⟮α⟯`
  have hrα : r ∈ (algebraMap L' Ω).range := by
    by_cases hc : ∃ b : L', b ^ q = algebraMap K L' c
    · obtain ⟨b, hb⟩ := hc
      have : NeZero q := ⟨hq.ne_zero⟩
      exact mem_range_of_pow_eq (b := b) hq.pos (hζ.map_of_injective (algebraMap K L').injective)
        (by rw [hb, hr, ← IsScalarTower.algebraMap_apply])
    · push Not at hc
      exfalso
      have hirr' : Irreducible (X ^ q - C (algebraMap K L' c)) :=
        irreducible_X_pow_sub_C_of_prime hq hc
      have hroot' : aeval r (X ^ q - C (algebraMap K L' c)) = 0 := by
        simp [hr, ← IsScalarTower.algebraMap_apply]
      have := minpoly.eq_of_irreducible_of_monic hirr' hroot'
        (monic_X_pow_sub_C _ hq.ne_zero)
      rw [← this, natDegree_X_pow_sub_C] at hd'
      exact lt_irrefl _ hd'
  -- `K⟮r⟯ ≤ K⟮α⟯`, both of degree `n`, so they are equal and `α ∈ K⟮r⟯`
  have : FiniteDimensional K L' := IntermediateField.adjoin.finiteDimensional hαK
  have hle : L ≤ L' := by
    rw [IntermediateField.adjoin_simple_le_iff]
    obtain ⟨y, hy⟩ := hrα
    rw [← hy]; exact y.2
  have heq : L = L' := IntermediateField.eq_of_le_of_finrank_eq hle (by rw [hL, hKα])
  rw [heq]
  exact IntermediateField.mem_adjoin_simple_self K α

/-- **Without roots of unity the factors need not be of the first degree**: `x³ − 2` is
irreducible over `ℚ`, becomes reducible over `ℚ(∛2)` (a radical of index `3`, the degree), but a
root `∛2 · (−1 + i√3)/2` is not in `ℚ(∛2) ⊆ ℝ`. -/
theorem prop6_premier_degre_contre_exemple :
    ∃ (p : ℚ[X]) (r : ℂ) (c : ℚ), Irreducible p ∧ p.natDegree = 3 ∧
      r ^ 3 = algebraMap ℚ ℂ c ∧ ¬ Irreducible (p.map (algebraMap ℚ ℚ⟮r⟯)) ∧
      ∃ x ∈ p.rootSet ℂ, x ∉ ℚ⟮r⟯ := by
  set s : ℝ := (2 : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ)
  have hs3 : s ^ 3 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
  have hs0 : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  set r : ℂ := (s : ℂ)
  have hr3 : r ^ 3 = algebraMap ℚ ℂ 2 := by
    simp only [r, map_ofNat]; exact_mod_cast hs3
  have hcube : ∀ b : ℚ, b ^ 3 ≠ 2 := by
    intro b hb
    have hbR : (b : ℝ) ^ 3 = ((2 : ℤ) : ℝ) := by exact_mod_cast hb
    by_cases hint : ∃ y : ℤ, (b : ℝ) = y
    · obtain ⟨y, hy⟩ := hint
      rw [hy] at hbR
      have hy3 : y ^ 3 = 2 := by exact_mod_cast hbR
      rcases le_or_gt y 1 with h | h
      · nlinarith [sq_nonneg y, sq_nonneg (y + 1)]
      · nlinarith [sq_nonneg y]
    · exact (irrational_nrt_of_notint_nrt 3 2 hbR hint (by norm_num)).ne_rat b rfl
  have hirr : Irreducible (X ^ 3 - C (2 : ℚ)) := irreducible_X_pow_sub_C_of_prime Nat.prime_three hcube
  have hdeg : (X ^ 3 - C (2 : ℚ)).natDegree = 3 := by rw [natDegree_X_pow_sub_C]
  have hp0 : (X ^ 3 - C (2 : ℚ)) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) 2
  refine ⟨X ^ 3 - C 2, r, 2, hirr, hdeg, hr3, ?_, ?_⟩
  · intro h
    have hroot : IsRoot ((X ^ 3 - C (2 : ℚ)).map (algebraMap ℚ ℚ⟮r⟯))
        ⟨r, IntermediateField.mem_adjoin_simple_self ℚ r⟩ := by
      rw [IsRoot.def, eval_map_algebraMap]
      apply Subtype.ext
      rw [← IntermediateField.aeval_coe]
      simp [hr3]
    have := degree_eq_one_of_irreducible_of_root h hroot
    rw [degree_map, degree_eq_natDegree hp0, hdeg] at this
    norm_num at this
  · set ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hω : ω ^ 3 = 1 := by
      apply Complex.ext
      · simp [ω, pow_succ, Complex.mul_re, Complex.mul_im]; linear_combination (3 / 8) * h3
      · simp [ω, pow_succ, Complex.mul_re, Complex.mul_im]
        linear_combination (-(Real.sqrt 3) / 8) * h3
    refine ⟨r * ω, ?_, ?_⟩
    · rw [mem_rootSet]
      refine ⟨hp0, ?_⟩
      simp only [map_sub, map_pow, aeval_X, aeval_C, mul_pow, hω, mul_one, hr3, sub_self]
    · intro hmem
      have hle : ℚ⟮r⟯ ≤ ((Complex.ofRealAm).restrictScalars ℚ).fieldRange := by
        rw [IntermediateField.adjoin_simple_le_iff]
        exact AlgHom.mem_fieldRange.2 ⟨s, rfl⟩
      obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 (hle hmem)
      have him := congrArg Complex.im hy
      simp only [AlgHom.restrictScalars_apply, Complex.ofRealAm_coe, Complex.ofReal_im, r,
        Complex.im_ofReal_mul, ω] at him
      have : 0 < s * (Real.sqrt 3 / 2) := by positivity
      linarith

/-!
## [memoire.prop6.groupe] Conclusion of Proposition VI

*(p. 46)*

> Ainsi, une équation irréductible de degré premier ne peut devenir réductible, à moins que son groupe ne se réduise à une seule permutation.

**Lean reading.** Read through Galois's Proposition III: adjoining a radical (roots of unity being
present) replaces the group of the equation by a normal subgroup, and the equation stays
irreducible exactly when that subgroup still acts transitively on the roots. The claim is thus:
a normal subgroup of a transitive group of permutations of a prime number of letters is either
trivial or transitive (`prop6_groupe`; the proof uses that a transitive group of prime degree is
primitive). `prop6_groupe_equation` applies it to the group of an irreducible equation of prime
degree. The field-theoretic translation (normal subgroups ↔ normal adjunctions) is Galois's
Proposition III, formalized elsewhere. The field form of the conclusion, under the corrected
hypotheses of `prop6` (index `q` prime, `q`-th roots of unity in `K`), is `prop6_premier_degre`
(unit `memoire.prop6.premier_degre`): if adjoining the radical `r` makes the equation reducible,
all its roots lie in `K⟮r⟯`, so its group over `K⟮r⟯` is reduced to the identity. Without the
roots of unity that form fails (`prop6_premier_degre_contre_exemple`: `x³ − 2` over `ℚ(∛2)`).

**Status.** proved (reading)
-/

/-- A normal subgroup of a transitive group of prime degree is trivial or transitive. -/
theorem prop6_groupe [Fintype X] (hn : n.Prime) (hX : Fintype.card X = n)
    {G N : Subgroup (Perm X)} (htr : ∀ x y, ∃ g ∈ G, g x = y) (hNG : N ≤ G)
    (hnorm : ∀ g ∈ G, ∀ h ∈ N, g * h * g⁻¹ ∈ N) :
    N = ⊥ ∨ ∀ x y, ∃ h ∈ N, h x = y := by
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · exact Or.inr (transitive_of_normal hn hX htr hNG hnorm hN)

/-- Applied to the group of an irreducible equation of prime degree. -/
theorem prop6_groupe_equation {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    (hn : p.natDegree.Prime) {N : Subgroup (Perm (p.rootSet Ω))} (hNG : N ≤ groupe p Ω)
    (hnorm : ∀ g ∈ groupe p Ω, ∀ h ∈ N, g * h * g⁻¹ ∈ N) :
    N = ⊥ ∨ ∀ x y, ∃ h ∈ N, h x = y :=
  prop6_groupe hn (card_rootSet_eq hp) (groupe_transitive hp) hNG hnorm

/-!
## [memoire.prop7] Problème (Proposition VII)

*(p. 46)*

> Quel est le groupe d'une équation irréductible d'un degré premier $n$, soluble par radicaux?

**Lean reading.** Galois's answer, assembled from the theorem he proves (`memoire.prop7b`) and its
converse (`memoire.prop7.reciproque`): an irreducible equation of prime degree `n` over a field of
characteristic zero is solvable by radicals iff, for a suitable numbering `x_k = e k` of its roots
by `ZMod n`, every substitution of its group has the form `x_k, x_{ak+b}`. Characteristic zero is
the project's reading of "équation" (it gives separability, so there are exactly `n` roots); `Ω`
algebraically closed is needed for the converse (to speak of `solvableByRad K Ω`). The sufficiency
direction uses `GaloisOeuvres.mem_solvableByRad_of_isSolvable` (Radicaux).

**Status.** proved
-/

/-- **Prop. VII, the answer.** Solvable by radicals iff the group consists of substitutions
`x_k, x_{ak+b}` for a suitable numbering of the roots. -/
theorem prop7 {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    (hn : p.natDegree.Prime) :
    SolubleParRadicaux p Ω ↔ ∃ e : ZMod p.natDegree ≃ p.rootSet Ω, ∀ σ ∈ groupe p Ω,
      ∃ a b : ZMod p.natDegree, a ≠ 0 ∧ ∀ k, σ (e k) = e (a * k + b) :=
  ⟨affine_of_soluble hp hn, fun ⟨e, he⟩ => soluble_of_affine hp hn e he⟩

/-!
## [memoire.prop7.avant_dernier] The last group before the identity has `n` elements

*(p. 46)*

> D'après proposition précédente, le plus petit groupe possible, avant celui qui n'a qu'une seule permutation, contiendra $n$ permutations.

**Lean reading.** Galois's chain of decompositions is the sequence `H` described in the header:
`H 0 = G` transitive, each `H (i+1)` normal in `H i` with abelian quotient (in Galois's chain the
quotients have prime order), and `H m = ⊥`. The claim: the last nontrivial group `H j` (with
`H (j+1) = ⊥`) has exactly `n` elements. Proof as Galois indicates: by Prop. VI (`prop6_groupe`)
every nontrivial `H i` is transitive; `H j` is abelian and transitive, hence regular, hence of
order `n`. We also record that it is generated by an `n`-cycle (the next unit).

**Status.** proved (reading)
-/

/-- **The penultimate group.** In Galois's chain, the last group before the identity has exactly
`n` elements and is generated by an `n`-cycle. -/
theorem prop7_avant_dernier [Fintype X] [DecidableEq X] (hn : n.Prime) (hX : Fintype.card X = n)
    (G : Subgroup (Perm X)) (htr : ∀ x y, ∃ g ∈ G, g x = y) (H : ℕ → Subgroup (Perm X))
    (h0 : H 0 = G) (hle : ∀ i, H (i + 1) ≤ H i)
    (hnorm : ∀ i, ∀ g ∈ H i, ∀ h ∈ H (i + 1), g * h * g⁻¹ ∈ H (i + 1))
    (hab : ∀ i, ∀ g ∈ H i, ∀ h ∈ H i, g * h * g⁻¹ * h⁻¹ ∈ H (i + 1)) (hbot : ∃ m, H m = ⊥) :
    ∃ j, H j ≠ ⊥ ∧ H (j + 1) = ⊥ ∧ Nat.card (H j) = n ∧
      ∃ σ : Perm X, σ.IsCycle ∧ σ.support = Finset.univ ∧ H j = Subgroup.zpowers σ := by
  obtain ⟨j, σ, hj, hσ, hj1⟩ := chain_last hn hX G htr H h0 hle hnorm hab hbot
  obtain ⟨hc, hs⟩ := support_eq_univ hn hX hσ
  refine ⟨j, ?_, hj1, by rw [hj, Nat.card_zpowers, hσ], σ, hc, hs, hj⟩
  rw [hj]
  intro hb
  have : σ = 1 := by
    have := Subgroup.mem_zpowers σ
    rwa [hb, Subgroup.mem_bot] at this
  rw [this, orderOf_one] at hσ
  exact hn.one_lt.ne hσ

/-!
## [memoire.prop7.cauchy] A group of `n` permutations of `n` letters is cyclic

*(p. 46)*

> Or, un groupe du permutations d'un nombre premier $n$ de lettres ne peut se réduire à $n$ permutations, à moins que l'une de ces permutations ne se déduise de l'autre par une substitution circulaire de l'ordre $n$. (*Voir* le Mémoire de M. Cauchy, *Journal de l'École Polytechnique*, XVIIᵉ cahier.) Ainsi, l'avant-dernier groupe sera \[ \Tag{(G)} … \] $x_{0}$, $x_{1}$, $x_{2}$, \dots, $x_{n-1}$ étant les racines.

**Lean reading.** A subgroup `P` of `Perm X`, `|X| = n` prime, with `|P| = n`, consists of the
powers of one `n`-cycle `σ` (a cycle moving all `n` letters): its permutations are deduced from
one another by the circular substitution `σ`. No transitivity is needed. The displayed table `(G)`
is the group of powers of `x_k ↦ x_{k+1}`; see the next unit.

**Status.** proved
-/

/-- A group of `n` permutations of `n` letters (`n` prime) is generated by an `n`-cycle. -/
theorem prop7_cauchy [Fintype X] [DecidableEq X] (hn : n.Prime) (hX : Fintype.card X = n)
    (P : Subgroup (Perm X)) (hP : Nat.card P = n) :
    ∃ σ : Perm X, σ.IsCycle ∧ σ.support = Finset.univ ∧ P = Subgroup.zpowers σ := by
  have hne : P ≠ ⊥ := by
    intro hb
    rw [hb, Subgroup.card_bot] at hP
    exact hn.one_lt.ne hP
  obtain ⟨⟨σ, hσP⟩, hσ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hord : orderOf σ = n := by
    have hd : orderOf σ ∣ n := by
      rw [← hP, ← Subgroup.orderOf_mk σ hσP]; exact orderOf_dvd_natCard _
    rcases hn.eq_one_or_self_of_dvd _ hd with h | h
    · exact absurd (Subtype.ext (orderOf_eq_one_iff.1 h)) hσ1
    · exact h
  obtain ⟨hc, hs⟩ := support_eq_univ hn hX hord
  refine ⟨σ, hc, hs, ?_⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hσP)
  rw [hP, Nat.card_zpowers, hord]

/-!
## [memoire.prop7.precedent] The group preceding `(G)` is made of groups with the same substitutions

*(p. 47)*

> Maintenant, le groupe qui précédera immédiatement celui-ci dans l'ordre des décompositions devra se composer d'un certain nombre de groupes ayant tous les mêmes substitutions que celui-ci.

**Lean reading.** For Galois a group of permutations is a set of arrangements of the letters, and
its *substitutions* are the `v u⁻¹` leading from one of its arrangements `u` to another `v`. The
group `H` preceding `(G) = N` in the chain decomposes (Theorem II) into the groups `g N`, `g ∈ H`,
obtained from `N` by operating a same substitution `g`; that they all have the same substitutions
as `N` (Theorem III, the roots of unity being adjoined) means exactly that `N` is normal in `H`:
`prop7_precedent` proves that `g h g⁻¹ ∈ N` for all `g ∈ H`, `h ∈ N` iff, for every `g ∈ H`, the
set of substitutions `(g v)(g u)⁻¹` (`u, v ∈ N`) of `g N` is `N`. This is why the chain of the
header is modelled with `H (i+1)` normal in `H i` (`hnorm`). The field-theoretic Theorems II–III
themselves are formalized in the files of those propositions, not here.

**Status.** proved (reading)
-/

/-- **The group preceding `(G)`.** A subgroup `N ≤ H` is normal in `H` iff `H` is made of the groups
of permutations `g N` (`g ∈ H`) all having the same substitutions as `N`: the substitutions
`v' u'⁻¹` leading from one permutation `u' = g u` of `g N` to another `v' = g v` are exactly the
elements of `N`. -/
theorem prop7_precedent {M : Type*} [Group M] (H N : Subgroup M) :
    (∀ g ∈ H, ∀ h ∈ N, g * h * g⁻¹ ∈ N) ↔
      ∀ g ∈ H, {s | ∃ u ∈ N, ∃ v ∈ N, s = (g * v) * (g * u)⁻¹} = (N : Set M) := by
  constructor
  · intro h g hg
    ext s
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      have := h g hg _ (N.mul_mem hv (N.inv_mem hu))
      simpa [mul_assoc] using this
    · intro hs
      have hg' : g⁻¹ ∈ H := H.inv_mem hg
      refine ⟨1, N.one_mem, g⁻¹ * s * g, ?_, by group⟩
      simpa using h g⁻¹ hg' s hs
  · intro h g hg n hn
    have := (h g hg).symm ▸ (show g * n * g⁻¹ ∈ {s | ∃ u ∈ N, ∃ v ∈ N, s = (g * v) * (g * u)⁻¹}
      from ⟨1, N.one_mem, n, hn, by group⟩)
    exact this

/-!
## [memoire.prop7.groupe_G] The group `(G)` consists of the substitutions `x_k, x_{k+c}`

*(p. 47)*

> Or, j'observe que ces substitutions peuvent s'exprimer ainsi (faisons, en général, $x_{n} = x_{0}$, $x_{n+1} = x_{1}$, \dots; il est clair que chacune des substitutions du groupe \Eq{(G)} s'obtient en mettant partout à la place de $x_{k}$, $x_{k+c}$, $c$ étant une constante).

**Lean reading.** Given an `n`-cycle `σ` (an element of order `n`) and a letter `x₀`, numbering
the letters `x_k = σ^k x₀` with indices in `ZMod n` (this is "`x_n = x_0`, `x_{n+1} = x_1`, …")
gives `σ : x_k ↦ x_{k+1}`, and the group `(G)` of powers of `σ` consists exactly of the
substitutions `x_k ↦ x_{k+c}`.

**Status.** proved
-/

/-- Numbering the letters along an `n`-cycle `σ`, the powers of `σ` are the substitutions
`x_k, x_{k+c}`. -/
theorem prop7_groupe_G [Fintype X] (hn : n.Prime) (hX : Fintype.card X = n) {σ : Perm X}
    (hσ : orderOf σ = n) (x₀ : X) :
    ∃ e : ZMod n ≃ X, e 0 = x₀ ∧ (∀ k, e (k + 1) = σ (e k)) ∧
      ∀ g : Perm X, g ∈ Subgroup.zpowers σ ↔ ∃ c : ZMod n, ∀ k, g (e k) = e (k + c) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have he := labEquiv_add_one hn hX hσ x₀
  refine ⟨labEquiv hn hX hσ x₀, labEquiv_zero hn hX hσ x₀, he, fun g => ⟨?_, ?_⟩⟩
  · intro hg
    rw [← mem_powers_iff_mem_zpowers] at hg
    obtain ⟨m, rfl⟩ := hg
    exact ⟨m, fun k => (add_nat_of_succ he k m).symm⟩
  · rintro ⟨c, hc⟩
    refine Subgroup.mem_zpowers_iff.2 ⟨(c.val : ℤ), ?_⟩
    ext x
    obtain ⟨k, rfl⟩ := (labEquiv hn hX hσ x₀).surjective x
    rw [zpow_natCast, hc, ← add_nat_of_succ he, ZMod.natCast_zmod_val]

/-!
## [memoire.prop7.semblables] A substitution transforming `(G)` into itself

*(p. 47)*

> Considérons l'un quelconque des groupes semblables au groupe \Eq{(G)}. D'après le théorème II, il devra s'obtenir en opérant partout dans ce groupe une même substitution; par exemple, en mettant partout dans le groupe \Eq{(G)}, à la place de $x_{k}$, $x_{f(k)}$, $f$ étant une certaine fonction. Les substitutions de ces nouveaux groupes devant être les mêmes que celles du groupe \Eq{(G)}, on devra avoir \[ f(x + c) = f(k) + C, \] $C$ étant indépendant de $k$.

**Lean reading.** The groups "semblables" to `(G)` are its conjugates `g (G) g⁻¹`, where `g` is the
substitution `x_k ↦ x_{f(k)}`; that their substitutions are those of `(G)` means
`g h g⁻¹ ∈ (G)` for `h ∈ (G)`. For a numbering `e` with `σ : x_k ↦ x_{k+1}`, writing
`f = e⁻¹ ∘ g ∘ e`, the conclusion is: for every `c` there is `C` with `f(k + c) = f(k) + C` for all
`k`. (Galois's "`f(x + c)`" is a misprint for `f(k + c)`.)

**Status.** proved
-/

/-- If `g` transforms `(G)` into itself, then `f = e⁻¹ g e` satisfies `f(k + c) = f(k) + C`. -/
theorem prop7_semblables [Fintype X] (hn : n.Prime) {σ g : Perm X} (e : ZMod n ≃ X)
    (he : ∀ k, e (k + 1) = σ (e k))
    (hg : ∀ h ∈ Subgroup.zpowers σ, g * h * g⁻¹ ∈ Subgroup.zpowers σ) :
    ∀ c, ∃ C, ∀ k, e.symm (g (e (k + c))) = e.symm (g (e k)) + C := by
  obtain ⟨a, b, -, hab⟩ := affine_of_conj hn e he (hg σ (Subgroup.mem_zpowers σ))
  intro c
  exact ⟨a * c, fun k => by simp only [hab, Equiv.symm_apply_apply]; ring⟩

/-!
## [memoire.prop7.fonction] Solving `f(k + c) = f(k) + C`: `f(k) = ak + b`

*(p. 47)*

> Donc \begin{alignat*}{2} &f(k + 2c) &&= f(k) + 2C, \\ \multispan{5}{\dotfill} \\ &f(k + mc) &&= f(k) + mC. \end{alignat*} Si $c = 1$, $k = 0$, on trouvera \[ f(m) = am + b \] ou bien \[ f(k) = ak + b, \] $a$ et $b$ étant des constantes.

**Lean reading.** For `f : ZMod n → ZMod n`: iterating `f(k + c) = f(k) + C` gives
`f(k + mc) = f(k) + mC` (`prop7_fonction_iter`); and `f` satisfies the functional equation for
every `c` iff `f(k) = ak + b` for constants `a, b` (`prop7_fonction`). That `a ≠ 0` when `f` is a
bijection is in `affine_of_conj`.

**Status.** proved
-/

theorem prop7_fonction_iter (f : ZMod n → ZMod n) {c C : ZMod n}
    (h : ∀ k, f (k + c) = f k + C) (m : ℕ) (k : ZMod n) : f (k + m * c) = f k + m * C := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := h (k + m * c)
    push_cast
    rw [show k + (m + 1) * c = k + m * c + c by ring, this, ih]; ring

theorem prop7_fonction [NeZero n] (f : ZMod n → ZMod n) :
    (∀ c, ∃ C, ∀ k, f (k + c) = f k + C) ↔ ∃ a b, ∀ k, f k = a * k + b := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h 1
    exact ⟨C, f 0, eq_of_add_one f C hC⟩
  · rintro ⟨a, b, h⟩ c
    exact ⟨a * c, fun k => by rw [h, h]; ring⟩

/-!
## [memoire.prop7.normalisateur] The group preceding `(G)` consists of substitutions `x_k, x_{ak+b}`

*(p. 47)*

> Donc, le groupe qui précède immédiatement le groupe \Eq{(G)} ne devra contenir que des substitutions telles que \[ x_{k}, \quad x_{ak+b}, \]

**Lean reading.** The group preceding `(G)` in the chain contains `(G)` as a normal subgroup.
`prop7_normalisateur`: every substitution normalizing `(G)` is, in the numbering along `σ`, of the
form `x_k, x_{ak+b}` with `a ≠ 0`. `normalizer_translations` proves the exact statement behind
it on `ZMod n`: the normalizer of the cyclic group `k ↦ k + c` in `Perm (ZMod n)` is precisely the
affine group (Galois only needs, and only states, the inclusion).

**Status.** proved
-/

/-- Every substitution normalizing `(G)` is of the form `x_k, x_{ak+b}`. -/
theorem prop7_normalisateur [Fintype X] (hn : n.Prime) {σ : Perm X} (e : ZMod n ≃ X)
    (he : ∀ k, e (k + 1) = σ (e k)) {H : Subgroup (Perm X)}
    (hH : ∀ g ∈ H, ∀ h ∈ Subgroup.zpowers σ, g * h * g⁻¹ ∈ Subgroup.zpowers σ) :
    ∀ g ∈ H, ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) :=
  fun g hg => affine_of_conj hn e he (hH g hg σ (Subgroup.mem_zpowers σ))

/-- The normalizer of the cyclic group `k ↦ k + c` of `ZMod n` is the affine group. -/
theorem normalizer_translations [Fact n.Prime] :
    Subgroup.normalizer (Subgroup.zpowers (Equiv.addRight (1 : ZMod n)) : Set (Perm (ZMod n))) =
      affineSub (Equiv.refl (ZMod n)) := by
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  ext g
  rw [Subgroup.mem_normalizer_iff, mem_affineSub]
  simp only [Equiv.refl_apply]
  constructor
  · intro hg
    obtain ⟨c, hc⟩ := mem_zpowers_addRight.1 ((hg _).1 (Subgroup.mem_zpowers _))
    have hf : ∀ k, g (k + 1) = g k + c := by
      intro k
      have := congrArg (fun τ : Perm (ZMod n) => τ (g k)) hc
      simpa using this
    have hfa := eq_of_add_one g c hf
    refine ⟨c, g 0, ?_, hfa⟩
    intro h0
    have h1 := hfa 1
    rw [h0, zero_mul, zero_add] at h1
    exact one_ne_zero (g.injective h1)
  · rintro ⟨a, b, ha, hab⟩ h
    constructor
    · intro hh
      obtain ⟨c, rfl⟩ := mem_zpowers_addRight.1 hh
      rw [conj_addRight hab]
      exact mem_zpowers_addRight.2 ⟨_, rfl⟩
    · intro hh
      obtain ⟨d, hd⟩ := mem_zpowers_addRight.1 hh
      have hinv : ∀ k, g⁻¹ k = a⁻¹ * k + -(a⁻¹ * b) := by
        intro k
        rw [Perm.inv_eq_iff_eq, hab]; field_simp; ring
      have : h = g⁻¹ * Equiv.addRight d * g⁻¹⁻¹ := by
        rw [← hd]; group
      rw [this, conj_addRight hinv]
      exact mem_zpowers_addRight.2 ⟨_, rfl⟩

/-!
## [memoire.prop7.une_circulaire] No other circular substitution than those of `(G)`

*(p. 47)*

> et ne contiendra pas, par conséquent, d'autre substitution circulaire que celle du groupe \Eq{(G)}.

**Lean reading.** "Substitution circulaire" is an `n`-cycle (a cycle moving all `n` letters). In
the numbering along `σ`, a substitution `x_k, x_{ak+b}` that is an `n`-cycle is a power of `σ`:
if `a ≠ 1` it fixes the letter `x_{b/(1-a)}`. This is what lets Galois repeat the argument one step
up the chain: `(G)` is the only cyclic subgroup of order `n` of any group of substitutions
`x_k, x_{ak+b}`.

**Status.** proved
-/

/-- An `n`-cycle of the form `x_k, x_{ak+b}` belongs to `(G)`. -/
theorem prop7_une_circulaire [Fintype X] [DecidableEq X] (hn : n.Prime) {σ g : Perm X}
    (e : ZMod n ≃ X) (he : ∀ k, e (k + 1) = σ (e k))
    (hg : ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b))
    (_hcyc : g.IsCycle) (hsupp : g.support = Finset.univ) : g ∈ Subgroup.zpowers σ :=
  mem_zpowers_of_affine hn e he hg (fun x => Perm.mem_support.1 (hsupp ▸ Finset.mem_univ x))

/-!
## [memoire.prop7.recurrence] Up the chain: the group of the equation

*(p. 48)*

> On raisonnera sur ce groupe comme sur le précédent, et il s'ensuivra que le premier groupe dans l'ordre des décompositions, c'est-à-dire le groupe *actuel* de l'équation, ne peut contenir que des substitutions de la forme \[ x_{k},\quad x_{ak+b}. \]

**Lean reading.** For Galois's chain `H` (see the header), with `G = H 0` transitive of prime
degree, there is a numbering in which every element of `G` is `x_k, x_{ak+b}`
(`prop7_recurrence`). The proof is Galois's induction: with `(G) = H j` the last nontrivial group,
if every element of `H (i+1)` normalizes `(G)` then they are all affine (`prop7_normalisateur`);
an element `g` of `H i` sends the `n`-cycle `σ` to the `n`-cycle `g σ g⁻¹ ∈ H (i+1)`, which is
affine, hence in `(G)` (`prop7_une_circulaire`); so `H i` normalizes `(G)`. `prop7_resoluble`
states the result for a solvable transitive group, using its derived series as the chain.

**Status.** proved (reading)
-/

theorem prop7_recurrence [Fintype X] (hn : n.Prime) (hX : Fintype.card X = n)
    (G : Subgroup (Perm X)) (htr : ∀ x y, ∃ g ∈ G, g x = y) (H : ℕ → Subgroup (Perm X))
    (h0 : H 0 = G) (hle : ∀ i, H (i + 1) ≤ H i)
    (hnorm : ∀ i, ∀ g ∈ H i, ∀ h ∈ H (i + 1), g * h * g⁻¹ ∈ H (i + 1))
    (hab : ∀ i, ∀ g ∈ H i, ∀ h ∈ H i, g * h * g⁻¹ * h⁻¹ ∈ H (i + 1)) (hbot : ∃ m, H m = ⊥) :
    ∃ e : ZMod n ≃ X, ∀ g ∈ G, ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) :=
  affine_of_chain hn hX G htr H h0 hle hnorm hab hbot

/-- A solvable transitive group of prime degree consists of substitutions `x_k, x_{ak+b}`. -/
theorem prop7_resoluble [Fintype X] (hn : n.Prime) (hX : Fintype.card X = n)
    (G : Subgroup (Perm X)) (htr : ∀ x y, ∃ g ∈ G, g x = y) (hG : Group.IsSolvable G) :
    ∃ e : ZMod n ≃ X, ∀ g ∈ G, ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) :=
  affine_of_isSolvable hn hX G htr hG

/-!
## [memoire.prop7b] Théorème (cité) (Proposition VII)

*(p. 48)*

> si une équation irréductible de degré premier est soluble par radicaux, le groupe de cette équation ne saurait contenir que des substitutions de la forme \[ x_{k}, \quad x_{ak+b}, \] $a$ et $b$ étant des constantes.

**Lean reading.** `p` irreducible of prime degree `n` over a field of characteristic zero, split in
`Ω`; if every root is in `solvableByRad K Ω`, there is a numbering `e : ZMod n ≃ p.rootSet Ω` of
the roots such that every `σ` in the group satisfies `σ (e k) = e (a * k + b)` for some constants
`a ≠ 0`, `b`. The proof: solvable by radicals ⇒ solvable Galois group (mathlib's
`isSolvable_gal_of_irreducible`), the group acts transitively on the `n` roots, and the
group-theoretic theorem `prop7_resoluble` applies. Galois's own proof is the chain argument of the
previous units; it relies on Prop. V for the existence of the chain.

**Status.** proved
-/

theorem prop7b {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    (hn : p.natDegree.Prime) (hsol : SolubleParRadicaux p Ω) :
    ∃ e : ZMod p.natDegree ≃ p.rootSet Ω, ∀ σ ∈ groupe p Ω,
      ∃ a b : ZMod p.natDegree, a ≠ 0 ∧ ∀ k, σ (e k) = e (a * k + b) :=
  affine_of_soluble hp hn hsol

/-!
## [memoire.prop7.reciproque] Converse: the condition suffices

*(p. 48)*

> Réciproquement, si cette condition a lieu, je dis que l'équation sera soluble par radicaux. … Donc, on pourra trouver $X_{1}$, $X_{a}$, $X_{a^{2}}$, \dots, par la méthode de M. Gauss pour les équations binômes. Donc, etc.

**Lean reading.** If, for some numbering of the roots, every substitution of the group is
`x_k, x_{ak+b}`, then every root lies in `solvableByRad K Ω` (`prop7_reciproque`). The proof here
is not Galois's: the affine group is solvable (`prop7_affine_resoluble`: `a` is a homomorphism to
`(ZMod n)ˣ` whose kernel, the group `x_k ↦ x_{k+b}`, is abelian), so the group of the equation is
solvable, and the converse of Abel–Ruffini (`GaloisOeuvres.mem_solvableByRad_of_isSolvable`)
applies. Galois's argument is a sketch through the Lagrange resolvents
`X_{a^i} = (x_0 + α x_{a^i} + α² x_{2a^i} + …)^n`, which the affine group permutes cyclically
(through the cyclic quotient `(ZMod n)ˣ`), so that they are roots of an equation solvable by
Gauss's method; its algebraic core (the substitutions permute the `X_{a^i}` circularly) is the
next unit, `memoire.prop7.lagrange`, and the appeal to Gauss's method is not formalized.

**Status.** proved
-/

/-- The group of substitutions `x_k, x_{ak+b}` is solvable. -/
theorem prop7_affine_resoluble [Fact n.Prime] (e : ZMod n ≃ X) :
    Group.IsSolvable (affineSub e) :=
  isSolvable_affineSub e

/-- **Converse of Prop. VII.** If the group consists of substitutions `x_k, x_{ak+b}`, the equation
is solvable by radicals. -/
theorem prop7_reciproque {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    (hn : p.natDegree.Prime) (e : ZMod p.natDegree ≃ p.rootSet Ω)
    (he : ∀ σ ∈ groupe p Ω, ∃ a b : ZMod p.natDegree, a ≠ 0 ∧ ∀ k, σ (e k) = e (a * k + b)) :
    SolubleParRadicaux p Ω :=
  soluble_of_affine hp hn e he

/-!
## [memoire.prop7.lagrange] The substitutions `x_k, x_{ak+b}` permute `X_1, X_a, X_{a²}, …` circularly

*(p. 48)*

> Considérons, en effet, les fonctions \begin{alignat*}{5} & (x_{0} + \alpha x_{1} &&{}+ \alpha^{2} x_{2} &&{}+ \dots + \alpha^{n-1} x_{n-1} &&)^{n} = X_{1} && , \\ & (x_{0} + \alpha x_{a} &&{}+ \alpha^{2} x_{2a} &&{}+ \dots + \alpha^{n-1} x_{(n-1)a} &&)^{n} = X_{a} && , \\ & (x_{0} + \alpha x_{a^{2}} &&{}+ \alpha^{2} x_{2a^{2}} &&{}+ \dots + \alpha^{n-1} x_{(n-1)a^{2}} &&)^{n} = X_{a^{2}} && , \\ \multispan{9}{\dotfill} & , \end{alignat*} $\alpha$ étant une racine $n^{\text{ième}}$ de l'unité, $a$ une racine primitive de $n$. Il est clair que toute fonction invariable par les substitutions circulaires des quantités $X_{1}$, $X_{a}$, $X_{a^{2}}$, \dots\ sera, dans ce cas, immédiatement connue.

**Lean reading.** `X_c = (x₀ + α x_c + α² x_{2c} + … + α^{n-1} x_{(n-1)c})^n` is
`resolvanteLagrange α c`, a polynomial in the letters `x_k` (indices in `ZMod n`) with coefficients
in any commutative ring containing `α`, `α ^ n = 1`. The algebraic core of Galois's "il est
clair": the substitution `x_k ↦ x_{ak+b}` sends `X_c` to `X_{ac}` for `c ≠ 0` (`prop7_lagrange`;
the translation by `b` only multiplies the inner sum by a power of `α`, which the `n`-th power
removes). So translations fix every `X_c`, and with `a` a primitive root modulo `n`
(`exists_racine_primitive`) the substitutions of the group permute `X₁, X_a, X_{a²}, …`
circularly; hence any polynomial in the `X_u` invariant under the circular substitution
`X_u ↦ X_{au}` is a function of the roots invariant under all `x_k, x_{ak+b}`
(`prop7_lagrange_invariant`), and is therefore known by the criterion of `memoire.prop7.critere`
(once `α` is adjoined). What is not formalized: the field-theoretic "immédiatement connue" over
`K(α)` (the criterion is proved over `K`), Galois's tacit `α ≠ 1`, and the passage to `X_1, X_a, …`
by Gauss's method for binomial equations; the converse of Prop. VII is proved by another route in
`memoire.prop7.reciproque`.

**Status.** proved (reading)
-/

/-- **The substitutions `x_k, x_{ak+b}` permute the `X_c`**: `x_k ↦ x_{ak+b}` sends `X_c` to
`X_{ac}` (for `c ≠ 0`); so translations fix every `X_c`, and `x_k ↦ x_{ak}` permutes
`X₁, X_a, X_{a²}, …` circularly. -/
theorem prop7_lagrange [Fact n.Prime] {R : Type*} [CommRing R] {α : R} (hα : α ^ n = 1)
    {a c : ZMod n} (ha : a ≠ 0) (hc : c ≠ 0) (b : ZMod n) :
    MvPolynomial.rename (fun k => a * k + b) (resolvanteLagrange α c) =
      resolvanteLagrange α (a * c) := by
  unfold resolvanteLagrange
  have hac : a * c ≠ 0 := mul_ne_zero ha hc
  set j₀ := b / (a * c)
  have hj₀ : ∀ j : ZMod n, a * (j * c) + b = (j + j₀) * (a * c) := by
    intro j; simp only [j₀]; field_simp
  rw [map_pow, map_sum]
  simp only [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, hj₀]
  -- reindex `j ↦ j + j₀`
  have : ∑ j : ZMod n, MvPolynomial.C (α ^ j.val) * MvPolynomial.X ((j + j₀) * (a * c)) =
      MvPolynomial.C (α ^ (-j₀).val) *
        ∑ j : ZMod n, MvPolynomial.C (α ^ j.val) * MvPolynomial.X (j * (a * c)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight j₀) _ _ fun j => ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc (MvPolynomial.C _), ← MvPolynomial.C_mul, ← pow_val_add hα, 
      show -j₀ + (j + j₀) = j by ring]
  rw [this, mul_pow, ← map_pow, ← pow_mul, mul_comm _ n, pow_mul, hα, one_pow, map_one, one_mul]

/-- A primitive root `g` modulo `n` exists: `(ZMod n)ˣ` is cyclic. -/
theorem exists_racine_primitive [Fact n.Prime] :
    ∃ g : (ZMod n)ˣ, ∀ u : (ZMod n)ˣ, u ∈ Subgroup.zpowers g :=
  have := ZMod.isCyclic_units_prime (Fact.out : n.Prime)
  IsCyclic.exists_generator

/-- Every polynomial `F` in `X_1, X_g, X_{g²}, …` (`g` a primitive root) invariant under their
circular substitution `X_u ↦ X_{gu}` is a function of the roots invariant under all substitutions
`x_k, x_{ak+b}`. -/
theorem prop7_lagrange_invariant [Fact n.Prime] {R : Type*} [CommRing R] {α : R}
    (hα : α ^ n = 1) {g : (ZMod n)ˣ} (hg : ∀ u : (ZMod n)ˣ, u ∈ Subgroup.zpowers g)
    (F : MvPolynomial (ZMod n)ˣ R) (hF : MvPolynomial.rename (fun u => g * u) F = F)
    {a : ZMod n} (ha : a ≠ 0) (b : ZMod n) :
    MvPolynomial.rename (fun k => a * k + b)
        (MvPolynomial.bind₁ (fun u : (ZMod n)ˣ => resolvanteLagrange α (u : ZMod n)) F) =
      MvPolynomial.bind₁ (fun u : (ZMod n)ˣ => resolvanteLagrange α (u : ZMod n)) F := by
  have hpow : ∀ m : ℕ, MvPolynomial.rename (fun u => g ^ m * u) F = F := by
    intro m
    induction m with
    | zero => simp only [pow_zero, one_mul]; exact MvPolynomial.rename_id_apply F
    | succ m ih =>
      have : (fun u => g ^ (m + 1) * u) = (fun u => g * u) ∘ (fun u => g ^ m * u) := by
        funext u; simp [pow_succ', mul_assoc]
      rw [this, ← MvPolynomial.rename_rename, ih, hF]
  have hall : ∀ c : (ZMod n)ˣ, MvPolynomial.rename (fun u => c * u) F = F := by
    intro c
    obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg c)
    exact hpow m
  rw [MvPolynomial.rename_bind₁]
  conv_rhs => rw [← hall (Units.mk0 a ha), MvPolynomial.bind₁_rename]
  refine congrArg (fun f => MvPolynomial.bind₁ f F) (funext fun u => ?_)
  simp only [Function.comp_apply, Units.val_mul, Units.val_mk0]
  exact prop7_lagrange hα ha u.ne_zero b

/-!
## [memoire.prop7.critere] Criterion: invariant functions are rational

*(p. 48)*

> Ainsi, pour qu'une équation irréductible de degré premier soit soluble par radicaux, il *faut* et il *suffit* que toute fonction invariable par les substitutions \[ x_{k}, \quad x_{ak+b} \] soit rationnellement connue.

**Lean reading.** A "fonction des racines" is a polynomial `φ ∈ K[x₀, …, x_{n-1}]` in the letters
(indices in `ZMod n`); it is "invariable par les substitutions `x_k, x_{ak+b}`" when renaming the
letters by every `k ↦ ak + b` (`a ≠ 0`) leaves `φ` unchanged; it is "rationnellement connue" when
its value at the roots, numbered `x_k = e k`, lies in `K`. The claim, an iff (`prop7_critere`): the
equation is solvable by radicals iff, for a suitable numbering `e` of the roots, every invariant
function has a rational value. Necessity: the group is affine for some numbering (`prop7`), so it
fixes the value of every invariant function, which is therefore rational (Galois correspondence,
`aeval_mem_bot_iff`). Sufficiency: if an element `τ` of the group is not affine, the invariant
function `θ_{t,X} = ∏_{a ≠ 0, b} (X − ∑_k t^k x_{ak+b})` for suitable `t, X ∈ K` (they exist as `K`
is infinite and the roots distinct) takes another value at the permuted roots, so its value is not
rational (`affine_of_resolvante_mem_bot`); then `prop7` (through Radicaux) applies. Reading
"fonction" as polynomial is no loss: an invariant rational function is a quotient of invariant
polynomials (multiply numerator and denominator by the transforms of the denominator). The
existential quantifier over numberings is implicit in Galois (the roots are numbered as in his
proof).

**Status.** proved (reading)
-/

/-- **Prop. VII, criterion.** Solvable by radicals iff, for a suitable numbering of the roots,
every polynomial function of the roots invariant under the substitutions `x_k, x_{ak+b}` has a
rational value. -/
theorem prop7_critere {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    (hn : p.natDegree.Prime) :
    SolubleParRadicaux p Ω ↔ ∃ e : ZMod p.natDegree ≃ p.rootSet Ω,
      ∀ φ : MvPolynomial (ZMod p.natDegree) K,
        (∀ a b : ZMod p.natDegree, a ≠ 0 → MvPolynomial.rename (fun k => a * k + b) φ = φ) →
        MvPolynomial.aeval (fun k => (e k : Ω)) φ ∈ (⊥ : IntermediateField K Ω) := by
  have : Fact p.natDegree.Prime := ⟨hn⟩
  rw [prop7 hp hn]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, aeval_mem_bot_of_affine hp e he⟩
  · rintro ⟨e, he⟩
    obtain ⟨π, hπ⟩ := affine_of_resolvante_mem_bot hp e (fun t X₀ =>
      ⟨1, he _ fun a b ha => fonctionResolvante_invariante t X₀ ha⟩)
    exact ⟨π.trans e, fun σ hσ => hπ σ hσ⟩

/-!
## [memoire.prop7.resolvante] The auxiliary equation of degree `1·2·3…(n−2)`

*(p. 48)*

> Ainsi, la fonction \[ (X_{1} - X) (X_{a} - X) (X_{a^{2}} - X) \dots \] devra, quel que soit $X$, être connue. Il *faut* donc et il *suffit* que l'équation qui donne cette fonction des racines admette, quel que soit $X$, une valeur rationnelle. Si l'équation proposée a tous ses coefficients rationnels, l'équation auxiliaire qui donne cette fonction les aura tous aussi, et il suffira de reconnaître si cette équation auxiliaire du degré $1 · 2 · 3 \dots (n - 2)$ a ou non une racine rationnelle, ce que l'on sait faire.

**Lean reading.** Galois's function `(X₁ − X)(X_a − X)(X_{a²} − X)…` is built from the Lagrange
resolvents of `memoire.prop7.lagrange`. We use instead the function
`θ_{t,X} = ∏_{a ≠ 0, b} (X − ℓ_t(x_{ak+b}))`, `ℓ_t = ∑_k t^k x_k` (`fonctionResolvante t X`), which
plays the same role: it is invariant under the substitutions `x_k, x_{ak+b}`
(`fonctionResolvante_invariante`), so its transform by a permutation `π` of the roots depends only
on the coset `π · AGL(1, n)` (`rename_out_fonctionResolvante`). The auxiliary equation is
`equationAuxiliaire t X x = ∏_{cosets} (Y − θ_{t,X}(x_{π 0}, …, x_{π (n-1)}))`; its roots are the
values of `θ_{t,X}` at the permuted roots (`isRoot_equationAuxiliaire_iff`). `prop7_resolvante`
proves the three claims of the passage, "quel que soit `X`" being read as a universal quantifier
over the parameters `t, X ∈ K`: (1) an iff, the equation is solvable by radicals iff for all
`t, X` the auxiliary equation has a rational root; (2) its coefficients are rational
(`coeff_equationAuxiliaire_mem_bot`, by the Galois correspondence: the group permutes the cosets);
(3) its degree is `1 · 2 · 3 ⋯ (n − 2)` (the index of `AGL(1, n)`, of order `n (n − 1)`, in
`S_n`). Necessity in (1): the numbering of Prop. VII makes a value rational for every `t, X`
(`aeval_mem_bot_of_affine`). Sufficiency: one generic choice of `t, X` suffices (the values on
distinct cosets are then distinct, which is the purpose of Galois's "quel que soit `X`"); the group
then fixes the coset of the rational root and is affine for the corresponding numbering
(`affine_of_resolvante_mem_bot`), and `prop7` (through Radicaux) applies. Departures: Galois's
particular function is replaced by `θ_{t,X}`, and the rational-root test ("ce que l'on sait
faire") is not formalized.

**Status.** proved (reading)
-/

/-- **Prop. VII, the auxiliary equation.** Solvable by radicals iff, for all `t, X`, the auxiliary
equation of the invariant function `θ_{t,X}` has a rational root; its coefficients are rational and
its degree is `(n − 2)!`. -/
theorem prop7_resolvante {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    [hn : Fact p.natDegree.Prime] (e₀ : ZMod p.natDegree ≃ p.rootSet Ω) :
    (SolubleParRadicaux p Ω ↔ ∀ t X₀ : K, ∃ y : K,
      (equationAuxiliaire t X₀ (fun k => (e₀ k : Ω))).IsRoot (algebraMap K Ω y)) ∧
    (∀ (t X₀ : K) (j : ℕ),
      (equationAuxiliaire t X₀ (fun k => (e₀ k : Ω))).coeff j ∈ (⊥ : IntermediateField K Ω)) ∧
    (∀ t X₀ : K, (equationAuxiliaire t X₀ (fun k => (e₀ k : Ω))).natDegree =
      (p.natDegree - 2).factorial) := by
  refine ⟨?_, coeff_equationAuxiliaire_mem_bot hp e₀, fun t X₀ => natDegree_equationAuxiliaire _ _ _⟩
  have hroot : ∀ t X₀ : K, (∃ y : K,
      (equationAuxiliaire t X₀ (fun k => (e₀ k : Ω))).IsRoot (algebraMap K Ω y)) ↔
      ∃ π : Perm (ZMod p.natDegree),
        MvPolynomial.aeval (fun k => (e₀ (π k) : Ω)) (fonctionResolvante t X₀) ∈
          (⊥ : IntermediateField K Ω) := by
    intro t X₀
    simp only [isRoot_equationAuxiliaire_iff, IntermediateField.mem_bot, Set.mem_range]
    constructor
    · rintro ⟨y, π, hy⟩
      exact ⟨π, y, hy⟩
    · rintro ⟨π, y, hy⟩
      exact ⟨y, π, hy⟩
  simp only [hroot]
  rw [prop7 hp hn.out]
  constructor
  · rintro ⟨e, he⟩ t X₀
    refine ⟨e.trans e₀.symm, ?_⟩
    have := aeval_mem_bot_of_affine hp e he _ fun a b ha => fonctionResolvante_invariante t X₀ ha
    simpa using this
  · intro h
    obtain ⟨π, hπ⟩ := affine_of_resolvante_mem_bot hp e₀ h
    exact ⟨π.trans e₀, fun σ hσ => hπ σ hσ⟩

/-!
## [memoire.prop8] Théorème (Proposition VIII)

*(p. 49)*

> Pour qu'une équation irréductible de degré premier soit soluble par radicaux, il *faut* et il *suffit* que deux quelconques des racines étant connues, les autres s'en déduisent rationnellement.

**Lean reading.** An iff, for `p` irreducible of prime degree over a field of characteristic zero
and `Ω` algebraically closed: `SolubleParRadicaux p Ω ↔ RationnellesDeDeux p Ω` (every root lies
in `K⟮a, b⟯` for any two distinct roots `a, b`). Necessity: the group consists of substitutions
`x_k, x_{ak+b}` (`prop7b`), none of which except the identity fixes two letters, so adjoining two
roots reduces the group to the identity (`prop8_adjonction`). Sufficiency: no element of the group
other than the identity fixes two roots, so the group is affine (`prop8_forme`, Galois's counting
argument) and `prop7_reciproque` applies (through Radicaux). The splitting hypothesis needed to
speak of the group is automatic since `Ω` is algebraically closed.

**Status.** proved
-/

theorem prop8 {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {p : K[X]} (hp : Irreducible p) (hn : p.natDegree.Prime) :
    SolubleParRadicaux p Ω ↔ RationnellesDeDeux p Ω := by
  have : Fact ((p.map (algebraMap K Ω)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : Fact p.natDegree.Prime := ⟨hn⟩
  rw [rationnellesDeDeux_iff hp]
  constructor
  · intro hsol g hg a b hab ha hb
    obtain ⟨e, he⟩ := prop7b hp hn hsol
    exact eq_one_of_two_fixed e (he g hg) hab ha hb
  · intro h2
    obtain ⟨e, he⟩ := affine_of_two_fixed hn (card_rootSet_eq hp) (groupe p Ω)
      (groupe_transitive hp) (fun g hg x y hxy hx hy => h2 g hg x y hxy hx hy)
    exact soluble_of_affine hp hn e he

/-!
## [memoire.prop8.deux_lettres] A substitution `x_k, x_{ak+b}` never fixes two letters

*(p. 49)*

> Premièrement, il le faut, car la substitution \[ x_{k}, \quad x_{ak+b} \] ne laissant jamais deux lettres à la même place,

**Lean reading.** A substitution `x_k, x_{ak+b}` other than the identity fixes at most one letter:
two fixed letters force `a = 1` and `b = 0`. (The identity, `a = 1, b = 0`, is tacitly excluded by
Galois.)

**Status.** proved
-/

theorem prop8_deux_lettres [Fact n.Prime] (e : ZMod n ≃ X) {g : Perm X} (hg : g ∈ affineSub e)
    (hg1 : g ≠ 1) {x y : X} (hx : g x = x) (hy : g y = y) : x = y := by
  by_contra hxy
  exact hg1 (eq_one_of_two_fixed e hg hxy hx hy)

/-!
## [memoire.prop8.prop4] Adjoining two roots reduces the group to the identity

*(p. 49)*

> il est clair qu'en adjoignant deux racines à l'équation, par la proposition IV, son groupe devra se réduire à une seule permutation.

**Lean reading.** By Proposition IV, adjoining roots `a, b` reduces the group to the substitutions
fixing `a` and `b`, and the group reduces to the identity iff all roots become rational. Read for
every pair of distinct roots: all roots lie in `K⟮a, b⟯` for all distinct roots `a, b` iff the only
element of the group fixing two distinct roots is the identity (`prop8_adjonction`). Proof by the
Galois correspondence in the splitting field (`IsGalois.fixedField_fixingSubgroup`), transported to
`Ω`.

**Status.** proved
-/

theorem prop8_adjonction {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p) :
    RationnellesDeDeux p Ω ↔
      ∀ g ∈ groupe p Ω, ∀ a b : p.rootSet Ω, a ≠ b → g a = a → g b = b → g = 1 :=
  rationnellesDeDeux_iff hp

/-!
## [memoire.prop8.au_plus] At most `n(n − 1)` permutations

*(p. 49)*

> En second lieu, cela suffit; car, dans ce cas, aucune substitution du groupe ne laissera deux lettres aux mêmes places. Par conséquent, le groupe contiendra tout au plus $n(n - 1)$ permutations.

**Lean reading.** Two claims. If all roots are rational in any two of them, no substitution of the
group other than the identity fixes two roots (`prop8_aucune`, from `prop8_adjonction`). A group
of permutations of `n` letters in which no non-identity element fixes two letters has at most
`n (n − 1)` elements (`prop8_au_plus`): `g ↦ (g x, g y)` is injective into the pairs of distinct
letters.

**Status.** proved
-/

theorem prop8_aucune {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {p : K[X]} [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    (h : RationnellesDeDeux p Ω) :
    ∀ g ∈ groupe p Ω, ∀ a b : p.rootSet Ω, a ≠ b → g a = a → g b = b → g = 1 :=
  (rationnellesDeDeux_iff hp).1 h

theorem prop8_au_plus [Fintype X] (hn : n.Prime) (hX : Fintype.card X = n)
    {G : Subgroup (Perm X)} (h2 : ∀ g ∈ G, ∀ x y, x ≠ y → g x = x → g y = y → g = 1) :
    Nat.card G ≤ n * (n - 1) :=
  card_le_of_two_fixed hn hX h2

/-!
## [memoire.prop8.une_circulaire] Only one circular group

*(p. 49)*

> Donc, il ne contiendra qu'une seule substitution circulaire (sans quoi il y aurait au moins $n^{2}$ permutations).

**Lean reading.** "Une seule substitution circulaire" is read as one cyclic group of `n`-cycles:
in a group of at most `n (n − 1)` permutations, two subgroups of order `n` coincide
(`prop8_une_circulaire`), because two distinct ones `P, Q` meet trivially and the products `p q`
give `n²` distinct elements, Galois's own argument. Galois tacitly uses that the group contains an
`n`-cycle at all; this holds because `n` divides the order of a transitive group (Cauchy's
theorem then gives an element of order `n`), and is used in `prop8_forme`.

**Status.** proved
-/

theorem prop8_une_circulaire [Fintype X] (hn : n.Prime) {G P Q : Subgroup (Perm X)}
    (hG : Nat.card G ≤ n * (n - 1)) (hP : P ≤ G) (hQ : Q ≤ G) (cP : Nat.card P = n)
    (cQ : Nat.card Q = n) : P = Q := by
  have hlt : Nat.card G < n * n := by
    have := hn.pos
    calc Nat.card G ≤ n * (n - 1) := hG
      _ < n * n := Nat.mul_lt_mul_of_pos_left (by omega) this
  exact eq_of_card_prime hn hP hQ cP cQ hlt

/-!
## [memoire.prop8.forme] Every substitution satisfies `f(k + c) = f(k) + C`

*(p. 49)*

> Donc, toute substitution du groupe, $x_{k}$, $x_{fk}$, devra satisfaire à la condition \[ f(k + c) = f(k) + C. \] Donc, etc.

**Lean reading.** A transitive group of permutations of a prime number `n` of letters in which no
element other than the identity fixes two letters consists, for a suitable numbering, of
substitutions `x_k, x_{ak+b}` (`prop8_forme`). Proof as Galois: at most `n(n−1)` elements; `n`
divides the order (transitivity); an element `σ` of order `n` exists (Cauchy); its cyclic group is
the only subgroup of order `n`, hence normal; so every element normalizes it and is affine in the
numbering along `σ` (`prop7_normalisateur`, i.e. `f(k + c) = f(k) + C`).

**Status.** proved
-/

theorem prop8_forme [Fintype X] (hn : n.Prime) (hX : Fintype.card X = n)
    (G : Subgroup (Perm X)) (htr : ∀ x y, ∃ g ∈ G, g x = y)
    (h2 : ∀ g ∈ G, ∀ x y, x ≠ y → g x = x → g y = y → g = 1) :
    ∃ e : ZMod n ≃ X, ∀ g ∈ G, ∃ a b : ZMod n, a ≠ 0 ∧ ∀ k, g (e k) = e (a * k + b) :=
  affine_of_two_fixed hn hX G htr h2

/-!
## [memoire.exemple] Exemple du théorème VII

*(p. 50)*

> Soit $n = 5$; le groupe sera le suivant: … \[ \begin{array}{c@{\qquad}*{3}{|@{\qquad}c@{\qquad}}} abcde & acebd & aedcb & adbec \\ bcdea & cebda & edcba & dbeca \\ cdeab & ebdac & dcbae & becad \\ deabc & bdace & cbaed & ecadb \\ eabcd & daceb & baedc & cadbe \end{array} \]

**Lean reading.** Galois's table, transcribed letter for letter (`exempleTable`, read column by
column), lists 20 arrangements of the roots `a, b, c, d, e = x₀, …, x₄`; the arrangement `w` is the
substitution `x_k ↦ x_{w_k}`. The claim is that these are exactly the substitutions
`x_k, x_{ak+b}` (`a ≠ 0`) of `ZMod 5`, i.e. the largest group a solvable irreducible quintic can
have: `exemple` (checked by `decide` via `exemple_finset`).

**Status.** proved
-/

/-- Galois's table, column by column. -/
def exempleTable : List (List Char) :=
  [['a','b','c','d','e'], ['b','c','d','e','a'], ['c','d','e','a','b'], ['d','e','a','b','c'],
   ['e','a','b','c','d'],
   ['a','c','e','b','d'], ['c','e','b','d','a'], ['e','b','d','a','c'], ['b','d','a','c','e'],
   ['d','a','c','e','b'],
   ['a','e','d','c','b'], ['e','d','c','b','a'], ['d','c','b','a','e'], ['c','b','a','e','d'],
   ['b','a','e','d','c'],
   ['a','d','b','e','c'], ['d','b','e','c','a'], ['b','e','c','a','d'], ['e','c','a','d','b'],
   ['c','a','d','b','e']]

/-- The letters `a, b, c, d, e` are the indices `0, 1, 2, 3, 4`. -/
def lettre (c : Char) : ZMod 5 := ((c.toNat - 'a'.toNat : ℕ) : ZMod 5)

/-- The arrangement `w` read as the substitution `k ↦ w_k`. -/
def substitution (w : List Char) : ZMod 5 → ZMod 5 := fun k => lettre (w.getD k.val 'a')

theorem exemple_finset :
    (exempleTable.map substitution).toFinset =
      ((Finset.univ.filter fun ab : ZMod 5 × ZMod 5 => ab.1 ≠ 0).image
        fun ab => fun k => ab.1 * k + ab.2) := by
  decide

theorem exemple_card : exempleTable.length = 20 ∧ (exempleTable.map substitution).Nodup := by
  decide

/-- **Exemple** (`n = 5`): Galois's twenty arrangements are exactly the substitutions
`x_k, x_{ak+b}`, `a ≠ 0`. -/
theorem exemple (f : ZMod 5 → ZMod 5) :
    f ∈ exempleTable.map substitution ↔ ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ k, f k = a * k + b := by
  rw [← List.mem_toFinset, exemple_finset]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, ha, rfl⟩
    exact ⟨a, b, ha, fun k => rfl⟩
  · rintro ⟨a, b, ha, hf⟩
    exact ⟨a, b, ha, funext fun k => (hf k).symm⟩

end GaloisOeuvres.Memoire.DegrePremier
