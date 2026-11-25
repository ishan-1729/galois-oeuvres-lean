import GaloisOeuvres.Radicaux

/-!
# Démonstration d'un théorème sur les fractions continues périodiques

*A theorem on periodic continued fractions (1829).* Pages 1–8 of the 1897 edition.

Bibliographic note of the 1846/1897 editors:

> Tome XIX des *Annales de Mathématiques* de M. Gergonne, page 294 (1828–1829). Galois était alors élève au collège Louis-le-Grand. (J. Liouville.)

Sections: (opening) (p. 1).
The full text of each section is in `data/oeuvres.json`.

## How continued fractions are read

* **La fraction continue d'un nombre** (developed "par la méthode de Lagrange") is the floor
  algorithm: complete quotients `qc x n` (`x₀ = x`, `x_{n+1} = 1/(x_n − ⌊x_n⌋)`) and partial
  quotients `qp x n = ⌊qc x n⌋`. For irrational `x` these are exactly the terms of mathlib's
  `GenContFract.of x` (`of_h`, `of_s_get?`), whose convergents converge to `x` (`tendsto_convs`,
  i.e. `GenContFract.of_convergence`); an irrational number is determined by its terms
  (`eq_of_qp_eq`). So "x est la fraction continue `[a₀; a₁, …]`" is read as "the terms of `x` are
  `a₀, a₁, …`", and the value of an infinite continued fraction is the limit of its convergents.
* **Immédiatement périodique** of period `a = [a₀, …, a_{n−1}]` (`ImmPeriodique x a`): `x` is
  irrational and `qp x k = a[k mod n]` for all `k`. It forces `x > 1` (`ImmPeriodique.one_lt`) and
  all `aᵢ ≥ 1`. **Périodique** (`Periodique x`): irrational, and the terms are periodic from some
  index on. **La fraction écrite dans un ordre inverse** is the number of period `a.reverse`; it
  exists and is unique for any nonempty list of positive integers (`existsUnique_immPeriodique`).
* `fc [a₀, …, a_{n−1}] t = a₀ + 1/(a₁ + ⋯ + 1/(a_{n−1} + 1/t))` is the finite continued fraction
  with tail `t`; `mat a = [[P, P'], [Q, Q']]` is the product of the matrices `[[aᵢ, 1], [1, 0]]`, so
  `fc a t = (Pt + P')/(Qt + Q')` (`fc_mat`), and `mat a.reverse = (mat a)ᵀ` (`mat_reverse`).
  The equation of a period is `quad a t = Q t² + (Q' − P) t − P' = 0` (`poly a` over `ℚ`).
* **Équation.** A polynomial with rational coefficients (`ℚ[X]`), roots taken in `ℝ`. Rational
  coefficients are what Galois's "facteur rationnel du second degré" needs; with real coefficients
  the theorem would fail (`X − x` has only the root `x`).
* **Transformée.** The equation satisfied by a complete quotient after Lagrange's substitutions
  `x = a₀ + 1/y`, …: for an equation `p` of any degree, `transformee p l =
  (Q y + Q')ⁿ p((P y + P')/(Q y + Q'))` (`l` the terms used, `pref x k` along the root `x`), whose
  positive roots `t` are those with `fc l t` a root of `p` (`aeval_transformee_pos`); it is nonzero
  when `p` is (`transformee_ne_zero`). For a root of a quadratic, the `k`-th transformée has the two
  roots `qc x k` and `qcc x x' k` (the conjugate complete quotient), with integer coefficients `tri`.
  `Reduit y y'` is Galois's condition "une racine positive plus grande que l'unité, et une autre
  comprise entre 0 et −1".

The proofs of Lagrange's theorem and of Galois's converse use the classical argument on the
transformed equations: their discriminant is constant (`disc_tri`); once a pair of roots is
reduced, all later ones are (`reduit_succ`) and their integer coefficients are bounded by the
discriminant (`Paire.bornes`), so a triple repeats; the step back from a reduced pair is
determined (`floor_conj`), so the repetition goes back to the first reduced pair
(`periodique_of_reduit`). A reduced pair is reached because otherwise the leading coefficients
would decrease strictly in absolute value forever (`exists_reduit`).
-/

namespace GaloisOeuvres.FractionsContinues

open Polynomial

/-- **Lagrange's method.** The complete quotients of `x`: `x₀ = x`, `x_{n+1} = 1 / (x_n - ⌊x_n⌋)`.
These are the roots of the successive *transformées* (`x = a₀ + 1/y`, `y = a₁ + 1/z`, …). -/
noncomputable def qc (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => (Int.fract (qc x n))⁻¹

/-- The partial quotients `aₙ = ⌊xₙ⌋`: the terms of the continued fraction of `x`. -/
noncomputable def qp (x : ℝ) (n : ℕ) : ℤ := ⌊qc x n⌋

/-- **Fraction continue immédiatement périodique** of period `a = [a₀, …, a_{n-1}]`: `x` is
irrational (its continued fraction is infinite) and its continued fraction is
`[a₀; a₁, …, a_{n-1}, a₀, a₁, …]`, i.e. `qp x k = a[k mod n]` for every `k`. -/
def ImmPeriodique (x : ℝ) (a : List ℤ) : Prop :=
  a ≠ [] ∧ Irrational x ∧ ∀ k, qp x k = a.getD (k % a.length) 0

/-- **Fraction continue périodique**: `x` is irrational and its partial quotients are periodic from
some index `k₀` on. -/
def Periodique (x : ℝ) : Prop :=
  Irrational x ∧ ∃ k₀ n : ℕ, 0 < n ∧ ∀ k, k₀ ≤ k → qp x (k + n) = qp x k

/-- The finite continued fraction with a tail:
`fc [a₀, …, a_{n-1}] t = a₀ + 1/(a₁ + ⋯ + 1/(a_{n-1} + 1/t))`.
Galois's `a + 1/(b + 1/(c + 1/(d + 1/x)))` is `fc [a, b, c, d] x`. -/
noncomputable def fc : List ℤ → ℝ → ℝ
  | [], t => t
  | c :: l, t => c + (fc l t)⁻¹

@[simp] lemma qc_zero (x : ℝ) : qc x 0 = x := rfl
lemma qc_succ (x : ℝ) (n : ℕ) : qc x (n + 1) = (Int.fract (qc x n))⁻¹ := rfl

lemma qc_qc (x : ℝ) (m k : ℕ) : qc (qc x m) k = qc x (m + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [qc_succ, ih, ← add_assoc, qc_succ]

lemma qp_qc (x : ℝ) (m k : ℕ) : qp (qc x m) k = qp x (m + k) := by
  simp [qp, qc_qc]

lemma irrational_fract {y : ℝ} (h : Irrational y) : Irrational (Int.fract y) := by
  rw [Int.fract]; exact h.sub_intCast _

lemma irrational_qc {x : ℝ} (hx : Irrational x) (n : ℕ) : Irrational (qc x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [qc_succ, irrational_inv_iff]; exact irrational_fract ih

lemma fract_pos_of_irrational {y : ℝ} (h : Irrational y) : 0 < Int.fract y := by
  rcases (Int.fract_nonneg y).lt_or_eq with h' | h'
  · exact h'
  · exact absurd h'.symm (by simpa using (irrational_fract h).ne_int 0)

lemma one_lt_qc {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0 < n) : 1 < qc x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, qc_succ]
  have h0 := fract_pos_of_irrational (irrational_qc hx m)
  exact (one_lt_inv₀ h0).mpr (Int.fract_lt_one _)

lemma one_le_qp {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0 < n) : 1 ≤ qp x n := by
  unfold qp; rw [Int.le_floor]; exact_mod_cast (one_lt_qc hx hn).le

lemma qc_eq (x : ℝ) (n : ℕ) : qc x n = qp x n + (qc x (n + 1))⁻¹ := by
  rw [qc_succ, inv_inv, qp, Int.floor_add_fract]

/-! ### Link with mathlib's continued fractions

For irrational `x`, `qp` gives exactly the terms of mathlib's `GenContFract.of x` (`of_h`,
`of_s_get?`), whose convergents tend to `x` (`tendsto_convs`). So `qp x` is the infinite continued
fraction of `x` in the usual sense, and an irrational number is determined by it (`eq_of_qp_eq`). -/

lemma stream_eq {x : ℝ} (h : ∀ k, Int.fract (qc x k) ≠ 0) (k : ℕ) :
    GenContFract.IntFractPair.stream x k = some (GenContFract.IntFractPair.of (qc x k)) := by
  induction k with
  | zero => exact GenContFract.IntFractPair.stream_zero x
  | succ k ih => exact GenContFract.IntFractPair.stream_succ_of_some ih (h k)

lemma irrational_iff_fract_ne_zero (x : ℝ) : Irrational x ↔ ∀ k, Int.fract (qc x k) ≠ 0 := by
  constructor
  · intro hx k; exact (fract_pos_of_irrational (irrational_qc hx k)).ne'
  · intro h ⟨q, hq⟩
    obtain ⟨n, hn⟩ := (GenContFract.terminates_iff_rat x).mpr ⟨q, hq.symm⟩
    have hn' : (GenContFract.of x).TerminatedAt n := hn
    rw [GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none,
      stream_eq h] at hn'
    exact Option.some_ne_none _ hn'

lemma of_h (x : ℝ) : (GenContFract.of x).h = (qp x 0 : ℝ) := GenContFract.of_h_eq_floor

lemma of_s_get? {x : ℝ} (hx : Irrational x) (k : ℕ) :
    (GenContFract.of x).s.get? k = some ⟨1, (qp x (k + 1) : ℝ)⟩ :=
  GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream
    (stream_eq ((irrational_iff_fract_ne_zero x).mp hx) (k + 1))

lemma tendsto_convs (x : ℝ) :
    Filter.Tendsto (GenContFract.of x).convs Filter.atTop (nhds x) :=
  GenContFract.of_convergence x

lemma eq_of_qp_eq {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    (h : ∀ k, qp x k = qp y k) : x = y := by
  have hof : GenContFract.of x = GenContFract.of y := by
    have hh : (GenContFract.of x).h = (GenContFract.of y).h := by rw [of_h, of_h, h]
    have hs : (GenContFract.of x).s = (GenContFract.of y).s :=
      Stream'.Seq.ext fun k => by rw [of_s_get? hx, of_s_get? hy, h]
    cases hgx : GenContFract.of x
    cases hgy : GenContFract.of y
    rw [hgx, hgy] at hh hs
    simp_all
  exact tendsto_nhds_unique (tendsto_convs x) (hof ▸ tendsto_convs y)

/-! ### The matrix of a period -/

/-- The matrix of one step `t ↦ c + 1/t`. -/
def Mc (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![c, 1; 1, 0]

/-- The matrix `[[P, P'], [Q, Q']]` of a period: `fc a t = (P t + P') / (Q t + Q')` (`fc_mat`).
Reversing the period transposes it (`mat_reverse`): this is Galois's "marche uniforme du calcul". -/
def mat (a : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ := (a.map Mc).prod

lemma mat_nil : mat [] = 1 := rfl

lemma mat_cons (c : ℤ) (l : List ℤ) : mat (c :: l) = Mc c * mat l := by
  simp [mat]

lemma mat_cons_apply (c : ℤ) (l : List ℤ) :
    mat (c :: l) 0 0 = c * mat l 0 0 + mat l 1 0 ∧ mat (c :: l) 0 1 = c * mat l 0 1 + mat l 1 1 ∧
    mat (c :: l) 1 0 = mat l 0 0 ∧ mat (c :: l) 1 1 = mat l 0 1 := by
  simp [mat_cons, Mc, Matrix.mul_apply, Fin.sum_univ_two]

lemma mat_reverse (a : List ℤ) : mat a.reverse = (mat a).transpose := by
  have hM : ∀ c, (Mc c).transpose = Mc c := fun c => by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [mat, Matrix.transpose_list_prod, List.map_map, List.map_reverse]
  congr 2
  exact List.map_congr_left fun c _ => (hM c).symm

lemma mat_nonneg {l : List ℤ} (hl : ∀ c ∈ l, 0 ≤ c) (i j : Fin 2) : 0 ≤ mat l i j := by
  revert i j
  induction l with
  | nil => intro i j; fin_cases i <;> fin_cases j <;> simp [mat_nil]
  | cons c l ih =>
    intro i j
    have hc : 0 ≤ c := hl c (by simp)
    have ih' := ih (fun d hd => hl d (by simp [hd]))
    obtain ⟨h1, h2, h3, h4⟩ := mat_cons_apply c l
    have := ih' 0 0; have := ih' 0 1; have := ih' 1 0; have := ih' 1 1
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h1, h2, h3, h4] <;>
      positivity

lemma mat_00_pos {l : List ℤ} (hl : ∀ c ∈ l, 1 ≤ c) : 1 ≤ mat l 0 0 := by
  induction l with
  | nil => simp [mat_nil]
  | cons c l ih =>
    have hc : 1 ≤ c := hl c (by simp)
    have ih' := ih (fun d hd => hl d (by simp [hd]))
    have h10 := mat_nonneg (l := l) (fun d hd => by linarith [hl d (by simp [hd])]) 1 0
    rw [(mat_cons_apply c l).1]; nlinarith

lemma mat_10_pos {l : List ℤ} (hl : ∀ c ∈ l, 1 ≤ c) (hne : l ≠ []) : 1 ≤ mat l 1 0 := by
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [(mat_cons_apply c l').2.2.1]; exact mat_00_pos fun d hd => hl d (by simp [hd])

lemma mat_01_pos {l : List ℤ} (hl : ∀ c ∈ l, 1 ≤ c) (hne : l ≠ []) : 1 ≤ mat l 0 1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons c l ih =>
    have hc : 1 ≤ c := hl c (by simp)
    have hl' : ∀ d ∈ l, 1 ≤ d := fun d hd => hl d (by simp [hd])
    have h11 := mat_nonneg (l := l) (fun d hd => by linarith [hl' d hd]) 1 1
    have h01 := mat_nonneg (l := l) (fun d hd => by linarith [hl' d hd]) 0 1
    rw [(mat_cons_apply c l).2.1]
    rcases eq_or_ne l [] with rfl | hne'
    · simp [mat_nil]
    · have := ih hl' hne'; nlinarith

lemma fc_mat {l : List ℤ} (hl : ∀ c ∈ l, 0 ≤ c) {t : ℝ} (ht : 0 < t) :
    0 < fc l t ∧ 0 < (mat l 1 0 : ℝ) * t + mat l 1 1 ∧
      fc l t * ((mat l 1 0 : ℝ) * t + mat l 1 1) = (mat l 0 0 : ℝ) * t + mat l 0 1 := by
  induction l with
  | nil => simp [fc, mat_nil, ht]
  | cons c l ih =>
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast hl c (by simp)
    obtain ⟨hf, hd, he⟩ := ih (fun d hd => hl d (by simp [hd]))
    obtain ⟨h1, h2, h3, h4⟩ := mat_cons_apply c l
    have hn : 0 < (mat l 0 0 : ℝ) * t + mat l 0 1 := by rw [← he]; positivity
    refine ⟨by simp only [fc]; positivity, by rw [h3, h4]; exact hn, ?_⟩
    have hinv : (fc l t)⁻¹ * ((mat l 0 0 : ℝ) * t + mat l 0 1) =
        (mat l 1 0 : ℝ) * t + mat l 1 1 := by rw [← he]; field_simp
    rw [h1, h2, h3, h4]; simp only [fc]; push_cast
    linear_combination hinv

lemma fc_append (l₁ l₂ : List ℤ) (t : ℝ) : fc (l₁ ++ l₂) t = fc l₁ (fc l₂ t) := by
  induction l₁ with
  | nil => rfl
  | cons c l ih => simp [fc, ih]

lemma fc_gt_one {l : List ℤ} (hl : ∀ c ∈ l, 1 ≤ c) {t : ℝ} (ht : 1 < t) : 1 < fc l t := by
  induction l with
  | nil => exact ht
  | cons c l ih =>
    have hc : (1 : ℝ) ≤ c := by exact_mod_cast hl c (by simp)
    have := ih (fun d hd => hl d (by simp [hd]))
    simp only [fc]; have : 0 < (fc l t)⁻¹ := by positivity
    linarith

lemma eq_fc_qc (x : ℝ) (k : ℕ) :
    x = fc ((List.range k).map (qp x)) (qc x k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, fc_append]
    simpa [fc, ← qc_eq x k] using ih

lemma qc_mod {x : ℝ} {n : ℕ} (h : qc x n = x) (k : ℕ) : qc x k = qc x (k % n) := by
  have key : ∀ q r, qc x (r + n * q) = qc x r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + n * (q + 1) = n + (r + n * q) by ring, ← qc_qc, h, ih]
  conv_lhs => rw [← Nat.mod_add_div k n]
  exact key _ _

lemma immPeriodique_of_qc {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0 < n) (h : qc x n = x) :
    ImmPeriodique x ((List.range n).map (qp x)) := by
  refine ⟨by simp [List.range_eq_nil]; omega, hx, fun k => ?_⟩
  have hk : k % n < n := Nat.mod_lt _ hn
  simp only [List.length_map, List.length_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp [qp, ← qc_mod h k]

namespace ImmPeriodique

variable {x : ℝ} {a : List ℤ}

lemma length_pos (h : ImmPeriodique x a) : 0 < a.length := List.length_pos_iff.mpr h.1

lemma qp_lt (h : ImmPeriodique x a) {i : ℕ} (hi : i < a.length) : qp x i = a[i] := by
  rw [h.2.2 i, Nat.mod_eq_of_lt hi, List.getD_eq_getElem]

lemma range (h : ImmPeriodique x a) : (List.range a.length).map (qp x) = a :=
  List.ext_getElem (by simp) fun i h1 _ => by
    simp only [List.getElem_map, List.getElem_range]
    exact h.qp_lt (by simpa using h1)

lemma qp_add (h : ImmPeriodique x a) (k : ℕ) : qp x (k + a.length) = qp x k := by
  rw [h.2.2, h.2.2, Nat.add_mod_right]

lemma pos (h : ImmPeriodique x a) : ∀ c ∈ a, 1 ≤ c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [← h.qp_lt hi]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [← h.qp_add 0, zero_add]; exact one_le_qp h.2.1 h.length_pos
  · exact one_le_qp h.2.1 hi0

lemma nonneg (h : ImmPeriodique x a) : ∀ c ∈ a, 0 ≤ c := fun c hc => by linarith [h.pos c hc]

lemma qc_length (h : ImmPeriodique x a) : qc x a.length = x :=
  eq_of_qp_eq (irrational_qc h.2.1 _) h.2.1 fun k => by rw [qp_qc, add_comm, h.qp_add]

lemma fixe (h : ImmPeriodique x a) : fc a x = x := by
  have := eq_fc_qc x a.length
  rw [h.range, h.qc_length] at this
  exact this.symm

lemma one_lt (h : ImmPeriodique x a) : 1 < x := by
  have h1 : (1 : ℝ) ≤ qp x 0 := by
    rw [← h.qp_add 0, zero_add]; exact_mod_cast one_le_qp h.2.1 h.length_pos
  have h2 : (qp x 0 : ℝ) ≤ x := Int.floor_le x
  exact lt_of_le_of_ne (h1.trans h2) (fun h' => h.2.1.ne_int 1 (by simp [← h']))

lemma unique {y : ℝ} (hx : ImmPeriodique x a) (hy : ImmPeriodique y a) : x = y :=
  eq_of_qp_eq hx.2.1 hy.2.1 fun k => by rw [hx.2.2, hy.2.2]

end ImmPeriodique

/-- The second-degree equation of a period: `Q t² + (Q' − P) t − P' = 0`, where
`[[P, P'], [Q, Q']]` is the matrix of the period. -/
noncomputable def quad (a : List ℤ) (t : ℝ) : ℝ :=
  (mat a 1 0 : ℝ) * t ^ 2 + ((mat a 1 1 : ℝ) - mat a 0 0) * t - mat a 0 1

noncomputable def poly (a : List ℤ) : ℚ[X] :=
  C (mat a 1 0 : ℚ) * X ^ 2 + C ((mat a 1 1 : ℚ) - mat a 0 0) * X + C (-(mat a 0 1 : ℚ))

lemma aeval_poly (a : List ℤ) (t : ℝ) : aeval t (poly a) = quad a t := by
  simp [poly, quad]; ring

lemma natDegree_poly {a : List ℤ} (hne : a ≠ []) (hl : ∀ c ∈ a, 1 ≤ c) :
    (poly a).natDegree = 2 := by
  have : (mat a 1 0 : ℚ) ≠ 0 := by
    have := mat_10_pos hl hne; exact_mod_cast (show mat a 1 0 ≠ 0 by omega)
  exact natDegree_quadratic this

lemma ImmPeriodique.quad_eq {x : ℝ} {a : List ℤ} (h : ImmPeriodique x a) : quad a x = 0 := by
  obtain ⟨_, _, he⟩ := fc_mat h.nonneg (by linarith [h.one_lt] : (0 : ℝ) < x)
  rw [h.fixe] at he; unfold quad; linear_combination he

lemma quad_neg_inv (a : List ℤ) {t : ℝ} (ht : t ≠ 0) :
    quad a (-1 / t) = -(quad a.reverse t) / t ^ 2 := by
  simp only [quad, mat_reverse, Matrix.transpose_apply]; field_simp; ring

lemma ImmPeriodique.quad_reverse {B : ℝ} {a : List ℤ} (h : ImmPeriodique B a.reverse) :
    quad a (-1 / B) = 0 := by
  rw [quad_neg_inv a (by linarith [h.one_lt] : B ≠ 0), h.quad_eq]; simp

lemma fc_gt_one' {l : List ℤ} (hne : l ≠ []) (hl : ∀ c ∈ l, 1 ≤ c) {t : ℝ} (ht : 0 < t) :
    1 < fc l t := by
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast hl c (by simp)
  have := (fc_mat (l := l') (fun d hd => by linarith [hl d (by simp [hd])]) ht).1
  simp only [fc]; have : 0 < (fc l' t)⁻¹ := by positivity
  linarith

lemma exists_pos_root (Q R P' : ℝ) (hQ : 0 < Q) (hP' : 0 < P') :
    ∃ B, 0 < B ∧ Q * B ^ 2 + R * B - P' = 0 := by
  set s := Real.sqrt (R ^ 2 + 4 * Q * P')
  have hs : s ^ 2 = R ^ 2 + 4 * Q * P' := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨(-R + s) / (2 * Q), div_pos (by nlinarith) (by linarith), ?_⟩
  field_simp
  linear_combination hs

lemma exists_immPeriodique {l : List ℤ} (hne : l ≠ []) (hl : ∀ c ∈ l, 1 ≤ c) :
    ∃ B, ImmPeriodique B l := by
  have hl0 : ∀ c ∈ l, 0 ≤ c := fun c hc => by linarith [hl c hc]
  have hQ : (1 : ℝ) ≤ mat l 1 0 := by exact_mod_cast mat_10_pos hl hne
  have hP' : (1 : ℝ) ≤ mat l 0 1 := by exact_mod_cast mat_01_pos hl hne
  obtain ⟨B, hB, hquad⟩ := exists_pos_root (mat l 1 0 : ℝ) ((mat l 1 1 : ℝ) - mat l 0 0)
    (mat l 0 1 : ℝ) (by linarith) (by linarith)
  replace hquad : quad l B = 0 := hquad
  have hfix : fc l B = B := by
    obtain ⟨_, hd, he⟩ := fc_mat hl0 hB
    have : (fc l B - B) * ((mat l 1 0 : ℝ) * B + mat l 1 1) = 0 := by
      simp only [quad] at hquad; linear_combination he - hquad
    linarith [(mul_eq_zero.mp this).resolve_right hd.ne']
  have hB1 : 1 < B := hfix ▸ fc_gt_one' hne hl hB
  -- the complete quotients of `B` run through the suffixes of the period
  have hstep : ∀ k (hk : k < l.length), qc B k = fc (l.drop k) B →
      qp B k = l[k] ∧ qc B (k + 1) = fc (l.drop (k + 1)) B := by
    intro k hk hqc
    rw [List.drop_eq_getElem_cons hk] at hqc
    set r := fc (l.drop (k + 1)) B
    have hr : 1 < r := fc_gt_one (fun c hc => hl c (List.mem_of_mem_drop hc)) hB1
    have hr0 : 0 < r⁻¹ := by positivity
    have hr1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    simp only [fc] at hqc
    have hfl : ⌊qc B k⌋ = l[k] := by
      rw [hqc, Int.floor_eq_iff]; constructor <;> linarith
    refine ⟨hfl, ?_⟩
    rw [qc_succ, hqc, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hr0.le, hr1⟩, inv_inv]
  have hall : ∀ k, k ≤ l.length → qc B k = fc (l.drop k) B := by
    intro k
    induction k with
    | zero => intro _; simp [hfix]
    | succ k ih => intro hk; exact (hstep k (by omega) (ih (by omega))).2
  have hper : qc B l.length = B := by rw [hall _ le_rfl]; simp [fc]
  have hn : 0 < l.length := List.length_pos_iff.mpr hne
  have hirr : Irrational B := by
    rw [irrational_iff_fract_ne_zero]
    intro k hk
    have hk' : Int.fract (qc B (k % l.length)) = 0 := by rwa [← qc_mod hper]
    have hlt : k % l.length < l.length := Nat.mod_lt _ hn
    have h1 := hall (k % l.length + 1) hlt
    rw [qc_succ, hk', inv_zero] at h1
    have := (fc_mat (l := l.drop (k % l.length + 1))
      (fun c hc => hl0 c (List.mem_of_mem_drop hc)) hB).1
    linarith
  refine ⟨B, ?_⟩
  have := immPeriodique_of_qc hirr hn hper
  convert this using 1
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact (hstep i h1 (hall i h1.le)).1.symm

lemma existsUnique_immPeriodique {l : List ℤ} (hne : l ≠ []) (hl : ∀ c ∈ l, 1 ≤ c) :
    ∃! B, ImmPeriodique B l := by
  obtain ⟨B, hB⟩ := exists_immPeriodique hne hl
  exact ⟨B, hB, fun y hy => hy.unique hB⟩

/-- A root shared with an irreducible rational quadratic forces the other root too. -/
lemma autre_racine {p q : ℚ[X]} (hq : q.natDegree = 2) {x y : ℝ} (hx : Irrational x)
    (hqx : aeval x q = 0) (hqy : aeval y q = 0) (hpx : aeval x p = 0) : aeval y p = 0 := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨q, hq0, hqx⟩).isIntegral
  have hdeg2 : 2 ≤ (minpoly ℚ x).natDegree :=
    (minpoly.two_le_natDegree_iff hint).mpr (by rintro ⟨r, rfl⟩; exact hx ⟨r, rfl⟩)
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ x hqx
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hq0 hr
  have hsum : (minpoly ℚ x).natDegree + r.natDegree = 2 := by
    rw [← natDegree_mul (minpoly.ne_zero hint) hr0, ← hr, hq]
  have hrdeg : r.natDegree = 0 := by omega
  rw [natDegree_eq_zero] at hrdeg
  obtain ⟨c, rfl⟩ := hrdeg
  have hc : c ≠ 0 := by rintro rfl; simp at hr0
  have hmy : aeval y (minpoly ℚ x) = 0 := by
    have := hqy
    rw [hr, map_mul, aeval_C] at this
    exact (mul_eq_zero.mp this).resolve_right (by simpa using hc)
  obtain ⟨t, ht⟩ := minpoly.dvd ℚ x hpx
  rw [ht, map_mul, hmy, zero_mul]

theorem theoreme_aux {p : ℚ[X]} {x : ℝ} {a : List ℤ} (hx : ImmPeriodique x a)
    (hp : aeval x p = 0) {B : ℝ} (hB : ImmPeriodique B a.reverse) :
    aeval (-1 / B) p = 0 ∧ -1 / B ≠ x := by
  refine ⟨autre_racine (natDegree_poly hx.1 hx.pos) hx.2.1 (by rw [aeval_poly, hx.quad_eq])
    (by rw [aeval_poly, hB.quad_reverse]) hp, ?_⟩
  have h1 := hB.one_lt; have h2 := hx.one_lt
  have : -1 / B < 0 := by apply div_neg_of_neg_of_pos <;> linarith
  linarith

/-! ### Pairs of conjugate roots, transformed equations, reduced pairs -/

/-- `y, y'` are the two distinct roots of the integer equation `A t² + B t + C = 0`. -/
structure Paire (y y' : ℝ) (A B C : ℤ) : Prop where
  hA : A ≠ 0
  hy : (A : ℝ) * y ^ 2 + B * y + C = 0
  hy' : (A : ℝ) * y' ^ 2 + B * y' + C = 0
  hne : y ≠ y'

namespace Paire

variable {y y' : ℝ} {A B C : ℤ}

lemma somme (h : Paire y y' A B C) : (A : ℝ) * (y + y') = -B := by
  have hsub : (y - y') * ((A : ℝ) * (y + y') + B) = 0 := by linear_combination h.hy - h.hy'
  have := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h.hne)
  linarith

lemma produit (h : Paire y y' A B C) : (A : ℝ) * y * y' = C := by
  linear_combination -h.hy + y * h.somme

lemma factor (h : Paire y y' A B C) (t : ℝ) :
    (A : ℝ) * t ^ 2 + B * t + C = A * (t - y) * (t - y') := by
  linear_combination t * h.somme - h.produit

lemma racine (h : Paire y y' A B C) {t : ℝ} (ht : (A : ℝ) * t ^ 2 + B * t + C = 0) :
    t = y ∨ t = y' := by
  rw [h.factor] at ht
  have hA : (A : ℝ) ≠ 0 := by exact_mod_cast h.hA
  rcases mul_eq_zero.mp ht with h1 | h1
  · left; exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hA)
  · right; exact sub_eq_zero.mp h1

lemma irrational' (h : Paire y y' A B C) (hy : Irrational y) : Irrational y' := by
  rintro ⟨r, hr⟩
  apply hy
  refine ⟨(-B / A - r : ℚ), ?_⟩
  have hA : (A : ℝ) ≠ 0 := by exact_mod_cast h.hA
  have := h.somme
  push_cast
  rw [hr]
  field_simp
  linarith

lemma symm (h : Paire y y' A B C) : Paire y' y A B C := ⟨h.hA, h.hy', h.hy, h.hne.symm⟩

lemma succ (h : Paire y y' A B C) (hy : Irrational y) :
    Paire (Int.fract y)⁻¹ (y' - ⌊y⌋)⁻¹ (A * ⌊y⌋ ^ 2 + B * ⌊y⌋ + C) (2 * A * ⌊y⌋ + B) A := by
  set a := ⌊y⌋
  have hy' := h.irrational' hy
  have hu : Int.fract y = y - a := rfl
  have hu0 : y - a ≠ 0 := sub_ne_zero.mpr (hy.ne_int a)
  have hv0 : y' - a ≠ 0 := sub_ne_zero.mpr (hy'.ne_int a)
  have hA : (A : ℝ) ≠ 0 := by exact_mod_cast h.hA
  rw [hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : (((A * a ^ 2 + B * a + C : ℤ)) : ℝ) = A * (a - y) * (a - y') := by
      push_cast; exact h.factor a
    rw [h0, Int.cast_zero] at h1
    have : (A : ℝ) * (a - y) * (a - y') ≠ 0 :=
      mul_ne_zero (mul_ne_zero hA (sub_ne_zero.mpr (hy.ne_int a).symm))
        (sub_ne_zero.mpr (hy'.ne_int a).symm)
    exact this h1.symm
  · set Y := (y - a)⁻¹
    have hY : Y * (y - a) = 1 := inv_mul_cancel₀ hu0
    push_cast
    linear_combination Y ^ 2 * h.hy - ((2 * A * a + B) * Y + A * (Y * (y - a) + 1)) * hY
  · set Y := (y' - a)⁻¹
    have hY : Y * (y' - a) = 1 := inv_mul_cancel₀ hv0
    push_cast
    linear_combination Y ^ 2 * h.hy' - ((2 * A * a + B) * Y + A * (Y * (y' - a) + 1)) * hY
  · intro h'
    exact h.hne (by simpa using inv_injective h')

end Paire

/-- The conjugate complete quotients: the other root of each transformed equation. -/
noncomputable def qcc (x x' : ℝ) : ℕ → ℝ
  | 0 => x'
  | n + 1 => (qcc x x' n - qp x n)⁻¹

/-- The coefficients of the successive transformed equations (Lagrange's method). -/
noncomputable def tri (x : ℝ) (T : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => T
  | n + 1 =>
    ((tri x T n).1 * qp x n ^ 2 + (tri x T n).2.1 * qp x n + (tri x T n).2.2,
      2 * (tri x T n).1 * qp x n + (tri x T n).2.1, (tri x T n).1)

@[simp] lemma qcc_zero (x x' : ℝ) : qcc x x' 0 = x' := rfl

lemma qcc_succ (x x' : ℝ) (n : ℕ) : qcc x x' (n + 1) = (qcc x x' n - qp x n)⁻¹ := rfl

lemma qcc_shift (x x' : ℝ) (k m : ℕ) : qcc (qc x k) (qcc x x' k) m = qcc x x' (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [qcc_succ, ih, qp_qc, ← add_assoc, qcc_succ]

lemma qcc_eq (x x' : ℝ) (n : ℕ) : qcc x x' n = qp x n + (qcc x x' (n + 1))⁻¹ := by
  rw [qcc_succ, inv_inv]; ring

lemma paire_tri {x x' : ℝ} {A B C : ℤ} (hx : Irrational x) (h : Paire x x' A B C) (n : ℕ) :
    Paire (qc x n) (qcc x x' n) (tri x (A, B, C) n).1 (tri x (A, B, C) n).2.1
      (tri x (A, B, C) n).2.2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.succ (irrational_qc hx n)

lemma disc_tri (x : ℝ) (A B C : ℤ) (n : ℕ) :
    (tri x (A, B, C) n).2.1 ^ 2 - 4 * (tri x (A, B, C) n).1 * (tri x (A, B, C) n).2.2 =
      B ^ 2 - 4 * A * C := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih]; simp only [tri]; ring

/-- Galois's condition on a pair of roots: one is `> 1`, the other lies between `0` and `-1`. -/
def Reduit (y y' : ℝ) : Prop := 1 < y ∧ -1 < y' ∧ y' < 0

lemma inv_mem_of_lt_neg_one {d : ℝ} (hd : d < -1) : -1 < d⁻¹ ∧ d⁻¹ < 0 := by
  have h1 : d⁻¹ * d = 1 := inv_mul_cancel₀ (by linarith)
  have h2 : d⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  exact ⟨by nlinarith, h2⟩

lemma one_le_qp_of_one_lt {x : ℝ} {n : ℕ} (h : 1 < qc x n) : (1 : ℝ) ≤ qp x n := by
  have : (1 : ℤ) ≤ qp x n := by unfold qp; rw [Int.le_floor]; exact_mod_cast h.le
  exact_mod_cast this

lemma reduit_succ {x x' : ℝ} (hx : Irrational x) {n : ℕ}
    (h : Reduit (qc x n) (qcc x x' n)) : Reduit (qc x (n + 1)) (qcc x x' (n + 1)) := by
  have ha := one_le_qp_of_one_lt h.1
  obtain ⟨h1, h2⟩ := inv_mem_of_lt_neg_one (show qcc x x' n - qp x n < -1 by linarith [h.2.2])
  exact ⟨one_lt_qc hx n.succ_pos, h1, h2⟩

lemma Paire.bornes {y y' : ℝ} {A B C : ℤ} (h : Paire y y' A B C) (hr : Reduit y y') :
    |A| ≤ B ^ 2 - 4 * A * C ∧ |B| ≤ B ^ 2 - 4 * A * C ∧ |C| ≤ B ^ 2 - 4 * A * C := by
  have hAC : A * C < 0 := by
    have hA : (A : ℝ) ≠ 0 := by exact_mod_cast h.hA
    have : (A : ℝ) * C = A ^ 2 * (y * y') := by rw [← h.produit]; ring
    have hyy : y * y' < 0 := mul_neg_of_pos_of_neg (by linarith [hr.1]) hr.2.2
    have : (A : ℝ) * C < 0 := by rw [this]; exact mul_neg_of_pos_of_neg (by positivity) hyy
    exact_mod_cast this
  have hC : C ≠ 0 := by rintro rfl; simp at hAC
  have hA1 : 1 ≤ |A| := Int.one_le_abs h.hA
  have hC1 : 1 ≤ |C| := Int.one_le_abs hC
  have habs : |A| * |C| = -(A * C) := by rw [← abs_mul, abs_of_neg hAC]
  have hB : |B| ≤ B ^ 2 := by
    rcases eq_or_ne B 0 with hB | hB
    · simp [hB]
    · have := Int.one_le_abs hB
      nlinarith [sq_abs B]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg B]

lemma floor_conj {x x' : ℝ} {n : ℕ} (h : Reduit (qc x n) (qcc x x' n)) :
    qp x n = ⌊-(qcc x x' (n + 1))⁻¹⌋ := by
  rw [qcc_succ, inv_inv, eq_comm, Int.floor_eq_iff]
  constructor <;> linarith [h.2.1, h.2.2]

lemma meme_triple {y y' z z' : ℝ} {A B C : ℤ} (h : Paire y y' A B C) (h' : Paire z z' A B C)
    (hr : Reduit y y') (hr' : Reduit z z') : y = z ∧ y' = z' := by
  constructor
  · rcases h.racine h'.hy with e | e
    · exact e.symm
    · exfalso; linarith [hr.2.2, hr'.1]
  · rcases h.racine h'.hy' with e | e
    · exfalso; linarith [hr.1, hr'.2.2]
    · exact e.symm

/-- **Purely periodic from a reduced pair on** (the heart of Galois's converse). -/
theorem periodique_of_reduit {x x' : ℝ} {A B C : ℤ} (hx : Irrational x) (h : Paire x x' A B C)
    (hr : Reduit x x') : ∃ n, 0 < n ∧ qc x n = x ∧ qcc x x' n = x' := by
  have hR : ∀ k, Reduit (qc x k) (qcc x x' k) := by
    intro k
    induction k with
    | zero => exact hr
    | succ k ih => exact reduit_succ hx ih
  have hP := paire_tri hx h
  set D := B ^ 2 - 4 * A * C
  have hmem : ∀ k, tri x (A, B, C) k ∈ Set.Icc (-D) D ×ˢ (Set.Icc (-D) D ×ˢ Set.Icc (-D) D) := by
    intro k
    obtain ⟨h1, h2, h3⟩ := (hP k).bornes (hR k)
    rw [disc_tri] at h1 h2 h3
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
  have hfin : (Set.Icc (-D) D ×ˢ (Set.Icc (-D) D ×ˢ Set.Icc (-D) D)).Finite :=
    (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))
  obtain ⟨i, j, hij, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  have hPj := hP j
  rw [← heq] at hPj
  have hfirst := meme_triple (hP i) hPj (hR i) (hR j)
  have back : ∀ k l, qc x (k + 1) = qc x (l + 1) → qcc x x' (k + 1) = qcc x x' (l + 1) →
      qc x k = qc x l ∧ qcc x x' k = qcc x x' l := by
    intro k l h1 h2
    have hq : qp x k = qp x l := by rw [floor_conj (hR k), floor_conj (hR l), h2]
    exact ⟨by rw [qc_eq x k, qc_eq x l, hq, h1], by rw [qcc_eq x x' k, qcc_eq x x' l, hq, h2]⟩
  have desc : ∀ t k, k + t = i → qc x k = qc x (k + (j - i)) ∧
      qcc x x' k = qcc x x' (k + (j - i)) := by
    intro t
    induction t with
    | zero =>
      intro k hk
      rw [add_zero] at hk; subst hk
      rw [show k + (j - k) = j by omega]; exact hfirst
    | succ t ih =>
      intro k hk
      obtain ⟨e1, e2⟩ := ih (k + 1) (by omega)
      rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega] at e1 e2
      exact back _ _ e1 e2
  obtain ⟨e1, e2⟩ := desc i 0 (by omega)
  exact ⟨j - i, by omega, by simpa using e1.symm, by simpa using e2.symm⟩

/-- **Some transformed pair is reduced** (Lagrange). -/
theorem exists_reduit {x x' : ℝ} {A B C : ℤ} (hx : Irrational x) (h : Paire x x' A B C) :
    ∃ k, Reduit (qc x k) (qcc x x' k) := by
  by_contra hcon'
  have hcon : ∀ k, ¬ Reduit (qc x k) (qcc x x' k) := fun k hk => hcon' ⟨k, hk⟩
  have hP := paire_tri hx h
  have hpos : ∀ k, 0 < k → 0 < qcc x x' k := by
    intro k hk
    rcases lt_trichotomy (qcc x x' k) 0 with hlt | heq | hgt
    · exfalso
      have ha := one_le_qp hx hk
      have ha' : (1 : ℝ) ≤ qp x k := by exact_mod_cast ha
      obtain ⟨h1, h2⟩ := inv_mem_of_lt_neg_one (show qcc x x' k - qp x k < -1 by linarith)
      exact hcon (k + 1) ⟨one_lt_qc hx k.succ_pos, h1, h2⟩
    · exact absurd heq ((hP k).irrational' (irrational_qc hx k)).ne_zero
    · exact hgt
  -- the leading coefficients decrease strictly in absolute value
  have hdec : ∀ k, ((tri x (A, B, C) (k + 1)).1).natAbs < ((tri x (A, B, C) k).1).natAbs := by
    intro k
    set a := qp x k
    have hu0 : 0 < qc x k - a := by
      have := fract_pos_of_irrational (irrational_qc hx k); exact this
    have hu1 : qc x k - a < 1 := Int.fract_lt_one _
    have hv0 : 0 < qcc x x' k - a := by
      have := hpos (k + 1) k.succ_pos
      rw [qcc_succ] at this; exact inv_pos.mp this
    have hv1 : qcc x x' k - a < 1 := by
      have h2 := hpos (k + 2) (by omega)
      rw [qcc_succ] at h2
      have h3 : qp x (k + 1) < qcc x x' (k + 1) := by linarith [inv_pos.mp h2]
      have h4 : (1 : ℝ) ≤ qp x (k + 1) := by exact_mod_cast one_le_qp hx k.succ_pos
      rw [qcc_succ] at h3
      have h5 : 1 < (qcc x x' k - a)⁻¹ := by linarith
      have h6 := (one_lt_inv₀ hv0).mp h5
      exact h6
    have hA : ((tri x (A, B, C) k).1 : ℝ) ≠ 0 := by exact_mod_cast (hP k).hA
    have hrel : ((tri x (A, B, C) (k + 1)).1 : ℝ) =
        (tri x (A, B, C) k).1 * ((qc x k - a) * (qcc x x' k - a)) := by
      have := (hP k).factor a
      simp only [tri]; push_cast
      linear_combination this
    have hlt : |((tri x (A, B, C) (k + 1)).1 : ℝ)| < |((tri x (A, B, C) k).1 : ℝ)| := by
      rw [hrel, abs_mul, abs_of_pos (mul_pos hu0 hv0)]
      have : (qc x k - a) * (qcc x x' k - a) < 1 := by nlinarith
      have hpos' : 0 < |((tri x (A, B, C) k).1 : ℝ)| := abs_pos.mpr hA
      nlinarith
    have : |(tri x (A, B, C) (k + 1)).1| < |(tri x (A, B, C) k).1| := by exact_mod_cast hlt
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have hle : ∀ k, ((tri x (A, B, C) k).1).natAbs + k ≤ ((tri x (A, B, C) 0).1).natAbs := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := hdec k; omega
  have := hle (((tri x (A, B, C) 0).1).natAbs + 1)
  omega

/-- Lagrange: complete quotients eventually repeat, from a reduced pair on. -/
theorem periodique_of_paire {x x' : ℝ} {A B C : ℤ} (hx : Irrational x) (h : Paire x x' A B C) :
    ∃ k n, 0 < n ∧ qc x (k + n) = qc x k ∧ Reduit (qc x k) (qcc x x' k) := by
  obtain ⟨k, hk⟩ := exists_reduit hx h
  obtain ⟨n, hn, h1, -⟩ := periodique_of_reduit (irrational_qc hx k) (paire_tri hx h k) hk
  exact ⟨k, n, hn, by rw [← qc_qc, h1], hk⟩

lemma periodique_of_qc {x : ℝ} (hx : Irrational x) {k n : ℕ} (hn : 0 < n)
    (h : qc x (k + n) = qc x k) : Periodique x := by
  refine ⟨hx, k, n, hn, fun m hm => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold qp
  rw [show k + r + n = (k + n) + r by ring, ← qc_qc, h, qc_qc]

/-! ### From rational polynomials of degree two to integer pairs -/

lemma aeval_quadratic (q : ℚ[X]) (hq : q.natDegree = 2) (t : ℝ) :
    aeval t q = (q.coeff 2 : ℝ) * t ^ 2 + (q.coeff 1 : ℝ) * t + (q.coeff 0 : ℝ) := by
  rw [aeval_eq_sum_range, hq]
  simp [Finset.sum_range_succ, Rat.smul_def]
  ring

lemma num_cast (r : ℚ) : ((r.num : ℤ) : ℝ) = (r : ℝ) * r.den := by
  have := Rat.mul_den_eq_num r
  exact_mod_cast this.symm

lemma exists_int_triple {q : ℚ[X]} (hq : q.natDegree = 2) :
    ∃ A B C : ℤ, A ≠ 0 ∧ ∀ t : ℝ, aeval t q = 0 ↔ (A : ℝ) * t ^ 2 + B * t + C = 0 := by
  set a := q.coeff 2
  set b := q.coeff 1
  set c := q.coeff 0
  have ha : a ≠ 0 := by
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have := leadingCoeff_ne_zero.mpr hq0
    rwa [leadingCoeff, hq] at this
  refine ⟨a.num * b.den * c.den, b.num * a.den * c.den, c.num * a.den * b.den, ?_, fun t => ?_⟩
  · have : a.num ≠ 0 := Rat.num_ne_zero.mpr ha
    positivity
  · have hN : (a.den : ℝ) * b.den * c.den ≠ 0 := by positivity
    rw [aeval_quadratic q hq]
    push_cast
    rw [num_cast, num_cast, num_cast]
    constructor
    · intro h0
      linear_combination (a.den : ℝ) * b.den * c.den * h0
    · intro h0
      have : (a.den : ℝ) * b.den * c.den * (a * t ^ 2 + b * t + c) = 0 := by
        linear_combination h0
      exact (mul_eq_zero.mp this).resolve_left hN

lemma paire_of_poly {q : ℚ[X]} (hq : q.natDegree = 2) {x x' : ℝ} (hx : aeval x q = 0)
    (hx' : aeval x' q = 0) (hne : x ≠ x') : ∃ A B C : ℤ, Paire x x' A B C ∧
      ∀ t : ℝ, aeval t q = 0 ↔ (A : ℝ) * t ^ 2 + B * t + C = 0 := by
  obtain ⟨A, B, C, hA, hiff⟩ := exists_int_triple hq
  exact ⟨A, B, C, ⟨hA, (hiff x).mp hx, (hiff x').mp hx', hne⟩, hiff⟩

lemma racines_deux {q : ℚ[X]} (hq : q.natDegree = 2) {x x' : ℝ} (hx : aeval x q = 0)
    (hx' : aeval x' q = 0) (hne : x ≠ x') {t : ℝ} (ht : aeval t q = 0) : t = x ∨ t = x' := by
  obtain ⟨A, B, C, hP, hiff⟩ := paire_of_poly hq hx hx' hne
  exact hP.racine ((hiff t).mp ht)

lemma autre_racine_existe {q : ℚ[X]} (hq : q.natDegree = 2) {x : ℝ} (hx : aeval x q = 0)
    (hirr : Irrational x) : ∃ x', x' ≠ x ∧ aeval x' q = 0 := by
  obtain ⟨A, B, C, hA, hiff⟩ := exists_int_triple hq
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  have h0 := (hiff x).mp hx
  refine ⟨-B / A - x, fun h => hirr ⟨-B / (2 * A), ?_⟩, (hiff _).mpr ?_⟩
  · have hx2 : (A : ℝ) * (2 * x) = -B := by
      have h' := h; field_simp at h'; linarith
    push_cast; field_simp; linarith
  · field_simp; linear_combination (A : ℝ) * h0

/-! ### Helpers for the units -/

noncomputable def polyZ (u v w : ℤ) : ℚ[X] := C (u : ℚ) * X ^ 2 + C (v : ℚ) * X + C (w : ℚ)

lemma aeval_polyZ (u v w : ℤ) (t : ℝ) : aeval t (polyZ u v w) = (u : ℝ) * t ^ 2 + v * t + w := by
  simp [polyZ]

lemma natDegree_polyZ {u : ℤ} (hu : u ≠ 0) (v w : ℤ) : (polyZ u v w).natDegree = 2 :=
  natDegree_quadratic (by exact_mod_cast hu)

lemma irrational_neg_inv {B : ℝ} (h : Irrational B) : Irrational (-1 / B) := by
  rw [neg_div, one_div]; exact (irrational_inv_iff.mpr h).neg

lemma ImmPeriodique.exists_reverse {x : ℝ} {a : List ℤ} (h : ImmPeriodique x a) :
    ∃! B, ImmPeriodique B a.reverse :=
  existsUnique_immPeriodique (by simpa using h.1) (fun c hc => h.pos c (List.mem_reverse.mp hc))

lemma neg_inv_mem {B : ℝ} (h : 1 < B) : -1 < -1 / B ∧ -1 / B < 0 := by
  have h1 : 1 / B < 1 := by rw [div_lt_one (by linarith)]; exact h
  have h2 : 0 < 1 / B := by positivity
  rw [neg_div]; constructor <;> linarith

/-- An immediately periodic root of a quadratic with two distinct roots: the other root is
`-1/B`. -/
lemma Paire.autre_eq {y y' : ℝ} {A B C : ℤ} (hP : Paire y y' A B C) {a : List ℤ}
    (hy : ImmPeriodique y a) {b : ℝ} (hb : ImmPeriodique b a.reverse) : y' = -1 / b := by
  have hroot := (theoreme_aux (p := polyZ A B C) hy (by rw [aeval_polyZ]; exact hP.hy) hb)
  rw [aeval_polyZ] at hroot
  rcases hP.racine hroot.1 with e | e
  · exact absurd e hroot.2
  · exact e.symm

lemma caracterisation_paire {y y' : ℝ} {A B C : ℤ} (hirr : Irrational y)
    (hP : Paire y y' A B C) : (∃ a, ImmPeriodique y a) ↔ Reduit y y' := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, -⟩ := ha.exists_reverse
    rw [hP.autre_eq ha hb]
    exact ⟨ha.one_lt, neg_inv_mem hb.one_lt⟩
  · intro hr
    obtain ⟨n, hn, h1, -⟩ := periodique_of_reduit hirr hP hr
    exact ⟨_, immPeriodique_of_qc hirr hn h1⟩

lemma paire_quad {x B : ℝ} {a : List ℤ} (hx : ImmPeriodique x a)
    (hB : ImmPeriodique B a.reverse) :
    Paire x (-1 / B) (mat a 1 0) (mat a 1 1 - mat a 0 0) (-mat a 0 1) := by
  have hQ := mat_10_pos hx.pos hx.1
  have e1 := hx.quad_eq
  have e2 := hB.quad_reverse
  unfold quad at e1 e2
  refine ⟨by omega, by push_cast; linarith, by push_cast; linarith, ?_⟩
  have := hx.one_lt; have := (neg_inv_mem hB.one_lt).2; intro h; linarith

lemma fixe_iff_quad {l : List ℤ} (hl : ∀ c ∈ l, 0 ≤ c) {t : ℝ} (ht : 0 < t) :
    fc l t = t ↔ quad l t = 0 := by
  obtain ⟨_, hd, he⟩ := fc_mat hl ht
  unfold quad
  constructor
  · intro h; rw [h] at he; linear_combination he
  · intro h
    have : (fc l t - t) * ((mat l 1 0 : ℝ) * t + mat l 1 1) = 0 := by linear_combination he - h
    linarith [(mul_eq_zero.mp this).resolve_right hd.ne']

lemma qc_step {x v w : ℝ} {n : ℕ} (c : ℤ) (h : qc x n = v) (h1 : (c : ℝ) ≤ v)
    (h2 : v < c + 1) (hw : (v - c) * w = 1) : qp x n = c ∧ qc x (n + 1) = w := by
  have hfl : qp x n = c := by unfold qp; rw [h, Int.floor_eq_iff]; exact ⟨h1, h2⟩
  refine ⟨hfl, ?_⟩
  rw [qc_succ, h, Int.fract, show ⌊v⌋ = c from h ▸ hfl]
  exact inv_eq_of_mul_eq_one_right hw

lemma sqrt_ten : Real.sqrt 10 ^ 2 = 10 ∧ 3 < Real.sqrt 10 ∧ Real.sqrt 10 < 4 := by
  have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg _
  exact ⟨hs, by nlinarith, by nlinarith⟩

lemma irrational_sqrt_ten : Irrational (Real.sqrt 10) := by
  have h10 : ¬ IsSquare 10 := by
    rintro ⟨r, hr⟩
    have : r ≤ 4 := by nlinarith
    interval_cases r <;> omega
  have := irrational_sqrt_natCast_iff.mpr h10
  simpa using this

/-- The positive root of `3y² − 2y − 3 = 0`. -/
noncomputable def yplus : ℝ := (1 + √10) / 3

lemma irrational_yplus : Irrational yplus := by
  have := (irrational_sqrt_ten.intCast_add 1).div_natCast (m := 3) (by norm_num)
  simpa [yplus] using this

/-- The expansion of `y₊`: `[1; 2, 1, 1, 2, 1, …]`. -/
lemma yplus_qc : qp yplus 0 = 1 ∧ qp yplus 1 = 2 ∧ qp yplus 2 = 1 ∧ qc yplus 3 = yplus := by
  obtain ⟨hs, h3, h4⟩ := sqrt_ten
  obtain ⟨a0, q1⟩ := qc_step (x := yplus) (n := 0) (v := (1 + √10) / 3) 1 rfl
    (by push_cast; linarith)
    (by push_cast; linarith) (w := (√10 + 2) / 2)
    (by push_cast; linear_combination hs / 6)
  obtain ⟨a1, q2⟩ := qc_step (x := yplus) 2 q1 (by push_cast; linarith) (by push_cast; linarith)
    (w := (√10 + 2) / 3) (by push_cast; linear_combination hs / 6)
  obtain ⟨a2, q3⟩ := qc_step (x := yplus) 1 q2 (by push_cast; linarith) (by push_cast; linarith)
    (w := yplus) (by unfold yplus; push_cast; linear_combination hs / 9)
  exact ⟨a0, a1, a2, q3⟩

lemma yplus_immPeriodique : ImmPeriodique yplus [1, 2, 1] := by
  obtain ⟨a0, a1, a2, q3⟩ := yplus_qc
  have := immPeriodique_of_qc irrational_yplus (n := 3) (by norm_num) q3
  simpa [List.range_succ, a0, a1, a2] using this

/-- The larger root `(8 + √10)/3` of `3x² − 16x + 18` is periodic but not immediately periodic
(its conjugate `(8 − √10)/3` is positive). -/
lemma exemple_non_imm :
    Periodique ((8 + √10) / 3) ∧ ¬ ∃ a, ImmPeriodique ((8 + √10) / 3) a := by
  obtain ⟨hs, h3, h4⟩ := sqrt_ten
  have hirr : Irrational ((8 + √10) / 3) := by
    have := (irrational_sqrt_ten.intCast_add 8).div_natCast (m := 3) (by norm_num)
    simpa using this
  have hP : Paire ((8 + √10) / 3) ((8 - √10) / 3) 3 (-16) 18 :=
    ⟨by norm_num, by push_cast; linear_combination hs / 3, by push_cast; linear_combination hs / 3,
      by intro h; linarith⟩
  obtain ⟨k, n, hn, h1, -⟩ := periodique_of_paire hirr hP
  refine ⟨periodique_of_qc hirr hn h1, fun h => ?_⟩
  have := ((caracterisation_paire hirr hP).mp h).2.2
  linarith

/-! ### Lagrange's transformées of an equation of any degree -/

/-- The first `k` terms `[a₀, …, a_{k−1}]` of the continued fraction of `x`. -/
noncomputable abbrev pref (x : ℝ) (k : ℕ) : List ℤ := (List.range k).map (qp x)

/-- **The transformée** of the equation `p = 0` after Lagrange's substitutions
`x = c₀ + 1/y₁`, `y₁ = c₁ + 1/y₂`, …, `y_{k−1} = c_{k−1} + 1/y` (`l = [c₀, …, c_{k−1}]`), with the
denominators cleared: `(Q y + Q')ⁿ · p((P y + P')/(Q y + Q'))`, where `n = deg p` and
`[[P, P'], [Q, Q']] = mat l`. For `k = 1` it is `yⁿ p(c₀ + 1/y)`, Lagrange's first transformée. -/
noncomputable def transformee (p : ℚ[X]) (l : List ℤ) : ℚ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) *
    (C (mat l 0 0 : ℚ) * X + C (mat l 0 1 : ℚ)) ^ i *
    (C (mat l 1 0 : ℚ) * X + C (mat l 1 1 : ℚ)) ^ (p.natDegree - i)

lemma aeval_transformee (p : ℚ[X]) (l : List ℤ) {t : ℝ}
    (hD : (mat l 1 0 : ℝ) * t + mat l 1 1 ≠ 0) :
    aeval t (transformee p l) = ((mat l 1 0 : ℝ) * t + mat l 1 1) ^ p.natDegree *
      aeval (((mat l 0 0 : ℝ) * t + mat l 0 1) / ((mat l 1 0 : ℝ) * t + mat l 1 1)) p := by
  rw [aeval_eq_sum_range (p := p), Finset.mul_sum]
  simp only [transformee, map_sum, map_mul, map_pow, map_add, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : ((mat l 1 0 : ℝ) * t + mat l 1 1) ^ p.natDegree =
      ((mat l 1 0 : ℝ) * t + mat l 1 1) ^ (p.natDegree - i) *
        ((mat l 1 0 : ℝ) * t + mat l 1 1) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  have hD' : t * (mat l 1 0 : ℝ) + mat l 1 1 ≠ 0 := by rwa [mul_comm] at hD
  rw [hpow, div_pow, Rat.smul_def]
  simp only [eq_ratCast, Rat.cast_intCast]
  field_simp

lemma fc_mat_cons {c : ℤ} {l : List ℤ} (hl : ∀ d ∈ l, 0 ≤ d) {t : ℝ} (ht : 0 < t) :
    0 < (mat (c :: l) 1 0 : ℝ) * t + mat (c :: l) 1 1 ∧
      fc (c :: l) t * ((mat (c :: l) 1 0 : ℝ) * t + mat (c :: l) 1 1) =
        (mat (c :: l) 0 0 : ℝ) * t + mat (c :: l) 0 1 := by
  obtain ⟨hf, hd, he⟩ := fc_mat hl ht
  obtain ⟨h1, h2, h3, h4⟩ := mat_cons_apply c l
  have hn : 0 < (mat l 0 0 : ℝ) * t + mat l 0 1 := by rw [← he]; positivity
  rw [h1, h2, h3, h4]; push_cast
  refine ⟨hn, ?_⟩
  have hff : (fc l t)⁻¹ * fc l t = 1 := inv_mul_cancel₀ hf.ne'
  simp only [fc]
  linear_combination (-(fc l t)⁻¹) * he + ((mat l 1 0 : ℝ) * t + mat l 1 1) * hff

/-- `fc l t = (P t + P')/(Q t + Q')` for `t > 0`, when all terms but the first are `≥ 0`. -/
lemma fc_mat_tail {l : List ℤ} (hl : ∀ d ∈ l.tail, 0 ≤ d) {t : ℝ} (ht : 0 < t) :
    0 < (mat l 1 0 : ℝ) * t + mat l 1 1 ∧
      fc l t * ((mat l 1 0 : ℝ) * t + mat l 1 1) = (mat l 0 0 : ℝ) * t + mat l 0 1 := by
  cases l with
  | nil => simp [fc, mat_nil]
  | cons c l => exact fc_mat_cons hl ht

lemma fc_injective (l : List ℤ) : Function.Injective (fc l) := by
  induction l with
  | nil => intro s u h; exact h
  | cons c l ih => intro s u h; simp only [fc] at h; exact ih (inv_injective (add_left_cancel h))

lemma pref_tail {x : ℝ} (hx : Irrational x) (k : ℕ) : ∀ d ∈ (pref x k).tail, 0 ≤ d := by
  intro d hd
  cases k with
  | zero => simp [pref] at hd
  | succ m =>
    simp only [pref, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map,
      List.mem_map, List.mem_range, Function.comp_apply] at hd
    obtain ⟨i, -, rfl⟩ := hd
    linarith [one_le_qp hx i.succ_pos]

/-- For `t > 0`, `t` is a root of the transformée iff `fc l t` is a root of the equation. -/
lemma aeval_transformee_pos (p : ℚ[X]) {l : List ℤ} (hl : ∀ d ∈ l.tail, 0 ≤ d) {t : ℝ}
    (ht : 0 < t) : aeval t (transformee p l) = 0 ↔ aeval (fc l t) p = 0 := by
  obtain ⟨hD, he⟩ := fc_mat_tail hl ht
  rw [aeval_transformee p l hD.ne', ← he, mul_div_assoc, div_self hD.ne', mul_one]
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hD.ne')
  · intro h; rw [h, mul_zero]

/-- The transformée of a nonzero equation is nonzero. -/
lemma transformee_ne_zero {p : ℚ[X]} (hp : p ≠ 0) {l : List ℤ} (hl : ∀ d ∈ l.tail, 0 ≤ d) :
    transformee p l ≠ 0 := by
  intro hT
  have hroots : fc l '' Set.Ioi 0 ⊆ {r : ℝ | IsRoot (p.map (algebraMap ℚ ℝ)) r} := by
    rintro _ ⟨t, ht, rfl⟩
    have h0 := (aeval_transformee_pos p hl (Set.mem_Ioi.mp ht)).mp (by rw [hT, map_zero])
    simpa [IsRoot, eval_map, ← aeval_def] using h0
  have hinf : (fc l '' Set.Ioi 0).Infinite :=
    (Set.infinite_image_iff (fc_injective l).injOn).mpr (Set.Ioi_infinite 0)
  apply hp
  apply Polynomial.map_injective _ (algebraMap ℚ ℝ).injective
  rw [Polynomial.map_zero]
  exact Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono hroots)

/-- The `k`-th complete quotient of a root is a root of the `k`-th transformée. -/
lemma aeval_transformee_qc (p : ℚ[X]) {x : ℝ} (hx : Irrational x) (k : ℕ) :
    aeval (qc x k) (transformee p (pref x k)) = 0 ↔ aeval x p = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hD : (mat (pref x 0) 1 0 : ℝ) * qc x 0 + mat (pref x 0) 1 1 = 1 := by
      simp [pref, mat_nil]
    have hN : (mat (pref x 0) 0 0 : ℝ) * qc x 0 + mat (pref x 0) 0 1 = x := by
      simp [pref, mat_nil]
    rw [aeval_transformee p _ (by rw [hD]; norm_num), hD, hN, one_pow, one_mul, div_one]
  · rw [aeval_transformee_pos p (pref_tail hx k) (by linarith [one_lt_qc hx hk])]
    rw [← eq_fc_qc x k]

/-!
## [fractions.lagrange] Lagrange's theorem (cited)

*(p. 1)*

> On sait que si, par la méthode du Lagrange, on développe en fraction continue une des racines d'une équation du second degré, cette fraction continue sera périodique, …

**Lean reading.** Galois cites ("On sait") Lagrange's theorem without proof. Read: if `x` is an
irrational real root of a rational polynomial of degree 2, its continued fraction (floor algorithm,
= mathlib's `GenContFract.of x`) is periodic from some index on (`Periodique x`). The hypothesis
that `x` is irrational is Galois's tacit one: an "équation du second degré" with a rational root
has a terminating fraction, which is not what he calls periodic. The proof is the classical one
(see the file header): some transformed pair of roots becomes reduced (`exists_reduit`), and from
there the complete quotients repeat (`periodique_of_reduit`).

**Status.** proved (reading)
-/

theorem lagrange {q : ℚ[X]} (hq : q.natDegree = 2) {x : ℝ} (hx : aeval x q = 0)
    (hirr : Irrational x) : Periodique x := by
  obtain ⟨x', hne, hx'⟩ := autre_racine_existe hq hx hirr
  obtain ⟨A, B, C, hP, -⟩ := paire_of_poly hq hx hx' hne.symm
  obtain ⟨k, n, hn, h1, -⟩ := periodique_of_paire hirr hP
  exact periodique_of_qc hirr hn h1

/-!
## [fractions.facteur_second_degre] Roots of a rational quadratic factor

*(p. 1)*

> … et qu'il en sera encore de même de l'une des racines d'une équation de degré quelconque, si cette racine est racine d'un facteur rationnel du second degré du premier membre de la proposée, auquel cas cette équation aura, tout au moins, une autre racine qui sera également périodique.

**Lean reading.** For `p q : ℚ[X]` with `q ∣ p`, `deg q = 2`, and an irrational real root `x` of
`q`: `x` is a root of `p` with a periodic continued fraction, and `p` has another real root `x' ≠ x`
(the other root of `q`) whose continued fraction is periodic too. As in `fractions.lagrange`, the
factor is tacitly irreducible over `ℚ` (equivalently its roots are irrational); this is the only
hypothesis added.

**Status.** proved (reading)
-/

theorem facteur_second_degre {p q : ℚ[X]} (hqp : q ∣ p) (hq : q.natDegree = 2) {x : ℝ}
    (hx : aeval x q = 0) (hirr : Irrational x) :
    aeval x p = 0 ∧ Periodique x ∧
      ∃ x', x' ≠ x ∧ aeval x' q = 0 ∧ aeval x' p = 0 ∧ Periodique x' := by
  obtain ⟨r, rfl⟩ := hqp
  obtain ⟨x', hne, hx'⟩ := autre_racine_existe hq hx hirr
  obtain ⟨A, B, C, hP, -⟩ := paire_of_poly hq hx hx' hne.symm
  refine ⟨by simp [hx], lagrange hq hx hirr, x', hne, hx', by simp [hx'],
    lagrange hq hx' (hP.irrational' hirr)⟩

/-!
## [fractions.transformee_periodique] Some transformée has an immediately periodic root

*(p. 2)*

> Dans l'un et dans l'autre cas, la fraction continue pourra d'ailleurs être immédiatement périodique ou ne l'être pas immédiatement; mais, lorsque cette dernière circonstance aura lieu, il y aura du moins une des transformées dont une des racines sera immédiatement périodique.

**Lean reading.** The `k`-th transformée of Lagrange's method is the equation obtained from the
proposed one `p = 0` by the substitutions `x = a₀ + 1/y₁, …, y_{k−1} = a_{k−1} + 1/y`, denominators
cleared (`transformee p (pref x k)`, a nonzero rational polynomial when `p ≠ 0`); its root is the
complete quotient `qc x k`, with `x = [a₀; …, a_{k−1}, qc x k]` (`eq_fc_qc`). "Dans l'un et dans
l'autre cas" covers a root `x` of a rational quadratic `q` (take `p = q`) and a root of an equation
`p` of any degree that is also a root of such a `q`. Read: for `x` irrational, root of `q` of degree
2 and of `p ≠ 0`, there is `k` such that `qc x k` is a root of the `k`-th transformée of `p` and is
immediately periodic (`transformee_periodique`). It follows from Lagrange's theorem as proved in
`fractions.lagrange` (the complete quotients repeat from a reduced pair on). The clause "pourra
… être immédiatement périodique ou ne l'être pas" (both cases occur) is checked on Galois's own
example (`transformee_periodique_deux_cas`): `y₊ = (1 + √10)/3` is immediately periodic, while
`(8 + √10)/3` is periodic but not immediately periodic.

**Status.** proved (reading)
-/

theorem transformee_periodique {p q : ℚ[X]} (hq : q.natDegree = 2) {x : ℝ} (hx : aeval x q = 0)
    (hirr : Irrational x) (hp : p ≠ 0) (hpx : aeval x p = 0) :
    ∃ k, x = fc (pref x k) (qc x k) ∧ transformee p (pref x k) ≠ 0 ∧
      aeval (qc x k) (transformee p (pref x k)) = 0 ∧ ∃ a, ImmPeriodique (qc x k) a := by
  obtain ⟨x', hne, hx'⟩ := autre_racine_existe hq hx hirr
  obtain ⟨A, B, C, hP, -⟩ := paire_of_poly hq hx hx' hne.symm
  obtain ⟨k, n, hn, h1, -⟩ := periodique_of_paire hirr hP
  refine ⟨k, eq_fc_qc x k, transformee_ne_zero hp (pref_tail hirr k),
    (aeval_transformee_qc p hirr k).mpr hpx, _, immPeriodique_of_qc (irrational_qc hirr k) hn ?_⟩
  rw [qc_qc, h1]

theorem transformee_periodique_deux_cas :
    (∃ a, ImmPeriodique yplus a) ∧ Periodique ((8 + √10) / 3) ∧
      ¬ ∃ a, ImmPeriodique ((8 + √10) / 3) a :=
  ⟨⟨_, yplus_immPeriodique⟩, exemple_non_imm⟩

/-!
## [fractions.theoreme] Théorème

*(p. 2)*

> Si une des racines d'une équation de degré quelconque est une fraction continue immédiatement périodique, cette équation aura nécessairement une autre racine également périodique que l'on obtiendra en divisant l'unité négative par cette même fraction continue périodique, écrite dans un ordre inverse.

**Lean reading.** For any `p : ℚ[X]` (any degree) and `x` immediately periodic of period `a` (of
any length) with `p(x) = 0`: the number `B` of period `a.reverse` exists and is unique, and for it
`p(−1/B) = 0`, `−1/B ≠ x` (it is another root) and `−1/B` is periodic. Galois's proof treats
periods of four terms and appeals to "la marche uniforme du calcul" for the rest; here every
length is done at once with the matrix of the period, whose transpose is the matrix of the reversed
period (`mat_reverse`): `x` is a root of `Q t² + (Q'−P) t − P'`, `B` of `P' t² + (Q'−P) t − Q`, so
`−1/B` is a root of the former, and the rational quadratic `poly a` divides into `p` through the
minimal polynomial (`autre_racine`). Galois's last step ("en mettant continuellement pour x, dans
son second membre, ce même second membre … c'est donc là l'autre valeur de x") is a gap: he does
not show that the infinite substitution converges, nor that its value is the *other* root rather
than `x` itself; here this is replaced by the sign argument `−1/B < 0 < x`. The first display of the
1897 text reads `a − x = a + 1/(b + …)`, a misprint for `x = a + 1/(b + …)`.

**Status.** proved
-/

theorem theoreme {p : ℚ[X]} {x : ℝ} {a : List ℤ} (hx : ImmPeriodique x a)
    (hp : aeval x p = 0) :
    (∃! B, ImmPeriodique B a.reverse) ∧
      ∀ B, ImmPeriodique B a.reverse → aeval (-1 / B) p = 0 ∧ -1 / B ≠ x ∧ Periodique (-1 / B) := by
  refine ⟨hx.exists_reverse, fun B hB => ?_⟩
  obtain ⟨h1, h2⟩ := theoreme_aux hx hp hB
  refine ⟨h1, h2, lagrange (natDegree_poly hx.1 hx.pos) ?_ (irrational_neg_inv hB.2.1)⟩
  rw [aeval_poly, hB.quad_reverse]

/-!
## [fractions.equation_correlative] The second-degree equation of the root and its corrélative

*(p. 2)*

> … l'équation du second degré, à laquelle appartiendra cette racine, et qui contiendra conséquemment sa corrélative, sera …

**Lean reading.** The displayed equation is `x = a + 1/(b + 1/(c + 1/(d + 1/x)))`, i.e.
`fc a x = x`. Proved for a period `a` of any length: an immediately periodic `x` satisfies
`fc a x = x`; for `t > 0` this fixed-point equation is equivalent to the integer quadratic
`quad a t = Q t² + (Q' − P) t − P' = 0`, which has `Q ≥ 1`, so it is genuinely of the second degree;
and its two roots are exactly `x` and the corrélative `−1/B` (`B` of reversed period).

**Status.** proved
-/

theorem equation_correlative {x : ℝ} {a : List ℤ} (hx : ImmPeriodique x a) :
    fc a x = x ∧ (∀ t, 0 < t → (fc a t = t ↔ quad a t = 0)) ∧ 1 ≤ mat a 1 0 ∧ quad a x = 0 ∧
      ∀ B, ImmPeriodique B a.reverse → ∀ t, quad a t = 0 ↔ t = x ∨ t = -1 / B := by
  refine ⟨hx.fixe, fun t ht => fixe_iff_quad hx.nonneg ht, mat_10_pos hx.pos hx.1, hx.quad_eq,
    fun B hB t => ?_⟩
  have hP := paire_quad hx hB
  have key : quad a t = (mat a 1 0 : ℝ) * t ^ 2 + ((mat a 1 1 - mat a 0 0 : ℤ) : ℝ) * t +
      ((-mat a 0 1 : ℤ) : ℝ) := by unfold quad; push_cast; ring
  constructor
  · intro h; rw [key] at h; exact hP.racine h
  · rintro (rfl | rfl)
    · exact hx.quad_eq
    · exact hB.quad_reverse

/-!
## [fractions.renversement] The equation rewritten with the period reversed

*(p. 3)*

> or, on tire de là successivement … c'est-à-dire … c'est donc toujours là l'équation du second degré qui donne les deux racines dont il s'agit; …

**Lean reading.** Galois's chain of manipulations turns `x = a + 1/(b + 1/(c + 1/(d + 1/x)))` into
`x = −1/(d + 1/(c + 1/(b + 1/(a − x))))`, i.e. `−1/x` is a fixed point of the reversed fraction
`[d; c, b, a, ·]`. Since `−1/x < 0`, the fixed-point equation of the reversed fraction is read in
its cleared form `quad a.reverse (−1/x) = 0`. Statement: for `t ≠ 0` and any period `a`,
`quad a t = 0 ↔ quad a.reverse (−1/t) = 0` (the same second-degree equation). For the negative root
the display holds literally (`renversement_litteral`): for `t < 0`, `quad a t = 0` iff
`t = −1/(d + 1/(c + 1/(b + 1/(a − t))))`, written `t = −1 / fc a.reverse (−1/t)`.

**Status.** proved (reading)
-/

theorem renversement (a : List ℤ) {t : ℝ} (ht : t ≠ 0) :
    quad a t = 0 ↔ quad a.reverse (-1 / t) = 0 := by
  rw [quad_neg_inv a.reverse ht, List.reverse_reverse]
  constructor
  · intro h; rw [h]; simp
  · intro h
    have : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp at h
    linarith

/-- Galois's display itself, for the negative root (where `−1/t > 0`, so every denominator of the
reversed fraction is positive): `t = −1/(d + 1/(c + 1/(b + 1/(a + 1/(−1/t)))))`, and
`a + 1/(−1/t) = a − t`. -/
theorem renversement_litteral {a : List ℤ} (hl : ∀ c ∈ a, 0 ≤ c) {t : ℝ} (ht : t < 0) :
    quad a t = 0 ↔ t = -1 / fc a.reverse (-1 / t) := by
  have hu : 0 < -1 / t := div_pos_of_neg_of_neg (by norm_num) ht
  have hl' : ∀ c ∈ a.reverse, 0 ≤ c := fun c hc => hl c (List.mem_reverse.mp hc)
  rw [renversement a ht.ne, ← fixe_iff_quad hl' hu]
  constructor
  · intro h; rw [h]; field_simp
  · intro h
    generalize fc a.reverse (-1 / t) = f at h ⊢
    have hf : f ≠ 0 := by
      intro h0; rw [h0, div_zero] at h; linarith
    have e : t * f = -1 := by rw [h]; field_simp
    rw [eq_div_iff ht.ne]
    linarith

/-!
## [fractions.inferieure_unite] A root below unity, `x = 1/(a + 1/(b + …))`

*(p. 4)*

> Dans ce qui précède, nous avons supposé que la racine proposée était plus grande que l'unité; mais, si l'on avait … on en conclurait, pour une des valeurs de 1/x, … l'autre valeur de 1/x serait donc, par ce qui précède, … d'où l'on conclurait, pour l'autre valeur de x, … ou … ce qui rentre exactement dans notre théorème.

**Lean reading.** If `x = 1/A` with `A` immediately periodic of period `a` (i.e.
`x = [0; a₀, a₁, …]`) is a root of `p : ℚ[X]`, and `B` has the reversed period, then `−B` is a root
of `p`; `−B = −1 : (1/B)`, where `1/B = [0; a_{n−1}, …, a₀, …]` is `x` written in reverse order
(this is how it "rentre exactement dans notre théorème"); `−B` is another root (`−B ≠ 1/A`), it is
periodic, and `−B < −1`. Proof via the reciprocal
quadratic `−P' t² + (Q' − P) t + Q`, whose roots are `1/A` and `−B`. Galois's intermediate display
`x = −d + 1/(c + 1/(b + …))` has a sign slip: the inverse of `−1/B` is `−B = −d − 1/(c + …)`; his
next display, `x = −1 : 1/(d + …)`, is correct.

**Status.** proved
-/

theorem inferieure_unite {p : ℚ[X]} {A : ℝ} {a : List ℤ} (hA : ImmPeriodique A a)
    (hp : aeval (1 / A) p = 0) {B : ℝ} (hB : ImmPeriodique B a.reverse) :
    aeval (-B) p = 0 ∧ -B ≠ 1 / A ∧ Periodique (-B) ∧ -B = -1 / (1 / B) ∧ -B < -1 := by
  have hA1 := hA.one_lt
  have hB1 := hB.one_lt
  have hP' := mat_01_pos hA.pos hA.1
  set q := polyZ (-mat a 0 1) (mat a 1 1 - mat a 0 0) (mat a 1 0)
  have hq : q.natDegree = 2 := natDegree_polyZ (by omega) _ _
  have e1 := hA.quad_eq
  have e2 := hB.quad_eq
  simp only [quad, mat_reverse, Matrix.transpose_apply] at e1 e2
  have h1 : aeval (1 / A) q = 0 := by
    rw [aeval_polyZ]; push_cast
    have : A ≠ 0 := by linarith
    field_simp
    linear_combination e1
  have h2 : aeval (-B) q = 0 := by
    rw [aeval_polyZ]; push_cast; linear_combination -e2
  have hirr : Irrational (1 / A) := by rw [one_div]; exact irrational_inv_iff.mpr hA.2.1
  have hirrB : Irrational (-B) := hB.2.1.neg
  have hpos : 0 < 1 / A := by positivity
  refine ⟨autre_racine hq hirr h1 h2 hp, by intro h; linarith, lagrange hq h2 hirrB,
    by field_simp, by linarith⟩

/-!
## [fractions.signes] Signs of the two roots

*(p. 5)*

> Soit A une fraction continue immédiatement périodique quelconque, et soit B la fraction continue qu'on en déduit en renversant la période; on voit que, si l'une des racines d'une équation est x = A, elle aura nécessairement une autre racine x = −1/B; or, si A est un nombre positif plus grand que l'unité, −1/B sera négatif et compris entre 0 et −1; et, à l'inverse, si A est un nombre négatif compris entre 0 et −1, −1/B sera un nombre positif plus grand que l'unité.

**Lean reading.** First half (`signes`): for an equation `p : ℚ[X]` of any degree, an immediately
periodic root `A` is `> 1`, `B > 1`, and `−1/B` is a root with `−1 < −1/B < 0`. In the floor
reading an immediately periodic fraction is always `> 1`, so the "à l'inverse" case needs Galois's
negative fractions: a negative immediately periodic fraction in `(−1, 0)` is
`1/(−c₀ + 1/(−c₁ + …)) = −1/C` with `C` immediately periodic of period `c`; written in reverse
order it is `−1/D` with `D` of period `c.reverse`, and "−1/B" is then `D`. Second half
(`signes_inverse`): if `−1/C` is a root of `p` then `−1 < −1/C < 0`, `D` is a root and `D > 1`.

**Status.** proved (reading)
-/

theorem signes {p : ℚ[X]} {A : ℝ} {a : List ℤ} (hA : ImmPeriodique A a) (hp : aeval A p = 0)
    {B : ℝ} (hB : ImmPeriodique B a.reverse) :
    1 < A ∧ 1 < B ∧ aeval (-1 / B) p = 0 ∧ -1 < -1 / B ∧ -1 / B < 0 :=
  ⟨hA.one_lt, hB.one_lt, (theoreme_aux hA hp hB).1, neg_inv_mem hB.one_lt⟩

theorem signes_inverse {p : ℚ[X]} {C : ℝ} {c : List ℤ} (hC : ImmPeriodique C c)
    (hp : aeval (-1 / C) p = 0) {D : ℝ} (hD : ImmPeriodique D c.reverse) :
    -1 < -1 / C ∧ -1 / C < 0 ∧ aeval D p = 0 ∧ 1 < D := by
  have hC' : ImmPeriodique C c.reverse.reverse := by rwa [List.reverse_reverse]
  refine ⟨(neg_inv_mem hC.one_lt).1, (neg_inv_mem hC.one_lt).2, ?_, hD.one_lt⟩
  exact autre_racine (natDegree_poly hD.1 hD.pos) (irrational_neg_inv hC.2.1)
    (by rw [aeval_poly, hC'.quad_reverse]) (by rw [aeval_poly, hD.quad_eq]) hp

/-!
## [fractions.corollaire_reduit] Second-degree equations: one root `> 1`, the other in `(−1, 0)`

*(p. 5)*

> Ainsi, lorsque l'une des racines d'une équation du second degré est une fraction continue immédiatement périodique, plus grande que l'unité, l'autre est nécessairement comprise entre 0 et −1; et réciproquement, si l'une d'elles est comprise entre 0 et −1, l'autre sera nécessairement positive et plus grande que l'unité.

**Lean reading.** For `q : ℚ[X]` of degree 2 with distinct roots `x, x'`: if `x` is immediately
periodic of period `a` then `−1 < x' < 0` and `x' = −1/B` for the `B` of reversed period
(`corollaire_reduit`). The "réciproquement" is read, as in `fractions.signes`, for the immediately
periodic root lying in `(−1, 0)`, i.e. `x = −1/C` with `C` of period `c`: then `x' > 1` and `x'` is
immediately periodic of period `c.reverse` (`corollaire_reduit_reciproque`). The bare reading
"one root in `(−1, 0)` forces the other `> 1`" is false (`x² + x/2 = 0` has roots `0` and `−1/2`),
and irrationality does not save it (`2t² − 1 = 0`: roots `±√2/2`, `corollaire_reduit_contre_exemple`),
so the clause must refer to the immediately periodic root, as the preceding sentence does.

**Status.** proved (reading)
-/

theorem corollaire_reduit {q : ℚ[X]} (hq : q.natDegree = 2) {x x' : ℝ} (hx : aeval x q = 0)
    (hx' : aeval x' q = 0) (hne : x ≠ x') {a : List ℤ} (ha : ImmPeriodique x a) :
    -1 < x' ∧ x' < 0 ∧ ∀ B, ImmPeriodique B a.reverse → x' = -1 / B := by
  obtain ⟨A, B, C, hP, -⟩ := paire_of_poly hq hx hx' hne
  obtain ⟨b, hb, -⟩ := ha.exists_reverse
  have e := hP.autre_eq ha hb
  refine ⟨e ▸ (neg_inv_mem hb.one_lt).1, e ▸ (neg_inv_mem hb.one_lt).2, fun B' hB' => ?_⟩
  rw [hB'.unique hb]; exact e

theorem corollaire_reduit_reciproque {q : ℚ[X]} (hq : q.natDegree = 2) {x x' : ℝ}
    (hx : aeval x q = 0) (hx' : aeval x' q = 0) (hne : x ≠ x') {C : ℝ} {c : List ℤ}
    (hC : ImmPeriodique C c) (hxC : x = -1 / C) :
    1 < x' ∧ ImmPeriodique x' c.reverse := by
  obtain ⟨D, hD, -⟩ := hC.exists_reverse
  obtain ⟨h1, h2, h3, h4⟩ := signes_inverse (p := q) hC (hxC ▸ hx) hD
  rcases racines_deux hq hx hx' hne h3 with e | e
  · exfalso; rw [hxC] at e; linarith
  · rw [← e]; exact ⟨h4, hD⟩

/-- The bare reading of the "réciproquement" fails even for irrational roots: `2t² − 1 = 0` has the
root `−√2/2 ∈ (−1, 0)`, and its other root `√2/2` is not `> 1`. -/
theorem corollaire_reduit_contre_exemple :
    (2 : ℝ) * (√2 / 2) ^ 2 - 1 = 0 ∧ (2 : ℝ) * (-(√2 / 2)) ^ 2 - 1 = 0 ∧ Irrational (√2 / 2) ∧
      -1 < -(√2 / 2) ∧ -(√2 / 2) < 0 ∧ ¬ 1 < √2 / 2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs2 : √2 < 2 := by nlinarith
  refine ⟨by linear_combination hs / 2, by linear_combination hs / 2,
    irrational_sqrt_two.div_natCast (m := 2) (by norm_num), by linarith, by linarith, by linarith⟩

/-!
## [fractions.reciproque] Converse: reduced roots are immediately periodic

*(p. 5)*

> On peut prouver que, réciproquement, si l'une des deux racines d'une équation du second degré est positive et plus grande que l'unité, et que l'autre soit comprise entre 0 et −1, ces racines seront exprimables en fractions continues immédiatement périodiques. … On prouverait, par un raisonnement analogue, que les périodes ne sauraient être précédées d'un plus grand nombre de termes n'en faisant pas partie.

**Lean reading.** For `q : ℚ[X]` of degree 2 with roots `x > 1` and `−1 < x' < 0`, `x` irrational:
there are a period `a` and the `B` of reversed period with `x` immediately periodic of period `a`
and `x' = −1/B` (`reciproque`). Together with `fractions.corollaire_reduit` this is Galois's
characterization (`caracterisation`): an irrational quadratic `x` is immediately periodic iff
`x > 1` and its conjugate lies in `(−1, 0)`. Correction: the roots must be irrational;
`2x² − 3x − 2 = 0` has the roots `2 > 1` and `−1/2 ∈ (−1, 0)`, and `2` has no immediately periodic
fraction (`reciproque_contre_exemple`). Galois's proof is incomplete: it presupposes Lagrange's
theorem (that the root is periodic at all), treats only one and two terms before the period and
ends with "par un raisonnement analogue"; the 1897 text also writes `a − B` for `p − B` and
"compris entre 0 et 1" for "entre 0 et −1". The proof here does not use Lagrange's theorem: it is
the finiteness/injectivity argument of `periodique_of_reduit`.

**Status.** proved (corrected)
-/

theorem reciproque {q : ℚ[X]} (hq : q.natDegree = 2) {x x' : ℝ} (hx : aeval x q = 0)
    (hx' : aeval x' q = 0) (hirr : Irrational x) (h1 : 1 < x) (h2 : -1 < x') (h3 : x' < 0) :
    ∃ a B, ImmPeriodique x a ∧ ImmPeriodique B a.reverse ∧ x' = -1 / B := by
  have hne : x ≠ x' := by intro h; linarith
  obtain ⟨A, B, C, hP, -⟩ := paire_of_poly hq hx hx' hne
  obtain ⟨a, ha⟩ := (caracterisation_paire hirr hP).mpr ⟨h1, h2, h3⟩
  obtain ⟨b, hb, -⟩ := ha.exists_reverse
  exact ⟨a, b, ha, hb, hP.autre_eq ha hb⟩

theorem caracterisation {q : ℚ[X]} (hq : q.natDegree = 2) {x x' : ℝ} (hx : aeval x q = 0)
    (hx' : aeval x' q = 0) (hne : x ≠ x') (hirr : Irrational x) :
    (∃ a, ImmPeriodique x a) ↔ Reduit x x' := by
  obtain ⟨A, B, C, hP, -⟩ := paire_of_poly hq hx hx' hne
  exact caracterisation_paire hirr hP

theorem reciproque_contre_exemple :
    (2 : ℝ) * 2 ^ 2 - 3 * 2 - 2 = 0 ∧ (2 : ℝ) * (-1 / 2) ^ 2 - 3 * (-1 / 2) - 2 = 0 ∧
      ∀ a, ¬ ImmPeriodique (2 : ℝ) a := by
  refine ⟨by norm_num, by norm_num, fun a ha => ?_⟩
  exact ha.2.1 ⟨2, by norm_num⟩

/-!
## [fractions.reciproque_un_terme] The converse's proof: one term before the period

*(p. 5)*

> La première des racines de la proposée ne pourra être de la forme … car alors, en vertu de notre théorème, la seconde devrait être … or a − B ne saurait être compris entre 0 et 1 qu'autant que la partie entière de B serait égale à p, auquel cas la première valeur serait immédiatement périodique.

**Lean reading.** The first step of Galois's proof of the converse, with his misprints corrected
(`a − B` is `p − B`, and "entre 0 et 1" is "entre 0 et −1"). Let `A` be immediately periodic of
period `a`, `B` of period `a.reverse`, `p` an integer, and `x = p + 1/A`. Then: every rational
equation having the root `x` also has the root `p − B` (Galois's "en vertu de notre théorème", via
the rational quadratic `Q + (Q' − P)(t − p) − P'(t − p)²`), and `p − B ≠ x`; `p − B` lies in
`(−1, 0)` iff `⌊B⌋ = p`; and in that case `x` is immediately periodic. The two-term step and the
"raisonnement analogue" for longer pre-periods are subsumed by `fractions.reciproque`, which is
proved for any pre-period by a different argument.

**Status.** proved (corrected)
-/

theorem reciproque_un_terme {A B : ℝ} {a : List ℤ} (hA : ImmPeriodique A a)
    (hB : ImmPeriodique B a.reverse) (p : ℤ) :
    (∀ P : ℚ[X], aeval ((p : ℝ) + 1 / A) P = 0 → aeval ((p : ℝ) - B) P = 0) ∧
      (p : ℝ) - B ≠ p + 1 / A ∧
      ((-1 < (p : ℝ) - B ∧ (p : ℝ) - B < 0) ↔ ⌊B⌋ = p) ∧
      (⌊B⌋ = p → ∃ l, ImmPeriodique ((p : ℝ) + 1 / A) l) := by
  have hA1 := hA.one_lt
  have hB1 := hB.one_lt
  have hA0 : A ≠ 0 := by linarith
  have hB0 : B ≠ 0 := by linarith
  have hP' := mat_01_pos hA.pos hA.1
  have hinv0 : 0 < 1 / A := by positivity
  have hinv1 : 1 / A < 1 := by rw [div_lt_one (by linarith)]; exact hA1
  have hirr : Irrational ((p : ℝ) + 1 / A) := by
    rw [one_div]; exact (irrational_inv_iff.mpr hA.2.1).intCast_add p
  refine ⟨fun P hP => ?_, by intro h; linarith, ?_, fun hfl => ?_⟩
  · set R := polyZ (-mat a 0 1) (2 * p * mat a 0 1 + mat a 1 1 - mat a 0 0)
      (mat a 1 0 - (mat a 1 1 - mat a 0 0) * p - mat a 0 1 * p ^ 2)
    have hR : R.natDegree = 2 := natDegree_polyZ (by omega) _ _
    have e1 := hA.quad_eq
    have e2 := hB.quad_eq
    simp only [quad, mat_reverse, Matrix.transpose_apply] at e1 e2
    have h1 : aeval ((p : ℝ) + 1 / A) R = 0 := by
      rw [aeval_polyZ]; push_cast
      field_simp
      linear_combination e1
    have h2 : aeval ((p : ℝ) - B) R = 0 := by
      rw [aeval_polyZ]; push_cast; linear_combination -e2
    exact autre_racine hR hirr h1 h2 hP
  · rw [Int.floor_eq_iff]
    have hBp : B ≠ p := hB.2.1.ne_int p
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hBp.symm)⟩
  · set x : ℝ := (p : ℝ) + 1 / A
    have hn := hA.length_pos
    have hq1 : qc x 1 = A := by
      rw [qc_succ, qc_zero, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hinv0.le, hinv1⟩,
        one_div, inv_inv]
    have hlast : qp A (a.length - 1) = qp B 0 := by
      rw [hA.qp_lt (by omega), hB.qp_lt (by simp; omega)]
      simp [List.getElem_reverse]
    have hqA : qc A (a.length - 1) = x := by
      rw [qc_eq A (a.length - 1), Nat.sub_add_cancel hn, hA.qc_length, hlast]
      simp only [x, qp, qc_zero, hfl, one_div]
    have hper : qc x a.length = x := by
      rw [show a.length = 1 + (a.length - 1) by omega, ← qc_qc, hq1, hqA]
    exact ⟨_, immPeriodique_of_qc hirr hn hper⟩

/-!
## [fractions.methode_lagrange] Where the period starts in Lagrange's method

*(p. 6)*

> Lors donc que l'on traitera une équation numérique par la méthode de Lagrange, on sera sûr qu'il n'y a point de racines périodiques à espérer tant qu'on ne rencontrera pas une transformée ayant au moins une racine positive plus grande que l'unité, et une autre comprise entre 0 et −1; et si, en effet, la racine que l'on poursuit doit être périodique, ce sera tout au plus à cette transformée que les périodes commenceront.

**Lean reading.** "Une équation numérique" is an equation `p = 0` of any degree with rational
coefficients, and its `k`-th transformée along the root `x` is `transformee p (pref x k)` (the
substitutions `x = a₀ + 1/y₁, …`, denominators cleared). General degree
(`methode_lagrange_degre_quelconque`): for `p ≠ 0` and an irrational root `x`, the `k`-th
transformée is nonzero, its positive roots `t` are exactly those with `[a₀; …, a_{k−1}, t]` a root of
`p`, and `qc x k` is one of them; any immediately periodic root `y` of a transformée forces that
transformée to have a root `> 1` (`y` itself) and a root in `(−1, 0)` (by the Théorème applied to
the transformée). So no transformée before the first one with such a pair of roots has an
immediately periodic root, and if the continued fraction of `x` becomes immediately periodic at
`qc x k`, the `k`-th transformée has such a pair: the period begins at that transformée at the
earliest. For a root of a quadratic `q` (`methode_lagrange`), with other root `x'`, the statement is
sharper: (1) the `k`-th transformée of `q` is an integer quadratic whose roots are exactly `qc x k`
and `qcc x x' k`; (2) `qc x k` is immediately periodic iff this pair is reduced (root `> 1`, other
root in `(−1, 0)`), so the period starts exactly at the first reduced transformée; (3) a reduced
transformée is reached; (4) once reduced, all later transformées are.

**Status.** proved (reading)
-/

theorem methode_lagrange_degre_quelconque {p : ℚ[X]} (hp : p ≠ 0) {x : ℝ} (hx : aeval x p = 0)
    (hirr : Irrational x) (k : ℕ) :
    transformee p (pref x k) ≠ 0 ∧
    (∀ t : ℝ, 0 < t → (aeval t (transformee p (pref x k)) = 0 ↔ aeval (fc (pref x k) t) p = 0)) ∧
    aeval (qc x k) (transformee p (pref x k)) = 0 ∧
    (∀ y : ℝ, aeval y (transformee p (pref x k)) = 0 → ∀ a, ImmPeriodique y a →
      1 < y ∧ ∃ y' : ℝ, aeval y' (transformee p (pref x k)) = 0 ∧ -1 < y' ∧ y' < 0) ∧
    ((∃ a, ImmPeriodique (qc x k) a) → 1 < qc x k ∧
      ∃ y' : ℝ, aeval y' (transformee p (pref x k)) = 0 ∧ -1 < y' ∧ y' < 0) := by
  have hroots : ∀ y : ℝ, aeval y (transformee p (pref x k)) = 0 → ∀ a, ImmPeriodique y a →
      1 < y ∧ ∃ y' : ℝ, aeval y' (transformee p (pref x k)) = 0 ∧ -1 < y' ∧ y' < 0 := by
    intro y hy a ha
    obtain ⟨B, hB, -⟩ := ha.exists_reverse
    exact ⟨ha.one_lt, -1 / B, (theoreme_aux ha hy hB).1, neg_inv_mem hB.one_lt⟩
  have hqc := (aeval_transformee_qc p hirr k).mpr hx
  refine ⟨transformee_ne_zero hp (pref_tail hirr k),
    fun t ht => aeval_transformee_pos p (pref_tail hirr k) ht, hqc, hroots, ?_⟩
  rintro ⟨a, ha⟩
  exact hroots _ hqc a ha

theorem methode_lagrange {q : ℚ[X]} (hq : q.natDegree = 2) {x x' : ℝ} (hx : aeval x q = 0)
    (hx' : aeval x' q = 0) (hne : x ≠ x') (hirr : Irrational x) :
    (∀ k, ∃ A B C : ℤ, A ≠ 0 ∧ ∀ t : ℝ, (A : ℝ) * t ^ 2 + B * t + C = 0 ↔
        t = qc x k ∨ t = qcc x x' k) ∧
    (∀ k, (∃ a, ImmPeriodique (qc x k) a) ↔ Reduit (qc x k) (qcc x x' k)) ∧
    (∃ k, Reduit (qc x k) (qcc x x' k)) ∧
    (∀ k, Reduit (qc x k) (qcc x x' k) → Reduit (qc x (k + 1)) (qcc x x' (k + 1))) := by
  obtain ⟨A, B, C, hP, -⟩ := paire_of_poly hq hx hx' hne
  refine ⟨fun k => ?_, fun k => caracterisation_paire (irrational_qc hirr k) (paire_tri hirr hP k),
    exists_reduit hirr hP, fun k hk => reduit_succ hirr hk⟩
  have hk := paire_tri hirr hP k
  refine ⟨_, _, _, hk.hA, fun t => ⟨hk.racine, ?_⟩⟩
  rintro (rfl | rfl)
  · exact hk.hy
  · exact hk.hy'

/-!
## [fractions.symetrique] Symmetric periods

*(p. 6)*

> Si l'une des racines d'une équation du second degré est non seulement immédiatement périodique, mais encore symétrique, c'est-à-dire si les termes de la période sont égaux à égale distance des extrêmes, on aura B = A; de sorte que ces deux racines seront A et −1/A; l'équation sera donc …

**Lean reading.** "Symétrique" is `a.reverse = a`. For `q : ℚ[X]` of degree 2 with an immediately
periodic root `A` of symmetric period: every `B` of reversed period equals `A`, and the roots of `q`
are exactly those of `A x² − (A² − 1) x − A = 0` (Galois's displayed equation, up to a constant
factor), namely `A` and `−1/A`.

**Status.** proved
-/

theorem symetrique {q : ℚ[X]} (hq : q.natDegree = 2) {A : ℝ} {a : List ℤ}
    (hA : ImmPeriodique A a) (hsym : a.reverse = a) (hqA : aeval A q = 0) :
    (∀ B, ImmPeriodique B a.reverse → B = A) ∧
      ∀ y, aeval y q = 0 ↔ A * y ^ 2 - (A ^ 2 - 1) * y - A = 0 := by
  have hA' : ImmPeriodique A a.reverse := by rwa [hsym]
  have hBA : ∀ B, ImmPeriodique B a.reverse → B = A := fun B hB => hB.unique hA'
  refine ⟨hBA, fun y => ?_⟩
  have h1 := hA.one_lt
  have hroot := theoreme_aux hA hqA hA'
  have hA0 : A ≠ 0 := by linarith
  have hfac : A * y ^ 2 - (A ^ 2 - 1) * y - A = A * (y - A) * (y - (-1 / A)) := by
    field_simp; ring
  rw [hfac]
  constructor
  · intro hy
    rcases racines_deux hq hqA hroot.1 hroot.2.symm hy with rfl | rfl <;> simp
  · intro hy
    rcases mul_eq_zero.mp hy with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hA0
      · rw [sub_eq_zero.mp h]; exact hqA
    · rw [sub_eq_zero.mp h]; exact hroot.1

/-!
## [fractions.symetrique_reciproque] `ax² − bx − a = 0` has symmetric periodic roots

*(p. 7)*

> Réciproquement, toute équation du second degré de la forme … aura ses racines à la fois immédiatement périodiques et symétriques. En effet, on mettant tour à tour pour x l'infini et −1, on obtient des résultats positifs, tandis qu'en faisant x=1 et x=0, on obtient des résultats négatifs; … de plus, cette équation ne change pas en y changeant x en −1/x; d'où il suit que, si A est une de ses racines, l'autre sera −1/A, et qu'ainsi, dans ce cas, B=A.

**Lean reading.** For rationals `a, b > 0` such that `ax² − bx − a` has no rational root: its roots
are some `A > 1` and `−1/A`; `A` is immediately periodic, and every period of `A` is symmetric
(`l.reverse = l`); the negative root is `−1/A`, i.e. `−1/B` with `B = A`. Corrections: (1) the roots
must be irrational: `2x² − 3x − 2 = 0` (`a = 2`, `b = 3`) has roots `2` and `−1/2`
(`reciproque_contre_exemple`); (2) Galois's sign evaluations at `∞, −1, 1, 0` presuppose `a > 0`
and `b > 0` (the case `a, b < 0` is the same equation multiplied by `−1`); for `ab < 0` the roots
are `−A` and `1/A`, neither of which is immediately periodic in the sense of the theorem.

**Status.** proved (corrected)
-/

theorem symetrique_reciproque (a b : ℚ) (ha : 0 < a) (hb : 0 < b)
    (hirr : ∀ r : ℚ, a * r ^ 2 - b * r - a ≠ 0) :
    ∃ A : ℝ, 1 < A ∧ (∀ y : ℝ, (a : ℝ) * y ^ 2 - b * y - a = 0 ↔ y = A ∨ y = -1 / A) ∧
      (∃ l, ImmPeriodique A l) ∧ ∀ l, ImmPeriodique A l → l.reverse = l := by
  set q : ℚ[X] := C a * X ^ 2 + C (-b) * X + C (-a)
  have hq : q.natDegree = 2 := natDegree_quadratic ha.ne'
  have haq : ∀ t : ℝ, aeval t q = (a : ℝ) * t ^ 2 - b * t - a := fun t => by
    simp [q]; ring
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set s := Real.sqrt ((b : ℝ) ^ 2 + 4 * a ^ 2)
  have hs : s ^ 2 = (b : ℝ) ^ 2 + 4 * a ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set A : ℝ := (b + s) / (2 * a)
  have hA2 : 2 * a * A = b + s := by simp only [A]; field_simp
  have hroot : (a : ℝ) * A ^ 2 - b * A - a = 0 := by
    have : (4 * a : ℝ) * ((a : ℝ) * A ^ 2 - b * A - a) = 0 := by
      linear_combination (2 * a * A + b + s - 2 * b) * hA2 + hs
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have hA1 : 1 < A := by
    have : 2 * a - b < s := by nlinarith
    nlinarith
  have hA0 : A ≠ 0 := by linarith
  have hirrA : Irrational A := by
    rintro ⟨r, hr⟩
    apply hirr r
    have : ((a * r ^ 2 - b * r - a : ℚ) : ℝ) = 0 := by push_cast; rw [hr]; exact hroot
    exact_mod_cast this
  have hroot' : (a : ℝ) * (-1 / A) ^ 2 - b * (-1 / A) - a = 0 := by
    field_simp; linear_combination -hroot
  have hqA : aeval A q = 0 := by rw [haq]; exact hroot
  have hqA' : aeval (-1 / A) q = 0 := by rw [haq]; exact hroot'
  have hneg := neg_inv_mem hA1
  have hne : A ≠ -1 / A := by intro h; linarith [hneg.2]
  refine ⟨A, hA1, fun y => ?_, ?_, fun l hl => ?_⟩
  · rw [← haq]
    exact ⟨racines_deux hq hqA hqA' hne, by rintro (rfl | rfl) <;> assumption⟩
  · obtain ⟨l, B, hl, -⟩ := reciproque hq hqA hqA' hirrA hA1 hneg.1 hneg.2
    exact ⟨l, hl⟩
  · obtain ⟨B, hB, -⟩ := hl.exists_reverse
    have e := (corollaire_reduit hq hqA hqA' hne hl).2.2 B hB
    have hBA : B = A := by
      have hB1 := hB.one_lt
      field_simp at e
      linarith
    subst hBA
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [← hB.qp_lt h1, hl.qp_lt h2]

/-!
## [fractions.exemple] The example `3x² − 16x + 18 = 0`: roots and transformées

*(p. 7)*

> Appliquons ces généralités à l'équation du second degré … on lui trouve d'abord une racine positive comprise entre 3 et 4; en posant … on obtient la transformée … dont la forme nous apprend que les valeurs de y sont à la fois immédiatement périodiques et symétriques; en effet, en posant tour à tour … on obtient les transformées …

**Lean reading.** The roots of `3x² − 16x + 18` are `(8 ± √10)/3`, the larger lies in `(3, 4)`;
the substitutions `x = 3 + 1/y`, `y = 1 + 1/z`, `z = 2 + 1/t`, `t = 1 + 1/u` give the transformées
`3y² − 2y − 3`, `2z² − 4z − 3`, `3t² − 4t − 2`, `3u² − 2u − 3` (each identity is stated with the
factor `−1/y²` that clearing denominators introduces). The equation in `y` has the form
`ay² − by − a` of `fractions.symetrique_reciproque`; its periodicity is checked in
`fractions.exemple_developpement`.

**Status.** proved
-/

theorem exemple :
    (∀ x : ℝ, 3 * x ^ 2 - 16 * x + 18 = 0 ↔ x = (8 + √10) / 3 ∨ x = (8 - √10) / 3) ∧
    (3 < (8 + √10) / 3 ∧ (8 + √10) / 3 < 4) ∧
    (∀ y : ℝ, y ≠ 0 →
      3 * (3 + 1 / y) ^ 2 - 16 * (3 + 1 / y) + 18 = -(3 * y ^ 2 - 2 * y - 3) / y ^ 2) ∧
    (∀ z : ℝ, z ≠ 0 →
      3 * (1 + 1 / z) ^ 2 - 2 * (1 + 1 / z) - 3 = -(2 * z ^ 2 - 4 * z - 3) / z ^ 2) ∧
    (∀ t : ℝ, t ≠ 0 →
      2 * (2 + 1 / t) ^ 2 - 4 * (2 + 1 / t) - 3 = -(3 * t ^ 2 - 4 * t - 2) / t ^ 2) ∧
    (∀ u : ℝ, u ≠ 0 →
      3 * (1 + 1 / u) ^ 2 - 4 * (1 + 1 / u) - 2 = -(3 * u ^ 2 - 2 * u - 3) / u ^ 2) := by
  obtain ⟨hs, h3, h4⟩ := sqrt_ten
  refine ⟨fun x => ?_, ⟨by linarith, by linarith⟩, fun y hy => ?_, fun z hz => ?_,
    fun t ht => ?_, fun u hu => ?_⟩
  · have hfac : 3 * x ^ 2 - 16 * x + 18 = 3 * (x - (8 + √10) / 3) * (x - (8 - √10) / 3) := by
      linear_combination (1 / 3) * hs
    rw [hfac]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · left; linarith [(mul_eq_zero.mp h).resolve_left (by norm_num)]
      · right; linarith
    · rintro (rfl | rfl) <;> ring
  all_goals field_simp; ring

/-!
## [fractions.exemple_developpement] The example: the periodic developments

*(p. 8)*

> L'identité entre les équations en u et en y prouve que la valeur positive de y est … sa valeur négative sera donc … les deux valeurs de x seront donc … dont la dernière, en vertu de la formule connue … devient …

**Lean reading.** With `y₊ = (1 + √10)/3` (`yplus`): `y₊` is immediately periodic of the symmetric
period `[1, 2, 1]` and is the positive root of `3y² − 2y − 3`; the negative root is
`−1/y₊ = (1 − √10)/3`; the two values of `x` are `3 + 1/y₊ = [3; 1, 2, 1, …]` and
`3 + 1/(−1/y₊) = 3 − y₊ = (8 − √10)/3 = [1; 1, 1, 1, 1, 2, 1, 1, 2, …]` (its fifth complete
quotient is `y₊`). Corrections to the printed text: the second value is printed
`x = 3 − 1/(1 + 1/(2 + …))`, which is not a root (it is `(10 − √10)/3`); it should be
`3 − (1 + 1/(2 + …))`. The final development is printed `[1; 1, 1, 1, 1, 3, 1, 1, 2, 1, …]`; the
term of index 5 is `2`, not `3`.

**Status.** proved (corrected)
-/

theorem exemple_developpement :
    ImmPeriodique yplus [1, 2, 1] ∧ [1, 2, 1].reverse = ([1, 2, 1] : List ℤ) ∧
    3 * yplus ^ 2 - 2 * yplus - 3 = 0 ∧ -1 / yplus = (1 - √10) / 3 ∧
    (8 + √10) / 3 = 3 + 1 / yplus ∧ (8 - √10) / 3 = 3 + 1 / (-1 / yplus) ∧
    (8 - √10) / 3 = 3 - yplus ∧
    qp ((8 + √10) / 3) 0 = 3 ∧ qc ((8 + √10) / 3) 1 = yplus ∧
    (∀ k < 4, qp ((8 - √10) / 3) k = 1) ∧ qc ((8 - √10) / 3) 4 = yplus ∧
    qp ((8 - √10) / 3) 5 = 2 ∧
    3 * (3 - 1 / yplus) ^ 2 - 16 * (3 - 1 / yplus) + 18 ≠ 0 := by
  obtain ⟨hs, h3, h4⟩ := sqrt_ten
  have hy0 : yplus ≠ 0 := by unfold yplus; positivity
  have hinv : 1 / yplus = (√10 - 1) / 3 := by
    unfold yplus; field_simp; linear_combination -hs
  have hper : ImmPeriodique yplus [1, 2, 1] := yplus_immPeriodique
  -- the larger root
  obtain ⟨b0, r1⟩ := qc_step (x := (8 + √10) / 3) (n := 0) (v := (8 + √10) / 3) 3 rfl
    (by push_cast; linarith)
    (by push_cast; linarith) (w := yplus) (by unfold yplus; push_cast; linear_combination hs / 9)
  -- the smaller root
  obtain ⟨c0, s1⟩ := qc_step (x := (8 - √10) / 3) (n := 0) (v := (8 - √10) / 3) 1 rfl
    (by push_cast; linarith)
    (by push_cast; linarith) (w := (5 + √10) / 5) (by push_cast; linear_combination -hs / 15)
  obtain ⟨c1, s2⟩ := qc_step 1 s1 (by push_cast; linarith) (by push_cast; linarith)
    (w := √10 / 2) (by push_cast; linear_combination hs / 10)
  obtain ⟨c2, s3⟩ := qc_step 1 s2 (by push_cast; linarith) (by push_cast; linarith)
    (w := (√10 + 2) / 3) (by push_cast; linear_combination hs / 6)
  obtain ⟨c3, s4⟩ := qc_step 1 s3 (by push_cast; linarith) (by push_cast; linarith)
    (w := yplus) (by unfold yplus; push_cast; linear_combination hs / 9)
  obtain ⟨c4, s5⟩ := qc_step (x := (8 - √10) / 3) (n := 4) 1 s4
    (by unfold yplus; push_cast; linarith)
    (by unfold yplus; push_cast; linarith) (w := (√10 + 2) / 2)
    (by unfold yplus; push_cast; linear_combination hs / 6)
  obtain ⟨c5, -⟩ := qc_step (x := (8 - √10) / 3) (n := 5) 2 s5 (by push_cast; linarith)
    (by push_cast; linarith) (w := (√10 + 2) / 3) (by push_cast; linear_combination hs / 6)
  refine ⟨hper, rfl, by unfold yplus; linear_combination hs / 3, ?_, ?_, ?_, ?_, b0, r1, ?_, s4,
    c5, ?_⟩
  · rw [neg_div, hinv]; ring
  · rw [hinv]; ring
  · rw [one_div_div, div_neg, div_one]; unfold yplus; ring
  · unfold yplus; ring
  · intro k hk
    interval_cases k <;> assumption
  · rw [hinv]
    intro h
    have : (4 - 4 * √10) / 3 = 0 := by linear_combination h - hs / 3
    linarith

/-!
## [fractions.formule_connue] The "formule connue"

*(p. 8)*

> … dont la dernière, en vertu de la formule connue … devient …

**Lean reading.** The formula is `p − 1/q = p − 1 + 1/(1 + 1/(q − 1))`, proved for real `p, q` with
`q ≠ 0, 1` (tacit in Galois: `q` is a continued fraction `> 1`; in Lean's convention `1/0 = 0` the
identity fails at `q = 0` and `q = 1`).

**Status.** proved
-/

theorem formule_connue (p q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    p - 1 / q = p - 1 + 1 / (1 + 1 / (q - 1)) := by
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h2 : 1 + 1 / (q - 1) = q / (q - 1) := by field_simp; ring
  rw [h2, one_div_div]
  field_simp
  ring

end GaloisOeuvres.FractionsContinues
