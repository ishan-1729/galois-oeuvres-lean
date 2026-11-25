import GaloisOeuvres.Radicaux

/-!
# Note sur la résolution des équations numériques

*Note on the solution of numerical equations (1830).* Pages 13–14 of the 1897 edition.

Bibliographic note of the 1846/1897 editors:

> *Bulletin des Sciences mathématiques* de M. Férussac, t. XIII, p. 413 (année 1830, cahier de juin). (J. Liouville.)

Sections: (opening) (p. 13).
The full text of each section is in `data/oeuvres.json`.

**Conventions of this file.** Equations are real: `φ : ℝ → ℝ`, and Galois's `Fx = X - Y` is
`(X - Y).eval x` for polynomials `X Y : ℝ[X]` with nonnegative coefficients ("n'ayant que des
termes positifs", `TermesPositifs`) of degree `≤ n`. Iterates `φ a, φ φ a, …` are `φ^[j] a`.
"La racine immédiatement plus grande que `a`" is the least fixed point (root) `≥ a`, written as
a `∀`-bound; the proofs use a few auxiliary lemmas collected under *Preliminaries*.
-/

namespace GaloisOeuvres.EquationsNumeriques

open Polynomial
open Set Filter Topology

/-! ### Preliminaries -/

/-- invariant of the increasing iteration -/
private theorem iterate_inv {φ : ℝ → ℝ} {a r : ℝ} (ha : a ≤ φ a) (har : a ≤ r) (hr : φ r = r)
    (hmono : MonotoneOn φ (Icc a r)) (n : ℕ) :
    a ≤ φ^[n] a ∧ φ^[n] a ≤ φ^[n + 1] a ∧ φ^[n + 1] a ≤ r := by
  induction n with
  | zero =>
    refine ⟨le_rfl, by simpa using ha, ?_⟩
    simpa [hr] using hmono ⟨le_rfl, har⟩ ⟨har, le_rfl⟩ har
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hmem : φ^[n + 1] a ∈ Icc a r := ⟨h1.trans h2, h3⟩
    have hmem' : φ^[n] a ∈ Icc a r := ⟨h1, h2.trans h3⟩
    refine ⟨h1.trans h2, ?_, ?_⟩
    · calc φ^[n + 1] a = φ (φ^[n] a) := Function.iterate_succ_apply' _ _ _
        _ ≤ φ (φ^[n + 1] a) := hmono hmem' hmem h2
        _ = φ^[n + 1 + 1] a := (Function.iterate_succ_apply' _ _ _).symm
    · rw [Function.iterate_succ_apply' φ (n + 1), ← hr]
      exact hmono hmem ⟨har, le_rfl⟩ h3

private theorem iterate_le_fixed {φ : ℝ → ℝ} {a r r' : ℝ} (har' : a ≤ r') (hr'r : r' ≤ r)
    (hr' : φ r' = r') (hmono : MonotoneOn φ (Icc a r)) (n : ℕ) (hinv : ∀ n, a ≤ φ^[n] a) :
    φ^[n] a ≤ r' := by
  induction n with
  | zero => simpa using har'
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hr']
    exact hmono ⟨hinv n, ih.trans hr'r⟩ ⟨har', hr'r⟩ ih

private theorem iterate_neg (φ : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    (fun x => -φ (-x))^[n] (-a) = -(φ^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', neg_neg]
/-!
## [numeriques.legendre_regle] Legendre's rule: iteration of an increasing `φ` finds the root next to `a`

*(p. 13)*

> M. Legendre a le premier remarqué que, lorsqu'une équation algébrique était mise sous la forme \[ \phi x = x, \] où $\phi x$ est une fonction de $x$ qui croît constamment en même temps que $x$, il était facile de trouver la racine de cette équation immédiatement plus petite qu'un nombre donné $a$, si $\phi a < a$, et la racine immédiatement plus grande que $a$, si $\phi a > a$.

**Lean reading.** "Easy to find" is read through the method Galois describes next (iteration): if
`φ a > a`, the iterates `φ^[j] a` increase and converge to the least root `≥ a` (the root
"immédiatement plus grande que `a`"), which is moreover `> a`; if `φ a < a`, they decrease to the
greatest root `≤ a` (`legendre_superieure`, `legendre_inferieure`). Hypotheses: `φ` monotone
("croît constamment"; non-strict monotonicity suffices here) and continuous on the interval between
`a` and the root; continuity is tacit in "équation algébrique" (algebraic functions are continuous
where defined). The phrase "la racine immédiatement plus grande" presupposes that some root lies on
that side of `a`; this is a hypothesis, and `legendre_sans_racine` shows it is needed: without a
root above `a` the iterates tend to `+∞`. Monotonicity and continuity are only assumed on the
interval concerned, so that the result applies to Legendre's forms below, defined for `x > 0`.

**Status.** proved (reading)
-/

/-- **Legendre's rule, root above `a`.** If `φ a > a`, `φ` is monotone and continuous on `[a, r]`
where `r ≥ a` is a root, the iterates increase to the least root `L ≥ a`, and `L > a`. -/
theorem legendre_superieure (φ : ℝ → ℝ) {a r : ℝ} (ha : a < φ a) (har : a ≤ r) (hr : φ r = r)
    (hmono : MonotoneOn φ (Icc a r)) (hcont : ContinuousOn φ (Icc a r)) :
    ∃ L, a < L ∧ L ≤ r ∧ φ L = L ∧ (∀ r', a ≤ r' → φ r' = r' → L ≤ r') ∧
      Monotone (fun n => φ^[n] a) ∧ (∀ n, φ^[n] a ≤ L) ∧
      Tendsto (fun n => φ^[n] a) atTop (𝓝 L) := by
  have inv := iterate_inv ha.le har hr hmono
  set x : ℕ → ℝ := fun n => φ^[n] a
  have hxmono : Monotone x := monotone_nat_of_le_succ fun n => (inv n).2.1
  have hbdd : BddAbove (range x) := ⟨r, by rintro _ ⟨n, rfl⟩; exact (inv n).2.1.trans (inv n).2.2⟩
  have hlim := tendsto_atTop_ciSup hxmono hbdd
  set L := ⨆ n, x n
  have hxL : ∀ n, x n ≤ L := fun n => le_ciSup hbdd n
  have hLr : L ≤ r := ciSup_le fun n => (inv n).2.1.trans (inv n).2.2
  have haL : a < L := lt_of_lt_of_le (by simpa [x] using ha) (hxL 1)
  have hmemL : L ∈ Icc a r := ⟨haL.le, hLr⟩
  have hfix : φ L = L := by
    have h1 : Tendsto (fun n => φ (x n)) atTop (𝓝 (φ L)) := by
      have hw : Tendsto x atTop (𝓝[Icc a r] L) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
          ⟨(inv n).1, (inv n).2.1.trans (inv n).2.2⟩⟩
      exact (hcont L hmemL).tendsto.comp hw
    have h2 : Tendsto (fun n => φ (x n)) atTop (𝓝 L) := by
      have := (tendsto_add_atTop_iff_nat 1).2 hlim
      refine this.congr fun n => ?_
      simp [x, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  refine ⟨L, haL, hLr, hfix, fun r' har' hr' => ?_, hxmono, hxL, hlim⟩
  rcases le_or_gt r' r with hr'r | hr'r
  · exact ciSup_le fun n => iterate_le_fixed har' hr'r hr' hmono n fun n => (inv n).1
  · exact hLr.trans hr'r.le

/-- **Legendre's rule, root below `a`.** If `φ a < a`, the iterates decrease to the greatest root
`L ≤ a`, and `L < a`. -/
theorem legendre_inferieure (φ : ℝ → ℝ) {a r : ℝ} (ha : φ a < a) (hra : r ≤ a) (hr : φ r = r)
    (hmono : MonotoneOn φ (Icc r a)) (hcont : ContinuousOn φ (Icc r a)) :
    ∃ L, r ≤ L ∧ L < a ∧ φ L = L ∧ (∀ r', r' ≤ a → φ r' = r' → r' ≤ L) ∧
      Antitone (fun n => φ^[n] a) ∧ (∀ n, L ≤ φ^[n] a) ∧
      Tendsto (fun n => φ^[n] a) atTop (𝓝 L) := by
  set ψ : ℝ → ℝ := fun x => -φ (-x)
  have hψmono : MonotoneOn ψ (Icc (-a) (-r)) := by
    intro u hu v hv huv
    have hu' : -u ∈ Icc r a := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hv' : -v ∈ Icc r a := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simp only [ψ, neg_le_neg_iff]
    exact hmono hv' hu' (neg_le_neg huv)
  have hψcont : ContinuousOn ψ (Icc (-a) (-r)) := by
    refine (hcont.comp continuousOn_neg fun u hu => ?_).neg
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨L, h1, h2, h3, h4, h5, h6, h7⟩ := legendre_superieure ψ (a := -a) (r := -r)
    (by simp [ψ, ha]) (by linarith) (by simp [ψ, hr]) hψmono hψcont
  simp only [ψ, iterate_neg] at h5 h6 h7
  refine ⟨-L, by linarith, by linarith, ?_, fun r' hr'a hr' => ?_, ?_, fun n => ?_, ?_⟩
  · have : -φ (-L) = L := h3; linarith
  · have := h4 (-r') (by linarith) (by simp [ψ, hr']); linarith
  · intro m k hmk; have := h5 hmk; simpa using this
  · have := h6 n; linarith
  · simpa using h7.neg

/-- Without a root above `a`, the iterates tend to `+∞`: the presupposition is needed. -/
theorem legendre_sans_racine (φ : ℝ → ℝ) {a : ℝ} (ha : a < φ a)
    (hmono : MonotoneOn φ (Ici a)) (hcont : ContinuousOn φ (Ici a))
    (hno : ∀ r, a ≤ r → φ r ≠ r) :
    Tendsto (fun n => φ^[n] a) atTop atTop := by
  have inv : ∀ n, a ≤ φ^[n] a ∧ φ^[n] a ≤ φ^[n + 1] a := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, by simpa using ha.le⟩
    | succ n ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      calc φ^[n + 1] a = φ (φ^[n] a) := Function.iterate_succ_apply' _ _ _
        _ ≤ φ (φ^[n + 1] a) := hmono (mem_Ici.2 ih.1) (mem_Ici.2 (ih.1.trans ih.2)) ih.2
        _ = φ^[n + 1 + 1] a := (Function.iterate_succ_apply' _ _ _).symm
  have hxmono : Monotone (fun n => φ^[n] a) := monotone_nat_of_le_succ fun n => (inv n).2
  refine tendsto_atTop_atTop_of_monotone' hxmono fun hbdd => ?_
  obtain ⟨B, hB⟩ := hbdd
  have hB' : ∀ n, φ^[n] a ≤ B := fun n => hB ⟨n, rfl⟩
  -- the iterates stay in `[a, B]`, so by the bounded case they converge to a fixed point
  have hlim := tendsto_atTop_ciSup hxmono ⟨B, hB⟩
  set L := ⨆ n, φ^[n] a
  have haL : a ≤ L := (inv 0).1.trans (le_ciSup ⟨B, hB⟩ 0)
  have h1 : Tendsto (fun n => φ (φ^[n] a)) atTop (𝓝 (φ L)) := by
    have hw : Tendsto (fun n => φ^[n] a) atTop (𝓝[Ici a] L) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (inv n).1⟩
    exact (hcont L haL).tendsto.comp hw
  have h2 : Tendsto (fun n => φ (φ^[n] a)) atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat 1).2 hlim
    refine this.congr fun n => ?_
    simp [Function.iterate_succ_apply']
  exact hno L haL (tendsto_nhds_unique h1 h2)

/-!
## [numeriques.iteration] Each iterate `φa, φφa, φφφa, …` is closer to the nearest root

*(p. 13)*

> Pour le démontrer, on construit la courbe $y = \phi x$ et la droite $y = x$. Soit prise une abscisse $= a$, et supposons, pour fixer les idées, $\phi a > a$, je dis qu'il sera aisé d'obtenir la racine immédiatement supérieure à $a$. En effet, les racines de l'équation $\phi x = x$ ne sont que les abscisses des points d'intersection de la droite et de la courbe, et il est clair que l'on s'approchera du point le plus voisin d'intersection en substituant à l'abscisse $a$ l'abscisse $\phi a$. On aura une valeur plus approchée encore en prenant $\phi\phi a$, puis $\phi\phi\phi a$, et ainsi de suite.

**Lean reading.** With `φ` strictly increasing ("croît constamment") on the interval between `a`
and the root, each iterate is strictly closer to the nearest root `L` than the previous one:
`|φ^[j+1] a - L| < |φ^[j] a - L|` (`approche_superieure`, `approche_inferieure`), and the iterates
are strictly monotone (`legendre_superieure_strict`). Galois's graphical argument proves only this
"closer and closer" claim; that the iterates actually *reach* the root in the limit (rather than
stalling below it) needs continuity, and is `numeriques.legendre_regle`.

**Status.** proved
-/

/-- The iterates strictly increase when `φ a > a` and `φ` is strictly increasing. -/
theorem legendre_superieure_strict (φ : ℝ → ℝ) {a r : ℝ} (ha : a < φ a) (har : a ≤ r)
    (hr : φ r = r) (hmono : StrictMonoOn φ (Icc a r)) (n : ℕ) :
    φ^[n] a < φ^[n + 1] a := by
  have inv := iterate_inv ha.le har hr hmono.monotoneOn
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    calc φ^[n + 1] a = φ (φ^[n] a) := Function.iterate_succ_apply' _ _ _
      _ < φ (φ^[n + 1] a) := hmono ⟨(inv n).1, (inv n).2.1.trans (inv n).2.2⟩
          ⟨(inv n).1.trans (inv n).2.1, (inv n).2.2⟩ ih
      _ = φ^[n + 1 + 1] a := (Function.iterate_succ_apply' _ _ _).symm

/-- **Each iterate is closer**, case `φ a > a`: `L` is the least root `≥ a`. -/
theorem approche_superieure (φ : ℝ → ℝ) {a r L : ℝ} (ha : a < φ a) (har : a ≤ r) (hr : φ r = r)
    (hmono : StrictMonoOn φ (Icc a r)) (haL : a ≤ L) (hL : φ L = L)
    (hleast : ∀ r', a ≤ r' → φ r' = r' → L ≤ r') (n : ℕ) :
    |φ^[n + 1] a - L| < |φ^[n] a - L| := by
  have hLr : L ≤ r := hleast r har hr
  have inv := iterate_inv ha.le har hr hmono.monotoneOn
  have hle : ∀ m, φ^[m] a ≤ L := fun m =>
    iterate_le_fixed haL hLr hL hmono.monotoneOn m fun m => (inv m).1
  have hlt := legendre_superieure_strict φ ha har hr hmono n
  rw [abs_of_nonpos (sub_nonpos.2 (hle _)), abs_of_nonpos (sub_nonpos.2 (hle _))]
  linarith

/-- **Each iterate is closer**, case `φ a < a`: `L` is the greatest root `≤ a`. -/
theorem approche_inferieure (φ : ℝ → ℝ) {a r L : ℝ} (ha : φ a < a) (hra : r ≤ a) (hr : φ r = r)
    (hmono : StrictMonoOn φ (Icc r a)) (hLa : L ≤ a) (hL : φ L = L)
    (hgreat : ∀ r', r' ≤ a → φ r' = r' → r' ≤ L) (n : ℕ) :
    |φ^[n + 1] a - L| < |φ^[n] a - L| := by
  set ψ : ℝ → ℝ := fun x => -φ (-x)
  have hψmono : StrictMonoOn ψ (Icc (-a) (-r)) := by
    intro u hu v hv huv
    have hu' : -u ∈ Icc r a := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hv' : -v ∈ Icc r a := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simp only [ψ, neg_lt_neg_iff]
    exact hmono hv' hu' (neg_lt_neg huv)
  have := approche_superieure ψ (a := -a) (r := -r) (L := -L) (by simp [ψ, ha]) (by linarith)
    (by simp [ψ, hr]) hψmono (by linarith) (by simp [ψ, hL])
    (fun r' har' hr' => by
      have := hgreat (-r') (by linarith) (by
        have : -φ (-r') = r' := hr'
        linarith)
      linarith) n
  simp only [ψ, iterate_neg] at this
  rwa [show -φ^[n + 1] a - -L = -(φ^[n + 1] a - L) by ring,
    show -φ^[n] a - -L = -(φ^[n] a - L) by ring, abs_neg, abs_neg] at this

/-!
## [numeriques.formes_legendre] Legendre's two forms `φ` and `ψ`, one greater and the other smaller than `x`

*(p. 13)*

> Soit $Fx = 0$ une équation donnée du degré $n$, et $Fx = X - Y$, $X$ et $Y$ n'ayant que des termes positifs. Legendre met successivement l'équation sous ces deux formes: \[ x = \phi x = \sqrt[n]{\frac{X}{\left(\dfrac{Y}{x^{n}}\right)}}, \qquad x = \psi x = \sqrt[n]{\frac{X}{\left(\dfrac{x^{n}}{Y}\right)}}; \] les deux fonctions $\phi x$ et $\psi x$ sont toujours, comme on voit, l'une plus grande, l'autre plus petite que $x$.

**Lean reading.** `X, Y` have nonnegative coefficients, degree `≤ n`, are nonzero, and `x > 0`
(the forms involve `ⁿ√` and division by `X`, `Y`, `xⁿ`, which are then positive; if `X = 0` or
`Y = 0`, `F` has no positive root and the forms are undefined; negative roots are reduced to
positive ones, see `numeriques.reduction`). The first form `φ x = ⁿ√(X/(Y/xⁿ)) = x ⁿ√(X/Y)` (`phi`, `phi_eq`) is
correct: `φ x = x ↔ F x = 0`, and `φ x > x ↔ X > Y`. The second form **as printed** is wrong:
`ⁿ√(X/(xⁿ/Y)) = ⁿ√(XY)/x` is not a fixed-point form of `F = 0` (`psiImprime_faux`: for
`F = x² + 2 - 3x`, `x = 1` is a root but the printed `ψ 1 = 3`, and then neither form is smaller
than `x`). The intended form, obtained by exchanging `X` and `Y`, is `ψ x = ⁿ√(Y/(X/xⁿ)) =
x ⁿ√(Y/X)`, i.e. `phi Y X n`. With it the claim holds, except that "toujours" must exclude the
roots, where both forms equal `x` (`une_plus_grande_autre_plus_petite`). We also prove what makes
these forms usable in Legendre's rule although Galois leaves it unsaid: `φ` is increasing and
continuous on `x > 0` (`phi_monotoneOn`, `phi_continuousOn`; the division by `xⁿ` is what makes
`Y/xⁿ` decrease, using `deg Y ≤ n`).

**Status.** proved (corrected)
-/

/-- `X` "n'a que des termes positifs": all its coefficients are `≥ 0`. -/
def TermesPositifs (p : ℝ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

private theorem eval_nonneg {p : ℝ[X]} (hp : TermesPositifs p) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ p.eval x := by
  rw [eval_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (pow_nonneg hx i)

private theorem eval_pos {p : ℝ[X]} (hp : TermesPositifs p) (hp0 : p ≠ 0) {x : ℝ} (hx : 0 < x) :
    0 < p.eval x := by
  rw [eval_eq_sum, Polynomial.sum]
  obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hp0)
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (pow_nonneg hx.le j)) ⟨i, hi, ?_⟩
  exact mul_pos (lt_of_le_of_ne (hp i) (Ne.symm (mem_support_iff.1 hi))) (pow_pos hx i)

private theorem eval_mono {p : ℝ[X]} (hp : TermesPositifs p) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [eval_eq_sum, eval_eq_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (hp i)

/-- `Y(x)/xⁿ` decreases on `x > 0` when `deg Y ≤ n`. -/
private theorem eval_div_pow_anti {p : ℝ[X]} (hp : TermesPositifs p) {n : ℕ}
    (hd : p.natDegree ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    p.eval y / y ^ n ≤ p.eval x / x ^ n := by
  have hy : 0 < y := hx.trans_le hxy
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    Finset.sum_div, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have key : ∀ z : ℝ, 0 < z → p.coeff i * z ^ i / z ^ n = p.coeff i / z ^ (n - i) := by
    intro z hz
    rw [show n = i + (n - i) by omega, pow_add]
    rw [show i + (n - i) - i = n - i by omega]
    field_simp
  rw [key y hy, key x hx]
  exact div_le_div_of_nonneg_left (hp i) (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy _)

/-- Legendre's first form `φ x = ⁿ√(X / (Y / xⁿ))` (the `n`-th root is `rpow (1/n)`). -/
noncomputable def phi (X Y : ℝ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  (X.eval x / (Y.eval x / x ^ n)) ^ (1 / (n : ℝ))

/-- Legendre's second form **as printed** in the 1897 edition: `ψ x = ⁿ√(X / (xⁿ / Y))`. -/
noncomputable def psiImprime (X Y : ℝ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  (X.eval x / (x ^ n / Y.eval x)) ^ (1 / (n : ℝ))

section legendre

variable {X Y : ℝ[X]} {n : ℕ}

/-- For `x > 0`, `φ x = x ⁿ√(X/Y)`. -/
theorem phi_eq (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) (hXx : 0 ≤ X.eval x) (hYx : 0 < Y.eval x) :
    phi X Y n x = x * (X.eval x / Y.eval x) ^ (1 / (n : ℝ)) := by
  unfold phi
  rw [show X.eval x / (Y.eval x / x ^ n) = (X.eval x / Y.eval x) * x ^ n by
    field_simp]
  rw [Real.mul_rpow (div_nonneg hXx hYx.le) (pow_nonneg hx.le n), one_div,
    Real.pow_rpow_inv_natCast hx.le hn, mul_comm]

/-- `φ x > x` exactly when `X > Y`, i.e. `F x > 0`. -/
theorem lt_phi_iff (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) (hXx : 0 < X.eval x) (hYx : 0 < Y.eval x) :
    x < phi X Y n x ↔ Y.eval x < X.eval x := by
  rw [phi_eq hn hx hXx.le hYx, lt_mul_iff_one_lt_right hx,
    Real.one_lt_rpow_iff_of_pos (div_pos hXx hYx), one_lt_div hYx]
  have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h
    · exact absurd h (not_lt.2 this.le)
  · exact fun h => Or.inl ⟨h, this⟩

/-- `φ x < x` exactly when `X < Y`, i.e. `F x < 0`. -/
theorem phi_lt_iff (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) (hXx : 0 < X.eval x) (hYx : 0 < Y.eval x) :
    phi X Y n x < x ↔ X.eval x < Y.eval x := by
  rw [phi_eq hn hx hXx.le hYx, mul_lt_iff_lt_one_right hx,
    Real.rpow_lt_one_iff_of_pos (div_pos hXx hYx), div_lt_one hYx]
  have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.2 this.le)
    · exact h
  · exact fun h => Or.inr ⟨h, this⟩

/-- The fixed points of `φ` on `x > 0` are the positive roots of `F`. -/
theorem phi_eq_self_iff (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) (hXx : 0 < X.eval x)
    (hYx : 0 < Y.eval x) : phi X Y n x = x ↔ (X - Y).eval x = 0 := by
  rw [eval_sub, sub_eq_zero]
  constructor
  · intro h
    rcases lt_trichotomy (X.eval x) (Y.eval x) with h' | h' | h'
    · exact absurd h ((phi_lt_iff hn hx hXx hYx).2 h').ne
    · exact h'
    · exact absurd h ((lt_phi_iff hn hx hXx hYx).2 h').ne'
  · intro h
    rw [phi_eq hn hx hXx.le hYx, h, div_self hYx.ne', Real.one_rpow, mul_one]

/-- `φ` is increasing on `x > 0` (Legendre's condition). -/
theorem phi_monotoneOn (hX : TermesPositifs X) (hY : TermesPositifs Y) (hY0 : Y ≠ 0)
    (hYd : Y.natDegree ≤ n) : MonotoneOn (phi X Y n) (Ioi 0) := by
  intro x hx y hy hxy
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  unfold phi
  have hDy : 0 < Y.eval y / y ^ n := div_pos (eval_pos hY hY0 hy) (pow_pos hy n)
  refine Real.rpow_le_rpow (div_nonneg (eval_nonneg hX hx.le)
    (div_pos (eval_pos hY hY0 hx) (pow_pos hx n)).le) ?_ (by positivity)
  exact div_le_div₀ (eval_nonneg hX hy.le) (eval_mono hX hx.le hxy) hDy
    (eval_div_pow_anti hY hYd hx hxy)

/-- `φ` is continuous on `x > 0`. -/
theorem phi_continuousOn (hY : TermesPositifs Y) (hY0 : Y ≠ 0) :
    ContinuousOn (phi X Y n) (Ioi 0) := by
  unfold phi
  refine ContinuousOn.rpow_const ?_ fun _ _ => Or.inr (by positivity)
  refine X.continuous.continuousOn.div ?_ fun x hx => ?_
  · exact Y.continuous.continuousOn.div (continuous_pow n).continuousOn
      fun x hx => (pow_pos (mem_Ioi.1 hx) n).ne'
  · exact (div_pos (eval_pos hY hY0 hx) (pow_pos (mem_Ioi.1 hx) n)).ne'

end legendre

/-- **One greater, the other smaller** (with the corrected `ψ = phi Y X n`): off the roots one of
`φ x`, `ψ x` is `> x` and the other `< x`; at a root both equal `x`. -/
theorem une_plus_grande_autre_plus_petite {X Y : ℝ[X]} {n : ℕ} (hn : n ≠ 0)
    (hX : TermesPositifs X) (hY : TermesPositifs Y) (hX0 : X ≠ 0) (hY0 : Y ≠ 0) {x : ℝ}
    (hx : 0 < x) :
    ((X - Y).eval x ≠ 0 →
      (x < phi X Y n x ∧ phi Y X n x < x) ∨ (phi X Y n x < x ∧ x < phi Y X n x)) ∧
    ((X - Y).eval x = 0 → phi X Y n x = x ∧ phi Y X n x = x) := by
  have pX := eval_pos hX hX0 hx
  have pY := eval_pos hY hY0 hx
  constructor
  · intro hF
    rw [eval_sub, sub_ne_zero] at hF
    rcases lt_or_gt_of_ne hF with h | h
    · exact Or.inr ⟨(phi_lt_iff hn hx pX pY).2 h, (lt_phi_iff hn hx pY pX).2 h⟩
    · exact Or.inl ⟨(lt_phi_iff hn hx pX pY).2 h, (phi_lt_iff hn hx pY pX).2 h⟩
  · intro hF
    refine ⟨(phi_eq_self_iff hn hx pX pY).2 hF, (phi_eq_self_iff hn hx pY pX).2 ?_⟩
    rw [← neg_sub, eval_neg, hF, neg_zero]

/-- **The printed `ψ` is wrong.** For `X = x² + 2`, `Y = 3x` (`n = 2`), `x = 1` is a root, but the
printed `ψ 1 = 3 ≠ 1`, while `φ 1 = 1`. -/
theorem psiImprime_faux :
    let X : ℝ[X] := Polynomial.X ^ 2 + C 2
    let Y : ℝ[X] := C 3 * Polynomial.X
    (X - Y).eval 1 = 0 ∧ psiImprime X Y 2 1 = 3 ∧ phi X Y 2 1 = 1 := by
  intro X Y
  refine ⟨by simp [X, Y]; norm_num, ?_, ?_⟩
  · simp only [psiImprime, X, Y]
    simp
    rw [show ((1 : ℝ) + 2) * 3 = 3 ^ 2 by norm_num]
    have := Real.pow_rpow_inv_natCast (x := (3 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    simpa using this
  · simp [phi, X, Y]
    norm_num

/-!
## [numeriques.deux_racines] With the two forms one gets the two roots nearest to `a`, one above and one below

*(p. 13)*

> Ainsi, à l'aide de ces deux fonctions, on pourra avoir les deux racines de l'équation les plus approchées d'un nombre donné $a$, l'une en plus et l'autre en moins.

**Lean reading.** For `a > 0` with `F a ≠ 0`, and assuming (as "les deux racines" presupposes) that
`F` has a root `≥ a` and a positive root `≤ a`: of the two forms `φ = phi X Y n` and the corrected
`ψ = phi Y X n`, the iterates of one (`ρ`) from `a` converge to the least root `≥ a`, and the
iterates of the other (`σ`) converge to the greatest positive root `≤ a`. Which is which depends on
the sign of `F a`. Same hypotheses as `numeriques.formes_legendre`; the correction of `ψ` is
needed.

**Status.** proved (corrected)
-/

private theorem deux_racines_aux {X Y : ℝ[X]} {n : ℕ} (hn : 0 < n) (hX : TermesPositifs X)
    (hY : TermesPositifs Y) (hXd : X.natDegree ≤ n) (hYd : Y.natDegree ≤ n) (hX0 : X ≠ 0)
    (hY0 : Y ≠ 0) {a : ℝ} (ha : 0 < a) (hFa : Y.eval a < X.eval a)
    {r₁ r₂ : ℝ} (hr₁ : a ≤ r₁) (hFr₁ : (X - Y).eval r₁ = 0)
    (hr₂ : 0 < r₂) (hr₂a : r₂ ≤ a) (hFr₂ : (X - Y).eval r₂ = 0) :
    (∃ L, a < L ∧ (X - Y).eval L = 0 ∧ (∀ r, a ≤ r → (X - Y).eval r = 0 → L ≤ r) ∧
      Tendsto (fun k => (phi X Y n)^[k] a) atTop (𝓝 L)) ∧
    (∃ L, 0 < L ∧ L < a ∧ (X - Y).eval L = 0 ∧
      (∀ r, 0 < r → r ≤ a → (X - Y).eval r = 0 → r ≤ L) ∧
      Tendsto (fun k => (phi Y X n)^[k] a) atTop (𝓝 L)) := by
  have hn0 : n ≠ 0 := hn.ne'
  have pX : ∀ {x : ℝ}, 0 < x → 0 < X.eval x := fun hx => eval_pos hX hX0 hx
  have pY : ∀ {x : ℝ}, 0 < x → 0 < Y.eval x := fun hx => eval_pos hY hY0 hx
  have fixXY : ∀ {x : ℝ}, 0 < x → (phi X Y n x = x ↔ (X - Y).eval x = 0) :=
    fun hx => phi_eq_self_iff hn0 hx (pX hx) (pY hx)
  have fixYX : ∀ {x : ℝ}, 0 < x → (phi Y X n x = x ↔ (X - Y).eval x = 0) := by
    intro x hx
    rw [phi_eq_self_iff hn0 hx (pY hx) (pX hx), ← neg_sub, eval_neg, neg_eq_zero]
  constructor
  · have hsub : Icc a r₁ ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
    obtain ⟨L, haL, hLr, hfix, hleast, -, -, hlim⟩ := legendre_superieure (phi X Y n)
      ((lt_phi_iff hn0 ha (pX ha) (pY ha)).2 hFa) hr₁
      ((fixXY (ha.trans_le hr₁)).2 hFr₁)
      ((phi_monotoneOn hX hY hY0 hYd).mono hsub) ((phi_continuousOn hY hY0).mono hsub)
    refine ⟨L, haL, (fixXY (ha.trans haL)).1 hfix, fun r har hr => ?_, hlim⟩
    exact hleast r har ((fixXY (ha.trans_le har)).2 hr)
  · have hsub : Icc r₂ a ⊆ Ioi 0 := fun x hx => hr₂.trans_le hx.1
    obtain ⟨L, hrL, hLa, hfix, hgreat, -, -, hlim⟩ := legendre_inferieure (phi Y X n)
      ((phi_lt_iff hn0 ha (pY ha) (pX ha)).2 hFa) hr₂a ((fixYX hr₂).2 hFr₂)
      ((phi_monotoneOn hY hX hX0 hXd).mono hsub) ((phi_continuousOn hX hX0).mono hsub)
    refine ⟨L, hr₂.trans_le hrL, hLa, (fixYX (hr₂.trans_le hrL)).1 hfix,
      fun r hr hra hFr => hgreat r hra ((fixYX hr).2 hFr), hlim⟩

/-- **The two roots nearest to `a`.** -/
theorem deux_racines {X Y : ℝ[X]} {n : ℕ} (hn : 0 < n) (hX : TermesPositifs X)
    (hY : TermesPositifs Y) (hXd : X.natDegree ≤ n) (hYd : Y.natDegree ≤ n) (hX0 : X ≠ 0)
    (hY0 : Y ≠ 0) {a : ℝ} (ha : 0 < a) (hFa : (X - Y).eval a ≠ 0)
    {r₁ r₂ : ℝ} (hr₁ : a ≤ r₁) (hFr₁ : (X - Y).eval r₁ = 0)
    (hr₂ : 0 < r₂) (hr₂a : r₂ ≤ a) (hFr₂ : (X - Y).eval r₂ = 0) :
    ∃ ρ σ : ℝ → ℝ, ((ρ = phi X Y n ∧ σ = phi Y X n) ∨ (ρ = phi Y X n ∧ σ = phi X Y n)) ∧
      (∃ L, a < L ∧ (X - Y).eval L = 0 ∧ (∀ r, a ≤ r → (X - Y).eval r = 0 → L ≤ r) ∧
        Tendsto (fun k => ρ^[k] a) atTop (𝓝 L)) ∧
      (∃ L, 0 < L ∧ L < a ∧ (X - Y).eval L = 0 ∧
        (∀ r, 0 < r → r ≤ a → (X - Y).eval r = 0 → r ≤ L) ∧
        Tendsto (fun k => σ^[k] a) atTop (𝓝 L)) := by
  rw [eval_sub, sub_ne_zero] at hFa
  rcases lt_or_gt_of_ne hFa with h | h
  · -- `X a < Y a`: swap the roles of `X` and `Y`
    have e : ∀ r, (Y - X).eval r = 0 ↔ (X - Y).eval r = 0 := fun r => by
      rw [← neg_sub, eval_neg, neg_eq_zero]
    obtain ⟨⟨L₁, h1, h2, h3, h4⟩, ⟨L₂, g1, g2, g3, g4, g5⟩⟩ := deux_racines_aux hn hY hX hYd hXd
      hY0 hX0 ha h hr₁ ((e r₁).2 hFr₁) hr₂ hr₂a ((e r₂).2 hFr₂)
    exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, ⟨L₁, h1, (e L₁).1 h2, fun r hr hFr => h3 r hr ((e r).2 hFr), h4⟩,
      ⟨L₂, g1, g2, (e L₂).1 g3, fun r hr hra hFr => g4 r hr hra ((e r).2 hFr), g5⟩⟩
  · obtain ⟨h1, h2⟩ := deux_racines_aux hn hX hY hXd hYd hX0 hY0 ha h hr₁ hFr₁ hr₂ hr₂a hFr₂
    exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h1, h2⟩

/-!
## [numeriques.inconvenient] Drawback of Legendre's forms: an `n`-th root at each step

*(p. 14)*

> Mais cette méthode a l'inconvénient d'exiger, à chaque opération, l'extraction d'une racine $n^{\text{ième}}$.

**Lean reading.** A remark on computational cost, with no mathematical claim to formalize. (It
motivates the rational forms below.)

**Status.** remark
-/

/-!
## [numeriques.forme_k] The rational form `x + Fx/(kxⁿ)`

*(p. 14)*

> Voici deux formes plus commodes. Cherchons un nombre $k$ tel que la fonction \[ x + \frac{Fx}{kx^{n}} \] croisse avec $x$, quand $x > 1$.

**Lean reading.** Introduces the function `formeK X Y n k x = x + F x / (k xⁿ)`. For `k ≠ 0` and
`x ≠ 0` its fixed points are exactly the roots of `F` (`formeK_eq_self_iff`), and for `k > 0`,
`x > 0` it lies above `x` exactly when `F x > 0` (`lt_formeK_iff`, `formeK_lt_iff`); it is
continuous on `x > 0`. The existence of a suitable `k` is `numeriques.choix_k`.

**Status.** definition
-/

/-- Galois's rational form `x + F x / (k xⁿ)`. -/
noncomputable def formeK (X Y : ℝ[X]) (n : ℕ) (k x : ℝ) : ℝ :=
  x + (X - Y).eval x / (k * x ^ n)

theorem formeK_continuousOn (X Y : ℝ[X]) (n : ℕ) {k : ℝ} (hk : k ≠ 0) :
    ContinuousOn (formeK X Y n k) (Ioi 0) := by
  unfold formeK
  refine continuousOn_id.add ((X - Y).continuous.continuousOn.div
    (continuousOn_const.mul (continuous_pow n).continuousOn) fun x hx => ?_)
  exact mul_ne_zero hk (pow_ne_zero _ (mem_Ioi.1 hx).ne')

/-- The fixed points of `x + F x/(k xⁿ)` (for `x ≠ 0`) are the roots of `F`. -/
theorem formeK_eq_self_iff (X Y : ℝ[X]) (n : ℕ) {k x : ℝ} (hk : k ≠ 0) (hx : x ≠ 0) :
    formeK X Y n k x = x ↔ (X - Y).eval x = 0 := by
  unfold formeK
  rw [add_eq_left, div_eq_zero_iff]
  simp [hk, hx]

theorem lt_formeK_iff (X Y : ℝ[X]) (n : ℕ) {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    x < formeK X Y n k x ↔ 0 < (X - Y).eval x := by
  unfold formeK
  rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right (by positivity)]

theorem formeK_lt_iff (X Y : ℝ[X]) (n : ℕ) {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    formeK X Y n k x < x ↔ (X - Y).eval x < 0 := by
  unfold formeK
  rw [add_lt_iff_neg_left, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.2 (by positivity))
    · exact h
  · exact fun h => Or.inr ⟨h, by positivity⟩

/-!
## [numeriques.reduction] It suffices to find the roots greater than one

*(p. 14)*

> (Il suffit, en effet, de savoir trouver les racines d'une équation qui sont plus grandes que l'unité.)

**Lean reading.** Every real root `x` of `F` (degree `≤ n`) with `x ≠ 0` and `|x| ≠ 1` comes from a
root `y > 1` of one of the four equations `F(x)`, `F(-x)`, `xⁿ F(1/x)` (`reflect n F`) and
`xⁿ F(-1/x)`, all of degree `≤ n`, via `x = y`, `-y`, `1/y` or `-1/y`. The excluded values `0` and
`±1` are tested directly. (Galois does not say how the reduction is made; this is the standard
one.)

**Status.** proved (reading)
-/

/-- **Reduction to roots `> 1`.** -/
theorem reduction (F : ℝ[X]) {n : ℕ} (hF : F.natDegree ≤ n) {x : ℝ} (hx : F.eval x = 0)
    (hx0 : x ≠ 0) (hx1 : |x| ≠ 1) :
    ∃ G ∈ ({F, F.comp (-Polynomial.X), reflect n F, reflect n (F.comp (-Polynomial.X))} :
        Set ℝ[X]), G.natDegree ≤ n ∧ ∃ y, 1 < y ∧ G.eval y = 0 ∧
        (x = y ∨ x = -y ∨ x = y⁻¹ ∨ x = -y⁻¹) := by
  have hFc : (F.comp (-Polynomial.X)).natDegree ≤ n := by
    rw [natDegree_comp]; simpa using hF
  have hrefl : ∀ {G : ℝ[X]} {z : ℝ}, G.natDegree ≤ n → z ≠ 0 → G.eval z = 0 →
      (reflect n G).eval z⁻¹ = 0 := by
    intro G z hG hz hGz
    let _ := invertibleOfNonzero hz
    exact (eval₂_reflect_eq_zero_iff (RingHom.id ℝ) z n G hG).2 hGz
  have hreflD : ∀ {G : ℝ[X]}, G.natDegree ≤ n → (reflect n G).natDegree ≤ n := fun hG =>
    natDegree_reflect_le.trans (max_le le_rfl hG)
  have hneg : (F.comp (-Polynomial.X)).eval (-x) = 0 := by simpa using hx
  rcases lt_or_gt_of_ne hx1 with h | h
  · -- `|x| < 1`: use the reciprocal equation
    have hpos : 0 < |x| := abs_pos.2 hx0
    rcases le_or_gt 0 x with hx' | hx'
    · rw [abs_of_nonneg hx'] at h hpos
      refine ⟨reflect n F, by simp, hreflD hF, x⁻¹, (one_lt_inv₀ hpos).2 h, hrefl hF hx0 hx, ?_⟩
      right; right; left; rw [inv_inv]
    · rw [abs_of_neg hx'] at h hpos
      refine ⟨reflect n (F.comp (-Polynomial.X)), by simp, hreflD hFc, (-x)⁻¹,
        (one_lt_inv₀ hpos).2 h, hrefl hFc (neg_ne_zero.2 hx0) hneg, ?_⟩
      right; right; right; rw [inv_inv, neg_neg]
  · rcases le_or_gt 0 x with hx' | hx'
    · rw [abs_of_nonneg hx'] at h
      exact ⟨F, by simp, hF, x, h, hx, Or.inl rfl⟩
    · rw [abs_of_neg hx'] at h
      exact ⟨F.comp (-Polynomial.X), by simp, hFc, -x, h, hneg, Or.inr (Or.inl (neg_neg x).symm)⟩

/-!
## [numeriques.derivee] The condition of increase: the derivative of `x + Fx/(kxⁿ)`

*(p. 14)*

> Nous aurons, pour la condition proposée, \[ 1 + \frac{d\dfrac{X - Y}{kx^{n}}}{dx} > 0, \quad\text{ou bien}\quad 1 - \frac{nX - xX'}{kx^{n+1}} + \frac{nY - xY'}{kx^{n+1}} > 0; \]

**Lean reading.** The computation: for `n ≥ 1`, `k ≠ 0`, `x ≠ 0`, the derivative of
`x + (X - Y)/(k xⁿ)` is `1 - (nX - xX')/(k xⁿ⁺¹) + (nY - xY')/(k xⁿ⁺¹)` (`derivee_formeK`;
`auxN X n x = n X(x) - x X'(x)`). That positivity of the derivative on `x > 1` gives the increase
is used in `numeriques.choix_k` (`strictMonoOn_of_deriv_pos`).

**Status.** proved
-/

/-- Galois's auxiliary function `nX - xX'`. -/
noncomputable def auxN (X : ℝ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  n * X.eval x - x * (derivative X).eval x

/-- **The derivative of `x + F x/(k xⁿ)`.** -/
theorem derivee_formeK (X Y : ℝ[X]) {n : ℕ} (hn : 0 < n) {k x : ℝ} (hk : k ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (formeK X Y n k)
      (1 - auxN X n x / (k * x ^ (n + 1)) + auxN Y n x / (k * x ^ (n + 1))) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : HasDerivAt (fun x => k * x ^ (m + 1)) (k * ((m + 1 : ℕ) * x ^ m)) x := by
    simpa using (hasDerivAt_pow (m + 1) x).const_mul k
  have h := (hasDerivAt_id' x).add ((Polynomial.hasDerivAt (X - Y) x).div hd
    (mul_ne_zero hk (pow_ne_zero _ hx)))
  show HasDerivAt (fun y => y + (X - Y).eval y / (k * y ^ (m + 1))) _ x
  convert h using 1
  simp only [auxN, derivative_sub, eval_sub]
  field_simp
  push_cast
  ring

/-!
## [numeriques.identiquement] `nX − xX' > 0` and `nY − xY' > 0` identically

*(p. 14)*

> or on a identiquement \[ nX - xX' > 0, \qquad nY - xY' >0; \]

**Lean reading.** If `X = Σ aᵢ xⁱ` (`aᵢ ≥ 0`, `i ≤ n`), then `nX - xX' = Σ (n - i) aᵢ xⁱ`
(`auxN_eq_sum`). Hence `nX - xX' ≥ 0` for `x ≥ 0` (`auxN_nonneg`), which is what the argument
uses. The strict inequality claimed by Galois is false in general: for `x > 0` it holds exactly
when `X` has a nonzero coefficient of degree `< n` (`auxN_pos_iff`); for `X = xⁿ` one gets
`nX - xX' = 0` identically (`auxN_monome`). Nor does it hold "identically" for negative `x`
(this is irrelevant here, since only `x > 1` is considered).

**Status.** proved (corrected)
-/

/-- `nX - xX' = Σ (n - i) aᵢ xⁱ`. -/
theorem auxN_eq_sum {X : ℝ[X]} {n : ℕ} (hd : X.natDegree ≤ n) (x : ℝ) :
    auxN X n x = ∑ i ∈ Finset.range (n + 1), ((n : ℝ) - i) * X.coeff i * x ^ i := by
  set Q : ℝ[X] := C (n : ℝ) * X - Polynomial.X * derivative X
  have hQ : ∀ i, Q.coeff i = ((n : ℝ) - i) * X.coeff i := by
    intro i
    simp only [Q, coeff_sub, coeff_C_mul]
    rcases i with _ | j
    · simp
    · rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have hQd : Q.natDegree < n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_)
    rw [hQ, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hN), mul_zero]
  have : auxN X n x = Q.eval x := by simp [auxN, Q]
  rw [this, eval_eq_sum_range' hQd]
  simp_rw [hQ]

/-- **`nX - xX' ≥ 0`** for `x ≥ 0`. -/
theorem auxN_nonneg {X : ℝ[X]} {n : ℕ} (hX : TermesPositifs X) (hd : X.natDegree ≤ n) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ auxN X n x := by
  rw [auxN_eq_sum hd]
  refine Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg ?_ (hX i)) (pow_nonneg hx i)
  have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [sub_nonneg]; exact_mod_cast this

/-- `nX - xX' > 0` (for `x > 0`) exactly when `X` has a nonzero term of degree `< n`. -/
theorem auxN_pos_iff {X : ℝ[X]} {n : ℕ} (hX : TermesPositifs X) (hd : X.natDegree ≤ n) {x : ℝ}
    (hx : 0 < x) : 0 < auxN X n x ↔ ∃ j < n, X.coeff j ≠ 0 := by
  rw [auxN_eq_sum hd]
  have hterm : ∀ i ∈ Finset.range (n + 1), 0 ≤ ((n : ℝ) - i) * X.coeff i * x ^ i := by
    intro i hi
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine mul_nonneg (mul_nonneg ?_ (hX i)) (pow_nonneg hx.le i)
    rw [sub_nonneg]; exact_mod_cast this
  constructor
  · intro h
    by_contra hne
    push Not at hne
    refine h.ne' (Finset.sum_eq_zero fun i hi => ?_)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) with h' | rfl
    · rw [hne i h']; ring
    · ring
  · rintro ⟨j, hj, hcj⟩
    refine Finset.sum_pos' hterm ⟨j, Finset.mem_range.2 (by omega), ?_⟩
    have : (j : ℝ) < n := by exact_mod_cast hj
    exact mul_pos (mul_pos (by linarith) (lt_of_le_of_ne (hX j) (Ne.symm hcj))) (pow_pos hx j)

/-- For `X = xⁿ`, `nX - xX'` vanishes identically: Galois's strict inequality fails. -/
theorem auxN_monome (m : ℕ) (x : ℝ) : auxN (Polynomial.X ^ (m + 1)) (m + 1) x = 0 := by
  simp [auxN]
  ring

/-!
## [numeriques.choix_k] It suffices to take for `k` the value of `nX − xX'` at `x = 1`

*(p. 14)*

> il suffit donc de poser \[ \frac{nX - xX'}{kx^{n+1}} < 1 \quad\text{pour}\quad x > 1, \] et il suffit, pour cela, de prendre pour $k$ la valeur de la fonction $nX - xX'$, relative à $x = 1$.

**Lean reading.** Two claims. First ("il suffit donc de poser"): since `nY - xY' ≥ 0`, the
condition `(nX - xX')/(kxⁿ⁺¹) < 1` for all `x > 1` makes the derivative positive, so
`x + F/(kxⁿ)` is strictly increasing on `[1, ∞)` (`condition_suffit`). This needs `k > 0`, which
Galois leaves tacit: for `k < 0` the condition holds trivially, but the sign of the `Y` term is
reversed. Second, the choice of `k`. The key estimate is `nX - xX' ≤ (nX - xX')|ₓ₌₁ · xⁿ` for
`x ≥ 1` (`auxN_le`), so the condition holds for every `k > 0` with `k ≥ (nX - xX')|ₓ₌₁`
(`condition_k`), and the form is then strictly increasing on `[1, ∞)` (`choix_k`). Galois's choice `k = (nX - xX')|ₓ₌₁`
works exactly when this value is `> 0` (`choix_k_galois`); it is `0` when `X = aₙxⁿ`
(`auxN_monome`), and then the form `x + F/(0 · xⁿ)` is meaningless, so the claim needs this
correction (any positive `k` works in that case).

**Status.** proved (corrected)
-/

/-- `nX - xX' ≤ (nX - xX')|ₓ₌₁ · xⁿ` for `x ≥ 1`. -/
theorem auxN_le {X : ℝ[X]} {n : ℕ} (hX : TermesPositifs X) (hd : X.natDegree ≤ n) {x : ℝ}
    (hx : 1 ≤ x) : auxN X n x ≤ auxN X n 1 * x ^ n := by
  rw [auxN_eq_sum hd, auxN_eq_sum hd, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : 0 ≤ ((n : ℝ) - i) * X.coeff i :=
    mul_nonneg (by rw [sub_nonneg]; exact_mod_cast hin) (hX i)
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hin) hc

/-- **The condition `(nX - xX')/(k xⁿ⁺¹) < 1` for `x > 1`**, for `k > 0`, `k ≥ (nX - xX')|ₓ₌₁`. -/
theorem condition_k {X : ℝ[X]} {n : ℕ} (hX : TermesPositifs X) (hXd : X.natDegree ≤ n) {k : ℝ}
    (hk : 0 < k) (hkA : auxN X n 1 ≤ k) {x : ℝ} (hx : 1 < x) :
    auxN X n x / (k * x ^ (n + 1)) < 1 := by
  have hden : 0 < k * x ^ (n + 1) := by positivity
  refine (div_lt_one hden).2 ?_
  calc auxN X n x ≤ auxN X n 1 * x ^ n := auxN_le hX hXd hx.le
    _ ≤ k * x ^ n := mul_le_mul_of_nonneg_right hkA (by positivity)
    _ < k * x ^ (n + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact lt_mul_of_one_lt_right (by positivity) hx

/-- **It suffices that `(nX - xX')/(k xⁿ⁺¹) < 1` for `x > 1`** (with `k > 0`): then
`x + F/(k xⁿ)` is strictly increasing on `[1, ∞)`. -/
theorem condition_suffit {X Y : ℝ[X]} {n : ℕ} (hn : 0 < n) (hY : TermesPositifs Y)
    (hYd : Y.natDegree ≤ n) {k : ℝ} (hk : 0 < k)
    (hcond : ∀ x, 1 < x → auxN X n x / (k * x ^ (n + 1)) < 1) :
    StrictMonoOn (formeK X Y n k) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    ((formeK_continuousOn X Y n hk.ne').mono fun x hx =>
      mem_Ioi.2 (zero_lt_one.trans_le (mem_Ici.1 hx))) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx : 1 < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [(derivee_formeK X Y hn hk.ne' hx0.ne').deriv]
  have hden : 0 < k * x ^ (n + 1) := by positivity
  have h1 := hcond x hx
  have h2 : 0 ≤ auxN Y n x / (k * x ^ (n + 1)) :=
    div_nonneg (auxN_nonneg hY hYd hx0.le) hden.le
  linarith

/-- **`x + F/(k xⁿ)` increases for `x ≥ 1`**, for every `k > 0` with `k ≥ (nX - xX')|ₓ₌₁`. -/
theorem choix_k {X Y : ℝ[X]} {n : ℕ} (hn : 0 < n) (hX : TermesPositifs X)
    (hY : TermesPositifs Y) (hXd : X.natDegree ≤ n) (hYd : Y.natDegree ≤ n) {k : ℝ}
    (hk : 0 < k) (hkA : auxN X n 1 ≤ k) : StrictMonoOn (formeK X Y n k) (Ici 1) :=
  condition_suffit hn hY hYd hk fun _ hx => condition_k hX hXd hk hkA hx

/-- **Galois's choice** `k = (nX - xX')|ₓ₌₁`, when it is positive. -/
theorem choix_k_galois {X Y : ℝ[X]} {n : ℕ} (hn : 0 < n) (hX : TermesPositifs X)
    (hY : TermesPositifs Y) (hXd : X.natDegree ≤ n) (hYd : Y.natDegree ≤ n)
    (hk : 0 < auxN X n 1) : StrictMonoOn (formeK X Y n (auxN X n 1)) (Ici 1) :=
  choix_k hn hX hY hXd hYd hk le_rfl

/-!
## [numeriques.choix_h] Likewise a number `h` making `x − Fx/(hxⁿ)` increase

*(p. 14)*

> On trouvera de même un nombre $h$ tel que la fonction \[ x - \frac{Fx}{hx^{n}} \] croîtra avec $x$, quand $x$ sera $> 1$, en changeant $Y$ en $X$.

**Lean reading.** `x - F/(hxⁿ) = x + (Y - X)/(hxⁿ)`, so exchanging `X` and `Y` in `numeriques.choix_k`
gives: for every `h > 0` with `h ≥ (nY - xY')|ₓ₌₁` the function is strictly increasing on `[1, ∞)`.
The same correction applies (`h = (nY - xY')|ₓ₌₁` must be positive).

**Status.** proved (corrected)
-/

/-- Galois's second rational form `x - F x / (h xⁿ)`. -/
noncomputable def formeH (X Y : ℝ[X]) (n : ℕ) (h x : ℝ) : ℝ :=
  x - (X - Y).eval x / (h * x ^ n)

theorem formeH_eq (X Y : ℝ[X]) (n : ℕ) (h : ℝ) : formeH X Y n h = formeK Y X n h := by
  funext x
  simp only [formeH, formeK, eval_sub]
  ring

/-- **`x - F/(h xⁿ)` increases for `x ≥ 1`.** -/
theorem choix_h {X Y : ℝ[X]} {n : ℕ} (hn : 0 < n) (hX : TermesPositifs X)
    (hY : TermesPositifs Y) (hXd : X.natDegree ≤ n) (hYd : Y.natDegree ≤ n) {h : ℝ}
    (hh : 0 < h) (hhA : auxN Y n 1 ≤ h) : StrictMonoOn (formeH X Y n h) (Ici 1) := by
  rw [formeH_eq]
  exact choix_k hn hY hX hYd hXd hh hhA

/-!
## [numeriques.formes_rationnelles] The two rational forms give an easy method of solution

*(p. 14)*

> Ainsi, l'équation donnée pourra se mettre sous l'une des formes \[ x = x + \frac{Fx}{kx^{n}}, \qquad x = x - \frac{Fx}{hx^{n}}, \] qui sont toutes deux rationnelles et donnent pour la résolution une méthode facile.

**Lean reading.** The "méthode facile" is Legendre's rule applied to these forms. For `a ≥ 1`, `k`
as in `numeriques.choix_k`: if `F a > 0` and `F` has a root `≥ a`, the iterates of
`x + F/(kxⁿ)` from `a` converge to the least root `≥ a`; if `F a < 0` and `F` has a root in
`[1, a]`, they converge to the greatest root in `[1, a]` (`methode_formeK`). Likewise for
`x - F/(hxⁿ)` with the signs exchanged (`methode_formeH`). Both forms are rational in `x` (no
`n`-th roots), by their definitions.

**Status.** proved (reading)
-/

/-- **The method with `x + F/(k xⁿ)`.** -/
theorem methode_formeK {X Y : ℝ[X]} {n : ℕ} (hn : 0 < n) (hX : TermesPositifs X)
    (hY : TermesPositifs Y) (hXd : X.natDegree ≤ n) (hYd : Y.natDegree ≤ n) {k : ℝ}
    (hk : 0 < k) (hkA : auxN X n 1 ≤ k) {a : ℝ} (ha : 1 ≤ a) :
    (0 < (X - Y).eval a → ∀ r, a ≤ r → (X - Y).eval r = 0 →
      ∃ L, a < L ∧ (X - Y).eval L = 0 ∧ (∀ r', a ≤ r' → (X - Y).eval r' = 0 → L ≤ r') ∧
        Tendsto (fun j => (formeK X Y n k)^[j] a) atTop (𝓝 L)) ∧
    ((X - Y).eval a < 0 → ∀ r, 1 ≤ r → r ≤ a → (X - Y).eval r = 0 →
      ∃ L, 1 ≤ L ∧ L < a ∧ (X - Y).eval L = 0 ∧
        (∀ r', 1 ≤ r' → r' ≤ a → (X - Y).eval r' = 0 → r' ≤ L) ∧
        Tendsto (fun j => (formeK X Y n k)^[j] a) atTop (𝓝 L)) := by
  have hmono := (choix_k hn hX hY hXd hYd hk hkA).monotoneOn
  have hcont : ContinuousOn (formeK X Y n k) (Ici 1) :=
    (formeK_continuousOn X Y n hk.ne').mono fun x hx => mem_Ioi.2 (zero_lt_one.trans_le (mem_Ici.1 hx))
  have hfix : ∀ {x : ℝ}, 1 ≤ x → (formeK X Y n k x = x ↔ (X - Y).eval x = 0) :=
    fun hx => formeK_eq_self_iff X Y n hk.ne' (zero_lt_one.trans_le hx).ne'
  constructor
  · intro hFa r har hr
    have hsub : Icc a r ⊆ Ici 1 := fun x hx => ha.trans hx.1
    obtain ⟨L, haL, -, hL, hleast, -, -, hlim⟩ := legendre_superieure (formeK X Y n k)
      ((lt_formeK_iff X Y n hk (zero_lt_one.trans_le ha)).2 hFa) har ((hfix (ha.trans har)).2 hr)
      (hmono.mono hsub) (hcont.mono hsub)
    exact ⟨L, haL, (hfix (ha.trans haL.le)).1 hL,
      fun r' har' hr' => hleast r' har' ((hfix (ha.trans har')).2 hr'), hlim⟩
  · intro hFa r hr1 hra hr
    have hsub : Icc r a ⊆ Ici 1 := fun x hx => hr1.trans hx.1
    obtain ⟨L, hrL, hLa, hL, hgreat, -, -, hlim⟩ := legendre_inferieure (formeK X Y n k)
      ((formeK_lt_iff X Y n hk (zero_lt_one.trans_le ha)).2 hFa) hra ((hfix hr1).2 hr)
      (hmono.mono hsub) (hcont.mono hsub)
    exact ⟨L, hr1.trans hrL, hLa, (hfix (hr1.trans hrL)).1 hL,
      fun r' hr1' hr'a hr' => hgreat r' hr'a ((hfix hr1').2 hr'), hlim⟩

/-- **The method with `x - F/(h xⁿ)`.** -/
theorem methode_formeH {X Y : ℝ[X]} {n : ℕ} (hn : 0 < n) (hX : TermesPositifs X)
    (hY : TermesPositifs Y) (hXd : X.natDegree ≤ n) (hYd : Y.natDegree ≤ n) {h : ℝ}
    (hh : 0 < h) (hhA : auxN Y n 1 ≤ h) {a : ℝ} (ha : 1 ≤ a) :
    ((X - Y).eval a < 0 → ∀ r, a ≤ r → (X - Y).eval r = 0 →
      ∃ L, a < L ∧ (X - Y).eval L = 0 ∧ (∀ r', a ≤ r' → (X - Y).eval r' = 0 → L ≤ r') ∧
        Tendsto (fun j => (formeH X Y n h)^[j] a) atTop (𝓝 L)) ∧
    (0 < (X - Y).eval a → ∀ r, 1 ≤ r → r ≤ a → (X - Y).eval r = 0 →
      ∃ L, 1 ≤ L ∧ L < a ∧ (X - Y).eval L = 0 ∧
        (∀ r', 1 ≤ r' → r' ≤ a → (X - Y).eval r' = 0 → r' ≤ L) ∧
        Tendsto (fun j => (formeH X Y n h)^[j] a) atTop (𝓝 L)) := by
  have e : ∀ r, (Y - X).eval r = -(X - Y).eval r := fun r => by
    rw [← neg_sub, eval_neg]
  have e0 : ∀ r, (Y - X).eval r = 0 ↔ (X - Y).eval r = 0 := fun r => by
    rw [e, neg_eq_zero]
  rw [formeH_eq]
  obtain ⟨h1, h2⟩ := methode_formeK hn hY hX hYd hXd hh hhA ha
  constructor
  · intro hFa r har hr
    obtain ⟨L, g1, g2, g3, g4⟩ := h1 (by rw [e]; linarith) r har ((e0 r).2 hr)
    exact ⟨L, g1, (e0 L).1 g2, fun r' h' hr' => g3 r' h' ((e0 r').2 hr'), g4⟩
  · intro hFa r hr1 hra hr
    obtain ⟨L, g1, g2, g3, g4, g5⟩ := h2 (by rw [e]; linarith) r hr1 hra ((e0 r).2 hr)
    exact ⟨L, g1, g2, (e0 L).1 g3, fun r' h1' h2' hr' => g4 r' h1' h2' ((e0 r').2 hr'), g5⟩

end GaloisOeuvres.EquationsNumeriques
