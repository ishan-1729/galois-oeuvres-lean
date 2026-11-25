import GaloisOeuvres.Radicaux

/-!
# Notes sur quelques points d'analyse

*Notes on some points of analysis (1830).* Pages 9–10 of the 1897 edition.

Bibliographic note of the 1846/1897 editors:

> *Annales de Mathématiques* de M. Gergonne, tome XXI, page 182 (1830–1831). C'est par suite d'une faute d'impression qu'on y lit: *Galais, élève à l'École normale*, au lieu de *Galois*. (J. Liouville.)

Sections: (opening) (p. 9), § I. démonstration d'un théorème d'analyse (p. 9), § II. rayon de courbure des courbes de l'espace (p. 10).
The full text of each section is in `data/oeuvres.json`.

**Conventions of this file.** § I is read for real functions `F f : ℝ → ℝ`; "la fonction
déterminée `φ`" of Galois's proof is `φ = F'/f'` (see `analyse.demonstration_phi`), written with
mathlib's `deriv`. In § II, space is `ℝ³ = EuclideanSpace ℝ (Fin 3)`, the curve is
`γ : ℝ → ℝ³` parametrized by arc length `s` (Galois's `ds`), with velocity `T = dγ/ds`
(`‖T‖ = 1`, Galois's identity `(dx/ds)² + (dy/ds)² + (dz/ds)² = 1`) and acceleration
`T' = d²γ/ds²`. The *radius of curvature* is the classical `ρ = 1/κ` with curvature
`κ = ‖d²γ/ds²‖` (`rayonCourbure`); Galois's claims are that this quantity is a certain
perpendicular distance, so the definition of `ρ` does not presuppose any of them.
The proofs of § II use a few auxiliary lemmas collected under *Preliminaries*.
-/

namespace GaloisOeuvres.NotesAnalyse

open Polynomial
open Set Filter Topology RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Preliminaries -/

/-- The normal plane at the point `M` of a curve with unit tangent `T`: the plane through `M`
orthogonal to `T`. -/
def planNormal (M T : ℝ³) : Set ℝ³ := {X | ⟪X - M, T⟫ = 0}

/-- The plane `(I)` of Galois at the point `M`, for the vector `N = d²M/ds²`:
`⟪X - M, N⟫ = 1`. -/
def planI (M N : ℝ³) : Set ℝ³ := {X | ⟪X - M, N⟫ = 1}

/-- The (classical) radius of curvature `ρ = 1/κ` of an arc-length parametrized curve at a point
where its acceleration is `N = d²γ/ds²` (curvature `κ = ‖N‖`). -/
noncomputable def rayonCourbure (N : ℝ³) : ℝ := ‖N‖⁻¹

/-- The inner product of `ℝ³` in coordinates `x, y, z` (indices `0, 1, 2`). -/
theorem inner_coords (U V : ℝ³) : ⟪U, V⟫ = U 0 * V 0 + U 1 * V 1 + U 2 * V 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Cauchy's mean value theorem in quotient form, on an ordered interval `[a, b]`. -/
private theorem cauchy_quotient {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hFc : ContinuousOn F (Icc a b)) (hfc : ContinuousOn f (Icc a b))
    (hFd : ∀ y ∈ Ioo a b, DifferentiableAt ℝ F y) (hfd : ∀ y ∈ Ioo a b, DifferentiableAt ℝ f y)
    (hf0 : ∀ y ∈ Ioo a b, deriv f y ≠ 0) :
    f b ≠ f a ∧ ∃ k ∈ Ioo a b, (F b - F a) / (f b - f a) = deriv F k / deriv f k := by
  have hne : f b ≠ f a := by
    intro h
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hab hfc h.symm
      (fun y hy => (hfd y hy).hasDerivAt)
    exact hf0 c hc hc0
  refine ⟨hne, ?_⟩
  obtain ⟨k, hk, hkeq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (deriv F) hab hFc
    (fun y hy => (hFd y hy).hasDerivAt) f (deriv f) hfc (fun y hy => (hfd y hy).hasDerivAt)
  refine ⟨k, hk, ?_⟩
  have h1 : f b - f a ≠ 0 := sub_ne_zero.2 hne
  have h2 := hf0 k hk
  field_simp
  linarith

section courbe

variable {γ T T' : ℝ → ℝ³}

private theorem tangente_orth_derivee (hT : ∀ s, HasDerivAt T (T' s) s) (hunit : ∀ s, ‖T s‖ = 1)
    (s : ℝ) : ⟪T s, T' s⟫ = 0 := by
  have h1 := (hT s).inner ℝ (hT s)
  have hconst : (fun t => ⟪T t, T t⟫) = fun _ => (1 : ℝ) := by
    funext t; rw [real_inner_self_eq_norm_sq, hunit t]; norm_num
  rw [hconst] at h1
  have h2 := h1.unique (hasDerivAt_const s (1 : ℝ))
  rw [real_inner_comm (T' s)] at h2
  rw [real_inner_comm]
  linarith

private theorem derivee_plan_normal (hγ : ∀ s, HasDerivAt γ (T s) s) (hT : ∀ s, HasDerivAt T (T' s) s)
    (hunit : ∀ s, ‖T s‖ = 1) (X : ℝ³) (s : ℝ) :
    HasDerivAt (fun σ => ⟪X - γ σ, T σ⟫) (⟪X - γ s, T' s⟫ - 1) s := by
  have h := ((hasDerivAt_const s X).sub (hγ s)).inner ℝ (hT s)
  convert h using 1
  rw [zero_sub, inner_neg_left, real_inner_self_eq_norm_sq, hunit s]
  ring_nf
  rfl

/-- Limit points of `N_s ∩ N_{s+h}` lie on `N_s ∩ I_s`. -/
private theorem limite_intersection (hγ : ∀ s, HasDerivAt γ (T s) s) (hT : ∀ s, HasDerivAt T (T' s) s)
    (hunit : ∀ s, ‖T s‖ = 1) (s : ℝ) (Xh : ℝ → ℝ³) (X : ℝ³)
    (hX : Tendsto Xh (𝓝[≠] 0) (𝓝 X))
    (hmem : ∀ᶠ h in 𝓝[≠] 0, Xh h ∈ planNormal (γ s) (T s) ∩ planNormal (γ (s + h)) (T (s + h))) :
    X ∈ planNormal (γ s) (T s) ∩ planI (γ s) (T' s) := by
  constructor
  · -- `(N)` is a closed condition
    have hc : Tendsto (fun h => ⟪Xh h - γ s, T s⟫) (𝓝[≠] 0) (𝓝 ⟪X - γ s, T s⟫) :=
      ((hX.sub tendsto_const_nhds).inner tendsto_const_nhds)
    exact tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds
      (hmem.mono fun h hh => hh.1)
  · -- difference quotient of the two plane equations
    set c : ℝ → ℝ := fun σ => ⟪γ σ, T σ⟫
    have hc : HasDerivAt c (⟪γ s, T' s⟫ + 1) s := by
      have := (hγ s).inner ℝ (hT s)
      convert this using 1
      rw [real_inner_self_eq_norm_sq, hunit s]; ring
    have hTs := (hT s).tendsto_slope_zero
    have hcs := hc.tendsto_slope_zero
    have key : Tendsto (fun h => ⟪Xh h, h⁻¹ • (T (s + h) - T s)⟫ - h⁻¹ • (c (s + h) - c s))
        (𝓝[≠] 0) (𝓝 (⟪X, T' s⟫ - (⟪γ s, T' s⟫ + 1))) :=
      (hX.inner hTs).sub hcs
    have hzero : ∀ᶠ h in 𝓝[≠] 0,
        (fun h => ⟪Xh h, h⁻¹ • (T (s + h) - T s)⟫ - h⁻¹ • (c (s + h) - c s)) h = 0 := by
      filter_upwards [hmem] with h hh
      obtain ⟨h1, h2⟩ := hh
      simp only [planNormal, mem_ofPred_eq, inner_sub_left] at h1 h2
      simp only [c, inner_smul_right, inner_sub_right, smul_eq_mul]
      rw [← mul_sub]
      have : ⟪Xh h, T (s + h)⟫ - ⟪Xh h, T s⟫ - (⟪γ (s + h), T (s + h)⟫ - ⟪γ s, T s⟫) = 0 := by
        linarith
      rw [this, mul_zero]
    have := tendsto_nhds_unique_of_eventuallyEq key tendsto_const_nhds hzero
    show ⟪X - γ s, T' s⟫ = 1
    rw [inner_sub_left]
    linarith

/-- Conversely, every point of `N_s ∩ I_s` is a limit of points of `N_s ∩ N_{s+h}`. -/
private theorem intersection_limite (hγ : ∀ s, HasDerivAt γ (T s) s) (hT : ∀ s, HasDerivAt T (T' s) s)
    (hunit : ∀ s, ‖T s‖ = 1) (s : ℝ) (hT' : T' s ≠ 0) (X : ℝ³)
    (hX : X ∈ planNormal (γ s) (T s) ∩ planI (γ s) (T' s)) :
    ∃ Xh : ℝ → ℝ³, Tendsto Xh (𝓝[≠] 0) (𝓝 X) ∧
      ∀ᶠ h in 𝓝[≠] 0, Xh h ∈ planNormal (γ s) (T s) ∩ planNormal (γ (s + h)) (T (s + h)) := by
  obtain ⟨hN, hI⟩ := hX
  simp only [planNormal, planI, mem_ofPred_eq] at hN hI
  set n := T' s
  -- numerator `g σ = ⟪X - γ σ, T σ⟫`, whose derivative at `s` vanishes since `X ∈ I`
  set g : ℝ → ℝ := fun σ => ⟪X - γ σ, T σ⟫
  have hg : HasDerivAt g 0 s := by
    have := derivee_plan_normal hγ hT hunit X s
    rwa [hI, sub_self] at this
  -- denominator `d σ = ⟪n, T σ⟫`, with derivative `‖n‖²`
  set d : ℝ → ℝ := fun σ => ⟪n, T σ⟫
  have hd : HasDerivAt d (‖n‖ ^ 2) s := by
    have := (hasDerivAt_const s n).inner ℝ (hT s)
    convert this using 1
    simp [n]
  have hgs : Tendsto (fun h => h⁻¹ * (g (s + h) - g s)) (𝓝[≠] 0) (𝓝 0) := hg.tendsto_slope_zero
  have hds : Tendsto (fun h => h⁻¹ * (d (s + h) - d s)) (𝓝[≠] 0) (𝓝 (‖n‖ ^ 2)) :=
    hd.tendsto_slope_zero
  have hg0 : g s = 0 := hN
  have hd0 : d s = 0 := by simp only [d, n]; rw [real_inner_comm]; exact tangente_orth_derivee hT hunit s
  simp only [hg0, hd0, sub_zero] at hgs hds
  have hn2 : (0 : ℝ) < ‖n‖ ^ 2 := by positivity
  set t : ℝ → ℝ := fun h => -((h⁻¹ * g (s + h)) / (h⁻¹ * d (s + h)))
  have ht : Tendsto t (𝓝[≠] 0) (𝓝 0) := by
    have := (hgs.div hds hn2.ne').neg
    simpa [t] using this
  refine ⟨fun h => X + t h • n, ?_, ?_⟩
  · simpa using tendsto_const_nhds.add (ht.smul_const n)
  · have hev : ∀ᶠ h in 𝓝[≠] 0, h⁻¹ * d (s + h) ≠ 0 :=
      hds.eventually (eventually_ne_nhds hn2.ne')
    filter_upwards [hev, self_mem_nhdsWithin] with h hh hh0
    have hh0 : h ≠ 0 := hh0
    have hdh : d (s + h) ≠ 0 := by
      intro h'; rw [h', mul_zero] at hh; exact hh rfl
    constructor
    · simp only [planNormal, mem_ofPred_eq, add_sub_right_comm, inner_add_left, inner_smul_left]
      rw [hN, real_inner_comm, tangente_orth_derivee hT hunit s]; simp
    · simp only [planNormal, mem_ofPred_eq, add_sub_right_comm, inner_add_left, inner_smul_left]
      simp only [t, g, d] at hdh ⊢
      simp only [conj_trivial]
      field_simp
      ring

end courbe

/-- The foot of the perpendicular. -/
private theorem pied_perpendiculaire (M T N : ℝ³) (hN : N ≠ 0) (horth : ⟪T, N⟫ = 0) :
    let P := M + (‖N‖ ^ 2)⁻¹ • N
    P ∈ planNormal M T ∩ planI M N ∧ dist M P = ‖N‖⁻¹ ∧
      (∀ Y ∈ planI M N, ⟪P - M, Y - P⟫ = 0) ∧ (∀ Y ∈ planI M N, dist M P ≤ dist M Y) := by
  intro P
  have hn : 0 < ‖N‖ := norm_pos_iff.2 hN
  have hPM : P - M = (‖N‖ ^ 2)⁻¹ • N := by simp [P]
  have hPI : ⟪P - M, N⟫ = 1 := by
    rw [hPM, inner_smul_left, real_inner_self_eq_norm_sq]; simp; field_simp
  have hdist : dist M P = ‖N‖⁻¹ := by
    rw [dist_comm, dist_eq_norm, hPM, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs,
      abs_norm]
    field_simp
  refine ⟨⟨?_, hPI⟩, hdist, ?_, ?_⟩
  · show ⟪P - M, T⟫ = 0
    rw [hPM, inner_smul_left, real_inner_comm, horth]; simp
  · intro Y hY
    have hY : ⟪Y - M, N⟫ = 1 := hY
    rw [show Y - P = (Y - M) - (P - M) by abel, inner_sub_right, hPM, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm, hY]
    field_simp
    ring
  · intro Y hY
    have hY : ⟪Y - M, N⟫ = 1 := hY
    rw [hdist, dist_comm, dist_eq_norm]
    have := real_inner_le_norm (Y - M) N
    rw [hY] at this
    rw [inv_le_iff_one_le_mul₀ hn]
    linarith


/-!
## [analyse.theoreme] Théorème (§ I. démonstration d'un théorème d'analyse)

*(p. 9)*

> Soient $Fx$ et $fx$ deux fonctions quelconques données; on aura, quels que soient $x$ et $h$, \[ \frac{F(x + h) - Fx}{f(x + h) - fx} = \phi(k), \] $\phi$ étant une fonction déterminée, et $k$ une quantité intermédiaire entre $x$ et $x + h$.

**Lean reading.** This is Cauchy's generalized mean value theorem. Galois's proof
(`analyse.demonstration_phi`) shows that his "fonction déterminée" is `φ = F'/f'`, depending on
`F` and `f` only, so the theorem is read: for `h ≠ 0` there is `k` strictly between `x` and
`x + h` (`Set.uIoo`) with `(F(x+h) - F x)/(f(x+h) - f x) = F'(k)/f'(k)`; we also prove that the
denominator does not vanish. As stated ("deux fonctions quelconques", "quels que soient `x` et
`h`") the claim is false; we add the hypotheses it needs: `h ≠ 0`, `F` and `f` continuous on the
closed interval and differentiable inside it, and `f'` nonvanishing inside it.
`theoreme_faux_abs` shows that continuity alone is not enough (`F = |·|`, `f = id` on `[-1, 2]`:
the quotient is `1/3`, while `F'/f'` only takes the values `-1, 0, 1`), and
`theoreme_faux_derivee_nulle` shows that even for polynomials the hypothesis `f' ≠ 0` cannot be
dropped (`F = x³`, `f = x²` on `[-1, 2]`: the quotient is `3`, while `F'(k)/f'(k) = 3k/2` takes
the value `3` only at `k = 2`, which is not interior).
Reading `φ` as an arbitrary function that is not specified ("∃ φ, ∀ x h, ∃ k …") would empty the
statement: one can then choose, by transfinite recursion over the continuum many pairs `(x, h)`, a
distinct point `k` in each interval and set `φ(k)` equal to the quotient, for any `F` and `f`. So
the theorem has content only once `φ` is named, and Galois's proof names it `F'/f'`.

**Status.** proved (corrected)
-/

/-- **Galois's theorem, corrected (Cauchy's mean value theorem).** -/
theorem theoreme (F f : ℝ → ℝ) {x h : ℝ} (hh : h ≠ 0)
    (hFc : ContinuousOn F (uIcc x (x + h))) (hfc : ContinuousOn f (uIcc x (x + h)))
    (hFd : ∀ y ∈ uIoo x (x + h), DifferentiableAt ℝ F y)
    (hfd : ∀ y ∈ uIoo x (x + h), DifferentiableAt ℝ f y)
    (hf0 : ∀ y ∈ uIoo x (x + h), deriv f y ≠ 0) :
    f (x + h) ≠ f x ∧ ∃ k ∈ uIoo x (x + h),
      (F (x + h) - F x) / (f (x + h) - f x) = deriv F k / deriv f k := by
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have hlt : x + h < x := by linarith
    rw [uIcc_of_ge hlt.le] at hFc hfc
    rw [uIoo_of_ge hlt.le] at hFd hfd hf0 ⊢
    obtain ⟨hne, k, hk, hkeq⟩ := cauchy_quotient hlt hFc hfc hFd hfd hf0
    refine ⟨hne.symm, k, hk, ?_⟩
    rw [← hkeq, ← neg_sub (F x), ← neg_sub (f x), neg_div_neg_eq]
  · have hlt : x < x + h := by linarith
    rw [uIcc_of_le hlt.le] at hFc hfc
    rw [uIoo_of_le hlt.le] at hFd hfd hf0 ⊢
    exact cauchy_quotient hlt hFc hfc hFd hfd hf0

/-- Galois's theorem fails when `f'` vanishes inside the interval, even for polynomials:
`F = x³`, `f = x²`, `x = -1`, `h = 3`. -/
theorem theoreme_faux_derivee_nulle :
    ∀ k ∈ Ioo (-1 : ℝ) 2,
      (((-1 : ℝ) + 3) ^ 3 - (-1) ^ 3) / (((-1 : ℝ) + 3) ^ 2 - (-1) ^ 2) ≠
        deriv (fun y : ℝ => y ^ 3) k / deriv (fun y : ℝ => y ^ 2) k := by
  intro k hk
  simp only [deriv_pow_field]
  norm_num
  rcases eq_or_ne k 0 with rfl | hk0
  · norm_num
  · rw [show (3 : ℝ) * k ^ 2 / (2 * k) = 3 * k / 2 by field_simp]
    intro h
    have : k = 2 := by linarith
    exact (lt_irrefl _ (this ▸ hk.2))

/-- Galois's theorem fails for continuous functions that are not differentiable:
`F = |·|`, `f = id`, `x = -1`, `h = 3`. -/
theorem theoreme_faux_abs :
    ∀ k ∈ Ioo (-1 : ℝ) 2,
      (|(-1 : ℝ) + 3| - |(-1 : ℝ)|) / (((-1 : ℝ) + 3) - (-1)) ≠
        deriv (fun y : ℝ => |y|) k / deriv (fun y : ℝ => y) k := by
  intro k _
  rw [deriv_abs, deriv_id'']
  rcases lt_trichotomy k 0 with h | h | h
  · rw [sign_neg h]; norm_num
  · rw [h, sign_zero]; norm_num
  · rw [sign_pos h]; norm_num

/-!
## [analyse.demonstration_identite] The function `Fx − Pfx` takes the same value at `x` and `x + h`

*(p. 9)*

> Posons, en effet, \[ \frac{F(x + h) - Fx}{f(x + h) - fx} = P; \] on en déduira \[ F(x + h) - Pf(x + h) = Fx - Pfx; \] d'où l'on voit que la fonction $Fx - Pfx$ ne change pas quand on y change $x$ en $x+h$;

**Lean reading.** An algebraic identity, valid as soon as the quotient `P` makes sense, i.e.
`f(x+h) ≠ f x` (Galois's tacit assumption; it is part of the conclusion of `theoreme` under the
corrected hypotheses).

**Status.** proved
-/

/-- With `P` the quotient, `F - P f` takes the same value at `x` and `x + h`. -/
theorem demonstration_identite (F f : ℝ → ℝ) {x h : ℝ} (hne : f (x + h) ≠ f x) :
    let P := (F (x + h) - F x) / (f (x + h) - f x)
    F (x + h) - P * f (x + h) = F x - P * f x := by
  intro P
  have h1 : f (x + h) - f x ≠ 0 := sub_ne_zero.2 hne
  simp only [P]
  field_simp
  ring

/-!
## [analyse.demonstration_extremum] A non-constant function with equal end values has an interior maximum or minimum

*(p. 9)*

> d'où il suit qu'à moins qu'elle ne reste constante entre ces limites, ce qui ne pourrait avoir lieu que dans des cas particuliers, cette fonction aura, entre $x$ et $x+h$, un ou plusieurs maxima et minima.

**Lean reading.** For `G` with `G a = G b` (`a < b`) which is not constant on `[a, b]`, there is a
point `k` of the open interval at which `G` attains its maximum or its minimum over `[a, b]`, with
`G k ≠ G a` (a genuine extremum). This is Rolle's argument. It is false for arbitrary
("quelconques") functions; the hypothesis needed, and added, is continuity on `[a, b]` (so that the
extreme values are attained). Galois's dismissal of the constant case as "particular" is
harmless: in that case every interior point is an extremum (mathlib's `exists_isLocalExtr_Ioo`
covers both cases).

**Status.** proved (corrected)
-/

/-- **Rolle's argument.** A continuous function on `[a, b]` with `G a = G b`, not constant, attains
its maximum or its minimum at an interior point, with a value different from `G a`. -/
theorem demonstration_extremum (G : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hGc : ContinuousOn G (Icc a b)) (hGab : G a = G b) (hnc : ∃ y ∈ Icc a b, G y ≠ G a) :
    ∃ k ∈ Ioo a b, IsExtrOn G (Icc a b) k ∧ G k ≠ G a := by
  have ne : (Icc a b).Nonempty := nonempty_Icc.2 hab.le
  obtain ⟨c, cmem, cle⟩ := isCompact_Icc.exists_isMinOn ne hGc
  obtain ⟨C, Cmem, Cge⟩ := isCompact_Icc.exists_isMaxOn ne hGc
  obtain ⟨y, hy, hya⟩ := hnc
  have interior_of {z : ℝ} (hz : z ∈ Icc a b) (hza : G z ≠ G a) : z ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
    · rintro rfl; exact hza rfl
    · rintro rfl; exact hza hGab.symm
  by_cases hC : G C = G a
  · have hlt : G y < G a := lt_of_le_of_ne (hC ▸ Cge hy) hya
    have hca : G c ≠ G a := (lt_of_le_of_lt (cle hy) hlt).ne
    exact ⟨c, interior_of cmem hca, Or.inl cle, hca⟩
  · exact ⟨C, interior_of Cmem hC, Or.inr Cge, hC⟩

/-!
## [analyse.demonstration_phi] At an extremum `k` of `Fx − Pfx`, `P = φ(k)`

*(p. 9)*

> Soit $k$ la valeur de $x$ répondant à l'un d'eux; on aura évidemment $k = \psi(P)$, $\psi$ étant une fonction déterminée; donc on doit avoir aussi $P = \phi(k)$, $\phi$ étant une autre fonction également déterminée; ce qui démontre le théorème.

**Lean reading.** The valid content is Fermat's rule: at a local extremum `k` of `F - P f`, where
`F` and `f` are differentiable, `F'(k) - P f'(k) = 0`, hence `P = F'(k)/f'(k)` when `f'(k) ≠ 0`
(`demonstration_phi`). This identifies Galois's `φ` as `F'/f'`. His route through
"`k = ψ(P)`, `ψ` a determined function, hence `P = φ(k)`" is a gap: `k` is not determined by `P`
(`demonstration_k_non_unique`: for `F = (y² - 1)²`, `f = y` on `[-2, 2]`, `P = 0` and both `-1`
and `1` are extrema of `F - P f`), and even a function `ψ` would only give `P = φ(k)` if it were
invertible. The hypotheses `F, f` differentiable at `k` and `f'(k) ≠ 0` are needed (see the
counterexamples of `analyse.theoreme`).

**Status.** proved (corrected)
-/

/-- **Fermat's rule** for `F - P f`: at an extremum `k`, `P = F'(k)/f'(k)`. -/
theorem demonstration_phi (F f : ℝ → ℝ) (P k : ℝ)
    (hk : IsLocalExtr (fun y => F y - P * f y) k)
    (hF : DifferentiableAt ℝ F k) (hf : DifferentiableAt ℝ f k) (hf0 : deriv f k ≠ 0) :
    P = deriv F k / deriv f k := by
  have := hk.hasDerivAt_eq_zero (hF.hasDerivAt.sub (hf.hasDerivAt.const_mul P))
  field_simp
  linarith

/-- The extremum `k` is not determined by `P`: two distinct extrema for the same `P`. -/
theorem demonstration_k_non_unique :
    let F : ℝ → ℝ := fun y => (y ^ 2 - 1) ^ 2
    let f : ℝ → ℝ := fun y => y
    let P := (F 2 - F (-2)) / (f 2 - f (-2))
    IsLocalExtr (fun y => F y - P * f y) (-1) ∧ IsLocalExtr (fun y => F y - P * f y) 1 ∧
      (-1 : ℝ) ∈ Ioo (-2) 2 ∧ (1 : ℝ) ∈ Ioo (-2) 2 := by
  intro F f P
  have hP : P = 0 := by simp [P, F, f]
  refine ⟨Or.inl (Eventually.of_forall fun y => ?_), Or.inl (Eventually.of_forall fun y => ?_),
    by norm_num, by norm_num⟩ <;> simp [hP, F] <;> positivity

/-!
## [analyse.corollaire] Corollary: the limit of the quotient is a function of `x`; *a priori* existence of derivatives

*(p. 9)*

> De là on peut conclure, comme corollaire, que la quantité \[ \lim \frac{F(x + h) - Fx}{f(x + h) - fx} = \psi(x), \] pour $h = 0$, est nécessairement une fonction de $x$, ce qui démontre, *a priori*, l'existence des fonctions dérivées.

**Lean reading.** As stated the corollary is false: the limit need not exist, and derivatives do
not exist *a priori*. `corollaire_faux`: for `F = |·|`, `f = id`, `x = 0` the quotient
`|h|/h` has no limit as `h → 0`, `h ≠ 0`. The argument is also circular, since the theorem it
rests on needs differentiability. What is true, and what Galois's squeezing argument (`k` lies
between `x` and `x + h`, so `k → x`) proves, is the corrected statement `corollaire`: if `F` and
`f` are differentiable near `x`, `f' ≠ 0` there, and `φ = F'/f'` is continuous at `x`, then the
quotient tends to `φ(x) = F'(x)/f'(x)` as `h → 0` (`𝓝[≠] 0`). So `ψ = φ`; the "derivative"
`ψ` exists because `F'` and `f'` are assumed to exist, not *a priori*. Once derivatives are
assumed, the mean value theorem is not even needed: differentiability of `F` and `f` at `x` with
`f'(x) ≠ 0` already gives the limit (`corollaire_derivees`). This makes the circularity plain.

**Status.** proved (corrected)
-/

/-- **Corollary, corrected.** Under the hypotheses of the mean value theorem near `x` and continuity
of `F'/f'` at `x`, the quotient tends to `F'(x)/f'(x)`. -/
theorem corollaire (F f : ℝ → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r)
    (hFd : ∀ y ∈ Ioo (x - r) (x + r), DifferentiableAt ℝ F y)
    (hfd : ∀ y ∈ Ioo (x - r) (x + r), DifferentiableAt ℝ f y)
    (hf0 : ∀ y ∈ Ioo (x - r) (x + r), deriv f y ≠ 0)
    (hφ : ContinuousAt (fun y => deriv F y / deriv f y) x) :
    Tendsto (fun h => (F (x + h) - F x) / (f (x + h) - f x)) (𝓝[≠] 0)
      (𝓝 (deriv F x / deriv f x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hφ ε hε
  refine ⟨min δ r, lt_min hδ hr, fun h hh hdist => ?_⟩
  have hh0 : h ≠ 0 := hh
  rw [dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hdist
  -- every point of the closed interval between `x` and `x + h` is within `|h| < r` of `x`
  have hsub : uIcc x (x + h) ⊆ Ioo (x - r) (x + r) := by
    intro y hy
    rw [mem_uIcc] at hy
    constructor <;> rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      cases abs_lt.1 hdist.2 <;> linarith
  have hcont : ∀ g : ℝ → ℝ, (∀ y ∈ Ioo (x - r) (x + r), DifferentiableAt ℝ g y) →
      ContinuousOn g (uIcc x (x + h)) := fun g hg y hy =>
    (hg y (hsub hy)).continuousAt.continuousWithinAt
  obtain ⟨-, k, hk, hkeq⟩ := theoreme F f hh0 (hcont F hFd) (hcont f hfd)
    (fun y hy => hFd y (hsub (uIoo_subset_uIcc_self hy)))
    (fun y hy => hfd y (hsub (uIoo_subset_uIcc_self hy)))
    (fun y hy => hf0 y (hsub (uIoo_subset_uIcc_self hy)))
  rw [hkeq]
  apply hδε
  rw [Real.dist_eq]
  have := uIoo_subset_uIcc_self hk
  rw [mem_uIcc] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] <;> constructor <;>
    cases abs_lt.1 hdist.1 <;> linarith

/-- Once `F'(x)` and `f'(x) ≠ 0` exist, the limit of the quotient is `F'(x)/f'(x)`, without the
mean value theorem. -/
theorem corollaire_derivees (F f : ℝ → ℝ) (x : ℝ) (hF : DifferentiableAt ℝ F x)
    (hf : DifferentiableAt ℝ f x) (hf0 : deriv f x ≠ 0) :
    Tendsto (fun h => (F (x + h) - F x) / (f (x + h) - f x)) (𝓝[≠] 0)
      (𝓝 (deriv F x / deriv f x)) := by
  have hA := hF.hasDerivAt.tendsto_slope_zero
  have hB := hf.hasDerivAt.tendsto_slope_zero
  refine (hA.div hB hf0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  simp only [smul_eq_mul, Pi.div_apply]
  rw [mul_div_mul_left _ _ (inv_ne_zero ht)]

/-- The corollary is false as stated: for `F = |·|`, `f = id` at `x = 0` the quotient has no
limit, i.e. a derivative need not exist. -/
theorem corollaire_faux :
    ¬ ∃ L : ℝ, Tendsto (fun h : ℝ => (|0 + h| - |(0 : ℝ)|) / ((0 + h) - 0)) (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  apply not_differentiableAt_abs_zero
  refine (hasDerivAt_iff_tendsto_slope_zero.2 ?_).differentiableAt (f' := L)
  refine hL.congr fun t => ?_
  simp [div_eq_inv_mul]

/-!
## [analyse.rayon_definition] The radius of curvature is the perpendicular from `M` to the intersection of the normal plane with the consecutive normal plane

*(p. 10)*

> Le rayon de courbure d'une courbe en l'un quelconque de ses points $M$ est la perpendiculaire abaissée de ce point sur l'intersection du plan normal au point $M$ avec le plan normal consécutif, comme il est aisé de s'en assurer par des considérations géométriques.

**Lean reading.** The curve is `γ : ℝ → ℝ³`, twice differentiable, parametrized by arc length
(`‖γ'‖ = 1`), with `γ''(s) ≠ 0` (Galois tacitly assumes a finite radius of curvature).
"The intersection of the normal plane at `M = γ(s)` with the consecutive normal plane" is read
rigorously as the set `L` of limit positions, as `h → 0`, of points of `N_s ∩ N_{s+h}`, where `N_σ`
is the normal plane at `γ(σ)`. "La perpendiculaire abaissée de ce point" is the shortest distance
from `M` to `L`. The theorem says this distance is attained and equals the classical radius of
curvature `ρ = 1/‖γ''(s)‖` (`IsLeast`). Galois gives only "geometric considerations"; the proof
here goes through his own analytic argument (the units below): `L = N_s ∩ I_s`, and the distance
from `M` to it is `1/‖γ''(s)‖`.

**Status.** proved (reading)
-/

/-- **The radius of curvature is the distance from `M` to the limit of the intersections of the
normal plane at `M` with the neighbouring normal planes.** -/
theorem rayon_definition {γ T T' : ℝ → ℝ³} (hγ : ∀ s, HasDerivAt γ (T s) s)
    (hT : ∀ s, HasDerivAt T (T' s) s) (hunit : ∀ s, ‖T s‖ = 1) (s : ℝ) (hT' : T' s ≠ 0) :
    let L := {X : ℝ³ | ∃ Xh : ℝ → ℝ³, Tendsto Xh (𝓝[≠] 0) (𝓝 X) ∧
      ∀ᶠ h in 𝓝[≠] 0, Xh h ∈ planNormal (γ s) (T s) ∩ planNormal (γ (s + h)) (T (s + h))}
    IsLeast (dist (γ s) '' L) (rayonCourbure (T' s)) := by
  intro L
  have hL : L = planNormal (γ s) (T s) ∩ planI (γ s) (T' s) := by
    ext X
    constructor
    · rintro ⟨Xh, hX, hmem⟩
      exact limite_intersection hγ hT hunit s Xh X hX hmem
    · intro hX
      exact intersection_limite hγ hT hunit s hT' X hX
  rw [hL]
  obtain ⟨hP, hdist, -, hmin⟩ :=
    pied_perpendiculaire (γ s) (T s) (T' s) hT' (tangente_orth_derivee hT hunit s)
  refine ⟨⟨_, hP, hdist⟩, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  rw [rayonCourbure, ← hdist]
  exact hmin Y hY.2

/-!
## [analyse.plan_normal] Equation `(N)` of the normal plane

*(p. 10)*

> Cela posé, soit $(x, y, z)$ un point de la courbe; on sait que le plan normal en ce point aura pour équation \[ \Tag{(N)} (X - x) \frac{dx}{ds} + (Y - y) \frac{dy}{ds} + (Z - z) \frac{dz}{ds} = 0, \] $X$, $Y$, $Z$ étant les symboles des coordonnées courantes.

**Lean reading.** The normal plane at `M` is defined geometrically (`planNormal`: the plane through
`M` orthogonal to the unit tangent `T = dM/ds`); its equation in coordinates is `(N)`.
Coordinates `x, y, z` are the components `0, 1, 2` of `EuclideanSpace ℝ (Fin 3)`.
Galois recalls this as known ("on sait"). The statement is just the coordinate form of the
definition: its only content is the coordinate formula for the inner product (`inner_coords`).

**Status.** proved
-/

/-- **Equation `(N)`.** -/
theorem planNormal_equation (M T P : ℝ³) :
    P ∈ planNormal M T ↔ (P 0 - M 0) * T 0 + (P 1 - M 1) * T 1 + (P 2 - M 2) * T 2 = 0 := by
  simp [planNormal, inner_coords]

/-!
## [analyse.plan_I] The intersection with the consecutive normal plane is given by `(N)` and `(I)`

*(p. 10)*

> L'intersection de ce plan normal avec le plan normal consécutif sera donnée par le système de cette équation et de la suivante \[ \Tag{(I)} (X - x) \frac{d · \left(\dfrac{dx}{ds}\right)}{ds} + (Y - y) \frac{d · \left(\dfrac{dy}{ds}\right)}{ds} + (Z - z) \frac{d · \left(\dfrac{dz}{ds}\right)}{ds} = 1, \] attendu que \[ \left(\frac{dx}{ds}\right)^{2} + \left(\frac{dy}{ds}\right)^{2} + \left(\frac{dz}{ds}\right)^{2} = 1. \]

**Lean reading.** Galois's computation is the derivative, with respect to `s`, of the left side of
`(N)` at a fixed point `X`: it is `⟪X - γ(s), γ''(s)⟫ - ‖γ'(s)‖² = ⟪X - γ(s), γ''(s)⟫ - 1`, by
the identity `‖γ'‖ = 1` he invokes (`derivee_equation_N`); setting it to zero gives `(I)`
(`planI_equation` in coordinates). The rigorous content of "the intersection with the consecutive
plane is given by `(N)` and `(I)`" is `intersection_consecutive`: a point is a limit, as `h → 0`,
of points of `N_s ∩ N_{s+h}` if and only if it satisfies `(N)` and `(I)`. The direction "⇐"
needs `γ''(s) ≠ 0` (otherwise `(I)` is empty, the radius is infinite).

**Status.** proved (reading)
-/

/-- **Equation `(I)`** in coordinates. -/
theorem planI_equation (M N P : ℝ³) :
    P ∈ planI M N ↔ (P 0 - M 0) * N 0 + (P 1 - M 1) * N 1 + (P 2 - M 2) * N 2 = 1 := by
  simp [planI, inner_coords]

/-- The derivative in `s` of the left side of `(N)`, at a fixed point `X`, is
`⟪X - γ, γ''⟫ - 1`. -/
theorem derivee_equation_N {γ T T' : ℝ → ℝ³} (hγ : ∀ s, HasDerivAt γ (T s) s)
    (hT : ∀ s, HasDerivAt T (T' s) s) (hunit : ∀ s, ‖T s‖ = 1) (X : ℝ³) (s : ℝ) :
    HasDerivAt (fun σ => ⟪X - γ σ, T σ⟫) (⟪X - γ s, T' s⟫ - 1) s :=
  derivee_plan_normal hγ hT hunit X s

/-- **The intersection of the normal plane with the consecutive normal plane is `(N) ∩ (I)`.** -/
theorem intersection_consecutive {γ T T' : ℝ → ℝ³} (hγ : ∀ s, HasDerivAt γ (T s) s)
    (hT : ∀ s, HasDerivAt T (T' s) s) (hunit : ∀ s, ‖T s‖ = 1) (s : ℝ) (hT' : T' s ≠ 0)
    (X : ℝ³) :
    (∃ Xh : ℝ → ℝ³, Tendsto Xh (𝓝[≠] 0) (𝓝 X) ∧
      ∀ᶠ h in 𝓝[≠] 0, Xh h ∈ planNormal (γ s) (T s) ∩ planNormal (γ (s + h)) (T (s + h))) ↔
    X ∈ planNormal (γ s) (T s) ∩ planI (γ s) (T' s) :=
  ⟨fun ⟨Xh, hX, hmem⟩ => limite_intersection hγ hT hunit s Xh X hX hmem,
    intersection_limite hγ hT hunit s hT' X⟩

/-!
## [analyse.plans_perpendiculaires] The plane `(I)` is perpendicular to the plane `(N)`

*(p. 10)*

> Or, il est aisé de voir que le plan \Eq{(I)} est perpendiculaire an plan \Eq{(N)}, car on a \[ \frac{dx}{ds}\, d· \left(\frac{dx}{ds}\right) + \frac{dy}{ds}\, d· \left(\frac{dy}{ds}\right) + \frac{dz}{ds}\, d· \left(\frac{dz}{ds}\right) = 0; \]

**Lean reading.** The normals of `(N)` and `(I)` are `γ'` and `γ''`; the identity Galois writes is
`⟪γ', γ''⟫ = 0` in coordinates, obtained by differentiating `‖γ'‖² = 1`.

**Status.** proved
-/

/-- **`dx/ds · d(dx/ds) + dy/ds · d(dy/ds) + dz/ds · d(dz/ds) = 0`**: the normals of `(N)` and
`(I)` are orthogonal. -/
theorem plans_perpendiculaires {T T' : ℝ → ℝ³} (hT : ∀ s, HasDerivAt T (T' s) s)
    (hunit : ∀ s, ‖T s‖ = 1) (s : ℝ) :
    T s 0 * T' s 0 + T s 1 * T' s 1 + T s 2 * T' s 2 = 0 := by
  rw [← inner_coords]
  exact tangente_orth_derivee hT hunit s

/-!
## [analyse.pied] The perpendicular on the line `(N) ∩ (I)` is the perpendicular on the plane `(I)`

*(p. 10)*

> donc la perpendiculaire abaissée du point $(x, y, z)$ sur l'intersection des deux plans \Eq{(N)} et \Eq{(I)} n'est autre chose que la perpendiculaire abaissée du même point sur le plan \Eq{(I)}.

**Lean reading.** Let `M = γ(s)` and `P = M + ‖γ''‖⁻² γ''` (the foot of the perpendicular from `M`
to `(I)`). Then `P` lies on both planes, the segment `MP` is orthogonal to `(I)` (hence to the line
`(N) ∩ (I)`), and `dist M P` is the least distance from `M` both to `(N) ∩ (I)` and to `(I)`: the
two perpendiculars are the same segment. The argument is Galois's: `M ∈ (N)` and `(N) ⊥ (I)`.

**Status.** proved
-/

/-- **The two perpendiculars coincide.** -/
theorem perpendiculaire_intersection {γ T T' : ℝ → ℝ³} (hT : ∀ s, HasDerivAt T (T' s) s)
    (hunit : ∀ s, ‖T s‖ = 1) (s : ℝ) (hT' : T' s ≠ 0) :
    let P := γ s + (‖T' s‖ ^ 2)⁻¹ • T' s
    P ∈ planNormal (γ s) (T s) ∩ planI (γ s) (T' s) ∧
      (∀ Y ∈ planI (γ s) (T' s), ⟪P - γ s, Y - P⟫ = 0) ∧
      IsLeast (dist (γ s) '' (planNormal (γ s) (T s) ∩ planI (γ s) (T' s))) (dist (γ s) P) ∧
      IsLeast (dist (γ s) '' planI (γ s) (T' s)) (dist (γ s) P) := by
  intro P
  obtain ⟨hP, -, horth, hmin⟩ :=
    pied_perpendiculaire (γ s) (T s) (T' s) hT' (tangente_orth_derivee hT hunit s)
  refine ⟨hP, horth, ⟨⟨P, hP, rfl⟩, ?_⟩, ⟨⟨P, hP.2, rfl⟩, ?_⟩⟩
  · rintro _ ⟨Y, hY, rfl⟩; exact hmin Y hY.2
  · rintro _ ⟨Y, hY, rfl⟩; exact hmin Y hY

/-!
## [analyse.rayon_plan_I] The radius of curvature is the perpendicular from the point to the plane `(I)`

*(p. 10)*

> Le rayon de courbure est donc la perpendiculaire abaissée du point $(x, y, z)$ sur le plan \Eq{(I)}.

**Lean reading.** The least distance from `M = γ(s)` to the plane `(I)` is `1/‖γ''(s)‖`, the
radius of curvature. (Combined with `analyse.pied` and `analyse.plan_I`, this proves
`analyse.rayon_definition`.)

**Status.** proved
-/

/-- **The radius of curvature is the distance from `M` to the plane `(I)`.** -/
theorem rayon_plan_I {γ T T' : ℝ → ℝ³} (hT : ∀ s, HasDerivAt T (T' s) s)
    (hunit : ∀ s, ‖T s‖ = 1) (s : ℝ) (hT' : T' s ≠ 0) :
    IsLeast (dist (γ s) '' planI (γ s) (T' s)) (rayonCourbure (T' s)) := by
  obtain ⟨hP, hdist, -, hmin⟩ :=
    pied_perpendiculaire (γ s) (T s) (T' s) hT' (tangente_orth_derivee hT hunit s)
  refine ⟨⟨_, hP.2, hdist⟩, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  rw [rayonCourbure, ← hdist]
  exact hmin Y hY

/-!
## [analyse.theoremes_connus] The known theorems on the radius of curvature

*(p. 10)*

> Cette considération donne, très simplement, les théorèmes connus sur les rayons de courbure des courbes dans l'espace.

**Lean reading.** Galois does not say which theorems he means. We prove the two standard ones that
his construction gives at once: the foot of the perpendicular from `M` on `(I)` is the centre of
curvature `M + ρ² d²M/ds²`, and `1/ρ² = (d²x/ds²)² + (d²y/ds²)² + (d²z/ds²)²`.

**Status.** proved (reading)
-/

/-- **Centre and radius of curvature.** The foot of the perpendicular is `M + ρ² γ''`, at distance
`ρ` from `M`, and `1/ρ² = (d²x/ds²)² + (d²y/ds²)² + (d²z/ds²)²`. -/
theorem theoremes_connus {γ T T' : ℝ → ℝ³} (hT : ∀ s, HasDerivAt T (T' s) s)
    (hunit : ∀ s, ‖T s‖ = 1) (s : ℝ) (hT' : T' s ≠ 0) :
    let C := γ s + rayonCourbure (T' s) ^ 2 • T' s
    C ∈ planNormal (γ s) (T s) ∩ planI (γ s) (T' s) ∧ dist (γ s) C = rayonCourbure (T' s) ∧
      (rayonCourbure (T' s) ^ 2)⁻¹ = T' s 0 ^ 2 + T' s 1 ^ 2 + T' s 2 ^ 2 := by
  intro C
  have hC : C = γ s + (‖T' s‖ ^ 2)⁻¹ • T' s := by simp [C, rayonCourbure, inv_pow]
  obtain ⟨hP, hdist, -, -⟩ :=
    pied_perpendiculaire (γ s) (T s) (T' s) hT' (tangente_orth_derivee hT hunit s)
  refine ⟨hC ▸ hP, hC ▸ hdist, ?_⟩
  rw [rayonCourbure, inv_pow, inv_inv, ← real_inner_self_eq_norm_sq, inner_coords]
  ring

end GaloisOeuvres.NotesAnalyse
