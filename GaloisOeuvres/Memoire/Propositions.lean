import GaloisOeuvres.Radicaux

/-!
# Mémoire sur les conditions de résolubilité des équations par radicaux

*Mémoire: Propositions I–V.* Pages 38–45 of the 1897 edition.

Sections: Proposition I (p. 38), Proposition II (p. 40), Proposition III (p. 41), Proposition IV (p. 42), Proposition V (p. 42).
The full text of each section is in `data/oeuvres.json`.

## How the pages are read

* **Fonctions des racines.** A function of the roots is a polynomial `F` with coefficients in the
  field `K` of rational quantities, in one variable for each root (`MvPolynomial (p.rootSet Ω) K`).
  Its value is `valeur p F`; the value after operating a substitution `σ` of the roots is
  `valeurApres p F σ`. Galois's footnote to Proposition I says that *invariable* refers to the
  numerical value; this is `Invariable`. Rational functions add nothing: every quantity rational in
  the roots is already a polynomial in them (`exists_valeur_eq`), because the roots are algebraic.
* **Proposition I** is proved for Basic's `groupe p Ω` (the Galois group acting on the roots in any
  field `Ω` where `p` splits), in characteristic zero, together with the uniqueness of the group;
  Galois's construction of the group from the resolvent `V` is proved in the setting of adjunctions
  below (`prop1_construction`).
* **Adjunctions (Propositions II–V).** Adjoining quantities means enlarging the field of rational
  quantities from `K` to an intermediate field `E`. To compare the groups before and after, all
  quantities are taken in one finite Galois extension `M` of `K` containing the roots of the
  equation and the adjoined quantities (for instance the splitting field of the product of the
  equation and the auxiliary equation inside `Ω`). The group of the equation after adjoining `E`,
  `groupeApres p E`, is the image of `Gal(M/E)` in the permutations of the roots; `groupeApres_iff`
  shows that it is exactly Basic's group of `p` viewed as an equation over `E`, and `groupeApres_bot`
  that before any adjunction it is `groupe p M`. The basic dictionary (`restrRacines`, `groupeApres`,
  `corps` = the field `L` of the roots, `valeurApres_restr`, and `index_groupeApres`:
  `[G : groupeApres p E] = [L ∩ E : K]`) is set up in the sections `Preliminaires` and `API` below,
  before the units, since it is used from the proof of Proposition I onwards.
* **Proposition V** is proved in Basic's setting (characteristic zero, `Ω` algebraically closed):
  solvable by radicals iff the group is solvable iff it reduces to the identity by a chain of normal
  subgroups of prime index. Its sufficiency uses `Radicaux.lean`. Galois's description of one
  reduction step (Kummer theory, the Lagrange resolvent) is proved in the setting of adjunctions.
-/

namespace GaloisOeuvres.Memoire.Propositions

open Polynomial IntermediateField

set_option linter.unusedSectionVars false

section Preliminaires

variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- The numerical value of a function `F` of the roots of `p`. -/
noncomputable def valeur (p : K[X]) (F : MvPolynomial (p.rootSet Ω) K) : Ω :=
  MvPolynomial.aeval (fun x : p.rootSet Ω => (x : Ω)) F

/-- The value of `F` after operating the substitution `σ` on the roots. -/
noncomputable def valeurApres (p : K[X]) (F : MvPolynomial (p.rootSet Ω) K)
    (σ : Equiv.Perm (p.rootSet Ω)) : Ω :=
  MvPolynomial.aeval (fun x : p.rootSet Ω => ((σ x : p.rootSet Ω) : Ω)) F

end Preliminaires

section API

variable {K : Type*} [Field K] {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
  [IsGalois K M]
variable (p : K[X]) [Fact ((p.map (algebraMap K M)).Splits)]

/-- An automorphism of `M` acting on the roots of `p`. -/
noncomputable def restrRacines : Gal(M/K) →* Equiv.Perm (p.rootSet M) :=
  (Gal.galActionHom p M).comp (Gal.restrict p M)

@[simp] lemma restrRacines_apply (φ : Gal(M/K)) (x : p.rootSet M) :
    ((restrRacines p φ x : p.rootSet M) : M) = φ x := Gal.galActionHom_restrict p M φ x

lemma groupe_eq_range : GaloisOeuvres.groupe p M = (restrRacines p).range := by
  unfold GaloisOeuvres.groupe restrRacines
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (Gal.restrict_surjective p M),
    ← MonoidHom.range_eq_map]

/-- **The group of the equation after adjoining the quantities of `E`**: the substitutions of the
roots induced by the automorphisms of `M` fixing `E` (Basic's group over `E`, see
`groupeApres_iff`). -/
noncomputable def groupeApres (E : IntermediateField K M) : Subgroup (Equiv.Perm (p.rootSet M)) :=
  E.fixingSubgroup.map (restrRacines p)

instance factSplitsMap (E : IntermediateField K M) :
    Fact (((p.map (algebraMap K E)).map (algebraMap E M)).Splits) :=
  ⟨by rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; exact Fact.out⟩

/-- `groupeApres p E` is Basic's group of `p` regarded as an equation over `E`. -/
theorem groupeApres_iff (E : IntermediateField K M) (σ : Equiv.Perm (p.rootSet M)) :
    σ ∈ groupeApres p E ↔ ∃ g ∈ GaloisOeuvres.groupe (p.map (algebraMap K E)) M,
      ∀ x : p.rootSet M, (σ x : M) = (g ⟨x, by rw [rootSet_map]; exact x.2⟩ : M) := by
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨Gal.galActionHom _ M (Gal.restrict _ M (E.fixingSubgroupEquiv ⟨φ, hφ⟩)), ⟨_, rfl⟩, ?_⟩
    intro x
    rw [Gal.galActionHom_restrict, restrRacines_apply]
    rfl
  · rintro ⟨_, ⟨g, rfl⟩, h⟩
    obtain ⟨φ', rfl⟩ := Gal.restrict_surjective (p.map (algebraMap K E)) M g
    refine ⟨(E.fixingSubgroupEquiv.symm φ').1, (E.fixingSubgroupEquiv.symm φ').2, ?_⟩
    ext x
    rw [restrRacines_apply, h x, Gal.galActionHom_restrict]
    rfl

lemma groupeApres_bot : groupeApres p (⊥ : IntermediateField K M) = GaloisOeuvres.groupe p M := by
  rw [groupeApres, fixingSubgroup_bot, ← MonoidHom.range_eq_map, groupe_eq_range]

/-- Adjoining quantities can only make the group smaller. -/
lemma groupeApres_le (E : IntermediateField K M) : groupeApres p E ≤ GaloisOeuvres.groupe p M := by
  rw [groupe_eq_range]; exact Subgroup.map_le_range _ _

/-- The field of the rational functions of the roots, `K⟮roots⟯`. -/
noncomputable def corps (M : Type*) [Field M] [Algebra K M] : IntermediateField K M :=
  IntermediateField.adjoin K (p.rootSet M)

omit [FiniteDimensional K M] [IsGalois K M] in
lemma mem_fixingSubgroup_adjoin (φ : Gal(M/K)) (S : Set M) (h : ∀ x ∈ S, φ x = x) :
    φ ∈ (IntermediateField.adjoin K S).fixingSubgroup := by
  rw [← Subgroup.zpowers_le, ← le_fixedField_iff_le_fixingSubgroup, adjoin_le_iff]
  intro x hx
  rw [SetLike.mem_coe, mem_fixedField_iff]
  intro f hf
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
  have h1 : φ ∈ MulAction.stabilizer Gal(M/K) x := h x hx
  exact (MulAction.mem_stabilizer_iff.mp (Subgroup.zpow_mem _ h1 k) : _)

lemma ker_restrRacines : (restrRacines p).ker = (corps p M).fixingSubgroup := by
  ext φ
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    refine mem_fixingSubgroup_adjoin φ _ fun x hx => ?_
    have := congrArg (fun σ : Equiv.Perm (p.rootSet M) => ((σ ⟨x, hx⟩ : p.rootSet M) : M)) h
    simpa using this
  · intro h
    ext x
    rw [restrRacines_apply]
    exact h ⟨x, subset_adjoin K _ x.2⟩

lemma valeurApres_restr (F : MvPolynomial (p.rootSet M) K) (φ : Gal(M/K)) :
    valeurApres p F (restrRacines p φ) = φ (valeur p F) := by
  unfold valeurApres valeur
  rw [show (fun x : p.rootSet M => ((restrRacines p φ x : p.rootSet M) : M)) =
      fun x : p.rootSet M => (φ : M →ₐ[K] M) (x : M) from funext fun x => restrRacines_apply p φ x]
  exact (MvPolynomial.comp_aeval_apply _ (φ : M →ₐ[K] M) F).symm

lemma valeur_mem_corps (F : MvPolynomial (p.rootSet M) K) : valeur p F ∈ corps p M := by
  have : valeur p F ∈ Algebra.adjoin K (p.rootSet M) := by
    rw [← Subtype.range_coe (s := p.rootSet M), ← MvPolynomial.aeval_range]
    exact ⟨F, rfl⟩
  rw [corps, ← mem_toSubalgebra, adjoin_toSubalgebra]
  exact this

/-- Every rational function of the roots is the value of a polynomial function of the roots. -/
lemma exists_valeur_eq {y : M} (hy : y ∈ corps p M) :
    ∃ F : MvPolynomial (p.rootSet M) K, valeur p F = y := by
  rw [corps, ← mem_toSubalgebra, adjoin_toSubalgebra, ← Subtype.range_coe (s := p.rootSet M),
    ← MvPolynomial.aeval_range] at hy
  exact hy

lemma mem_groupe_iff (σ : Equiv.Perm (p.rootSet M)) :
    σ ∈ GaloisOeuvres.groupe p M ↔ ∃ φ : Gal(M/K), restrRacines p φ = σ := by
  rw [groupe_eq_range]; rfl

/-- `restrRacines` with codomain the group of the equation (surjective). -/
noncomputable def restrGroupe : Gal(M/K) →* GaloisOeuvres.groupe p M :=
  (restrRacines p).codRestrict _ fun φ => (mem_groupe_iff p _).mpr ⟨φ, rfl⟩

lemma restrGroupe_surjective : Function.Surjective (restrGroupe p (M := M)) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨φ, rfl⟩ := (mem_groupe_iff p σ).mp hσ
  exact ⟨φ, rfl⟩

lemma subgroupOf_groupeApres (E : IntermediateField K M) :
    (groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M) =
      E.fixingSubgroup.map (restrGroupe p) := by
  ext ⟨σ, hσ⟩
  simp only [Subgroup.mem_subgroupOf, groupeApres, Subgroup.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩; exact ⟨φ, hφ, rfl⟩
  · rintro ⟨φ, hφ, h⟩
    exact ⟨φ, hφ, congrArg Subtype.val h⟩

lemma ker_restrGroupe : (restrGroupe p (M := M)).ker = (corps p M).fixingSubgroup := by
  rw [← ker_restrRacines]
  ext φ
  simp [MonoidHom.mem_ker, restrGroupe]

lemma fixingSubgroup_inf (E L : IntermediateField K M) :
    (E ⊓ L).fixingSubgroup = E.fixingSubgroup ⊔ L.fixingSubgroup := by
  have := (IsGalois.intermediateFieldEquivSubgroup (F := K) (E := M)).map_inf E L
  simp only [IsGalois.intermediateFieldEquivSubgroup_apply] at this
  exact congrArg OrderDual.ofDual this

/-- The index of the new group in the old one is the degree of `L ∩ E` over `K`. -/
theorem index_groupeApres (E : IntermediateField K M) :
    ((groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M)).index =
      Module.finrank K ↥(corps p M ⊓ E) := by
  rw [subgroupOf_groupeApres, ← Subgroup.index_comap_of_surjective _ (restrGroupe_surjective p),
    Subgroup.comap_map_eq, ker_restrGroupe, ← fixingSubgroup_inf, inf_comm,
    finrank_eq_fixingSubgroup_index]

lemma restr_mem_groupe (φ : Gal(M/K)) : restrRacines p φ ∈ GaloisOeuvres.groupe p M :=
  (mem_groupe_iff p _).mpr ⟨φ, rfl⟩

lemma mem_fixingSubgroup_adjoin_simple_iff (φ : Gal(M/K)) (θ : M) :
    φ ∈ K⟮θ⟯.fixingSubgroup ↔ φ θ = θ := by
  constructor
  · intro h; exact (mem_fixingSubgroup_iff _ _).mp h θ (mem_adjoin_simple_self K θ)
  · intro h
    exact mem_fixingSubgroup_adjoin _ _ fun x hx => by rw [Set.mem_singleton_iff.mp hx, h]

end API

/-- A finite solvable nontrivial group has a normal subgroup of prime index. -/
private lemma exists_normal_prime_index {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    [Nontrivial G] : ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := G)
  obtain ⟨N, hN, hle⟩ := (eq_top_or_exists_le_coatom (commutator G)).resolve_left hlt.ne
  have hnorm : N.Normal := by
    rw [← Subgroup.commutator_top_left_le_iff]
    exact le_trans (Subgroup.commutator_mono le_rfl le_top) (commutator_def G ▸ hle)
  refine ⟨N, hnorm, ?_⟩
  have : IsSimpleGroup (G ⧸ N) := Group.isSimpleGroup_of_isCoatom hN
  have : Group.IsSolvable (G ⧸ N) := Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective N)
  have hcomm := (IsSimpleGroup.comm_iff_isSolvable (G := G ⧸ N)).mpr this
  have : IsMulCommutative (G ⧸ N) := ⟨⟨hcomm⟩⟩
  rw [Subgroup.index_eq_card]
  exact Group.is_simple_iff_prime_card.mp ‹_›

/-!
## [memoire.prop1] Théorème (Proposition I)

*(p. 38)*

> Soit une équation donnée, dont $a$, $b$, $c$, \dots\ sont les $m$ racines. Il y aura toujours un groupe de permutations des lettres $a$, $b$, $c$, \dots\ qui jouira de la propriété suivante:
>
> 1° Que toute fonction des racines, invariable [Note: Nous appelons ici invariable non seulement une fonction dont la forme est invariable par les substitutions des racines entre elles, mais encore celle dont la valeur numérique ne varierait pas par ces substitutions. Par exemple, si $Fx = 0$ est une équation, $Fx$ est une fonction des racines qui ne varie par aucune permutation. Quand nous disons qu'une fonction est rationnellement connue, nous voulons dire que sa valeur numérique est exprimable en fonction rationnelle des coefficients de l'équation et des quantités adjointes.] par les substitutions de ce groupe, soit rationnellement connue;
>
> 2° Réciproquement, que toute fonction des racines, déterminable rationnellement, soit invariable par les substitutions.

**Lean reading.** A function of the roots is a polynomial `F` over `K` in the roots (see the header), and
"rationnellement connue" is Galois's footnote: the value lies in `K`, the field of the coefficients
and of the adjoined quantities (`RationnellementConnue`). The theorem is the existence of a group `G`
of permutations of the roots with 1° every `G`-invariant function has a known value and 2° every
function with a known value is `G`-invariant (`prop1`); the group is Basic's `groupe p Ω`, and the
two properties together are the iff `invariable_groupe_iff`. The hypothesis `CharZero K` (Basic's
convention) is needed: in characteristic `p` the inseparable `X^p - t` over `F_p(t)` has a trivial
group but its root is not rational. `Ω` is any field in which `p` splits. Galois proves it with
the Galois resolvent `V` (Lemmas II–IV); the Lean proof goes through the Galois correspondence in
the abstract splitting field (`IsGalois.mem_range_algebraMap_iff_fixed`), which is the same
argument: a quantity fixed by every automorphism is rational.

**Status.** proved
-/
section Racines

variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- **Invariable** (Galois's footnote): the numerical value of `F` does not change under the
substitutions of `G`. -/
def Invariable (p : K[X]) (G : Subgroup (Equiv.Perm (p.rootSet Ω)))
    (F : MvPolynomial (p.rootSet Ω) K) : Prop :=
  ∀ σ ∈ G, valeurApres p F σ = valeur p F

/-- **Rationnellement connue** (Galois's footnote): expressible rationally in the coefficients and
the adjoined quantities, i.e. an element of the base field `K`. -/
def RationnellementConnue (y : Ω) : Prop := y ∈ Set.range (algebraMap K Ω)

variable (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)]

private lemma coe_galAction (g : p.Gal) (x : p.rootSet Ω) :
    ((Gal.galActionHom p Ω g x : p.rootSet Ω) : Ω) =
      algebraMap p.SplittingField Ω (g ((Gal.rootsEquivRootsAux p Ω).symm x)) := rfl

private lemma coe_root (x : p.rootSet Ω) :
    (x : Ω) = algebraMap p.SplittingField Ω ((Gal.rootsEquivRootsAux p Ω).symm x) := by
  conv_lhs => rw [← (Gal.rootsEquivRootsAux p Ω).apply_symm_apply x]
  rfl

/-- Evaluation of a function of the roots in the abstract splitting field. -/
private noncomputable def evalSF : MvPolynomial (p.rootSet Ω) K →ₐ[K] p.SplittingField :=
  MvPolynomial.aeval (fun x => ((Gal.rootsEquivRootsAux p Ω).symm x : p.SplittingField))

private lemma valeur_eq (F : MvPolynomial (p.rootSet Ω) K) :
    valeur p F = algebraMap p.SplittingField Ω (evalSF p F) := by
  unfold valeur evalSF
  rw [← IsScalarTower.coe_toAlgHom' K p.SplittingField Ω, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f F) (funext (coe_root p))

private lemma valeurApres_eq (F : MvPolynomial (p.rootSet Ω) K) (g : p.Gal) :
    valeurApres p F (Gal.galActionHom p Ω g) = algebraMap p.SplittingField Ω (g (evalSF p F)) := by
  unfold valeurApres evalSF
  have := MvPolynomial.comp_aeval_apply
    (fun x => ((Gal.rootsEquivRootsAux p Ω).symm x : p.SplittingField))
    ((IsScalarTower.toAlgHom K p.SplittingField Ω).comp
      (AlgEquiv.toAlgHom (g : p.SplittingField ≃ₐ[K] p.SplittingField))) F
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at this
  exact this.symm

private lemma evalSF_surjective : Function.Surjective (evalSF p (Ω := Ω)) := by
  rw [← AlgHom.range_eq_top, evalSF, MvPolynomial.aeval_range, eq_top_iff,
    ← SplittingField.adjoin_rootSet]
  apply Algebra.adjoin_mono
  intro y hy
  exact ⟨Gal.rootsEquivRootsAux p Ω ⟨y, hy⟩, by simp⟩

private instance [CharZero K] : IsGalois K p.SplittingField := by
  have : Algebra.IsSeparable K p.SplittingField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨⟩

omit [Fact ((p.map (algebraMap K Ω)).Splits)] in
private lemma algebraMap_SF_injective (Ω : Type*) [Field Ω] [Algebra K Ω]
    [Fact ((p.map (algebraMap K Ω)).Splits)] :
    Function.Injective (algebraMap p.SplittingField Ω) := (algebraMap p.SplittingField Ω).injective

private lemma mem_range_iff (y : p.SplittingField) :
    algebraMap p.SplittingField Ω y ∈ Set.range (algebraMap K Ω) ↔
      y ∈ Set.range (algebraMap K p.SplittingField) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, algebraMap_SF_injective p Ω ?_⟩
    rw [← hc, ← IsScalarTower.algebraMap_apply]
  · rintro ⟨c, rfl⟩
    exact ⟨c, IsScalarTower.algebraMap_apply K p.SplittingField Ω c⟩

/-- **Proposition I**, as an iff: a function of the roots is invariant under the group of the
equation if and only if its value is rationally known. -/
theorem invariable_groupe_iff [CharZero K] (F : MvPolynomial (p.rootSet Ω) K) :
    Invariable p (GaloisOeuvres.groupe p Ω) F ↔ RationnellementConnue (K := K) (valeur p F) := by
  unfold Invariable RationnellementConnue
  rw [valeur_eq, mem_range_iff, IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · intro h g
    have := h _ ⟨g, rfl⟩
    rw [valeurApres_eq p F g] at this
    exact algebraMap_SF_injective p Ω this
  · rintro h _ ⟨g, rfl⟩
    rw [valeurApres_eq]
    exact congrArg _ (h g)

/-- **Proposition I.** There is a group of permutations of the roots such that 1° every function
of the roots invariant under it is rationally known and 2° every rationally known function is
invariant under it: the group of the equation. -/
theorem prop1 [CharZero K] :
    ∃ G : Subgroup (Equiv.Perm (p.rootSet Ω)),
      (∀ F, Invariable p G F → RationnellementConnue (K := K) (valeur p F)) ∧
      (∀ F, RationnellementConnue (K := K) (valeur p F) → Invariable p G F) :=
  ⟨GaloisOeuvres.groupe p Ω, fun F => (invariable_groupe_iff p F).mp,
    fun F => (invariable_groupe_iff p F).mpr⟩

/-!
## [memoire.prop1_exemple] Exemple de la note: la fonction $Fx$

*(p. 38)*

> Par exemple, si $Fx = 0$ est une équation, $Fx$ est une fonction des racines qui ne varie par aucune permutation.

**Lean reading.** Galois's own footnote to Proposition I. With `p` the equation `Fx = 0` and `a` one of
its roots, `F a` is the function `p(X_a)` of the roots (a polynomial over `K` in the root `a`). Its
form changes under a substitution sending `a` to `b` (it becomes `p(X_b)`), but its numerical value
is `0` before and after every permutation of the roots whatsoever (`prop1_exemple`). This is the
example showing why "invariable" must refer to the numerical value (`Invariable`). No hypothesis on
`K` is needed.

**Status.** proved
-/
/-- Galois's example: `F a` (with `Fx = 0` the equation) keeps the value `0` under every
permutation of the roots. -/
theorem prop1_exemple (a : p.rootSet Ω) (σ : Equiv.Perm (p.rootSet Ω)) :
    valeurApres p (Polynomial.aeval (MvPolynomial.X a) p) σ =
        valeur p (Polynomial.aeval (MvPolynomial.X a) p) ∧
      valeur p (Polynomial.aeval (MvPolynomial.X a) p) = 0 := by
  have h : ∀ x : p.rootSet Ω, aeval (x : Ω) p = 0 := fun x => (mem_rootSet.mp x.2).2
  unfold valeurApres valeur
  rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, h, h]
  exact ⟨rfl, rfl⟩

end Racines

/-!
## [memoire.prop1_algebriques] Le groupe des équations générales

*(p. 38)*

> (Dans le cas des équations algébriques, ce groupe n'est autre chose que l'ensemble des $1 · 2 · 3 \dots\ m$ permutations possibles sur les $m$ lettres, puisque, dans ce cas, les fonctions symétriques sont seules déterminables rationnellement.)

**Lean reading.** "Équations algébriques" are the general (literal) equations: the roots are independent
indeterminates `X₀, …, X_{m-1}` and the rational quantities are the coefficients, i.e. the
elementary symmetric functions. Galois's reason, "only the symmetric functions are rationally
determinable", is formalized for polynomial functions as the fundamental theorem of symmetric
polynomials: a polynomial in the roots is invariant under all `m!` permutations iff it is a
polynomial in the elementary symmetric functions `esymm (i + 1)` (`fonctions_symetriques`, from
mathlib's `esymmAlgHom_surjective`). Galois's conclusion is then proved in this polynomial model
(`groupe_equation_generale`, any nontrivial commutative ring of coefficients): a group `G` of
permutations of the `m` roots has the two properties of Proposition I (1° every `G`-invariant
polynomial is a polynomial in the coefficients, 2° every polynomial in the coefficients is
`G`-invariant) iff `G` is the group of all `1 · 2 · 3 ⋯ m` permutations. For `G ≠ ⊤` the
`G`-orbit sum of the monomial `X₁ X₂² ⋯ X_{m-1}^{m-1}` is `G`-invariant but not symmetric. The
reading replaces rational functions of the coefficients by polynomials (the field of rational
functions in the coefficients and Basic's `groupe` of the generic polynomial are not built here).

**Status.** proved (reading)
-/
/-- **The general equation.** A polynomial function of `m` independent roots is invariant under
all permutations iff it is a polynomial in the coefficients (the elementary symmetric functions). -/
theorem fonctions_symetriques {K : Type*} [CommRing K] (m : ℕ) (f : MvPolynomial (Fin m) K) :
    (∀ σ : Equiv.Perm (Fin m), MvPolynomial.rename σ f = f) ↔
      ∃ g : MvPolynomial (Fin m) K,
        f = MvPolynomial.aeval (fun i : Fin m => MvPolynomial.esymm (Fin m) K (i + 1)) g := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin m) (R := K) (n := m)
      (by simp) ⟨f, h⟩
    refine ⟨g, ?_⟩
    have := congrArg Subtype.val hg
    rw [MvPolynomial.esymmAlgHom_apply] at this
    exact this.symm
  · rintro ⟨g, rfl⟩ σ
    have := (MvPolynomial.esymmAlgHom (Fin m) K m g).2
    rw [MvPolynomial.esymmAlgHom_apply] at this
    exact this σ

private lemma mapDomain_perm_inj {m : ℕ} (g τ : Equiv.Perm (Fin m)) :
    (Finsupp.equivFunOnFinite.symm (fun i : Fin m => (i : ℕ))).mapDomain g =
      (Finsupp.equivFunOnFinite.symm (fun i : Fin m => (i : ℕ))).mapDomain τ ↔ g = τ := by
  constructor
  · intro h
    ext i
    set e : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin m => (i : ℕ))
    have h1 : e.mapDomain g (τ i) = e (g.symm (τ i)) := by
      conv_lhs => rw [← g.apply_symm_apply (τ i)]
      exact Finsupp.mapDomain_apply_of_injective g.injective _ _
    have h2 : e.mapDomain τ (τ i) = e i := Finsupp.mapDomain_apply_of_injective τ.injective _ _
    have h3 := congrArg (fun d => d (τ i)) h
    simp only [h1, h2, e, Finsupp.coe_equivFunOnFinite_symm] at h3
    have h4 : g.symm (τ i) = i := Fin.ext h3
    rw [Equiv.symm_apply_eq] at h4
    rw [← h4]
  · rintro rfl; rfl

/-- **The group of the general equation is the whole symmetric group.** In the polynomial model of
the general equation of degree `m` (independent roots `X_i`, rational quantities the polynomials in
the coefficients), a group `G` of permutations of the roots has the two properties of
Proposition I iff `G` is the group of all `m!` permutations. -/
theorem groupe_equation_generale {K : Type*} [CommRing K] [Nontrivial K] (m : ℕ)
    (G : Subgroup (Equiv.Perm (Fin m))) :
    ((∀ f : MvPolynomial (Fin m) K, (∀ σ ∈ G, MvPolynomial.rename σ f = f) →
        ∃ g : MvPolynomial (Fin m) K,
          f = MvPolynomial.aeval (fun i : Fin m => MvPolynomial.esymm (Fin m) K (i + 1)) g) ∧
      (∀ f : MvPolynomial (Fin m) K, (∃ g : MvPolynomial (Fin m) K,
          f = MvPolynomial.aeval (fun i : Fin m => MvPolynomial.esymm (Fin m) K (i + 1)) g) →
        ∀ σ ∈ G, MvPolynomial.rename σ f = f)) ↔ G = ⊤ := by
  constructor
  · rintro ⟨h1, -⟩
    classical
    set e : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin m => (i : ℕ)) with he
    set f : MvPolynomial (Fin m) K :=
      ∑ g : G, MvPolynomial.rename (g : Equiv.Perm (Fin m)) (MvPolynomial.monomial e 1) with hf
    have hinv : ∀ σ ∈ G, MvPolynomial.rename σ f = f := by
      intro σ hσ
      rw [hf, map_sum]
      simp_rw [MvPolynomial.rename_rename]
      exact Fintype.sum_equiv (Equiv.mulLeft ⟨σ, hσ⟩) _ _ (fun g => by simp [Equiv.Perm.coe_mul])
    have hsym := (fonctions_symetriques m f).mpr (h1 f hinv)
    have hcoeff : ∀ τ : Equiv.Perm (Fin m),
        f.coeff (e.mapDomain τ) = if τ ∈ G then 1 else 0 := by
      intro τ
      rw [hf, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, he, mapDomain_perm_inj]
      split_ifs with hτ
      · rw [Finset.sum_eq_single ⟨τ, hτ⟩]
        · simp
        · intro b _ hb
          exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hb
        · simp
      · exact Finset.sum_eq_zero fun b _ =>
          ite_eq_right_iff.mpr fun h => (hτ (by rw [← h]; exact b.2)).elim
    rw [eq_top_iff]
    intro σ _
    by_contra hσ
    have h := congrArg (fun φ : MvPolynomial (Fin m) K => φ.coeff (e.mapDomain σ)) (hsym σ)
    simp only [MvPolynomial.coeff_rename_mapDomain _ σ.injective] at h
    have h0 := hcoeff 1
    rw [show e.mapDomain ⇑(1 : Equiv.Perm (Fin m)) = e by
      rw [Equiv.Perm.coe_one, Finsupp.mapDomain_id], ite_eq_left G.one_mem] at h0
    rw [hcoeff σ, ite_eq_right hσ, h0] at h
    exact one_ne_zero h
  · rintro rfl
    exact ⟨fun f hf => (fonctions_symetriques m f).mp (fun σ => hf σ (Subgroup.mem_top σ)),
      fun f hf σ _ => (fonctions_symetriques m f).mpr hf σ⟩

/-!
## [memoire.prop1_cyclotomique] Le groupe de l'équation $(x^n-1)/(x-1)=0$

*(p. 38)*

> (Dans le cas de l'équation $\dfrac{x^{n} - 1}{x - 1} = 0$, si l'on suppose $a = r$, $b = r^{g}$, $c = r^{g^{2}}$, \dots, $g$ étant une racine primitive, le groupe de permutations sera simplement celui-ci: \[ \begin{array}{c} abcd \dots\dots k, \\ bcd \dotfill ka, \\ cd \dotfill kab, \\ \dotfill \\ kabc \dotfill i; \end{array} \] dans ce cas particulier, le nombre des permutations est égal au degré de l'équation, …

**Lean reading.** Galois tacitly takes `n` prime (he uses a primitive root `g` mod `n`, and
`(x^n - 1)/(x - 1)` is then the cyclotomic polynomial `Φ_n`, mathlib's `cyclotomic_prime`), over
`ℚ` (nothing adjoined); `Ω` is any field of characteristic zero where `Φ_n` splits. His table lists
the arrangement `a b c … k = r, r^g, r^{g²}, …` and its cyclic shifts; the substitution passing
from the first row to the `k`-th shifts `r^{g^i}` to `r^{g^{i+k}}`, i.e. it is `x ↦ x^{g^k}` on all
the roots. Proved: the group of the equation consists exactly of the maps `x ↦ x^{g^k}`
(`cyclotomique_table`, for `g` with `orderOf (g : ZMod n) = n - 1`, i.e. a primitive root); it is
cyclic and has `natDegree Φ_n = n - 1` elements, as many as the degree (`cyclotomique`, via
mathlib's `Gal ≃* (ZMod n)ˣ`, `autEquivPow`, which uses the irreducibility of `Φ_n` over `ℚ`). In
`cyclotomique_table` the inclusion "⊆" uses Proposition I, 2° (a substitution of the group
preserves the rational relation `x = r^j`), and "⊇" a count: the substitutions of the group are
determined by the image of `r`, and there are as many of them as roots.

**Status.** proved
-/
/-- **The cyclotomic equation** `(x^n - 1)/(x - 1) = 0`, `n` prime, over `ℚ`: its group is cyclic
and has as many permutations as the degree. -/
theorem cyclotomique (n : ℕ) [hn : Fact n.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    [Fact (((cyclotomic n ℚ).map (algebraMap ℚ Ω)).Splits)] :
    Nat.card (GaloisOeuvres.groupe (cyclotomic n ℚ) Ω) = (cyclotomic n ℚ).natDegree ∧
      IsCyclic (GaloisOeuvres.groupe (cyclotomic n ℚ) Ω) := by
  let e1 := (MonoidHom.ofInjective (Gal.galActionHom_injective (cyclotomic n ℚ) Ω)).symm
  have : NeZero n := ⟨hn.out.ne_zero⟩
  have : NeZero ((n : ℚ)) := ⟨by exact_mod_cast hn.out.ne_zero⟩
  have hcyc : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let e2 : (cyclotomic n ℚ).Gal ≃* (ZMod n)ˣ :=
    IsCyclotomicExtension.autEquivPow (n := n) (K := ℚ) (CyclotomicField n ℚ)
      (cyclotomic.irreducible_rat hn.out.pos)
  let e := e1.trans e2
  have : IsCyclic (ZMod n)ˣ := ZMod.isCyclic_units_prime hn.out
  refine ⟨?_, ?_⟩
  · show Nat.card (Gal.galActionHom _ Ω).range = _
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units, natDegree_cyclotomic,
      Nat.totient_prime hn.out]
  · show IsCyclic (Gal.galActionHom _ Ω).range
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- **Galois's table for the cyclotomic equation**: with `g` a primitive root mod `n`, the
substitutions of the group are exactly the maps `x ↦ x^{g^k}` on the roots, i.e. the passages from
the arrangement `r, r^g, r^{g²}, …` to its cyclic shifts. -/
theorem cyclotomique_table (n : ℕ) [hn : Fact n.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    [Fact (((cyclotomic n ℚ).map (algebraMap ℚ Ω)).Splits)] (g : ℕ)
    (hg : orderOf (g : ZMod n) = n - 1) (σ : Equiv.Perm ((cyclotomic n ℚ).rootSet Ω)) :
    σ ∈ GaloisOeuvres.groupe (cyclotomic n ℚ) Ω ↔
      ∃ k : ℕ, ∀ x : (cyclotomic n ℚ).rootSet Ω, (σ x : Ω) = (x : Ω) ^ (g ^ k) := by
  have : CharZero Ω := algebraRat.charZero Ω
  have hsplit : ((cyclotomic n ℚ).map (algebraMap ℚ Ω)).Splits := Fact.out
  have hirr : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat hn.out.pos
  have hprim : ∀ x : (cyclotomic n ℚ).rootSet Ω, IsPrimitiveRoot (x : Ω) n := fun x => by
    have h := (mem_rootSet.mp x.2).2
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic] at h
    exact (isRoot_cyclotomic_iff_charZero hn.out.pos).mp h
  have hcard : Nat.card ((cyclotomic n ℚ).rootSet Ω) = n - 1 := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hirr.separable hsplit,
      natDegree_cyclotomic, Nat.totient_prime hn.out]
  have hcardG : Nat.card (GaloisOeuvres.groupe (cyclotomic n ℚ) Ω) = n - 1 := by
    have := (cyclotomique n (Ω := Ω)).1
    rw [natDegree_cyclotomic, Nat.totient_prime hn.out] at this
    exact this
  obtain ⟨r⟩ : Nonempty ((cyclotomic n ℚ).rootSet Ω) :=
    (Nat.card_pos_iff.mp (by rw [hcard]; have := hn.out.two_le; omega)).1
  have hpow : ∀ x : (cyclotomic n ℚ).rootSet Ω, ∃ j, (x : Ω) = (r : Ω) ^ j := fun x => by
    obtain ⟨j, -, hj⟩ := (hprim r).eq_pow_of_pow_eq_one (hprim x).pow_eq_one
    exact ⟨j, hj.symm⟩
  have hmod : ∀ y : Ω, IsPrimitiveRoot y n → ∀ a b : ℕ, a ≡ b [MOD n] → y ^ a = y ^ b := by
    intro y hy a b h
    rw [← pow_mod_orderOf, ← hy.eq_orderOf, show a % n = b % n from h, hy.eq_orderOf,
      pow_mod_orderOf]
  -- a substitution of the group preserves the rational relation `x = r ^ j` (Proposition I, 2°)
  have hrel : ∀ τ ∈ GaloisOeuvres.groupe (cyclotomic n ℚ) Ω, ∀ (x : (cyclotomic n ℚ).rootSet Ω) (j : ℕ),
      (x : Ω) = (r : Ω) ^ j → (τ x : Ω) = (τ r : Ω) ^ j := by
    intro τ hτ x j hxr
    have h0 : valeur (cyclotomic n ℚ) (MvPolynomial.X x - MvPolynomial.X r ^ j :
        MvPolynomial ((cyclotomic n ℚ).rootSet Ω) ℚ) = 0 := by
      simp [valeur, hxr]
    have hinv := (invariable_groupe_iff (cyclotomic n ℚ) _).mpr ⟨0, by rw [h0, map_zero]⟩ τ hτ
    rw [h0] at hinv
    simpa [valeurApres, sub_eq_zero] using hinv
  constructor
  · intro hσ
    obtain ⟨a, ha⟩ := hpow (σ r)
    have ha0 : ¬ n ∣ a := by
      intro hdvd
      have h1 : (σ r : Ω) = 1 := by rw [ha, (hprim r).pow_eq_one_iff_dvd]; exact hdvd
      have := hprim (σ r)
      rw [h1, IsPrimitiveRoot.one_left_iff] at this
      exact hn.out.one_lt.ne' this
    obtain ⟨k, hk⟩ : ∃ k, a ≡ g ^ k [MOD n] := by
      have hn1 := hn.out.two_le
      have hg0 : (g : ZMod n) ≠ 0 := by
        intro h0
        have h1 := pow_orderOf_eq_one (g : ZMod n)
        rw [hg, h0, zero_pow (by omega)] at h1
        exact zero_ne_one h1
      have ha0' : (a : ZMod n) ≠ 0 := fun h => ha0 ((ZMod.natCast_eq_zero_iff a n).mp h)
      set ug := Units.mk0 (g : ZMod n) hg0
      set ua := Units.mk0 (a : ZMod n) ha0'
      have htop : Subgroup.zpowers ug = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, ← orderOf_units, Units.val_mk0, hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hn.out]
      have hmem : ua ∈ Submonoid.powers ug :=
        mem_powers_iff_mem_zpowers.mpr (htop ▸ Subgroup.mem_top ua)
      obtain ⟨k, hk⟩ := hmem
      refine ⟨k, ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_).symm⟩
      have := congrArg Units.val hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, ug, ua] at this
      rw [Nat.cast_pow, this]
    refine ⟨k, fun x => ?_⟩
    obtain ⟨j, hj⟩ := hpow x
    rw [hrel σ hσ x j hj, ha, ← pow_mul, mul_comm, pow_mul, ← hj]
    exact hmod (x : Ω) (hprim x) a _ hk
  · rintro ⟨k, hk⟩
    let f : GaloisOeuvres.groupe (cyclotomic n ℚ) Ω → (cyclotomic n ℚ).rootSet Ω := fun τ => τ.1 r
    have hf : Function.Injective f := by
      rintro ⟨τ, hτ⟩ ⟨τ', hτ'⟩ h
      have h' : (τ r : Ω) = τ' r := congrArg Subtype.val h
      apply Subtype.ext
      apply Equiv.ext
      intro x
      apply Subtype.ext
      obtain ⟨j, hj⟩ := hpow x
      rw [hrel τ hτ x j hj, hrel τ' hτ' x j hj, h']
    have hbij := hf.bijective_of_nat_card_le (by rw [hcard, hcardG])
    obtain ⟨⟨τ, hτ⟩, hτr⟩ := hbij.2 (σ r)
    have hτr' : (τ r : Ω) = σ r := congrArg Subtype.val hτr
    have hστ : σ = τ := by
      apply Equiv.ext
      intro x
      apply Subtype.ext
      obtain ⟨j, hj⟩ := hpow x
      rw [hk x, hrel τ hτ x j hj, hτr', hk r, hj, ← pow_mul, ← pow_mul, mul_comm]
    exact hστ ▸ hτ

/-!
## [memoire.prop1_rationnelles] Racines fonctions rationnelles les unes des autres

*(p. 38)*

> … et la même chose aurait lieu dans les équations dont toutes les racines seraient des fonctions rationnelles les unes des autres.)

**Lean reading.** Read as: if all roots are rational functions of one root `a` (they lie in `K⟮a⟯`), then the number
of permutations of the group equals the degree (`racines_rationnelles`). As stated this is false for
reducible equations: for `(x - 1)(x - 2)` over `ℚ` every root is rational in every other, yet the
group has one element and the degree is 2. The correct statement adds that the equation is
irreducible (Galois's equations in this remark, like the cyclotomic one, are irreducible), with
`CharZero K` for separability. Proof: the group has `[K⟮roots⟯ : K] = [K⟮a⟯ : K] = deg p` elements.

**Status.** proved (corrected)
-/
/-- If the roots of an irreducible equation are rational functions of one of them, the group has
as many permutations as the degree. -/
theorem racines_rationnelles {K : Type*} [Field K] [CharZero K] {Ω : Type*} [Field Ω]
    [Algebra K Ω] (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)] (hp : Irreducible p)
    (a : Ω) (ha : a ∈ p.rootSet Ω) (h : ∀ b ∈ p.rootSet Ω, b ∈ K⟮a⟯) :
    Nat.card (GaloisOeuvres.groupe p Ω) = p.natDegree := by
  let e1 := (MonoidHom.ofInjective (Gal.galActionHom_injective p Ω)).symm
  have hsplit : (p.map (algebraMap K Ω)).Splits := Fact.out
  have := adjoin_rootSet_isSplittingField hsplit
  have hadj : adjoin K (p.rootSet Ω) = K⟮a⟯ :=
    le_antisymm (adjoin_le_iff.mpr h) (adjoin_simple_le_iff.mpr (subset_adjoin K _ ha))
  have hint : IsIntegral K a :=
    IsAlgebraic.isIntegral ⟨p, hp.ne_zero, (mem_rootSet.mp ha).2⟩
  show Nat.card (Gal.galActionHom _ Ω).range = _
  rw [Nat.card_congr e1.toEquiv, Gal.card_of_separable hp.separable,
    ← (IsSplittingField.algEquiv (adjoin K (p.rootSet Ω)) p).toLinearEquiv.finrank_eq, hadj,
    adjoin.finrank hint, ← minpoly.eq_of_irreducible hp (mem_rootSet.mp ha).2,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]

/-!
## [memoire.prop1_construction] Construction du groupe par la résolvante $V$

*(p. 38)*

> **Démonstration.** Quelle que soit l'équation donnée, on pourra trouver une fonction rationnelle $V$ des racines, telle que toutes les racines soient fonctions rationnelles de $V$. Cela posé, considérons l'équation irréductible dont $V$ est racine (lemmes III et IV)\@. Soient $V$, $V'$, $V”$, \dots, $V^{(n-1)}$ les racines de cette équation. … Écrivons les $n$ permutations suivantes des racines: … je dis que ce groupe de permutations jouit de la propriété énoncée.

**Lean reading.** The claims of the proof of Proposition I, besides the theorem itself (`prop1`). Setting of
the header: a finite Galois extension `M ⊇ K` in which `p` splits. `V = valeur p F` is a function
of the roots of which all the roots are rational functions (`corps p M ≤ K⟮V⟯`; its existence is
Lemmas II–III, `exists_valeur_eq` and the primitive element theorem). Galois's group consists of the
`n` permutations `(V')`, `φ_i V ↦ φ_i V'`, one for each root `V'` of the irreducible equation of `V`.
Proved (`prop1_construction`): every substitution `σ` of the group of the equation sends `V` to a root
`V'` of that equation, for each root `V'` exactly one `σ` does, so the group has exactly
`n = deg (minpoly K V)` permutations; and every `V'` is a rational function of `V` (used by Galois in
the proof of Proposition II: "toutes les valeurs de `V` étaient des fonctions rationnelles les unes
des autres"). "σ sends `V` to `V'`" is `valeurApres p F σ = V'`: operating the substitution on the
function `F` that defines `V`.

**Status.** proved
-/
section Construction

variable {K : Type*} [Field K] {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
  [IsGalois K M]
variable (p : K[X]) [Fact ((p.map (algebraMap K M)).Splits)]

/-- **Galois's construction of the group** from a resolvent `V`: its substitutions correspond one to
one to the roots `V'` of the irreducible equation of `V` (the substitution `(V')` being the one that
turns `V` into `V'`), so there are `deg (minpoly K V)` of them, and all the `V'` are rational
functions of `V`. -/
theorem prop1_construction (F : MvPolynomial (p.rootSet M) K)
    (hV : corps p M ≤ K⟮valeur p F⟯) :
    (∀ σ ∈ GaloisOeuvres.groupe p M, aeval (valeurApres p F σ) (minpoly K (valeur p F)) = 0) ∧
    (∀ V', aeval V' (minpoly K (valeur p F)) = 0 →
      ∃! σ, σ ∈ GaloisOeuvres.groupe p M ∧ valeurApres p F σ = V') ∧
    (∀ V', aeval V' (minpoly K (valeur p F)) = 0 → V' ∈ K⟮valeur p F⟯) ∧
    Nat.card (GaloisOeuvres.groupe p M) = (minpoly K (valeur p F)).natDegree := by
  set V := valeur p F with hVdef
  have hint := Algebra.IsIntegral.isIntegral (R := K) V
  have hconj : ∀ V', aeval V' (minpoly K V) = 0 → ∃ φ : Gal(M/K), φ V = V' := by
    intro V' hV'
    have hmin : minpoly K V = minpoly K V' :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hV' (minpoly.monic hint)
    exact (Normal.minpoly_eq_iff_mem_orbit M).mp hmin.symm
  have hcorps : corps p M = K⟮V⟯ :=
    le_antisymm hV (adjoin_simple_le_iff.mpr (valeur_mem_corps p F))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨φ, rfl⟩ := (mem_groupe_iff p σ).mp hσ
    rw [valeurApres_restr, ← hVdef]
    have := Polynomial.aeval_algHom_apply (φ : M →ₐ[K] M) V (minpoly K V)
    rw [minpoly.aeval, map_zero] at this
    exact this
  · intro V' hV'
    obtain ⟨φ, hφ⟩ := hconj V' hV'
    refine ⟨restrRacines p φ, ⟨restr_mem_groupe p φ, by rw [valeurApres_restr]; exact hφ⟩, ?_⟩
    rintro σ ⟨hσ, hσV⟩
    obtain ⟨ψ, rfl⟩ := (mem_groupe_iff p σ).mp hσ
    rw [valeurApres_restr, ← hVdef, ← hφ] at hσV
    have hfix : φ⁻¹ * ψ ∈ (corps p M).fixingSubgroup := by
      apply fixingSubgroup_le hV
      rw [mem_fixingSubgroup_adjoin_simple_iff, AlgEquiv.mul_apply, hσV, AlgEquiv.aut_inv,
        AlgEquiv.symm_apply_apply]
    rw [← ker_restrRacines, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hfix
    exact hfix.symm
  · intro V' hV'
    obtain ⟨φ, rfl⟩ := hconj V' hV'
    rw [← hcorps]
    have hsplit : (p.map (algebraMap K M)).Splits := Fact.out
    have := adjoin_rootSet_isSplittingField hsplit
    have hN : Normal K (IntermediateField.adjoin K (p.rootSet M)) := Normal.of_isSplittingField p
    have hmap := normal_iff_forall_map_eq'.mp hN φ
    show φ V ∈ IntermediateField.adjoin K (p.rootSet M)
    rw [← hmap]
    exact ⟨V, valeur_mem_corps p F, rfl⟩
  · have hbot : groupeApres p (⊤ : IntermediateField K M) = ⊥ := by
      rw [groupeApres, IntermediateField.fixingSubgroup_top, Subgroup.map_bot]
    have := index_groupeApres p (⊤ : IntermediateField K M)
    rw [hbot, Subgroup.bot_subgroupOf, Subgroup.index_bot, inf_top_eq, hcorps,
      IntermediateField.adjoin.finrank hint] at this
    exact this

end Construction

/-!
## [memoire.prop1_def] Le groupe de l'équation

*(p. 39)*

> Nous appellerons *groupe de l'équation* le groupe en question.

**Lean reading.** The definition is Basic's `groupe p Ω`, the image of `p.Gal` in the permutations of the roots.
Galois's definite article ("le groupe en question") presupposes that the group of Proposition I is
unique; this is proved (`groupe_unique`): any group of permutations with properties 1° and 2° is
`groupe p Ω`. Property 2° applied to the relations `F = 0` forces every element to preserve all
rational relations among the roots, hence to come from the Galois group
(`mem_groupe_of_relations`); property 1° and Artin's theorem (`fixingSubgroup_fixedField`) give
the reverse inclusion.

**Status.** definition
-/
section Unicite

variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable (p : K[X]) [Fact ((p.map (algebraMap K Ω)).Splits)]

/-- A permutation preserving every rational relation among the roots comes from the Galois group. -/
private lemma mem_groupe_of_relations (σ : Equiv.Perm (p.rootSet Ω))
    (hσ : ∀ F : MvPolynomial (p.rootSet Ω) K, valeur p F = 0 → valeurApres p F σ = 0) :
    σ ∈ GaloisOeuvres.groupe p Ω := by
  set e := Gal.rootsEquivRootsAux p Ω
  let τ : MvPolynomial (p.rootSet Ω) K →ₐ[K] p.SplittingField :=
    MvPolynomial.aeval (fun x => ((e.symm (σ x)) : p.SplittingField))
  have hτ : ∀ F, valeurApres p F σ = algebraMap p.SplittingField Ω (τ F) := by
    intro F
    unfold valeurApres
    rw [← IsScalarTower.coe_toAlgHom' K p.SplittingField Ω, MvPolynomial.comp_aeval_apply]
    exact congrArg (fun f => MvPolynomial.aeval f F) (funext fun x => coe_root p (σ x))
  have hker : ∀ F ∈ RingHom.ker (evalSF p (Ω := Ω)), τ F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    have h1 : valeur p F = 0 := by rw [valeur_eq]; simp [hF]
    have h2 := hσ F h1
    rw [hτ] at h2
    exact (map_eq_zero_iff _ (algebraMap_SF_injective p Ω)).mp h2
  let ψ : p.SplittingField →ₐ[K] p.SplittingField :=
    (Ideal.Quotient.liftₐ (RingHom.ker (evalSF p (Ω := Ω))) τ hker).comp
      (Ideal.quotientKerAlgEquivOfSurjective (evalSF_surjective p)).symm.toAlgHom
  have hψ : ∀ F, ψ (evalSF p F) = τ F := by
    intro F
    have : (Ideal.quotientKerAlgEquivOfSurjective (evalSF_surjective p)).symm (evalSF p F) =
        Ideal.Quotient.mk _ F := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change Ideal.Quotient.liftₐ _ τ hker
      ((Ideal.quotientKerAlgEquivOfSurjective (evalSF_surjective p)).symm (evalSF p F)) = τ F
    rw [this]; rfl
  let g : p.Gal := AlgEquiv.ofBijective ψ (AlgHom.bijective ψ)
  refine ⟨g, ?_⟩
  ext x
  rw [coe_galAction]
  have hx : e.symm x = evalSF p (MvPolynomial.X x) := by simp [evalSF, e]
  have : g (e.symm x) = e.symm (σ x) := by
    rw [hx]
    change ψ _ = _
    rw [hψ]; simp [τ]
  rw [this, ← coe_root]

/-- **Uniqueness of the group of the equation**: a group of permutations of the roots with the two
properties of Proposition I is the Galois group. -/
theorem groupe_unique [CharZero K] (G : Subgroup (Equiv.Perm (p.rootSet Ω)))
    (h1 : ∀ F, Invariable p G F → RationnellementConnue (K := K) (valeur p F))
    (h2 : ∀ F, RationnellementConnue (K := K) (valeur p F) → Invariable p G F) :
    G = GaloisOeuvres.groupe p Ω := by
  have hle : G ≤ GaloisOeuvres.groupe p Ω := by
    intro σ hσ
    apply mem_groupe_of_relations
    intro F hF
    have := h2 F ⟨0, by rw [hF, map_zero]⟩ σ hσ
    rw [this, hF]
  refine le_antisymm hle ?_
  let H : Subgroup (p.SplittingField ≃ₐ[K] p.SplittingField) := G.comap (Gal.galActionHom p Ω)
  have hfix : IntermediateField.fixedField H = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨F, rfl⟩ := evalSF_surjective p (Ω := Ω) y
    have hinv : Invariable p G F := by
      intro σ hσ
      obtain ⟨g, rfl⟩ := hle hσ
      rw [valeurApres_eq, valeur_eq]
      congr 1
      exact hy ⟨g, hσ⟩
    have := h1 F hinv
    rw [RationnellementConnue, valeur_eq, mem_range_iff] at this
    exact IntermediateField.mem_bot.mpr this
  have hH : H = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField H, hfix,
      IntermediateField.fixingSubgroup_bot]
  rintro _ ⟨g, rfl⟩
  have : g ∈ H := hH ▸ Subgroup.mem_top g
  exact this

end Unicite

/-!
## [memoire.prop1_scolie1] Scolie I

*(p. 39)*

> Il est évident que, dans le groupe de permutations dont il s'agit ici, la disposition des lettres n'est point à considérer, mais seulement les substitutions de lettres par lesquelles on passe d'une permutation à l'autre.
>
> Ainsi l'on peut se donner arbitrairement une première permutation, pourvu que les autres permutations s'en déduisent toujours par les mêmes substitutions de lettres. Le nouveau groupe ainsi formé jouira évidemment des mêmes propriétés que le premier, puisque, dans le théorème précédent, il ne s'agit que des substitutions que l'on peut faire dans les fonctions.

**Lean reading.** Galois's "groupe de permutations" is a set of arrangements of the letters (bijections
`ι ≃ S` from places to roots); its substitutions are the passages `β⁻¹ ≫ β'` between two of its
arrangements (`substitutions`). The scolie says that starting from an arbitrary first arrangement
`β₀` and applying the substitutions of a group `G` gives a set of arrangements whose substitutions
are exactly `G` (`scolie1`); since Proposition I involves only the substitutions, the new set has the
same properties. This is why Basic reads the group as a subgroup of `Equiv.Perm` of the roots.

**Status.** proved (reading)
-/
/-- The substitutions of a set of arrangements: the passages from one arrangement to another. -/
def substitutions {ι S : Type*} (A : Set (ι ≃ S)) : Set (Equiv.Perm S) :=
  {s | ∃ β ∈ A, ∃ β' ∈ A, s = β.symm.trans β'}

/-- **Scolie I**: whatever the first arrangement, the substitutions are those of the group. -/
theorem scolie1 {ι S : Type*} (G : Subgroup (Equiv.Perm S)) (β₀ : ι ≃ S) :
    substitutions {β | ∃ σ ∈ G, β = β₀.trans σ} = G := by
  ext s
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨σ', hσ', rfl⟩, rfl⟩
    have : (β₀.trans σ).symm.trans (β₀.trans σ') = σ' * σ⁻¹ := by
      ext x; simp [Equiv.Perm.mul_apply]
    rw [this]
    exact G.mul_mem hσ' (G.inv_mem hσ)
  · intro hs
    refine ⟨β₀, ⟨1, G.one_mem, by ext; simp⟩, β₀.trans s, ⟨s, hs, rfl⟩, ?_⟩
    ext x; simp

/-!
## [memoire.prop1_scolie2] Scolie II

*(p. 40)*

> Les substitutions sont indépendantes même du nombre des racines.

**Lean reading.** The sentence is too terse to have a definite mathematical content. A plausible reading is that a
substitution is an abstract operation on letters, defined independently of how many roots the
equation has (so that the same substitution group can be considered for different equations); in
Basic's reading a substitution is just an element of `Equiv.Perm` of the root set, and there is
nothing to prove.

**Status.** remark
-/
/-!
## [memoire.prop2] Théorème (Proposition II)

*(p. 40)*

> Si l'on adjoint à une équation donnée la racine $r$ d'une équation auxiliaire irréductible, 1° il arrivera de deux choses l'une: ou bien le groupe de l'équation ne sera pas changé, ou bien il se partagera en $p$ groupes appartenant chacun à l'équation proposée respectivement quand on lui adjoint chacune des racines de l'équation auxiliaire; 2° ces groupes jouiront de la propriété remarquable, que l'on passera de l'un à l'autre en opérant dans toutes les permutations du premier une même substitution de lettres.
>
> [Note: Dans l'énoncé du théorème, après ces mots: *la racine $r$ d'une équation auxiliaire irréductible*, Galois avait mis d'abord ceux-ci: *de degré $p$ premier*, qu'il a effacés plus tard. De même, dans la démonstration, au lieu de $r$, $r'$, $r”$, \dots\ étant d'autres valeurs de $r$, la rédaction primitive portait: $r$, $r'$, $r”$, \dots\ étant les diverses valeurs de $r$. Enfin on trouve à la marge du manuscrit la note suivante de l'auteur: «Il y a quelque chose à compléter dans cette démonstration. Je n'ai pas le temps.» Cette ligne a été jetée avec une grande rapidité sur le papier; circonstance qui, jointe aux mots: «Je n'ai pas le temps», me fait penser que Galois a relu son Mémoire pour le corriger avant d'aller sur le terrain. (A. Ch.)]

**Lean reading.** Adjunction is read inside a finite Galois extension `M ⊇ K` containing the roots and `r`
(see the header); the group after adjoining `r` is `H = groupeApres p K⟮r⟯`, the old group is
`G = groupe p M`, `L = corps p M` is the field of the roots and `q = minpoly K r` is the auxiliary
equation (irreducible by construction). Galois's "groupes" are sets of arrangements; the group
"belonging to the equation when `r'` is adjoined" is read as `classe p r r'`, the substitutions of
`G` induced by automorphisms sending `r` to `r'` (by Scolie I, as a set of arrangements it has the
substitutions of `groupeApres p K⟮r'⟯`).

*What is false.* After the erasure of "de degré `p` premier" (Chevalier's note) the letter `p` is no
longer defined; read as the degree of `q` (one group for each root, as in the original version), the
statement is false: over `ℚ`, adjoining `r = 2^{1/4}` (degree 4) to `x² - 2` splits its group of
order 2 into 2 groups, not 4. Several roots of `q` can give the same group, which is what Galois's
own correction of the proof ("`r, r', r'', …` étant *d'autres* valeurs de `r`" instead of "*les
diverses* valeurs") and his margin note ("Il y a quelque chose à compléter") point to.

*What is proved.* The general statement, for any `r` (`prop2_partition`): every substitution of `G`
lies in some `classe p r r'`, `r'` a root of `q`; each `classe p r r'` is a left coset `τ H`
(`τ ∈ G`), so these sets are the cosets of `H` and partition `G` into groups with the same number of
permutations; the group belonging to `r'` is `τ H τ⁻¹`; one passes from one set to another by
operating one and the same substitution on all its permutations (2°); and the number of groups is
`[G : H] = [L ∩ K(r) : K]`, which divides `deg q` (also `index_groupeApres`, `index_groupeApres_dvd`).
Either the group is unchanged, iff `L ∩ K(r) = K` (`groupeApres_eq_iff`), or it splits. With the
original hypothesis that `q` has prime degree `p` the original statement holds verbatim (`prop2`):
`H = G`, or `[G : H] = p` and then `r` is a rational function of the roots, so that
`prop2_classes` applies and the `p` groups correspond one to one to the `p` roots of `q`.
`prop2_conj` is the conjugacy part for an arbitrary root `r'`.

**Status.** proved (corrected)
-/
section Adjonction

variable {K : Type*} [Field K] {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
  [IsGalois K M]
variable (p : K[X]) [Fact ((p.map (algebraMap K M)).Splits)]

/-- The number of groups into which the group splits divides the degree of the auxiliary
equation. -/
theorem index_groupeApres_dvd (E : IntermediateField K M) :
    ((groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M)).index ∣ Module.finrank K E := by
  rw [index_groupeApres, finrank_eq_fixingSubgroup_index, finrank_eq_fixingSubgroup_index]
  exact Subgroup.index_dvd_of_le (fixingSubgroup_le inf_le_right)

/-- The group is unchanged iff the adjoined field meets the field of the roots only in `K`. -/
theorem groupeApres_eq_iff (E : IntermediateField K M) :
    groupeApres p E = GaloisOeuvres.groupe p M ↔ corps p M ⊓ E = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, ← index_groupeApres, Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top]
  exact ⟨fun h => h ▸ le_rfl, fun h => le_antisymm (groupeApres_le p E) h⟩

theorem index_eq_finrank_iff (E : IntermediateField K M) :
    ((groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M)).index = Module.finrank K E ↔
      E ≤ corps p M := by
  rw [index_groupeApres]
  constructor
  · intro h
    have := IntermediateField.eq_of_le_of_finrank_eq inf_le_right h
    rw [← this]; exact inf_le_left
  · intro h
    rw [inf_eq_right.mpr h]

/-- **Proposition II, 1°**, with Galois's original hypothesis that the auxiliary equation has
prime degree: either the group is unchanged, or it splits into `deg q` groups, and then `r` is a
rational function of the roots. -/
theorem prop2 (r : M) (hr : (minpoly K r).natDegree.Prime) :
    groupeApres p K⟮r⟯ = GaloisOeuvres.groupe p M ∨
      (((groupeApres p K⟮r⟯).subgroupOf (GaloisOeuvres.groupe p M)).index =
        (minpoly K r).natDegree ∧ K⟮r⟯ ≤ corps p M) := by
  have hdvd := index_groupeApres_dvd p K⟮r⟯
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r)] at hdvd
  rcases hr.eq_one_or_self_of_dvd _ hdvd with h | h
  · left
    rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at h
    exact le_antisymm (groupeApres_le p _) h
  · right
    refine ⟨h, (index_eq_finrank_iff p _).mp ?_⟩
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r)]
    exact h

theorem groupeApres_map (E : IntermediateField K M) (φ : Gal(M/K)) :
    groupeApres p (E.map (φ : M →ₐ[K] M)) =
      (groupeApres p E).map (MulAut.conj (restrRacines p φ)).toMonoidHom := by
  ext σ
  rw [groupeApres, IsGalois.map_fixingSubgroup, groupeApres]
  simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨ψ, ⟨χ, hχ, rfl⟩, rfl⟩
    refine ⟨restrRacines p χ, ⟨χ, hχ, rfl⟩, ?_⟩
    simp [MulAut.conj_apply]
  · rintro ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
    refine ⟨MulAut.conj φ • χ, ⟨χ, hχ, rfl⟩, ?_⟩
    simp [MulAut.conj_apply]

/-- **Proposition II, 2°** (conjugacy, for any auxiliary equation): the group after adjoining another
root `r'` of the auxiliary equation is obtained by operating one substitution `τ` of the group. -/
theorem prop2_conj (r r' : M) (hr' : aeval r' (minpoly K r) = 0) :
    ∃ τ ∈ GaloisOeuvres.groupe p M,
      groupeApres p K⟮r'⟯ = (groupeApres p K⟮r⟯).map (MulAut.conj τ).toMonoidHom := by
  have hint := Algebra.IsIntegral.isIntegral (R := K) r
  have hmin : minpoly K r = minpoly K r' :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' (minpoly.monic hint)
  obtain ⟨φ, hφ⟩ := (Normal.minpoly_eq_iff_mem_orbit M).mp hmin.symm
  refine ⟨restrRacines p φ, (mem_groupe_iff p _).mpr ⟨φ, rfl⟩, ?_⟩
  rw [← groupeApres_map, adjoin_map, Set.image_singleton]
  congr
  exact hφ.symm

/-- **Proposition II, 1° and 2°** when `r` is a rational function `valeur p F` of the roots: the
substitutions of the group sending `r` to the various roots `r'` of the auxiliary equation form
the cosets `τ H` of the new group `H` (one for each `r'`, all of the same size, passing from one to
another by one substitution), the group belonging to `r'` is `τ H τ⁻¹`, and there are `deg q` of
them. -/
theorem prop2_classes (F : MvPolynomial (p.rootSet M) K) :
    (∀ σ ∈ GaloisOeuvres.groupe p M, aeval (valeurApres p F σ) (minpoly K (valeur p F)) = 0) ∧
    (∀ r', aeval r' (minpoly K (valeur p F)) = 0 →
      ∃ σ ∈ GaloisOeuvres.groupe p M, valeurApres p F σ = r') ∧
    (∀ σ ∈ GaloisOeuvres.groupe p M, ∀ τ ∈ GaloisOeuvres.groupe p M,
      valeurApres p F σ = valeurApres p F τ ↔ τ⁻¹ * σ ∈ groupeApres p K⟮valeur p F⟯) ∧
    (∀ τ ∈ GaloisOeuvres.groupe p M, groupeApres p K⟮valeurApres p F τ⟯ =
      (groupeApres p K⟮valeur p F⟯).map (MulAut.conj τ).toMonoidHom) ∧
    ((groupeApres p K⟮valeur p F⟯).subgroupOf (GaloisOeuvres.groupe p M)).index =
      (minpoly K (valeur p F)).natDegree := by
  set r := valeur p F with hr
  have hint := Algebra.IsIntegral.isIntegral (R := K) r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨φ, rfl⟩ := (mem_groupe_iff p σ).mp hσ
    rw [valeurApres_restr, ← hr]
    have := Polynomial.aeval_algHom_apply (φ : M →ₐ[K] M) r (minpoly K r)
    rw [minpoly.aeval, map_zero] at this
    exact this
  · intro r' hr'
    have hmin : minpoly K r = minpoly K r' :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' (minpoly.monic hint)
    obtain ⟨φ, hφ⟩ := (Normal.minpoly_eq_iff_mem_orbit M).mp hmin.symm
    exact ⟨restrRacines p φ, restr_mem_groupe p φ, by rw [valeurApres_restr]; exact hφ⟩
  · intro σ hσ τ hτ
    obtain ⟨φ, rfl⟩ := (mem_groupe_iff p σ).mp hσ
    obtain ⟨ψ, rfl⟩ := (mem_groupe_iff p τ).mp hτ
    rw [valeurApres_restr, valeurApres_restr, ← hr, ← map_inv, ← map_mul]
    constructor
    · intro h
      refine ⟨ψ⁻¹ * φ, mem_fixingSubgroup_adjoin _ _ ?_, rfl⟩
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, AlgEquiv.mul_apply, h, AlgEquiv.aut_inv,
        AlgEquiv.symm_apply_apply]
    · rintro ⟨χ, hχ, hres⟩
      have h1 : valeurApres p F (restrRacines p χ) = valeurApres p F (restrRacines p (ψ⁻¹ * φ)) := by
        rw [hres]
      rw [valeurApres_restr, valeurApres_restr, ← hr,
        (mem_fixingSubgroup_iff _ _).mp hχ r (mem_adjoin_simple_self K r), AlgEquiv.mul_apply,
        AlgEquiv.aut_inv] at h1
      have := congrArg ψ h1
      rw [AlgEquiv.apply_symm_apply] at this
      exact this.symm
  · intro τ hτ
    obtain ⟨φ, rfl⟩ := (mem_groupe_iff p τ).mp hτ
    rw [← groupeApres_map, adjoin_map, Set.image_singleton, valeurApres_restr]
    rfl
  · rw [← IntermediateField.adjoin.finrank hint]
    exact (index_eq_finrank_iff p _).mpr (adjoin_simple_le_iff.mpr (valeur_mem_corps p F))

/-- The substitutions of the group that "turn `r` into `r'`": those induced by an automorphism of
`M` sending `r` to `r'`. Read as a set of arrangements (Proposition I, scolie I), it is Galois's
group "appartenant à l'équation proposée quand on lui adjoint `r'`". -/
def classe (r r' : M) : Set (Equiv.Perm (p.rootSet M)) :=
  {σ | ∃ φ : Gal(M/K), φ r = r' ∧ restrRacines p φ = σ}

/-- **Proposition II** for an arbitrary irreducible auxiliary equation (the final version, with
"`r'`, `r''`, … étant d'autres valeurs de `r`"): the group `G` is covered by the sets `classe r'`,
`r'` running over the roots of the auxiliary equation; each is a left coset `τ H` of the new group
`H`, and the group belonging to `r'` is `τ H τ⁻¹`; one passes from one set to another by operating
one and the same substitution on all its permutations; the number of distinct sets, the index
`[G : H]`, is `[L ∩ K(r) : K]`, which divides the degree of the auxiliary equation. -/
theorem prop2_partition (r : M) :
    (∀ σ ∈ GaloisOeuvres.groupe p M, ∃ r', aeval r' (minpoly K r) = 0 ∧ σ ∈ classe p r r') ∧
    (∀ r', aeval r' (minpoly K r) = 0 → ∃ τ ∈ GaloisOeuvres.groupe p M,
        classe p r r' = {σ | τ⁻¹ * σ ∈ groupeApres p K⟮r⟯} ∧
        groupeApres p K⟮r'⟯ = (groupeApres p K⟮r⟯).map (MulAut.conj τ).toMonoidHom) ∧
    (∀ r' r'', aeval r' (minpoly K r) = 0 → aeval r'' (minpoly K r) = 0 →
        ∃ s ∈ GaloisOeuvres.groupe p M, classe p r r'' = (fun σ => s * σ) '' classe p r r') ∧
    ((groupeApres p K⟮r⟯).subgroupOf (GaloisOeuvres.groupe p M)).index =
        Module.finrank K ↥(corps p M ⊓ K⟮r⟯) ∧
    Module.finrank K ↥(corps p M ⊓ K⟮r⟯) ∣ (minpoly K r).natDegree := by
  have hint := Algebra.IsIntegral.isIntegral (R := K) r
  have hconj : ∀ r', aeval r' (minpoly K r) = 0 → ∃ φ : Gal(M/K), φ r = r' := by
    intro r' hr'
    have hmin : minpoly K r = minpoly K r' :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' (minpoly.monic hint)
    exact (Normal.minpoly_eq_iff_mem_orbit M).mp hmin.symm
  have hcoset : ∀ r', aeval r' (minpoly K r) = 0 → ∃ τ ∈ GaloisOeuvres.groupe p M,
      classe p r r' = {σ | τ⁻¹ * σ ∈ groupeApres p K⟮r⟯} ∧
      groupeApres p K⟮r'⟯ = (groupeApres p K⟮r⟯).map (MulAut.conj τ).toMonoidHom := by
    intro r' hr'
    obtain ⟨φ, hφ⟩ := hconj r' hr'
    refine ⟨restrRacines p φ, restr_mem_groupe p φ, ?_, ?_⟩
    · ext σ
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        refine ⟨φ⁻¹ * ψ, ?_, by rw [map_mul, map_inv]⟩
        rw [SetLike.mem_coe, mem_fixingSubgroup_adjoin_simple_iff, AlgEquiv.mul_apply, hψ, ← hφ,
          AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
      · rintro ⟨χ, hχ, hres⟩
        refine ⟨φ * χ, ?_, ?_⟩
        · rw [AlgEquiv.mul_apply, (mem_fixingSubgroup_adjoin_simple_iff χ r).mp hχ, hφ]
        · rw [map_mul, hres, mul_inv_cancel_left]
    · rw [← groupeApres_map, adjoin_map, Set.image_singleton]
      congr
      exact hφ.symm
  refine ⟨?_, hcoset, ?_, index_groupeApres p _, ?_⟩
  · intro σ hσ
    obtain ⟨φ, rfl⟩ := (mem_groupe_iff p σ).mp hσ
    refine ⟨φ r, ?_, φ, rfl, rfl⟩
    have := Polynomial.aeval_algHom_apply (φ : M →ₐ[K] M) r (minpoly K r)
    rw [minpoly.aeval, map_zero] at this
    exact this
  · intro r' r'' hr' hr''
    obtain ⟨τ', hτ', h', -⟩ := hcoset r' hr'
    obtain ⟨τ'', hτ'', h'', -⟩ := hcoset r'' hr''
    refine ⟨τ'' * τ'⁻¹, mul_mem hτ'' (inv_mem hτ'), ?_⟩
    rw [h', h'']
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hσ
      refine ⟨τ' * τ''⁻¹ * σ, ?_, by group⟩
      have : τ'⁻¹ * (τ' * τ''⁻¹ * σ) = τ''⁻¹ * σ := by group
      rwa [this]
    · rintro ⟨x, hx, rfl⟩
      have : τ''⁻¹ * (τ'' * τ'⁻¹ * x) = τ'⁻¹ * x := by group
      rwa [this]
  · have := index_groupeApres_dvd p K⟮r⟯
    rwa [index_groupeApres, adjoin.finrank hint] at this

/-!
## [memoire.prop2_equation_V] La démonstration: l'équation en $V$ après l'adjonction

*(p. 40)*

> 1° Si, après l'adjonction de $r$, l'équation en $V$, dont il est question plus haut, reste irréductible, il est clair que le groupe de l'équation ne sera pas changé. Si, au contraire, elle se réduit, alors l'équation en $V$ se décomposera en $p$ facteurs, tous de même degré et de la forme \[ f(V, r) × f(V, r') × f(V, r”) × \dots, \] $r$, $r'$, $r”$, \dots\ étant d'autres valeurs de $r$. Ainsi, le groupe de l'équation proposée se décomposera aussi en groupes chacun d'un même nombre de permutations, puisque à chaque valeur de $V$ correspond une permutation.

**Lean reading.** The claims of Galois's proof of Proposition II, for an arbitrary adjoined field `E`
(`E = K⟮r⟯` in the text) inside `M`, and a resolvent `V = valeur p F` (all roots are rational in
`V`). The irreducible factor of the equation in `V` over `E` that has `V` as a root is
`minpoly E V`. Proved (`prop2_equation_V`): its roots are exactly the values `σ·V` for `σ` in the
new group `H` (one root for each substitution, "à chaque valeur de `V` correspond une
permutation"); the factor containing any other root `τ·V` has the same degree `|H|` ("tous de même
degré"); the degree of the equation in `V` is `[G : H] · |H|`, so it splits into `[G : H]` factors
(this is Galois's `p`, which is `[L ∩ E : K]`, not necessarily the degree of the auxiliary equation:
see `memoire.prop2`); and the equation in `V` remains irreducible over `E` iff the group is unchanged
(the first sentence, proved as an iff). The shape `f(V, r')` of the other factors (obtained by
replacing `r` by a conjugate) is the conjugation of `prop2_partition`.

**Status.** proved
-/
/-- The factor of the equation in `V` over `E` that contains `V`: its roots are the `σ·V`,
`σ ∈ groupeApres p E`, and its degree is the order of that group. -/
private lemma minpoly_apres (E : IntermediateField K M) (F : MvPolynomial (p.rootSet M) K)
    (hV : corps p M ≤ K⟮valeur p F⟯) :
    (∀ V', aeval V' (minpoly E (valeur p F)) = 0 ↔
      ∃ σ ∈ groupeApres p E, valeurApres p F σ = V') ∧
    (minpoly E (valeur p F)).natDegree = Nat.card (groupeApres p E) := by
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  set V := valeur p F with hVdef
  have hintE : IsIntegral E V := Algebra.IsIntegral.isIntegral V
  have hroots : ∀ V', aeval V' (minpoly E V) = 0 ↔
      ∃ σ ∈ groupeApres p E, valeurApres p F σ = V' := by
    intro V'
    constructor
    · intro hV'
      have hmin : minpoly E V = minpoly E V' :=
        minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hintE) hV' (minpoly.monic hintE)
      obtain ⟨φ', hφ'⟩ := (Normal.minpoly_eq_iff_mem_orbit M).mp hmin.symm
      refine ⟨restrRacines p (E.fixingSubgroupEquiv.symm φ').1,
        ⟨_, (E.fixingSubgroupEquiv.symm φ').2, rfl⟩, ?_⟩
      rw [valeurApres_restr]
      exact hφ'
    · rintro ⟨σ, ⟨φ, hφ, rfl⟩, rfl⟩
      rw [valeurApres_restr]
      have := Polynomial.aeval_algHom_apply
        ((E.fixingSubgroupEquiv ⟨φ, hφ⟩ : M ≃ₐ[E] M) : M →ₐ[E] M) V (minpoly E V)
      rw [minpoly.aeval, map_zero] at this
      exact this
  refine ⟨hroots, ?_⟩
  have hsep : (minpoly E V).Separable := Algebra.IsSeparable.isSeparable E V
  have hsplit := Normal.splits (inferInstance : Normal E M) V
  have hcard := card_rootSet_eq_natDegree hsep hsplit
  obtain ⟨-, huniq, -, -⟩ := prop1_construction p F hV
  let f : groupeApres p E → (minpoly E V).rootSet M := fun σ =>
    ⟨valeurApres p F σ.1, mem_rootSet.mpr ⟨minpoly.ne_zero hintE, (hroots _).mpr ⟨σ.1, σ.2, rfl⟩⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
      have h' : valeurApres p F σ = valeurApres p F τ := congrArg Subtype.val h
      have hroot : aeval (valeurApres p F σ) (minpoly K V) = 0 :=
        (prop1_construction p F hV).1 σ (groupeApres_le p E hσ)
      obtain ⟨σ₀, -, hσ₀⟩ := huniq _ hroot
      have e1 := hσ₀ σ ⟨groupeApres_le p E hσ, rfl⟩
      have e2 := hσ₀ τ ⟨groupeApres_le p E hτ, h'.symm⟩
      exact Subtype.ext (e1.trans e2.symm)
    · rintro ⟨V', hV'⟩
      obtain ⟨σ, hσ, hσV⟩ := (hroots V').mp (mem_rootSet.mp hV').2
      exact ⟨⟨σ, hσ⟩, Subtype.ext hσV⟩
  rw [← hcard, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective f hf)]

/-- **Galois's proof of Proposition II**: over the adjoined field `E`, the equation in `V` splits
into `[G : H]` factors of the same degree `|H|`, the roots of the factor containing `V` are the
`σ·V` for `σ ∈ H`, and the equation stays irreducible iff the group is unchanged. -/
theorem prop2_equation_V (E : IntermediateField K M) (F : MvPolynomial (p.rootSet M) K)
    (hV : corps p M ≤ K⟮valeur p F⟯) :
    (∀ V', aeval V' (minpoly E (valeur p F)) = 0 ↔
      ∃ σ ∈ groupeApres p E, valeurApres p F σ = V') ∧
    (∀ τ ∈ GaloisOeuvres.groupe p M,
      (minpoly E (valeurApres p F τ)).natDegree = Nat.card (groupeApres p E)) ∧
    (minpoly K (valeur p F)).natDegree =
      ((groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M)).index *
        (minpoly E (valeur p F)).natDegree ∧
    (Irreducible ((minpoly K (valeur p F)).map (algebraMap K E)) ↔
      groupeApres p E = GaloisOeuvres.groupe p M) := by
  obtain ⟨hroots, hdeg⟩ := minpoly_apres p E F hV
  obtain ⟨hconjroot, -, hrat, hcardG⟩ := prop1_construction p F hV
  set V := valeur p F with hVdef
  have hint := Algebra.IsIntegral.isIntegral (R := K) V
  have h1 := Subgroup.card_mul_index ((groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (groupeApres_le p E)).toEquiv] at h1
  have hprod : (minpoly K V).natDegree =
      ((groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M)).index *
        (minpoly E V).natDegree := by
    rw [← hcardG, hdeg, ← h1, mul_comm]
  refine ⟨hroots, ?_, hprod, ?_⟩
  · intro τ hτ
    have hval : valeur p (MvPolynomial.rename τ F) = valeurApres p F τ := by
      unfold valeur valeurApres
      rw [MvPolynomial.aeval_rename]
      rfl
    have hV'root := hconjroot τ hτ
    have hint' := Algebra.IsIntegral.isIntegral (R := K) (valeurApres p F τ)
    have hmin : minpoly K V = minpoly K (valeurApres p F τ) :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hV'root (minpoly.monic hint)
    have hle : K⟮valeurApres p F τ⟯ ≤ K⟮V⟯ := adjoin_simple_le_iff.mpr (hrat _ hV'root)
    have heq : K⟮valeurApres p F τ⟯ = K⟮V⟯ :=
      IntermediateField.eq_of_le_of_finrank_eq hle (by
        rw [adjoin.finrank hint, adjoin.finrank hint', hmin])
    have hV' : corps p M ≤ K⟮valeur p (MvPolynomial.rename τ F)⟯ := by
      rw [hval, heq]; exact hV
    have := (minpoly_apres p E (MvPolynomial.rename τ F) hV').2
    rwa [hval] at this
  · have hdvd : minpoly E V ∣ (minpoly K V).map (algebraMap K E) :=
      minpoly.dvd_map_of_isScalarTower K E V
    have hmonic : ((minpoly K V).map (algebraMap K E)).Monic := (minpoly.monic hint).map _
    have hroot : aeval V ((minpoly K V).map (algebraMap K E)) = 0 := by
      rw [aeval_map_algebraMap, minpoly.aeval]
    have hdegmap : ((minpoly K V).map (algebraMap K E)).natDegree = (minpoly K V).natDegree :=
      natDegree_map _
    have hpos : 0 < (minpoly E V).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral V)
    constructor
    · intro hirr
      have he := minpoly.eq_of_irreducible_of_monic hirr hroot hmonic
      rw [he] at hdegmap
      rw [← hdegmap] at hprod
      have hidx : ((groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M)).index = 1 := by
        have := hprod
        nlinarith
      rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at hidx
      exact le_antisymm (groupeApres_le p E) hidx
    · intro hH
      have hidx : ((groupeApres p E).subgroupOf (GaloisOeuvres.groupe p M)).index = 1 := by
        rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top, hH]
      rw [hidx, one_mul] at hprod
      have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral V))
        hmonic hdvd (by rw [hdegmap, hprod])
      rw [he]
      exact minpoly.irreducible (Algebra.IsIntegral.isIntegral V)

/-!
## [memoire.prop3] Théorème (Proposition III)

*(p. 41)*

> Si l'on adjoint à une équation *toutes* les racines d'une équation auxiliaire, les groupes dont il est question dans le théorème II jouiront, de plus, de cette propriété que les substitutions sont les mêmes dans chaque groupe.

**Lean reading.** Adjoining *all* the roots of an auxiliary equation `q` (assumed to split in `M`, so that its roots
are available) means passing to `E = K⟮roots of q⟯`, a normal extension. "Les substitutions sont
les mêmes dans chaque groupe" is read as: the conjugates `τ H τ⁻¹` (`τ ∈ G`) of the new group `H`,
i.e. the groups of substitutions of the cosets `τ H` of Proposition II, all coincide with `H`
(`prop3`); equivalently `H` is a normal subgroup of `G` (`normal_of_conj`). Proof: `E` is stable
under `Gal(M/K)`, and `groupeApres_map` turns this into conjugation invariance. Galois gives no
proof (only a reference to the erased one of `prop3b`).

**Status.** proved (reading)
-/
lemma normal_of_conj (H : Subgroup (Equiv.Perm (p.rootSet M)))
    (h : ∀ τ ∈ GaloisOeuvres.groupe p M, H.map (MulAut.conj τ).toMonoidHom = H) :
    (H.subgroupOf (GaloisOeuvres.groupe p M)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  rw [← h g.1 g.2]
  exact ⟨n.1, hn, rfl⟩

/-- **Proposition III**: after adjoining all the roots of an auxiliary equation, the groups of
Proposition II have the same substitutions (the new group is normal). -/
theorem prop3 (q : K[X]) (hq : (q.map (algebraMap K M)).Splits) :
    ∀ τ ∈ GaloisOeuvres.groupe p M,
      (groupeApres p (adjoin K (q.rootSet M))).map (MulAut.conj τ).toMonoidHom =
        groupeApres p (adjoin K (q.rootSet M)) := by
  intro τ hτ
  obtain ⟨φ, rfl⟩ := (mem_groupe_iff p τ).mp hτ
  have := adjoin_rootSet_isSplittingField hq
  have : Normal K (adjoin K (q.rootSet M)) := Normal.of_isSplittingField q
  rw [← groupeApres_map, normal_iff_forall_map_eq'.mp ‹_› φ]

/-!
## [memoire.prop3b] Théorème (Proposition III)

*(p. 41)*

> Si l'équation en $r$ est de la forme $r^{p} = A$, et que les racines $p^\text{ièmes}$ de l'unité se trouvent au nombre des quantités précédemment adjointes, les $p$ groupes dont il est question dans le Théorème II jouiront, de plus, de cette propriété que les substitutions de lettres par lesquelles on passe d'une permutation à une autre dans chaque groupe soient les mêmes pour tous les groupes.

**Lean reading.** This is the erased first version of Proposition III (Chevalier's footnote), with Galois's proof:
"il revient au même d'adjoindre telle ou telle valeur de `r`". Read with `r ∈ M`, `r^n = A ∈ K`
and all `n`-th roots of unity in `K` (`hζ`); `n` need not be prime. Proved: adjoining any other
root `r'` of `x^n = A` gives the same field, `K⟮r'⟯ = K⟮r⟯` (`prop3b_adjoin`, Galois's argument), and
hence the conjugates of the new group all coincide with it (`prop3b`), i.e. it is normal in the old
group (`normal_of_conj`). Galois's appeal to "Proposition I, scolie" is the passage from "same
properties" to "same substitutions", made precise by `groupeApres_map`.

**Status.** proved
-/
omit [FiniteDimensional K M] [IsGalois K M] in
private lemma adjoin_le_of_pow_eq {n : ℕ} (hn : n ≠ 0)
    (hζ : ∀ ζ : M, ζ ^ n = 1 → ζ ∈ Set.range (algebraMap K M)) {r r' : M} (h : r' ^ n = r ^ n) :
    K⟮r'⟯ ≤ K⟮r⟯ := by
  rw [adjoin_simple_le_iff]
  by_cases hr : r = 0
  · rw [hr, zero_pow hn, pow_eq_zero_iff hn] at h
    rw [h]; exact zero_mem _
  · obtain ⟨c, hc⟩ := hζ (r' / r) (by rw [div_pow, h, div_self (pow_ne_zero n hr)])
    have : r' = algebraMap K M c * r := by rw [hc, div_mul_cancel₀ _ hr]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self K r)

omit [FiniteDimensional K M] [IsGalois K M] in
/-- It comes to the same to adjoin one value or another of `r` when `r^n = A` and the `n`-th roots
of unity are known. -/
theorem prop3b_adjoin (n : ℕ) (hζ : ∀ ζ : M, ζ ^ n = 1 → ζ ∈ Set.range (algebraMap K M))
    {r r' : M} (h : r' ^ n = r ^ n) : K⟮r'⟯ = K⟮r⟯ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hall : ∀ x : M, K⟮x⟯ = ⊥ := fun x =>
      adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr (hζ x (pow_zero x)))
    rw [hall, hall]
  · exact le_antisymm (adjoin_le_of_pow_eq hn hζ h) (adjoin_le_of_pow_eq hn hζ h.symm)

/-- **Proposition III (first version)**: adjoining a root of `r^n = A`, the `n`-th roots of unity
being known, the groups of Proposition II have the same substitutions. -/
theorem prop3b (n : ℕ) (hζ : ∀ ζ : M, ζ ^ n = 1 → ζ ∈ Set.range (algebraMap K M))
    (r : M) (hr : r ^ n ∈ Set.range (algebraMap K M)) :
    ∀ τ ∈ GaloisOeuvres.groupe p M,
      (groupeApres p K⟮r⟯).map (MulAut.conj τ).toMonoidHom = groupeApres p K⟮r⟯ := by
  intro τ hτ
  obtain ⟨φ, rfl⟩ := (mem_groupe_iff p τ).mp hτ
  obtain ⟨a, ha⟩ := hr
  rw [← groupeApres_map, adjoin_map, Set.image_singleton]
  apply congrArg
  apply prop3b_adjoin n hζ
  change φ r ^ n = r ^ n
  rw [← map_pow, ← ha, AlgEquiv.commutes]

/-!
## [memoire.prop4] Théorème (Proposition IV)

*(p. 42)*

> Si l'on adjoint à une équation la valeur *numérique* d'une certaine fonction de ses racines, le groupe de l'équation s'abaissera de manière à n'avoir plus d'autres permutations que celles par lesquelles cette fonction est invariable.

**Lean reading.** The function is `F` (a polynomial in the roots over `K`) and its numerical value `valeur p F` is
adjoined. Galois claims the new group contains only substitutions leaving the value of `F`
unchanged; his proof (by Proposition I, a known quantity is invariant) gives this inclusion. The
theorem is proved at full strength as an equality (`prop4`): the new group consists exactly of the
substitutions of the old group under which `F` is invariable. The reverse inclusion is the
Galois correspondence (an automorphism fixing `valeur p F` fixes `K⟮valeur p F⟯`).

**Status.** proved
-/
/-- **Proposition IV**: adjoining the numerical value of a function of the roots reduces the group to
the substitutions under which that function is invariable. -/
theorem prop4 (F : MvPolynomial (p.rootSet M) K) (σ : Equiv.Perm (p.rootSet M)) :
    σ ∈ groupeApres p K⟮valeur p F⟯ ↔
      σ ∈ GaloisOeuvres.groupe p M ∧ valeurApres p F σ = valeur p F := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨restr_mem_groupe p φ, ?_⟩
    rw [valeurApres_restr]
    exact (mem_fixingSubgroup_iff _ _).mp hφ _ (mem_adjoin_simple_self K _)
  · rintro ⟨hσ, h⟩
    obtain ⟨φ, rfl⟩ := (mem_groupe_iff p σ).mp hσ
    rw [valeurApres_restr] at h
    refine ⟨φ, mem_fixingSubgroup_adjoin _ _ ?_, rfl⟩
    intro x hx
    rw [Set.mem_singleton_iff.mp hx, h]

end Adjonction

/-!
## [memoire.prop5] Problème (Proposition V)

*(p. 42)*

> Dans quel cas une équation est-elle soluble par de simples radicaux?

**Lean reading.** Galois's answer, assembled at the end of the section, is: exactly when the group can be reduced
to a single permutation by successive decompositions into `p` groups, `p` prime, with the double
property (normal subgroups of prime index). Proved in Basic's setting (`CharZero K`, `Ω`
algebraically closed, `p` arbitrary, even reducible or zero): `SolubleParRadicaux p Ω` iff
`groupe p Ω` is solvable (`prop5`), iff it reduces to the identity by a chain of normal subgroups
of prime index (`prop5_reductible`, unit `memoire.prop5_iteration`). Necessity is mathlib's
Abel–Ruffini direction applied to each irreducible factor (`isSolvable_gal_of_irreducible`,
`gal_prod_isSolvable`); sufficiency is `Radicaux.lean` applied to the minimal polynomial of each root,
whose group is a quotient of `p.Gal` (`restrictDvd_surjective`). Galois's own argument, step by
step, is formalized in the units below.

**Status.** proved
-/
section Radicaux

variable {K : Type*} [Field K] [CharZero K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- Solvable by radicals iff the Galois group is solvable (for any `p`, even reducible). -/
theorem soluble_iff_isSolvable_gal (p : K[X]) :
    GaloisOeuvres.SolubleParRadicaux p Ω ↔ Group.IsSolvable p.Gal := by
  classical
  constructor
  · intro h
    by_cases hp : p = 0
    · subst hp; exact gal_zero_isSolvable
    have hs : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors p, Group.IsSolvable q.Gal := by
      intro q hq
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (degree_pos_of_irreducible hirr).ne'
      have hxp : x ∈ p.rootSet Ω :=
        (mem_rootSet).mpr ⟨hp, Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hx⟩
      exact isSolvable_gal_of_irreducible (h x hxp) hirr hx
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp
    obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    generalize UniqueFactorizationMonoid.normalizedFactors p = s at hs hu
    have hprod : Group.IsSolvable s.prod.Gal := gal_prod_isSolvable hs
    have hpu : p = s.prod * C c := by rw [← hu, ← hc]
    refine gal_isSolvable_of_splits ⟨?_⟩ hprod
    rw [hpu, Polynomial.map_mul, Polynomial.map_C]
    exact (SplittingField.splits s.prod).mul (Splits.C _)
  · intro hG x hx
    have hp : p ≠ 0 := (mem_rootSet.mp hx).1
    have hint : IsIntegral K x :=
      (IsAlgebraic.isIntegral ⟨p, hp, (mem_rootSet.mp hx).2⟩)
    have hdvd : minpoly K x ∣ p := minpoly.dvd K x (mem_rootSet.mp hx).2
    have : Group.IsSolvable (minpoly K x).Gal :=
      Group.isSolvable_of_surjective (Gal.restrictDvd_surjective hdvd hp)
    exact GaloisOeuvres.mem_solvableByRad_of_isSolvable hint this

instance factSplitsAlgClosed (p : K[X]) : Fact ((p.map (algebraMap K Ω)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

theorem isSolvable_groupe_iff (p : K[X]) :
    Group.IsSolvable (GaloisOeuvres.groupe p Ω) ↔ Group.IsSolvable p.Gal := by
  let e := MonoidHom.ofInjective (Gal.galActionHom_injective p Ω)
  constructor
  · intro h
    have : Group.IsSolvable (Gal.galActionHom p Ω).range := h
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  · intro h
    show Group.IsSolvable (Gal.galActionHom p Ω).range
    exact Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective

/-- **Proposition V**: an equation is solvable by radicals iff its group is solvable. -/
theorem prop5 (p : K[X]) :
    GaloisOeuvres.SolubleParRadicaux p Ω ↔ Group.IsSolvable (GaloisOeuvres.groupe p Ω) :=
  (soluble_iff_isSolvable_gal p).trans (isSolvable_groupe_iff p).symm

end Radicaux

section Adjonction

variable {K : Type*} [Field K] {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M]
  [IsGalois K M]
variable (p : K[X]) [Fact ((p.map (algebraMap K M)).Splits)]

/-!
## [memoire.prop5_resolue] Résoudre, c'est réduire le groupe à une permutation

*(p. 42)*

> J'observerai d'abord que, pour résoudre une équation, il faut successivement abaisser son groupe jusqu'à ne contenir plus qu'une seule permutation. Car, quand une équation est résolue, une fonction quelconque de ses racines est connue, même quand elle n'est invariable par aucune permutation.

**Lean reading.** "L'équation est résolue" after adjoining `E` means that all its roots are known, i.e. lie in
`E`. Galois's claim (the group is then reduced to the identity) is proved with its converse
(`prop5_resolue`): the group after adjoining `E` is trivial iff the field of the roots is contained in
`E`. Galois's reason is Proposition I: a function invariant by no substitution (a Galois resolvent)
can be known only if the group is trivial.

**Status.** proved
-/
/-- The equation is solved after adjoining `E` (all its roots lie in `E`) iff its group is reduced
to the identity. -/
theorem prop5_resolue (E : IntermediateField K M) :
    groupeApres p E = ⊥ ↔ corps p M ≤ E := by
  rw [groupeApres, Subgroup.map_eq_bot_iff, ker_restrRacines]
  constructor
  · intro h
    have := fixedField_le h
    rwa [IsGalois.fixedField_fixingSubgroup, IsGalois.fixedField_fixingSubgroup] at this
  · exact fun h => fixingSubgroup_le h

/-!
## [memoire.prop5_premier] Les radicaux de degré premier suffisent

*(p. 42)*

> Suivons la marche des opérations possibles dans cette solution, en considérant comme opérations distinctes l'extraction de chaque racine de degré premier.

**Lean reading.** The tacit claim is that nothing is lost by extracting only roots of prime degree: an `n`-th root
is obtained by successive roots of prime degrees (`x^{qm} = A` gives `(x^m)^q = A`). Proved for
mathlib's `solvableByRad K Ω` (any fields `K ⊆ Ω`; `prop5_premier`): it is closed under roots of
prime degree, and it is contained in every intermediate field closed under roots of prime degree, so
it is the smallest such field. Hence "soluble par radicaux" (Basic's `SolubleParRadicaux`, with
`n`-th roots of every `n`) is the same as solvable by roots of prime degree.

**Status.** proved
-/
/-- **Radicals of prime degree suffice**: `solvableByRad K Ω` is the smallest intermediate field
closed under the extraction of roots of prime degree. -/
theorem prop5_premier {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] :
    (∀ (x : Ω) (q : ℕ), q.Prime → x ^ q ∈ solvableByRad K Ω → x ∈ solvableByRad K Ω) ∧
    ∀ S : IntermediateField K Ω, (∀ (x : Ω) (q : ℕ), q.Prime → x ^ q ∈ S → x ∈ S) →
      solvableByRad K Ω ≤ S := by
  refine ⟨fun x q hq hx => solvableByRad.rad_mem hq.ne_zero hx, fun S hS => ?_⟩
  apply solvableByRad_le
  intro x n hn hx
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; simpa using hx
    obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm0 : m ≠ 0 := by rintro rfl; simp at hn
    have hlt : m < q * m := by
      have := hq.two_le
      have := Nat.pos_of_ne_zero hm0
      nlinarith
    rw [mul_comm, pow_mul] at hx
    exact ih m hlt x hm0 (hS _ q hq hx)

/-!
## [memoire.prop5_fini] Le groupe doit diminuer

*(p. 43)*

> Adjoignons à l'équation le premier radical extrait dans la solution. Il pourra arriver deux cas: ou bien, par l'adjonction de ce radical, le groupe des permutations de l'équation sera diminué; ou bien, cette extraction de racine n'étant qu'une simple préparation, le groupe restera le même.
>
> Toujours sera-t-il qu'après un certain nombre *fini* d'extractions de racines, le groupe devra se trouver diminué, sans quoi l'équation ne serait pas soluble.

**Lean reading.** The two cases: adjoining any quantities either diminishes the group (to a proper
subgroup) or leaves it the same; it never enlarges it (`prop5_deux_cas`, from `groupeApres_le`).
The second sentence is read as: if after adjoining `E` (the radicals extracted so far) the group has
not diminished and was not trivial, then the equation is not yet solved over `E` (`prop5_fini`). It
is a corollary of `prop5_resolue`; that a solution by radicals is reached after finitely many
extractions is built into `solvableByRad` (an inductive closure).

**Status.** proved
-/
/-- **The two cases**: after an adjunction the group is either diminished or unchanged. -/
theorem prop5_deux_cas (E : IntermediateField K M) :
    groupeApres p E < GaloisOeuvres.groupe p M ∨ groupeApres p E = GaloisOeuvres.groupe p M :=
  lt_or_eq_of_le (groupeApres_le p E)

/-- If the group has not diminished (and is not trivial), the equation is not solved. -/
theorem prop5_fini (E : IntermediateField K M) (h : groupeApres p E = GaloisOeuvres.groupe p M)
    (hG : GaloisOeuvres.groupe p M ≠ ⊥) : ¬ corps p M ≤ E :=
  fun hle => hG (h ▸ (prop5_resolue p E).mpr hle)

/-!
## [memoire.prop5_unite] Adjonction d'une racine de l'unité

*(p. 43)*

> Nous pouvons toujours supposer, du moins pour ce qui est relatif au groupe de l'équation, que, parmi les quantités adjointes précédemment à l'équation, se trouve une racine $p^{\text{ième}}$ de l'unité, $\alpha$. Car, comme cette expression s'obtient par des extractions de racines de degré inférieur à $p$, sa connaissance n'altérera en rien le groupe de l'équation.

**Lean reading.** Out of context, "adjoining a `p`-th root of unity does not change the group" is false
(adjoining `ζ₃` to `x³ - 2` over `ℚ` halves its group). Galois's claim depends on his choice of `p`
as the least prime degree of a simple radical that diminishes the group, and his justification uses
Gauss's theorem (`ζ_p` is obtained by radicals of degrees `< p`) together with that minimality; the
justification is incomplete, since the minimality is only assumed for single radicals over the
current field, not for the later radicals of Gauss's tower. Writing `ℓ` for Galois's `p`:

* `prop5_unite` (the precise effect of the adjunction): adjoining a primitive `ℓ`-th root of unity
  reduces the group to a normal subgroup whose index divides `ℓ - 1` (the proof embeds
  `Gal(K(ζ)/K)` in `(ZMod ℓ)ˣ`, `autToPow_injective`);
* `prop5_unite_minimal` (the corrected claim): if the group has no normal subgroup of prime index
  `< ℓ`, adjoining a primitive `ℓ`-th root of unity does not alter the group at all. Proof: the
  automorphisms commute on `ζ`, so the quotient of the group by the new group is abelian, of order
  dividing `ℓ - 1`; if it were nontrivial it would have a normal subgroup of some prime index
  `q ≤ ℓ - 1`, which pulls back to a normal subgroup of index `q` of the group.

The minimality hypothesis is stated group-theoretically (no normal subgroup of prime index `< ℓ`)
rather than with radicals. With the roots of unity of lower degree available the two coincide by
`prop5_condition`; Gauss's theorem itself is not formalized.

**Status.** proved (corrected)
-/
/-- Adjoining a primitive `ℓ`-th root of unity reduces the group to a normal subgroup of index
dividing `ℓ - 1`. -/
theorem prop5_unite {ℓ : ℕ} (hℓ : ℓ.Prime) (ζ : M) (hζ : IsPrimitiveRoot ζ ℓ) :
    (∀ τ ∈ GaloisOeuvres.groupe p M,
      (groupeApres p K⟮ζ⟯).map (MulAut.conj τ).toMonoidHom = groupeApres p K⟮ζ⟯) ∧
    ((groupeApres p K⟮ζ⟯).subgroupOf (GaloisOeuvres.groupe p M)).index ∣ ℓ - 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hroot : ∀ {ω : M}, IsPrimitiveRoot ω ℓ → ∀ η : M, η ^ ℓ = 1 → η ∈ K⟮ω⟯ := by
    intro ω hω η hη
    obtain ⟨i, -, rfl⟩ := hω.eq_pow_of_pow_eq_one hη
    exact pow_mem (mem_adjoin_simple_self K ω) i
  have hmap : ∀ φ : Gal(M/K), K⟮ζ⟯.map (φ : M →ₐ[K] M) = K⟮ζ⟯ := by
    intro φ
    rw [adjoin_map, Set.image_singleton]
    have hφ : IsPrimitiveRoot (φ ζ) ℓ := hζ.map_of_injective φ.injective
    refine le_antisymm (adjoin_simple_le_iff.mpr (hroot hζ _ ?_))
      (adjoin_simple_le_iff.mpr (hroot hφ _ hζ.pow_eq_one))
    change φ ζ ^ ℓ = 1
    rw [← map_pow, hζ.pow_eq_one, map_one]
  refine ⟨fun τ hτ => ?_, ?_⟩
  · obtain ⟨φ, rfl⟩ := (mem_groupe_iff p τ).mp hτ
    rw [← groupeApres_map, hmap]
  · refine dvd_trans (index_groupeApres_dvd p _) ?_
    have : Normal K K⟮ζ⟯ := normal_iff_forall_map_eq'.mpr hmap
    have : Algebra.IsSeparable K K⟮ζ⟯ := Algebra.isSeparable_tower_bot_of_isSeparable K K⟮ζ⟯ M
    have : IsGalois K K⟮ζ⟯ := ⟨⟩
    have : IsCyclotomicExtension {ℓ} K K⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension K
    have hζ' : IsPrimitiveRoot (⟨ζ, mem_adjoin_simple_self K ζ⟩ : K⟮ζ⟯) ℓ :=
      IsPrimitiveRoot.of_map_of_injective (f := K⟮ζ⟯.val) hζ K⟮ζ⟯.val.injective
    rw [← IsGalois.card_aut_eq_finrank]
    have hdvd := Subgroup.card_dvd_of_injective _ (IsPrimitiveRoot.autToPow_injective K hζ')
    have : Fact ℓ.Prime := ⟨hℓ⟩
    rwa [Nat.card_eq_fintype_card (α := (ZMod ℓ)ˣ), ZMod.card_units] at hdvd

/-- **The `ℓ`-th root of unity does not alter the group** (corrected form of Galois's claim): if
the group has no normal subgroup of prime index smaller than `ℓ` (the minimality of `ℓ`), adjoining
a primitive `ℓ`-th root of unity leaves the group unchanged. -/
theorem prop5_unite_minimal {ℓ : ℕ} (hℓ : ℓ.Prime) (ζ : M) (hζ : IsPrimitiveRoot ζ ℓ)
    (hmin : ∀ N : Subgroup (Equiv.Perm (p.rootSet M)), N ≤ GaloisOeuvres.groupe p M →
      (N.subgroupOf (GaloisOeuvres.groupe p M)).Normal →
      (N.subgroupOf (GaloisOeuvres.groupe p M)).index.Prime →
      ℓ ≤ (N.subgroupOf (GaloisOeuvres.groupe p M)).index) :
    groupeApres p K⟮ζ⟯ = GaloisOeuvres.groupe p M := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨hconj, hdvd⟩ := prop5_unite p hℓ ζ hζ
  set G := GaloisOeuvres.groupe p M with hG
  set H' := (groupeApres p K⟮ζ⟯).subgroupOf G with hH'
  have hN : H'.Normal := normal_of_conj p _ hconj
  -- all automorphisms commute on `ζ`
  have hc : ∀ χ₁ χ₂ : Gal(M/K), χ₁ (χ₂ ζ) = χ₂ (χ₁ ζ) := by
    have hroot : ∀ χ : Gal(M/K), ∃ k : ℕ, χ ζ = ζ ^ k := fun χ => by
      obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one (ξ := χ ζ)
        (by rw [← map_pow, hζ.pow_eq_one, map_one])
      exact ⟨k, hk.symm⟩
    intro χ₁ χ₂
    obtain ⟨a, ha⟩ := hroot χ₁
    obtain ⟨b, hb⟩ := hroot χ₂
    rw [hb, ha, map_pow, map_pow, ha, hb, ← pow_mul, ← pow_mul, mul_comm]
  have hfix : ∀ φ ψ : Gal(M/K), φ * ψ * φ⁻¹ * ψ⁻¹ ∈ K⟮ζ⟯.fixingSubgroup := by
    intro φ ψ
    rw [mem_fixingSubgroup_adjoin_simple_iff]
    simp only [AlgEquiv.mul_apply]
    rw [hc φ⁻¹ ψ⁻¹, AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  -- hence `G / H` is commutative
  have hcomm : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H' := by
    intro a b
    obtain ⟨φ, hφ⟩ := (mem_groupe_iff p a.1).mp a.2
    obtain ⟨ψ, hψ⟩ := (mem_groupe_iff p b.1).mp b.2
    rw [hH', Subgroup.mem_subgroupOf]
    refine ⟨φ * ψ * φ⁻¹ * ψ⁻¹, hfix φ ψ, ?_⟩
    simp only [map_mul, map_inv, hφ, hψ, Subgroup.coe_mul, Subgroup.coe_inv]
  by_contra hne
  have hH'top : H' ≠ ⊤ := by
    intro htop
    rw [hH', Subgroup.subgroupOf_eq_top] at htop
    exact hne (le_antisymm (groupeApres_le p _) htop)
  have hcardQ : Nat.card (G ⧸ H') = H'.index := (Subgroup.index_eq_card _).symm
  have : Nontrivial (G ⧸ H') := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcardQ]
    have h0 : H'.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : H'.index ≠ 1 := fun h => hH'top (Subgroup.index_eq_one.mp h)
    omega
  have hcommQ : ∀ x y : G ⧸ H', x * y = y * x := by
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ := by group
    rw [this]
    exact hcomm b⁻¹ a⁻¹
  have : Group.IsSolvable (G ⧸ H') := Group.isSolvable_of_comm hcommQ
  obtain ⟨N, hNn, hNp⟩ := exists_normal_prime_index (G := G ⧸ H')
  set N₁ := N.comap (QuotientGroup.mk' H') with hN₁
  have hidx1 : N₁.index = N.index :=
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective H')
  set N₀ := N₁.map G.subtype with hN₀
  have hsub : N₀.subgroupOf G = N₁ := by
    rw [hN₀, ← Subgroup.comap_subtype]
    exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective N₁
  have hle := hmin N₀ (Subgroup.map_subtype_le N₁) (by rw [hsub]; exact hNn.comap _)
    (by rw [hsub, hidx1]; exact hNp)
  rw [hsub, hidx1] at hle
  have hdvdN : N.index ∣ ℓ - 1 :=
    dvd_trans (Subgroup.index_dvd_card N) (by rw [hcardQ]; exact hdvd)
  have := Nat.le_of_dvd (by have := hℓ.two_le; omega) hdvdN
  have := hℓ.two_le
  omega

/-!
## [memoire.prop5_necessaire] Condition nécessaire

*(p. 43)*

> Par conséquent, d'après les théorèmes II et III, le groupe de l'équation devra se décomposer en $p$ groupes jouissant les uns par rapport aux autres de cette double propriété: 1° que l'on passe de l'un à l'autre par une seule et même substitution; 2° que tous contiennent les mêmes substitutions.

**Lean reading.** Setting: `ℓ` prime, a primitive `ℓ`-th root of unity `ζ ∈ K` (already adjoined), and a radical
`y` with `y^ℓ ∈ K`. Proved (`prop5_necessaire`): the new group `H` is normal in `G` (property 2°,
from Proposition III) and either `H = G` or `[G : H] = ℓ` (the `ℓ` cosets, property 1°, from
Proposition II). The prime-degree hypothesis that Proposition II needs is supplied as in Galois's
original version: `x^ℓ - A` is irreducible over `K` (`irreducible_X_pow_sub_C_of_prime`) unless
`A` is an `ℓ`-th power in `K`, in which case `y ∈ K` and nothing changes.

**Status.** proved
-/
omit [FiniteDimensional K M] [IsGalois K M] in
/-- If all `ℓ`-th roots of unity come from a primitive one in `K`, they are all known. -/
lemma racines_unite_connues {ℓ : ℕ} (hℓ : ℓ ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    ∀ ω : M, ω ^ ℓ = 1 → ω ∈ Set.range (algebraMap K M) := by
  intro ω hω
  have : NeZero ℓ := ⟨hℓ⟩
  obtain ⟨i, -, hi⟩ :=
    (hζ.map_of_injective (algebraMap K M).injective).eq_pow_of_pow_eq_one hω
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

/-- **Necessity of the condition** for one step: adjoining an `ℓ`-th root (`ℓ` prime, roots of
unity known) leaves the group unchanged or reduces it to a normal subgroup of index `ℓ`. -/
theorem prop5_necessaire {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (y : M) (hy : y ^ ℓ ∈ Set.range (algebraMap K M)) :
    (∀ τ ∈ GaloisOeuvres.groupe p M,
      (groupeApres p K⟮y⟯).map (MulAut.conj τ).toMonoidHom = groupeApres p K⟮y⟯) ∧
    (groupeApres p K⟮y⟯ = GaloisOeuvres.groupe p M ∨
      ((groupeApres p K⟮y⟯).subgroupOf (GaloisOeuvres.groupe p M)).index = ℓ) := by
  have hζM := racines_unite_connues (M := M) hℓ.ne_zero hζ
  refine ⟨prop3b p ℓ hζM y hy, ?_⟩
  obtain ⟨a, ha⟩ := hy
  by_cases hb : ∃ b : K, b ^ ℓ = a
  · obtain ⟨b, rfl⟩ := hb
    left
    have : K⟮y⟯ = K⟮algebraMap K M b⟯ := prop3b_adjoin ℓ hζM (by rw [← ha, map_pow])
    rw [this, adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ b), groupeApres_bot]
  · push Not at hb
    have hirr := irreducible_X_pow_sub_C_of_prime hℓ hb
    have hmin : minpoly K y = X ^ ℓ - C a :=
      (minpoly.eq_of_irreducible_of_monic hirr (x := y) (by simp [ha])
        (monic_X_pow_sub_C a hℓ.ne_zero)).symm
    have hdeg : (minpoly K y).natDegree = ℓ := by rw [hmin, natDegree_X_pow_sub_C]
    rw [← hdeg]
    exact (prop2 p y (hdeg ▸ hℓ)).imp_right And.left

/-!
## [memoire.prop5_suffisante] Condition suffisante

*(p. 43)*

> Je dis réciproquement que, si le groupe de l'équation peut se partager en $p$ groupes qui jouissent de cette double propriété, on pourra, par une simple extraction de racine $p^{\text{ième}}$, et par l'adjonction de cette racine $p^{\text{ième}}$, réduire le groupe de l'équation à l'un de ces groupes partiels.

**Lean reading.** Setting as in `memoire.prop5_necessaire`. Proved (`prop5_suffisante`): if `H ≤ G` is normal of
index `ℓ`, there is `y ∈ M` with `y^ℓ ∈ K` and `groupeApres p K⟮y⟯ = H`. The proof is Kummer theory
(mathlib's `exists_root_adjoin_eq_top_of_isCyclic`) applied to the fixed field of `H`, a cyclic
extension of degree `ℓ`; mathlib's proof is Galois's Lagrange-resolvent argument (units
`memoire.prop5_theta` to `memoire.prop5_resolvante`) completed by the linear independence of
characters, which supplies the missing nonvanishing of the resolvent.

**Status.** proved
-/
/-- **Sufficiency of the condition** for one step: a normal subgroup of prime index `ℓ` is reached
by adjoining one `ℓ`-th root of a known quantity. -/
theorem prop5_suffisante {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (H : Subgroup (Equiv.Perm (p.rootSet M))) (hHG : H ≤ GaloisOeuvres.groupe p M)
    (hconj : ∀ τ ∈ GaloisOeuvres.groupe p M, H.map (MulAut.conj τ).toMonoidHom = H)
    (hidx : (H.subgroupOf (GaloisOeuvres.groupe p M)).index = ℓ) :
    ∃ y : M, y ^ ℓ ∈ Set.range (algebraMap K M) ∧ groupeApres p K⟮y⟯ = H := by
  set B := H.comap (restrRacines p) with hB
  have hBn : B.Normal := by
    refine ⟨fun b hb φ => ?_⟩
    show restrRacines p (φ * b * φ⁻¹) ∈ H
    rw [← hconj _ (restr_mem_groupe p φ)]
    exact ⟨restrRacines p b, hb, by simp [MulAut.conj_apply]⟩
  have hBidx : B.index = ℓ := by
    have : (H.subgroupOf (GaloisOeuvres.groupe p M)).comap (restrGroupe p) = B := by
      ext φ
      simp [Subgroup.mem_subgroupOf, restrGroupe, hB]
    rw [← this, Subgroup.index_comap_of_surjective _ (restrGroupe_surjective p), hidx]
  set E := fixedField B
  have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup B
  have hfin : Module.finrank K E = ℓ := by
    rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField, hBidx]
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : IsCyclic Gal(E/K) := isCyclic_of_prime_card (by rw [IsGalois.card_aut_eq_finrank, hfin])
  have hK : (primitiveRoots (Module.finrank K E) K).Nonempty :=
    ⟨ζ, by rw [hfin]; exact (mem_primitiveRoots hℓ.pos).mpr hζ⟩
  obtain ⟨α, ⟨c, hc⟩, hadj⟩ := exists_root_adjoin_eq_top_of_isCyclic K E hK
  rw [hfin] at hc
  refine ⟨(α : M), ⟨c, ?_⟩, ?_⟩
  · have := congrArg (fun z : E => (z : M)) hc
    simpa using this
  · have h1 := congrArg (IntermediateField.map E.val) hadj
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val] at h1
    change groupeApres p K⟮E.val α⟯ = H
    rw [h1, groupeApres, fixingSubgroup_fixedField, hB, Subgroup.map_comap_eq,
      ← groupe_eq_range, inf_eq_right.mpr hHG]

/-!
## [memoire.prop5_theta] Une fonction invariable exactement par un groupe partiel

*(p. 43)*

> Prenons, en effet, une fonction des racines qui soit invariable pour toutes les substitutions de l'un des groupes partiels, et varie pour toute autre substitution. (Il suffit, pour cela, de choisir une fonction symétrique des diverses valeurs que prend, par toutes les permutations de l'un des groupes partiels, une fonction qui n'est invariable par aucune substitution.)

**Lean reading.** The existence claim is proved for any subgroup `H` (`prop5_theta`): there is a function `F` of the
roots such that, for `σ` in the group, `F` is invariable under `σ` iff `σ ∈ H`. Proof: a primitive
element of the fixed field of `H` (`Field.exists_primitive_element`), written as a polynomial in the
roots. Galois's parenthetical recipe ("il suffit de choisir une fonction symétrique…") is proved
too, read as: a *suitably chosen* symmetric function works (a constant, or a symmetric function
that happens to be rational, would not). `prop5_theta_recette`: if `V` is a function of the roots
invariable by no substitution of the group (a Galois resolvent) and `H` is a subgroup of the group,
there is a rational `c` such that `∏_{h ∈ H} (c - h·V)`, a symmetric function of the values of `V`
under `H`, is invariable exactly under the substitutions of `H`. The hypothesis `Infinite K` (true
in characteristic zero, Basic's convention) lets `c` avoid the finitely many bad values: for
`σ ∉ H` the polynomials `∏ (X - h·V)` and `∏ (X - σh·V)` differ because the values `h·V` are
distinct.

**Status.** proved
-/
/-- Galois correspondence: every subgroup of `Gal(M/K)` fixes a field `K⟮θ⟯`. -/
lemma exists_adjoin_eq_fixedField (B : Subgroup Gal(M/K)) :
    ∃ θ : M, K⟮θ⟯ = fixedField B := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (fixedField B)
  refine ⟨(α : M), ?_⟩
  have := congrArg (IntermediateField.map (fixedField B).val) hα
  rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val] at this

/-- A function of the roots invariable exactly under the substitutions of a given group `H`. -/
theorem prop5_theta (H : Subgroup (Equiv.Perm (p.rootSet M))) :
    ∃ F : MvPolynomial (p.rootSet M) K, ∀ σ ∈ GaloisOeuvres.groupe p M,
      (valeurApres p F σ = valeur p F ↔ σ ∈ H) := by
  set B := H.comap (restrRacines p)
  obtain ⟨θ, hθ⟩ := exists_adjoin_eq_fixedField B
  have hker : (corps p M).fixingSubgroup ≤ B := by
    rw [← ker_restrRacines]
    intro χ hχ
    rw [MonoidHom.mem_ker] at hχ
    show restrRacines p χ ∈ H
    rw [hχ]; exact H.one_mem
  have hθL : θ ∈ corps p M := by
    have := fixedField_le hker
    rw [IsGalois.fixedField_fixingSubgroup, ← hθ] at this
    exact this (mem_adjoin_simple_self K θ)
  obtain ⟨F, hF⟩ := exists_valeur_eq p hθL
  refine ⟨F, fun σ hσ => ?_⟩
  obtain ⟨φ, rfl⟩ := (mem_groupe_iff p σ).mp hσ
  rw [valeurApres_restr, hF, ← mem_fixingSubgroup_adjoin_simple_iff, hθ,
    fixingSubgroup_fixedField]
  rfl

open Classical in
/-- **Galois's recipe for `θ`**: if `V` is a function of the roots invariable by no substitution of
the group, then for a suitable rational `c` the symmetric function `∏_{h ∈ H} (c - h·V)` of the
values of `V` under the partial group `H` is invariable exactly under the substitutions of `H`. -/
theorem prop5_theta_recette [Infinite K] (H : Subgroup (Equiv.Perm (p.rootSet M)))
    (hH : H ≤ GaloisOeuvres.groupe p M) (V : MvPolynomial (p.rootSet M) K)
    (hV : ∀ σ ∈ GaloisOeuvres.groupe p M, valeurApres p V σ = valeur p V → σ = 1) :
    ∃ c : K, ∀ σ ∈ GaloisOeuvres.groupe p M,
      (valeurApres p (∏ h ∈ Finset.univ.filter (· ∈ H),
          (MvPolynomial.C c - MvPolynomial.rename h V)) σ =
        valeur p (∏ h ∈ Finset.univ.filter (· ∈ H),
          (MvPolynomial.C c - MvPolynomial.rename h V)) ↔ σ ∈ H) := by
  set G := GaloisOeuvres.groupe p M with hG
  set S : Finset (Equiv.Perm (p.rootSet M)) := Finset.univ.filter (· ∈ H) with hS
  set v : Equiv.Perm (p.rootSet M) → M := fun τ => valeurApres p V τ with hv
  have hval : ∀ (c : K) (σ : Equiv.Perm (p.rootSet M)),
      valeurApres p (∏ h ∈ S, (MvPolynomial.C c - MvPolynomial.rename h V)) σ =
        ∏ h ∈ S, (algebraMap K M c - v (σ * h)) := by
    intro c σ
    unfold valeurApres
    rw [map_prod]
    refine Finset.prod_congr rfl fun h _ => ?_
    rw [map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_rename]
    rfl
  have hval1 : ∀ c : K, valeur p (∏ h ∈ S, (MvPolynomial.C c - MvPolynomial.rename h V)) =
      ∏ h ∈ S, (algebraMap K M c - v h) := by
    intro c
    show valeurApres p _ 1 = _
    rw [hval]
    simp only [one_mul]
  have hinj : ∀ τ₁ ∈ G, ∀ τ₂ ∈ G, v τ₁ = v τ₂ → τ₁ = τ₂ := by
    intro τ₁ h₁ τ₂ h₂ he
    obtain ⟨φ₁, rfl⟩ := (mem_groupe_iff p τ₁).mp h₁
    obtain ⟨φ₂, rfl⟩ := (mem_groupe_iff p τ₂).mp h₂
    simp only [hv, valeurApres_restr] at he
    have h3 := hV (restrRacines p (φ₂⁻¹ * φ₁)) (restr_mem_groupe p _) (by
      rw [valeurApres_restr, AlgEquiv.mul_apply, he, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply])
    rw [map_mul, map_inv, inv_mul_eq_one] at h3
    exact h3.symm
  set P : M[X] := ∏ h ∈ S, (X - C (v h)) with hP
  set Q : Equiv.Perm (p.rootSet M) → M[X] := fun σ => ∏ h ∈ S, (X - C (v (σ * h))) with hQ
  set T : Finset (Equiv.Perm (p.rootSet M)) :=
    Finset.univ.filter (fun σ => σ ∈ G ∧ σ ∉ H) with hT
  have hPQ : ∀ σ ∈ T, P - Q σ ≠ 0 := by
    intro σ hσ h0
    rw [hT, Finset.mem_filter] at hσ
    obtain ⟨-, hσG, hσH⟩ := hσ
    have hPQ' : P = Q σ := sub_eq_zero.mp h0
    have hroot : (Q σ).eval (v σ) = 0 := by
      rw [hQ, eval_prod]
      apply Finset.prod_eq_zero (i := 1) (by simp [hS, H.one_mem])
      simp
    rw [← hPQ', hP, eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨h, hhS, hh⟩ := hroot
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hh
    have hhH : h ∈ H := by simpa [hS] using hhS
    exact hσH (hinj σ hσG h (hH hhH) hh ▸ hhH)
  set R : M[X] := ∏ σ ∈ T, (P - Q σ) with hR
  have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.mpr hPQ
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (R.roots.toFinset.preimage (algebraMap K M) (algebraMap K M).injective.injOn)
  have hRc : R.eval (algebraMap K M c) ≠ 0 := by
    intro h
    apply hc
    rw [Finset.mem_preimage, Multiset.mem_toFinset, mem_roots hR0]
    exact h
  have hne : ∀ σ ∈ T, (P - Q σ).eval (algebraMap K M c) ≠ 0 := by
    intro σ hσ h
    apply hRc
    rw [hR, eval_prod]
    exact Finset.prod_eq_zero hσ h
  refine ⟨c, fun σ hσG => ?_⟩
  rw [hval, hval1]
  constructor
  · intro heq
    by_contra hσH
    apply hne σ (by simp [hT, hσG, hσH])
    rw [eval_sub, sub_eq_zero, hP, hQ]
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact heq.symm
  · intro hσH
    refine Finset.prod_nbij' (fun h => σ * h) (fun h => σ⁻¹ * h) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      have hh' : h ∈ H := by simpa [hS] using hh
      simpa [hS] using H.mul_mem hσH hh'
    · intro h hh
      have hh' : h ∈ H := by simpa [hS] using hh
      simpa [hS] using H.mul_mem (H.inv_mem hσH) hh'
    · intro h _; simp
    · intro h _; simp
    · intro h _; rfl

/-!
## [memoire.prop5_suite] La suite $\theta, \theta_1, \theta_2, \dots$

*(p. 44)*

> Opérons sur la fonction $\theta$ une des substitutions du groupe total qui ne lui sont pas communes avec les groupes partiels. Soit $\theta_{1}$ le résultat. Opérons sur la fonction $\theta_{1}$ la même substitution, et soit $\theta_{2}$ le résultat, et ainsi de suite.
>
> Comme $p$ est un nombre premier, cette suite ne pourra s'arrêter qu'au terme $\theta_{p-1}$; ensuite l'on aura $\theta_{p} = \theta_{1}$, $\theta_{p+1}=\theta_{1}$, et ainsi de suite.

**Lean reading.** `θ_i = s^i θ` where `s` is a substitution of the total group outside the partial group (normal
of prime index `ℓ`) and `θ` is invariable exactly under the partial group. The group-theoretic core
is `prop5_suite` (for any group): `s^ℓ ∈ N` and `s^i ∉ N` for `0 < i < ℓ`, since `s` has order `ℓ`
in the quotient of prime order. The claim about the values is `prop5_suite_theta`, stated with
automorphisms of `M` (`B` normal of prime index `ℓ` in `Gal(M/K)`, `s ∉ B`, the stabilizer of `θ`
exactly `B`): `θ_i = θ_j` iff `i ≡ j [MOD ℓ]`. So `θ, θ_1, …, θ_{ℓ-1}` are distinct ("cette suite ne
pourra s'arrêter qu'au terme `θ_{p-1}`"), `θ_ℓ = θ` and `θ_{ℓ+1} = θ_1`. The printed `θ_p = θ_1`
(also in the LaTeX source) is false (it would give `θ_{p-1} = θ`, contradicting the distinctness just
asserted); it is a misprint for `θ_p = θ`, and that corrected version is what is proved.

**Status.** proved (corrected)
-/
/-- `s ∉ N`, `N` normal of prime index `ℓ`: `s^ℓ ∈ N`, and no smaller positive power of `s` lies in
`N`. -/
theorem prop5_suite {G : Type*} [Group G] (N : Subgroup G) [N.Normal] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hidx : N.index = ℓ) (s : G) (hs : s ∉ N) :
    s ^ ℓ ∈ N ∧ ∀ i, 0 < i → i < ℓ → s ^ i ∉ N := by
  have hcard : Nat.card (G ⧸ N) = ℓ := by rw [← Subgroup.index_eq_card, hidx]
  have hne : (s : G ⧸ N) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
  have hord : orderOf (s : G ⧸ N) = ℓ := by
    have hdvd : orderOf (s : G ⧸ N) ∣ ℓ := hcard ▸ orderOf_dvd_natCard _
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hne
    · exact h
  refine ⟨?_, fun i hi0 hil => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hord, pow_orderOf_eq_one]
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_ne_one_of_lt_orderOf hi0.ne' (hord ▸ hil)

/-- **The sequence `θ, θ₁, θ₂, …`**: `θ_i = s^i θ`, with `θ` invariable exactly under the normal
subgroup `B` of prime index `ℓ` and `s ∉ B`, satisfies `θ_i = θ_j` iff `i ≡ j [MOD ℓ]`. -/
theorem prop5_suite_theta {ℓ : ℕ} (hℓ : ℓ.Prime) (B : Subgroup Gal(M/K)) [B.Normal]
    (hB : B.index = ℓ) {s : Gal(M/K)} (hs : s ∉ B) {θ : M}
    (hθ : ∀ φ : Gal(M/K), φ θ = θ ↔ φ ∈ B) :
    ∀ i j : ℕ, (s ^ i) θ = (s ^ j) θ ↔ i ≡ j [MOD ℓ] := by
  have hcard : Nat.card (Gal(M/K) ⧸ B) = ℓ := by rw [← Subgroup.index_eq_card, hB]
  have hne : (s : Gal(M/K) ⧸ B) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
  have hord : orderOf (s : Gal(M/K) ⧸ B) = ℓ := by
    have hdvd : orderOf (s : Gal(M/K) ⧸ B) ∣ ℓ := hcard ▸ orderOf_dvd_natCard _
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hne
    · exact h
  intro i j
  rw [← hord, ← pow_eq_pow_iff_modEq, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow,
    QuotientGroup.eq, ← hθ, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  constructor
  · intro h
    rw [← h, AlgEquiv.symm_apply_apply]
  · intro h
    rw [AlgEquiv.symm_apply_eq] at h
    exact h.symm

/-!
## [memoire.prop5_resolvante] La résolvante de Lagrange

*(p. 44)*

> Cela posé, il est clair que la fonction \[ (\theta + \alpha\theta_{1} + \alpha^{2}\theta_{2} + \dots + \alpha^{p-1}\theta_{p-1})^{p} \] sera invariable par toutes les permutations du groupe total et, par conséquent, sera actuellement connue.
>
> Si l'on extrait la racine $p^\text{ième}$ de cette fonction, et qu'on l'adjoigne à l'équation, alors, par la proposition IV, le groupe de l'équation ne contiendra plus d'autres substitutions que celles des groupes partiels.

**Lean reading.** Formalized with automorphisms of `M`: `B` is a normal subgroup of `Gal(M/K)` of prime index `ℓ`
(the preimage of the partial group), `s ∉ B`, `θ` is fixed by `B`, `α ∈ K` with `α^ℓ = 1`, and
`R = Σ_{i<ℓ} α^i s^i(θ)`. Proved (`prop5_resolvante`): `R^ℓ ∈ K` (first sentence), and, when `α` is
primitive and `R ≠ 0`, the automorphisms fixing `R` are exactly `B` (second sentence, so that
adjoining `R` reduces the group to the partial group, with equality). The hypothesis `R ≠ 0` is a
gap in Galois's argument: `θ ↦ R` is `K`-linear with a kernel of dimension `ℓ - 1` in the fixed
field of `B`, which contains elements with exact stabilizer `B` as soon as `ℓ ≥ 3`; one must choose
`θ` with `R ≠ 0`, which is possible by the independence of characters (as in mathlib's Kummer
theory, used in `prop5_suffisante`).

**Status.** proved (corrected)
-/
omit [FiniteDimensional K M] [IsGalois K M] in
private lemma sum_decale {ℓ : ℕ} (f : ℕ → M) (hf : ∀ j, f (j + ℓ) = f j) (k : ℕ) :
    ∑ i ∈ Finset.range ℓ, f (i + k) = ∑ i ∈ Finset.range ℓ, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ' (fun i => f (i + k)) ℓ
    have h2 := Finset.sum_range_succ (fun i => f (i + k)) ℓ
    have h3 : f (ℓ + k) = f (0 + k) := by rw [zero_add, add_comm]; exact hf k
    rw [h3] at h2
    have : ∑ i ∈ Finset.range ℓ, f (i + (k + 1)) = ∑ i ∈ Finset.range ℓ, f (i + 1 + k) :=
      Finset.sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 k]
    rw [this]
    exact add_right_cancel (h1.symm.trans h2)

/-- Galois's resolvent `(θ + αθ₁ + ⋯ + α^{p-1}θ_{p-1})^p`. -/
theorem prop5_resolvante {ℓ : ℕ} (hℓ : ℓ.Prime) {α : K} (hα : α ^ ℓ = 1)
    (B : Subgroup Gal(M/K)) [B.Normal] (hB : B.index = ℓ) {s : Gal(M/K)} (hs : s ∉ B)
    {θ : M} (hθ : ∀ b ∈ B, b θ = θ) :
    (∑ i ∈ Finset.range ℓ, algebraMap K M α ^ i * (s ^ i) θ) ^ ℓ ∈
        Set.range (algebraMap K M) ∧
      (IsPrimitiveRoot α ℓ → ∑ i ∈ Finset.range ℓ, algebraMap K M α ^ i * (s ^ i) θ ≠ 0 →
        K⟮∑ i ∈ Finset.range ℓ, algebraMap K M α ^ i * (s ^ i) θ⟯.fixingSubgroup = B) := by
  set a := algebraMap K M α with ha_def
  set R := ∑ i ∈ Finset.range ℓ, a ^ i * (s ^ i) θ with hR
  have ha : a ^ ℓ = 1 := by rw [ha_def, ← map_pow, hα, map_one]
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcard : Nat.card (Gal(M/K) ⧸ B) = ℓ := by rw [← Subgroup.index_eq_card, hB]
  have hne : (s : Gal(M/K) ⧸ B) ≠ 1 := by rwa [ne_eq, QuotientGroup.eq_one_iff]
  have hord : orderOf (s : Gal(M/K) ⧸ B) = ℓ := by
    have hdvd : orderOf (s : Gal(M/K) ⧸ B) ∣ ℓ := hcard ▸ orderOf_dvd_natCard _
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hne
    · exact h
  have hpowB : ∀ k : ℕ, s ^ k ∈ B ↔ ℓ ∣ k := by
    intro k
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hord, orderOf_dvd_iff_pow_eq_one]
  have hgen : ∀ ψ : Gal(M/K), ∃ k : ℕ, (s ^ k)⁻¹ * ψ ∈ B := by
    intro ψ
    have htop := zpowers_eq_top_of_prime_card hcard hne
    have : (ψ : Gal(M/K) ⧸ B) ∈ Subgroup.zpowers (s : Gal(M/K) ⧸ B) := htop ▸ Subgroup.mem_top _
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr this
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.eq, QuotientGroup.mk_pow]
    exact hk
  have hfixi : ∀ b ∈ B, ∀ i : ℕ, b ((s ^ i) θ) = (s ^ i) θ := by
    intro b hb i
    have hc : (s ^ i)⁻¹ * b * (s ^ i)⁻¹⁻¹ ∈ B := ‹B.Normal›.conj_mem b hb _
    rw [inv_inv] at hc
    have := hθ _ hc
    simp only [AlgEquiv.mul_apply] at this
    have := congrArg (s ^ i) this
    rwa [← AlgEquiv.mul_apply (s ^ i) (s ^ i)⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at this
  have hact : ∀ ψ : Gal(M/K), ∀ k : ℕ, (s ^ k)⁻¹ * ψ ∈ B → a ^ k * ψ R = R := by
    intro ψ k hk
    have hψ : ∀ i : ℕ, ψ ((s ^ i) θ) = (s ^ (i + k)) θ := by
      intro i
      have : ψ = s ^ k * ((s ^ k)⁻¹ * ψ) := by group
      rw [this, AlgEquiv.mul_apply, hfixi _ hk, ← AlgEquiv.mul_apply, ← pow_add, add_comm]
    rw [hR, map_sum, Finset.mul_sum]
    have : ∀ i ∈ Finset.range ℓ, a ^ k * ψ (a ^ i * (s ^ i) θ) =
        (fun j => a ^ j * (s ^ j) θ) (i + k) := by
      intro i _
      have hc : ψ a = a := AlgEquiv.commutes ψ α
      rw [map_mul, map_pow, hc, hψ]
      show a ^ k * (a ^ i * (s ^ (i + k)) θ) = a ^ (i + k) * (s ^ (i + k)) θ
      rw [pow_add a i k]
      ring
    rw [Finset.sum_congr rfl this]
    refine sum_decale (fun j => a ^ j * (s ^ j) θ) (fun j => ?_) k
    show a ^ (j + ℓ) * (s ^ (j + ℓ)) θ = a ^ j * (s ^ j) θ
    rw [pow_add a j ℓ, ha, mul_one, pow_add s j ℓ, AlgEquiv.mul_apply,
      (hθ _ ((hpowB ℓ).mpr dvd_rfl))]
  constructor
  · rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro ψ
    obtain ⟨k, hk⟩ := hgen ψ
    have h1 : (a ^ k * ψ R) ^ ℓ = R ^ ℓ := by rw [hact ψ k hk]
    rw [mul_pow, ← pow_mul, mul_comm k ℓ, pow_mul, ha, one_pow, one_mul] at h1
    rw [map_pow]
    exact h1
  · intro hprim hR0
    ext ψ
    rw [mem_fixingSubgroup_adjoin_simple_iff]
    obtain ⟨k, hk⟩ := hgen ψ
    have h1 := hact ψ k hk
    have hprimM : IsPrimitiveRoot a ℓ := hprim.map_of_injective (algebraMap K M).injective
    have hψB : ψ ∈ B ↔ s ^ k ∈ B := by
      constructor
      · intro h
        have := B.mul_mem h (B.inv_mem hk)
        simpa using this
      · intro h
        have := B.mul_mem h hk
        simpa using this
    rw [hψB, hpowB, ← hprimM.pow_eq_one_iff_dvd]
    constructor
    · intro h
      rw [h] at h1
      have : a ^ k * R = 1 * R := by rw [h1, one_mul]
      exact mul_right_cancel₀ hR0 this
    · intro h
      rw [h, one_mul] at h1
      exact h1

/-!
## [memoire.prop5_condition] La condition est nécessaire et suffisante

*(p. 44)*

> Ainsi, pour que le groupe d'une équation puisse s'abaisser par une simple extraction de racine, la condition ci-dessus est nécessaire et suffisante.

**Lean reading.** With `ℓ` prime and a primitive `ℓ`-th root of unity in `K`: some `ℓ`-th root of a known quantity
diminishes the group iff the group has a normal subgroup of index `ℓ` (`prop5_condition`). It
combines `prop5_necessaire` and `prop5_suffisante`.

**Status.** proved
-/
/-- **The condition is necessary and sufficient**: an `ℓ`-th root (`ℓ` prime, roots of unity known)
can diminish the group iff the group has a normal subgroup of index `ℓ`. -/
theorem prop5_condition {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    (∃ y : M, y ^ ℓ ∈ Set.range (algebraMap K M) ∧
      groupeApres p K⟮y⟯ ≠ GaloisOeuvres.groupe p M) ↔
    ∃ H : Subgroup (Equiv.Perm (p.rootSet M)), H ≤ GaloisOeuvres.groupe p M ∧
      (∀ τ ∈ GaloisOeuvres.groupe p M, H.map (MulAut.conj τ).toMonoidHom = H) ∧
      (H.subgroupOf (GaloisOeuvres.groupe p M)).index = ℓ := by
  constructor
  · rintro ⟨y, hy, hne⟩
    obtain ⟨hc, hd⟩ := prop5_necessaire p hℓ hζ y hy
    exact ⟨_, groupeApres_le p _, hc, hd.resolve_left hne⟩
  · rintro ⟨H, hHG, hc, hidx⟩
    obtain ⟨y, hy, hH⟩ := prop5_suffisante p hℓ hζ H hHG hc hidx
    refine ⟨y, hy, ?_⟩
    rw [hH]
    intro h
    rw [h, Subgroup.subgroupOf_self, Subgroup.index_top] at hidx
    exact hℓ.one_lt.ne hidx

end Adjonction

/-!
## [memoire.prop5_iteration] Réduction jusqu'à une seule permutation

*(p. 44)*

> Adjoignons à l'équation le radical en question; nous pourrons raisonner maintenant sur le nouveau groupe comme sur le précédent, et il faudra qu'il se décompose lui-même de la manière indiquée, et ainsi de suite, jusqu'à un certain groupe qui ne contiendra plus qu'une seule permutation.

**Lean reading.** The chain is the inductive predicate `Reductible`: a group is reducible if it is trivial, or has a
normal subgroup of prime index (Galois's decomposition into `p` groups with the double property)
which is itself reducible. For a finite group this is equivalent to solvability (`reductible_iff`);
the nontrivial direction takes a maximal subgroup containing the commutator subgroup, whose quotient
is simple and abelian, hence of prime order. With Proposition V: an equation is solvable by radicals
iff its group reduces in this way to a single permutation (`prop5_reductible`).

**Status.** proved
-/
/-- **Reduction to a single permutation** by successive normal subgroups of prime index. -/
inductive Reductible {G : Type*} [Group G] : Subgroup G → Prop
  | bot : Reductible ⊥
  | step {A B : Subgroup G} : B ≤ A → (B.subgroupOf A).Normal → (B.subgroupOf A).index.Prime →
      Reductible B → Reductible A

private lemma isSolvable_of_step {G : Type*} [Group G] {A B : Subgroup G} (hBA : B ≤ A)
    (hN : (B.subgroupOf A).Normal) (hp : (B.subgroupOf A).index.Prime) (hB : Group.IsSolvable B) :
    Group.IsSolvable A := by
  have : Group.IsSolvable (B.subgroupOf A) :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe hBA).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hBA).injective
  have hc : Nat.card (A ⧸ B.subgroupOf A) = (B.subgroupOf A).index := (Subgroup.index_eq_card _).symm
  have : Fact (B.subgroupOf A).index.Prime := ⟨hp⟩
  have : IsCyclic (A ⧸ B.subgroupOf A) := isCyclic_of_prime_card hc
  have : Group.IsSolvable (A ⧸ B.subgroupOf A) := 
    Group.isSolvable_of_comm (fun a b => Std.Commutative.comm a b)
  refine Group.isSolvable_of_ker_le_range (B.subgroupOf A).subtype
    (QuotientGroup.mk' (B.subgroupOf A)) ?_
  rw [QuotientGroup.ker_mk', Subgroup.range_subtype]

/-- A finite group reduces to the identity by normal subgroups of prime index iff it is solvable. -/
theorem reductible_iff {G : Type*} [Group G] [Finite G] (A : Subgroup G) :
    Reductible A ↔ Group.IsSolvable A := by
  constructor
  · intro h
    induction h with
    | bot => infer_instance
    | step hBA hN hp _ ih => exact isSolvable_of_step hBA hN hp ih
  · intro hA
    induction h : Nat.card A using Nat.strong_induction_on generalizing A with
    | _ n ih =>
    by_cases hbot : A = ⊥
    · rw [hbot]; exact Reductible.bot
    have : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr hbot
    obtain ⟨N, hN, hp⟩ := exists_normal_prime_index (G := A)
    set B := N.map A.subtype
    have hBA : B ≤ A := Subgroup.map_subtype_le N
    have hsub : B.subgroupOf A = N := by
      rw [← Subgroup.comap_subtype]
      exact Subgroup.comap_map_eq_self_of_injective A.subtype_injective N
    have hcardB : Nat.card B = Nat.card N := Subgroup.card_map_of_injective A.subtype_injective
    have hlt : Nat.card B < n := by
      rw [hcardB, ← h, ← N.card_mul_index]
      have := Nat.card_pos (α := N)
      exact lt_mul_of_one_lt_right this hp.one_lt
    have : Group.IsSolvable B :=
      Group.isSolvable_of_isSolvable_injective (f := (N.equivMapOfInjective A.subtype
        A.subtype_injective).symm.toMonoidHom) (MulEquiv.injective _)
    refine Reductible.step hBA (hsub ▸ hN) (hsub ▸ hp) (ih _ hlt B this rfl)

/-- **Proposition V**, in Galois's terms: an equation is solvable by radicals iff its group can be
reduced to a single permutation by successive normal subgroups of prime index. -/
theorem prop5_reductible {K : Type*} [Field K] [CharZero K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] (p : K[X]) :
    GaloisOeuvres.SolubleParRadicaux p Ω ↔ Reductible (GaloisOeuvres.groupe p Ω) :=
  (prop5 p).trans (reductible_iff _).symm

/-!
## [memoire.prop5_scolie] Scolie: l'équation du quatrième degré

*(p. 44)*

> Il est aisé d'observer cette marche dans la résolution connue des équations générales du quatrième degré. … Or, en adjoignant à l'équation du quatrième degré cette racine carrée, le groupe de l'équation, qui contenait en tout vingt-quatre substitutions, se décompose en deux qui n'en contiennent que douze. En désignant par $a$, $b$, $c$, $d$ les racines, voici l'un de ces groupes: \[ \begin{array}{*{3}{l}} abcd, & acdb, & adbc, \\ badc, & cabd, & dacb, \\ cdab, & dbac, & bcad, \\ dcba, & bdca, & cbda. \end{array} \] Maintenant ce groupe se partage lui-même en trois groupes, comme il est indiqué aux théorèmes II et III\@. Ainsi, par l'extraction d'un seul radical du troisième degré, il reste simplement le groupe \[ \begin{array}{l} abcd, \\ badc, \\ cdab, \\ dcba: \end{array} \] ce groupe se partage de nouveau en deux groupes: \[ \begin{array}{ll} abcd, & cdab, \\ badc, & dcba. \end{array} \] Ainsi, après une simple extraction de racine carrée, il restera \[ \begin{array}{l} abcd, \\ badc; \end{array} \] ce qui se résoudra enfin par une simple extraction de racine carrée.

**Lean reading.** The group-theoretic content is checked on Galois's own tables, with `a, b, c, d = 0, 1, 2, 3` and
an arrangement `xyzw` read as the permutation `a ↦ x, b ↦ y, c ↦ z, d ↦ w` (`arr`). His twelve
arrangements form a subgroup (`groupeA`), which is the alternating group (`groupeA_eq`); then
`groupeV = {abcd, badc, cdab, dcba}` and `groupeW = {abcd, badc}`. Proved by computation
(`scolie_quartique`): the orders are `24, 12, 4, 2, 1`, each group is normal in the preceding one
with index `2, 3, 2, 2`, so the general quartic's group `S₄` reduces to the identity (`Reductible`),
matching the square root, cube root, square root, square root of the solution. That the general
quartic has group `S₄` is the reading of `memoire.prop1_algebriques`; the field-theoretic
identification of the adjoined radicals is not formalized.

**Status.** proved (reading)
-/
/-- arrangement `σ 0 σ 1 σ 2 σ 3` of the letters `a b c d` (= `0 1 2 3`), with its inverse. -/
def arr (f g : Fin 4 → Fin 4) (h1 : ∀ x, g (f x) = x := by decide)
    (h2 : ∀ x, f (g x) = x := by decide) : Equiv.Perm (Fin 4) := ⟨f, g, h1, h2⟩

def A12 : Finset (Equiv.Perm (Fin 4)) :=
  {arr ![0,1,2,3] ![0,1,2,3], arr ![0,2,3,1] ![0,3,1,2], arr ![0,3,1,2] ![0,2,3,1],
   arr ![1,0,3,2] ![1,0,3,2], arr ![2,0,1,3] ![1,2,0,3], arr ![3,0,2,1] ![1,3,2,0],
   arr ![2,3,0,1] ![2,3,0,1], arr ![3,1,0,2] ![2,1,3,0], arr ![1,2,0,3] ![2,0,1,3],
   arr ![3,2,1,0] ![3,2,1,0], arr ![1,3,2,0] ![3,0,2,1], arr ![2,1,3,0] ![3,1,0,2]}

def V4 : Finset (Equiv.Perm (Fin 4)) :=
  {arr ![0,1,2,3] ![0,1,2,3], arr ![1,0,3,2] ![1,0,3,2], arr ![2,3,0,1] ![2,3,0,1],
   arr ![3,2,1,0] ![3,2,1,0]}

def W2 : Finset (Equiv.Perm (Fin 4)) :=
  {arr ![0,1,2,3] ![0,1,2,3], arr ![1,0,3,2] ![1,0,3,2]}

/-- The subgroup of `Perm (Fin 4)` with an explicit finite carrier. -/
def sousGroupe (s : Finset (Equiv.Perm (Fin 4))) (h1 : 1 ∈ s)
    (hmul : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) (hinv : ∀ a ∈ s, a⁻¹ ∈ s) :
    Subgroup (Equiv.Perm (Fin 4)) where
  carrier := s
  mul_mem' ha hb := hmul _ ha _ hb
  one_mem' := h1
  inv_mem' ha := hinv _ ha

lemma card_sousGroupe (s : Finset (Equiv.Perm (Fin 4))) (h1 hmul hinv) :
    Nat.card (sousGroupe s h1 hmul hinv) = s.card := by
  rw [← Nat.card_eq_finsetCard]; rfl

/-- Galois's twelve arrangements: the group after adjoining the square root. -/
def groupeA : Subgroup (Equiv.Perm (Fin 4)) := sousGroupe A12 (by decide) (by decide) (by decide)

/-- `abcd, badc, cdab, dcba`: after the cube root. -/
def groupeV : Subgroup (Equiv.Perm (Fin 4)) := sousGroupe V4 (by decide) (by decide) (by decide)

/-- `abcd, badc`: after the second square root. -/
def groupeW : Subgroup (Equiv.Perm (Fin 4)) := sousGroupe W2 (by decide) (by decide) (by decide)

private lemma index_mul_card {G : Type*} [Group G] {A B : Subgroup G} (h : B ≤ A) :
    (B.subgroupOf A).index * Nat.card B = Nat.card A := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv, mul_comm,
    Subgroup.card_mul_index]

private lemma index_eq {G : Type*} [Group G] {A B : Subgroup G} (h : B ≤ A) {a b : ℕ}
    (ha : Nat.card A = a) (hb : Nat.card B = b) (hb0 : 0 < b) : (B.subgroupOf A).index = a / b := by
  rw [← ha, ← hb, ← index_mul_card h, Nat.mul_div_cancel _ (hb ▸ hb0)]

theorem groupeA_eq : groupeA = alternatingGroup (Fin 4) := by
  have hle : groupeA ≤ alternatingGroup (Fin 4) := by
    intro σ hσ
    have : ∀ a ∈ A12, Equiv.Perm.sign a = 1 := by decide
    exact Equiv.Perm.mem_alternatingGroup.mpr (this σ hσ)
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  have h2 := two_mul_card_alternatingGroup (α := Fin 4)
  rw [Fintype.card_perm, Fintype.card_fin] at h2
  simp only [Nat.factorial, Nat.succ_eq_add_one] at h2
  rw [groupeA, card_sousGroupe, Nat.card_eq_fintype_card]
  have : A12.card = 12 := by decide
  omega

theorem scolie_quartique :
    Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 4))) = 24 ∧ Nat.card groupeA = 12 ∧
    Nat.card groupeV = 4 ∧ Nat.card groupeW = 2 ∧
    groupeA ≤ ⊤ ∧ (groupeA.subgroupOf ⊤).Normal ∧ (groupeA.subgroupOf ⊤).index = 2 ∧
    groupeV ≤ groupeA ∧ (groupeV.subgroupOf groupeA).Normal ∧
      (groupeV.subgroupOf groupeA).index = 3 ∧
    groupeW ≤ groupeV ∧ (groupeW.subgroupOf groupeV).Normal ∧
      (groupeW.subgroupOf groupeV).index = 2 ∧
    ((⊥ : Subgroup (Equiv.Perm (Fin 4))).subgroupOf groupeW).index = 2 ∧
    Reductible (⊤ : Subgroup (Equiv.Perm (Fin 4))) := by
  have c0 : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 4))) = 24 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have cA : Nat.card groupeA = 12 := by rw [groupeA, card_sousGroupe]; decide
  have cV : Nat.card groupeV = 4 := by rw [groupeV, card_sousGroupe]; decide
  have cW : Nat.card groupeW = 2 := by rw [groupeW, card_sousGroupe]; decide
  have hVA : groupeV ≤ groupeA := by
    intro σ hσ
    have : ∀ a ∈ V4, a ∈ A12 := by decide
    exact this σ hσ
  have hWV : groupeW ≤ groupeV := by
    intro σ hσ
    have : ∀ a ∈ W2, a ∈ V4 := by decide
    exact this σ hσ
  have iA : (groupeA.subgroupOf ⊤).index = 2 := index_eq le_top c0 cA (by norm_num)
  have iV : (groupeV.subgroupOf groupeA).index = 3 := index_eq hVA cA cV (by norm_num)
  have iW : (groupeW.subgroupOf groupeV).index = 2 := index_eq hWV cV cW (by norm_num)
  have iB : ((⊥ : Subgroup (Equiv.Perm (Fin 4))).subgroupOf groupeW).index = 2 :=
    index_eq (b := 1) bot_le cW (by simp) (by norm_num)
  have nA : (groupeA.subgroupOf ⊤).Normal := Subgroup.normal_of_index_eq_two iA
  have nV : (groupeV.subgroupOf groupeA).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have : ∀ n ∈ V4, ∀ g ∈ A12, g * n * g⁻¹ ∈ V4 := by decide
    exact this n.1 hn g.1 g.2
  have nW : (groupeW.subgroupOf groupeV).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have : ∀ n ∈ W2, ∀ g ∈ V4, g * n * g⁻¹ ∈ W2 := by decide
    exact this n.1 hn g.1 g.2
  have nB : ((⊥ : Subgroup (Equiv.Perm (Fin 4))).subgroupOf groupeW).Normal :=
    Subgroup.normal_bot.subgroupOf _
  refine ⟨c0, cA, cV, cW, le_top, nA, iA, hVA, nV, iV, hWV, nW, iW, iB, ?_⟩
  exact .step le_top nA (iA ▸ Nat.prime_two) <| .step hVA nV (iV ▸ Nat.prime_three) <|
    .step hWV nW (iW ▸ Nat.prime_two) <| .step bot_le nB (iB ▸ Nat.prime_two) .bot

/-!
## [memoire.prop5_euler] Les solutions de Descartes et d'Euler

*(p. 45)*

> On obtient ainsi, soit la solution de Descartes, soit celle d'Euler; car, bien qu'après la résolution de l'équation auxiliaire du troisième degré ce dernier extraye trois racines carrées, on sait qu'il suffit de deux, puisque la troisième s'en déduit rationnellement.

**Lean reading.** The claim that "the third square root is deduced rationally from the other two" is formalized
for the depressed quartic `x⁴ + P x² + Q x + R` with roots `a, b, c, d` (so `a + b + c + d = 0`,
`P = e₂`, `Q = -e₃`, `R = e₄`; Galois's text says only "équations générales du quatrième degré", and
the reduction to the depressed form is the usual first step). Euler's three square roots are
`s₁ = a + b - c - d`, `s₂ = a - b + c - d`, `s₃ = a - b - c + d` (up to the factor his normalization
uses). Proved by computation (`euler_quartique`, any field): `s₁², s₂², s₃²` are the roots of the
auxiliary cubic `X³ + 8P X² + (16P² - 64R) X - 64Q²`, whose coefficients are rational in those of the
quartic; the roots of the quartic are recovered as `4a = s₁ + s₂ + s₃` (and similarly for `b, c, d`
with the signs changed); and `s₁ s₂ s₃ = -8Q`, so `s₃ = -8Q / (s₁ s₂)` is a rational function of
the other two square roots whenever `s₁ s₂ ≠ 0`. That `s₁ s₂ = 0` can happen (and then `Q = 0`, the
biquadratic case, where Galois's remark degenerates) is a caveat Galois does not mention. The
reference to Descartes's solution is historical and has no further content.

**Status.** proved (reading)
-/
/-- **Euler's solution of the quartic**: the three square roots `s₁, s₂, s₃` of the roots of the
auxiliary cubic satisfy `s₁ s₂ s₃ = -8Q`, so the third is a rational function of the other two. -/
theorem euler_quartique {F : Type*} [Field F] (a b c d : F) (hsum : a + b + c + d = 0)
    (P Q R s₁ s₂ s₃ : F) (hP : P = a * b + a * c + a * d + b * c + b * d + c * d)
    (hQ : Q = -(a * b * c + a * b * d + a * c * d + b * c * d)) (hR : R = a * b * c * d)
    (h₁ : s₁ = a + b - c - d) (h₂ : s₂ = a - b + c - d) (h₃ : s₃ = a - b - c + d) :
    (∀ X : F, (X - s₁ ^ 2) * (X - s₂ ^ 2) * (X - s₃ ^ 2) =
      X ^ 3 + 8 * P * X ^ 2 + (16 * P ^ 2 - 64 * R) * X - 64 * Q ^ 2) ∧
    4 * a = s₁ + s₂ + s₃ ∧ s₁ * s₂ * s₃ = -8 * Q ∧ (s₁ * s₂ ≠ 0 → s₃ = -8 * Q / (s₁ * s₂)) := by
  obtain rfl : d = -a - b - c := by linear_combination hsum
  subst hP hQ hR h₁ h₂ h₃
  have h : (a + b - c - (-a - b - c)) * (a - b + c - (-a - b - c)) * (a - b - c + (-a - b - c)) =
      -8 * -(a * b * c + a * b * (-a - b - c) + a * c * (-a - b - c) + b * c * (-a - b - c)) := by
    ring
  refine ⟨fun X => by ring, by ring, h, fun hne => ?_⟩
  rw [eq_div_iff hne, ← h]
  ring

end GaloisOeuvres.Memoire.Propositions
