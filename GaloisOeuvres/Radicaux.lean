import GaloisOeuvres.Basic
import GaloisOeuvres.RadicauxAux

/-!
# Solvable group ⇒ solvable by radicals

Galois's main theorem (Mémoire, Proposition V) is an equivalence: an equation is solvable by
radicals if and only if its group can be reduced, by adjoining radicals, to the identity through a
chain of normal subgroups of prime index, i.e. if and only if the group is solvable.

Mathlib proves one direction (`isSolvable_gal_minpoly`: solvable by radicals ⇒ solvable Galois
group, the Abel–Ruffini direction). This file proves the other direction, which Galois's
sufficiency claims need: the preface theorem, and Propositions V and VIII of the Mémoire. It is
stated in the form mathlib's `solvableByRad` invites: over a field of characteristic zero, inside an
algebraically closed field, an algebraic element whose minimal polynomial has a solvable Galois
group is solvable by radicals.

**Proof.** Let `p` be the minimal polynomial of `x` and `n` the order of its Galois group over `K`.
A primitive `n`-th root of unity `ζ ∈ Ω` is a radical (`ζ ^ n = 1`), so `F₀ = K(ζ)` lies in
`solvableByRad K Ω`. Over `F₀` the Galois group of `p` embeds into the one over `K`
(`RadicauxAux.exists_injective_gal_map`): it is solvable and its order `[E : F₀]` (with `E` the
splitting field of `p` over `F₀`) divides `n`, so `F₀` contains a primitive `[E : F₀]`-th root of
unity. Galois's descent through a chain of normal subgroups with cyclic quotients, each step being
a Kummer extension `M = F(α)`, `α ^ [M : F] ∈ F`, shows that all of `E` is solvable by radicals
over `F₀` (`RadicauxAux.solvableByRad_eq_top_of_isGalois`). The root of `p` in `E` that maps to
`x` is therefore solvable by radicals over `F₀`, hence so is `x`
(`RadicauxAux.map_mem_solvableByRad`), and radical towers concatenate
(`RadicauxAux.mem_solvableByRad_of_le`).
-/

namespace GaloisOeuvres

open Polynomial IntermediateField Module RadicauxAux

/-- **Converse of Abel–Ruffini.** In characteristic zero, if the minimal polynomial of `x` has a
solvable Galois group, then `x` is solvable by radicals (inside any algebraically closed `Ω`). -/
theorem mem_solvableByRad_of_isSolvable {K Ω : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] {x : Ω} (hx : IsIntegral K x)
    (h : Group.IsSolvable (minpoly K x).Gal) : x ∈ solvableByRad K Ω := by
  classical
  set p := minpoly K x
  have hp0 : p ≠ 0 := minpoly.ne_zero hx
  set n := Nat.card p.Gal
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : NeZero (n : Ω) := ⟨by exact_mod_cast hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  have hζrad : ζ ∈ solvableByRad K Ω :=
    solvableByRad.rad_mem hn (by rw [hζ.pow_eq_one]; exact one_mem _)
  set F₀ : IntermediateField K Ω := K⟮ζ⟯
  have hF₀ : F₀ ≤ solvableByRad K Ω := adjoin_simple_le_iff.2 hζrad
  let ζ₀ : F₀ := ⟨ζ, mem_adjoin_simple_self K ζ⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ n := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  set q := p.map (algebraMap K F₀)
  obtain ⟨f, hf⟩ := exists_injective_gal_map (F := F₀) p
  have hsolv : Group.IsSolvable q.Gal := Group.isSolvable_of_isSolvable_injective hf
  have hsep : q.Separable := (minpoly.irreducible hx).separable.map
  have : IsGalois F₀ q.SplittingField := IsGalois.of_separable_splitting_field hsep
  have hdvd : finrank F₀ q.SplittingField ∣ n := by
    rw [← IsGalois.card_aut_eq_finrank]; exact Subgroup.card_dvd_of_injective f hf
  obtain ⟨ζ', hζ'⟩ := exists_isPrimitiveRoot_of_dvd hζ₀ hn hdvd
  have htop := solvableByRad_eq_top_of_isGalois hsolv hζ'
  have : Fact ((q.map (algebraMap F₀ Ω)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hxroot : x ∈ q.rootSet Ω := by
    rw [mem_rootSet']
    refine ⟨(Polynomial.map_ne_zero_iff (algebraMap F₀ Ω).injective).2
      ((Polynomial.map_ne_zero_iff (algebraMap K F₀).injective).2 hp0), ?_⟩
    rw [aeval_map_algebraMap]; exact minpoly.aeval K x
  obtain ⟨⟨y, hy⟩, hyx⟩ := (Gal.mapRoots_bijective q Ω).2 ⟨x, hxroot⟩
  have hxy : algebraMap q.SplittingField Ω y = x := congrArg Subtype.val hyx
  have hyrad : y ∈ solvableByRad F₀ q.SplittingField := by rw [htop]; trivial
  have hxrad : x ∈ solvableByRad F₀ Ω := by
    rw [← hxy]
    exact map_mem_solvableByRad (IsScalarTower.toAlgHom F₀ q.SplittingField Ω) hyrad
  exact mem_solvableByRad_of_le hF₀ hxrad

end GaloisOeuvres
