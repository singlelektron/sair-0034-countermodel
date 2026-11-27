module

public import MathMiner.Problems.SAIR0034CentralExtension
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

public section

namespace MathMiner.SAIR0034

open Function
open scoped commutatorElement

private theorem lift_derived {F E L : Type*} [Group F] [Group E] [Group L]
    (f : F →* E) (π : E →* L) (sur : Surjective (π.comp f))
    (central : π.ker ≤ Subgroup.center E) : commutator E ≤ (commutator F).map f := by
  have factor (x : E) : ∃ a : F, ∃ c ∈ Subgroup.center E, x = f a * c := by
    obtain ⟨a, ha⟩ := sur (π x)
    change π (f a) = π x at ha
    refine ⟨a, (f a)⁻¹ * x, central ?_, by simp⟩
    exact MonoidHom.mem_ker.mpr (by simp only [map_mul, map_inv, ha, inv_mul_cancel])
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨a,c,hc,rfl⟩ := factor x
  obtain ⟨b,d,hd,rfl⟩ := factor y
  refine ⟨⁅a,b⁆, ?_, ?_⟩
  · rw [commutator_eq_closure]
    exact Subgroup.subset_closure ⟨a,b,rfl⟩
  · have h₁ : ⁅c, f b * d⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hc _).symm
    have h₂ : ⁅f a, d⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hd _)
    rw [map_commutatorElement, commutatorElement_mul_left_eq_conj_mul, h₁,
      commutatorElement_mul_right_eq_mul_conj, h₂]
    simp [mul_assoc]

/-- A presentation gives central kernel comparison when the exponent-sum
vectors of its relators are independent in the free abelian group. -/
theorem centralKernelComparison_of_independent_relators {L : Type} [Group L]
    {A R : Type} (P : FreeGroup A →* L) (onto : Surjective P) (rel : R → FreeGroup A)
    (relations : P.ker = Subgroup.normalClosure (Set.range rel))
    (indep : Injective (Group.Abelianization.map (FreeGroup.lift rel))) :
    CentralKernelComparison L := by
  classical
  intro E _ π hπ hcent
  let r : FreeGroup R →* FreeGroup A := FreeGroup.lift rel
  let f : FreeGroup A →* E := FreeGroup.lift (fun a ↦ (hπ (P (FreeGroup.of a))).choose)
  have fac : π.comp f = P := FreeGroup.ext_hom _ _ (fun a ↦ by
    simpa only [MonoidHom.comp_apply, f, FreeGroup.lift_apply_of] using
      (hπ (P (FreeGroup.of a))).choose_spec)
  have krel (i : R) : rel i ∈ P.ker := relations ▸ Subgroup.subset_normalClosure ⟨_, rfl⟩
  have krange : r.range ≤ P.ker := by
    rw [FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact krel i
  let pair := f.prod (Group.Abelianization.of : FreeGroup A →* _)
  let products := pair.comp r
  have central : products.range ≤ Subgroup.center (E × Group.Abelianization (FreeGroup A)) := by
    rintro _ ⟨z, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro t
    apply Prod.ext
    · apply Subgroup.mem_center_iff.mp (hcent ?_)
      exact MonoidHom.mem_ker.mpr ((DFunLike.congr_fun fac _).trans (krange ⟨z,rfl⟩))
    · exact mul_comm _ _
  have : products.range.Normal := Subgroup.normal_of_le_center central
  have kp : P.ker ≤ products.range.comap pair := by
    rw [relations]; apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact ⟨FreeGroup.of i, congrArg pair (FreeGroup.lift_apply_of)⟩
  have zero : commutator (FreeGroup R) ≤ products.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a,b,rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (central ⟨b,rfl⟩) _)
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨w, hw, rfl⟩ := lift_derived f π (fac ▸ onto) hcent hx.2
  have wker : w ∈ P.ker := by rw [← fac]; exact hx.1
  obtain ⟨t, ht⟩ := kp wker
  have hwa : Group.Abelianization.of w = 1 := by
    rw [← Group.Abelianization.ker_of] at hw
    exact hw
  have ht2 : Group.Abelianization.of (r t) = 1 := (congrArg Prod.snd ht).trans hwa
  have htcomm : t ∈ commutator (FreeGroup R) := by
    rw [← Group.Abelianization.ker_of]
    apply indep
    rw [map_one, Group.Abelianization.map_of]
    exact ht2
  exact Subgroup.mem_bot.mpr ((congrArg Prod.fst ht).symm.trans
    (congrArg Prod.fst (MonoidHom.mem_ker.mp (zero htcomm))))

/-- Equal numbers of generators and relators give an injective exponent-sum
endomorphism whenever the presented group has finite abelianization. -/
theorem independent_relators_of_balanced {L : Type} [Group L]
    [Finite (Group.Abelianization L)] {A : Type} [Finite A]
    (P : FreeGroup A →* L) (onto : Surjective P) (rel : A → FreeGroup A)
    (relations : P.ker = Subgroup.normalClosure (Set.range rel)) :
    Injective (Group.Abelianization.map (FreeGroup.lift rel)) := by
  classical
  let r := Group.Abelianization.map (FreeGroup.lift rel)
  let n := Nat.card (Group.Abelianization L)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have kerRange : P.ker ≤ r.range.comap Group.Abelianization.of := by
    rw [relations]; apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a,rfl⟩
    refine ⟨Group.Abelianization.of (FreeGroup.of a), ?_⟩
    simp only [r, Group.Abelianization.map_of, FreeGroup.lift_apply_of]
  have multRange (x : Group.Abelianization (FreeGroup A)) : x^n ∈ r.range := by
    obtain ⟨w, rfl⟩ := Group.Abelianization.surjective_of _ x
    have hcomm : P (w ^ n) ∈ commutator L := by
      rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow, map_pow]
      exact pow_card_eq_one'
    rw [← map_commutator_of_surjective onto] at hcomm
    obtain ⟨v, hv, hPv⟩ := hcomm
    have zero : Group.Abelianization.of v = 1 := by
      rw [← Group.Abelianization.ker_of] at hv
      exact hv
    have hw : w^n * v⁻¹ ∈ P.ker :=
      MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hPv, mul_inv_cancel])
    have belongs := kerRange hw
    change Group.Abelianization.of (w^n*v⁻¹) ∈ r.range at belongs
    simpa only [map_mul, map_pow, map_inv, zero, inv_one, mul_one] using belongs
  let a : FreeAbelianGroup A →ₗ[ℤ] FreeAbelianGroup A := r.toAdditive.toIntLinearMap
  have : IsNoetherian ℤ (FreeAbelianGroup A) :=
    isNoetherian_of_injective (FreeAbelianGroup.equivFinsupp A).toIntLinearEquiv.toLinearMap
      (FreeAbelianGroup.equivFinsupp A).injective
  let times := DistribSMul.toLinearMap ℤ (FreeAbelianGroup A) n
  have into (x : FreeAbelianGroup A) : times x ∈ a.range := multRange x.toMul
  let i := LinearMap.codRestrict a.range times into
  have hi : Injective i := fun _ _ h ↦
    AddSubgroup.distribSMulToLinearMap_injective_of_isTorsionFree hn (congrArg Subtype.val h)
  have hres := IsNoetherian.injective_of_surjective_of_injective i a.rangeRestrict hi
    a.surjective_rangeRestrict
  intro x y hxy
  exact hres (a₁ := Additive.ofMul x) (a₂ := Additive.ofMul y) (Subtype.ext hxy)

/-- A finite balanced presentation of a group with finite abelianization gives
the central-kernel comparison, by free-group and integer-lattice arguments. -/
theorem centralKernelComparison_of_balanced {L : Type} [Group L]
    [Finite (Group.Abelianization L)] {A : Type} [Finite A]
    (P : FreeGroup A →* L) (onto : Surjective P) (rel : A → FreeGroup A)
    (relations : P.ker = Subgroup.normalClosure (Set.range rel)) : CentralKernelComparison L :=
  centralKernelComparison_of_independent_relators P onto rel relations
    (independent_relators_of_balanced P onto rel relations)

/-- A finite presentation with the same number of generators and relators.
The surjection identifies the presented group with the specified group `L`. -/
@[expose] def HasFiniteBalancedPresentation (L : Type) [Group L] : Prop :=
  ∃ (n : ℕ) (P : FreeGroup (Fin n) →* L) (rel : Fin n → FreeGroup (Fin n)),
    Surjective P ∧ P.ker = Subgroup.normalClosure (Set.range rel)

/-- The finite group case requires only the existence of a balanced presentation. -/
theorem HasFiniteBalancedPresentation.centralKernelComparison {L : Type} [Group L] [Finite L]
    (h : HasFiniteBalancedPresentation L) : CentralKernelComparison L := by
  obtain ⟨_, P, rel, onto, relations⟩ := h
  have : Finite (Group.Abelianization L) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of L)
  intro E _ π sur central
  exact centralKernelComparison_of_balanced (L := L) P onto rel relations π sur central

end MathMiner.SAIR0034
