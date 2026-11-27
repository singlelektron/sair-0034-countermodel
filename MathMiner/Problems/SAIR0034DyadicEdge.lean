module

public import MathMiner.Problems.SAIR0034IntegerModular
public import MathMiner.Problems.SAIR0034DyadicTree
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

public section

namespace MathMiner.SAIR0034

open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

/-- The intersection of the integral group with its dyadic neighbour is generated
by the lower shear squared, the upper shear, and the negative identity. The proof
uses the three right cosets represented by the identity, S, and ST. -/
theorem dyadicEdge_generators :
    Subgroup.closure ({integerShear ^ 2, T, integerTurn ^ 2} : Set (SL(2, ℤ))) = Gamma0 2 := by
  let K := Subgroup.closure ({integerShear ^ 2, T, integerTurn ^ 2} : Set (SL(2, ℤ)))
  have le : K ≤ Gamma0 2 := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    intro g h
    change (g 1 0 : ZMod 2) = 0
    rcases h with rfl | rfl | rfl <;> decide
  refine le_antisymm le ?_
  have l : integerShear ^ 2 ∈ K := Subgroup.subset_closure (by simp)
  have t : T ∈ K := Subgroup.subset_closure (by simp)
  have neg : integerTurn ^ 2 ∈ K := Subgroup.subset_closure (by simp)
  let rep : Fin 3 → SL(2, ℤ) := ![1, S, S*T]
  let cover (g : SL(2, ℤ)) := ∃ i : Fin 3, ∃ k ∈ K, g = k * rep i
  have step {g w : SL(2, ℤ)} (hg : cover g)
      (table : ∀ i, ∃ (k : SL(2, ℤ)), k ∈ K ∧ ∃ j, rep i * w = k * rep j) :
      cover (g * w) := by
    obtain ⟨i,k,hk,rfl⟩ := hg
    obtain ⟨v,hv,j,eqn⟩ := table i
    exact ⟨j,k*v,K.mul_mem hk hv,by rw [mul_assoc, eqn, mul_assoc]⟩
  have sstep (g) (hg : cover g) : cover (g*S) := by
    apply step hg
    intro i
    fin_cases i
    · exact ⟨1, K.one_mem, 1, by decide⟩
    · exact ⟨integerTurn ^ 2, neg, 0, by decide⟩
    · exact ⟨integerTurn ^ 2 * (integerShear ^ 2)⁻¹ * T,
        K.mul_mem (K.mul_mem neg (K.inv_mem l)) t, 2, by decide⟩
  have tstep (g) (hg : cover g) : cover (g*T) := by
    apply step hg
    intro i
    fin_cases i
    · exact ⟨T,t,0,by decide⟩
    · exact ⟨1,K.one_mem,2,by decide⟩
    · exact ⟨(integerShear ^ 2)⁻¹,K.inv_mem l,1,by decide⟩
  have tback (g) (hg : cover g) : cover (g*T⁻¹) := by
    apply step hg
    intro i
    fin_cases i
    · exact ⟨T⁻¹,K.inv_mem t,0,by decide⟩
    · exact ⟨integerShear ^ 2,l,2,by decide⟩
    · exact ⟨1,K.one_mem,1,by decide⟩
  have allCover (g : SL(2, ℤ)) : cover g := by
    have hall : g ∈ Subgroup.closure ({S,T} : Set (SL(2, ℤ))) := by
      rw [SpecialLinearGroup.SL2Z_generators]
      trivial
    induction hall using Subgroup.closure_induction_right with
    | one => exact ⟨0,1,K.one_mem,by decide⟩
    | mul_right x hx y hy ih =>
      rcases hy with rfl | rfl
      · exact sstep _ ih
      · exact tstep _ ih
    | mul_inv_cancel x hx y hy ih =>
      rcases hy with rfl | rfl
      · have hs : S*S*S = S⁻¹ := by decide
        simpa only [mul_assoc, ← hs] using sstep _ (sstep _ (sstep _ ih))
      · exact tback _ ih
  intro g hg
  obtain ⟨i,k,hk,rfl⟩ := allCover g
  have hi : rep i ∈ Gamma0 2 := ((Gamma0 2).mul_mem_cancel_left (le hk)).mp hg
  fin_cases i
  · simpa [rep] using hk
  · exact (by decide : (S 1 0 : ZMod 2) ≠ 0) hi |>.elim
  · exact (by decide : ((S*T) 1 0 : ZMod 2) ≠ 0) hi |>.elim

/-- Agreement of two integral representations on the three edge generators gives
agreement on every equality between their matrices in the two rational copies. -/
theorem dyadicEdge_agreement {G : Type*} [Group G] (f g : SL(2, ℤ) →* G)
    (shear : f (integerShear ^ 2) = g integerShear)
    (upper : f T = g (T ^ 2))
    (central : f (integerTurn ^ 2) = g (integerTurn ^ 2)) :
    ∀ a b, DyadicTree.integral a = DyadicTree.twisted b → f a = g b := by
  let F := DyadicTree.integral.prod f
  let H := DyadicTree.twisted.prod g
  let K := H.range.comap F
  have contains {a b : SL(2, ℤ)} (matrix : DyadicTree.integral a = DyadicTree.twisted b)
      (values : f a = g b) : a ∈ K := ⟨b, Prod.ext matrix.symm values.symm⟩
  have le : Gamma0 2 ≤ K := by
    rw [← dyadicEdge_generators, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact contains ((DyadicTree.twisted_eq_integral_iff _ _).mpr (by decide)).symm shear
    · exact contains ((DyadicTree.twisted_eq_integral_iff _ _).mpr (by decide)).symm upper
    · exact contains ((DyadicTree.twisted_eq_integral_iff _ _).mpr (by decide)).symm central
  intro a b eqn
  have entries := (DyadicTree.twisted_eq_integral_iff b a).mp eqn.symm
  have mem : a ∈ Gamma0 2 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨b 1 0, entries.2.2.1.symm⟩
  obtain ⟨c,hc⟩ := le mem
  have eqc : DyadicTree.twisted c = DyadicTree.integral a :=
    congrArg Prod.fst hc
  have ec := (DyadicTree.twisted_eq_integral_iff c a).mp eqc
  have cb : c = b := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp <;> omega
  exact (congrArg Prod.snd hc).symm.trans (congrArg g cb)

end MathMiner.SAIR0034
