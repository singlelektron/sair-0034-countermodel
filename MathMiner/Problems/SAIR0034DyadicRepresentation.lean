module

public import MathMiner.Problems.SAIR0034DyadicAmalgam
public import MathMiner.Problems.SAIR0034DyadicEdge
public import MathMiner.Problems.SAIR0034DyadicGenerators
public import MathMiner.Problems.SAIR0034Modular

/-!
# The dyadic modular representation

Construct the representation on the two adjacent integral matrix groups and
identify their restrictions on the common index-three subgroup.
-/

public section

namespace MathMiner.SAIR0034

open scoped MatrixGroups

private theorem integral_upper_word :
    ModularGroup.T = integerTurn * integerShear⁻¹ * integerTurn⁻¹ := by decide

private theorem dyadic_lift_rational {Q : Type*} [Group Q]
    (l s d : Q) (s4 : s ^ 4 = 1) (sd : s ^ 2 = (s * d) ^ 2)
    (sl : s ^ 2 = (s * l) ^ 3) (sdl : s ^ 2 = (s * d * l ^ 2) ^ 3)
    (dl : d⁻¹ * l * d = l ^ 4) :
    ∃ F : DyadicTree.dyadicSubgroup →* Q,
      F (DyadicTree.integralInDyadic integerShear) = l ∧
      F (DyadicTree.integralInDyadic integerTurn) = s ∧
      F ((DyadicTree.integralInDyadic integerTurn)⁻¹ * DyadicTree.twistedInDyadic integerTurn) = d := by
  obtain ⟨f, fl, fs⟩ := integerModular_lift l s s4 sl
  have turn4 : (s * d) ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, ← sd, ← pow_mul, s4]
  obtain ⟨g, gl, gs⟩ := integerModular_lift (l ^ 2) (s * d) turn4 (sd.symm.trans sdl)
  have sh : f (integerShear ^ 2) = g integerShear := by rw [map_pow, fl, gl]
  have central : f (integerTurn ^ 2) = g (integerTurn ^ 2) := by simp [fs, gs, ← sd]
  have conjugate : d * (l ^ 4)⁻¹ * d⁻¹ = l⁻¹ := by rw [← dl]; group
  have up : f ModularGroup.T = g (ModularGroup.T ^ 2) := by
    rw [integral_upper_word]
    simp only [map_mul, map_inv, map_pow, fl, fs, gl, gs]
    calc
      s * l⁻¹ * s⁻¹ = s * (d * (l ^ 4)⁻¹ * d⁻¹) * s⁻¹ := by rw [conjugate]
      _ = _ := by
        simp only [show 4 = 2 + 2 by decide, pow_add, pow_two]
        group
  obtain ⟨F, left, right⟩ := DyadicTree.exists_glue f g (dyadicEdge_agreement f g sh up central)
  exact ⟨F, (left _).trans fl, (left _).trans fs, by simp [left, right, fs, gs]⟩

/-- The five modular relators extend the generator assignments to all dyadic matrices. -/
theorem exists_dyadic_hom_of_relators {Q : Type*} [Group Q] (l s d : Q)
    (s4 : s ^ 4 = 1) (sd : s ^ 2 = (s * d) ^ 2) (sl : s ^ 2 = (s * l) ^ 3)
    (sdl : s ^ 2 = (s * d * l ^ 2) ^ 3) (dl : d⁻¹ * l * d = l ^ 4) :
    ∃ F : Mennicke.SL DyadicRing →* Q, F (Mennicke.lower 1) = l ∧ F dyadicTurn = s ∧
      F (Mennicke.diagonal Mennicke.twoUnit) = d := by
  obtain ⟨F, hL, hS, hD⟩ := dyadic_lift_rational l s d s4 sd sl sdl dl
  refine ⟨F.comp dyadicSLToSubgroup.toMonoidHom, ?_, ?_, ?_⟩
  · exact (congrArg F (Subtype.ext ((dyadicSLToSubgroup_apply _).trans dyadicSLToRat_lower_one))).trans hL
  · exact (congrArg F (Subtype.ext ((dyadicSLToSubgroup_apply _).trans dyadicSLToRat_turn))).trans hS
  · exact (congrArg F (Subtype.ext ((dyadicSLToSubgroup_apply _).trans dyadicSLToRat_dilation))).trans hD

/-- Killing the central element produces a representation of the dyadic modular group. -/
theorem exists_dyadic_modular_hom {G Q : Type*} [Group G] [Group Q] {J U A C : G}
    (h : DyadicModularRelations J U A C) (f : G →* Q) (killed : f C = 1) :
    ∃ F : Mennicke.SL DyadicRing →* Q, F (Mennicke.lower 1) = f U ∧ F dyadicTurn = f J ∧
      F (Mennicke.diagonal Mennicke.twoUnit) = (f A) ^ 2 := by
  obtain ⟨s4, sd, sl, sdl, dl⟩ := h.projective_relators f killed
  exact exists_dyadic_hom_of_relators (f U) (f J) ((f A) ^ 2) s4 sd sl sdl dl

end MathMiner.SAIR0034
