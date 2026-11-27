module

public import MathMiner.Problems.SAIR0034DyadicGeneration
public import MathMiner.Problems.SAIR0034IntegerModular
public import MathMiner.Problems.SAIR0034DyadicUnit
public import MathMiner.Problems.SAIR0034MennickeRows
public import MathMiner.Problems.SAIR0034CongruenceProof
import Mathlib.Tactic

public section

namespace MathMiner.SAIR0034

open Matrix

/-- The integral quarter turn regarded as a dyadic matrix. -/
@[expose] noncomputable def dyadicTurn : Mennicke.SL DyadicRing :=
  SpecialLinearGroup.map (Int.castRingHom DyadicRing) integerTurn

theorem dyadicSLToRat_lower_one :
    dyadicSLToRat (Mennicke.lower (1 : DyadicRing)) = DyadicTree.integral integerShear := by
  apply SpecialLinearGroup.ext
  intro i j
  change dyadicToRat ((Mennicke.lower (1 : DyadicRing)) i j) = (integerShear i j : ℚ)
  fin_cases i <;> fin_cases j <;> norm_num [Mennicke.lower, integerShear]

theorem dyadicSLToRat_turn : dyadicSLToRat dyadicTurn = DyadicTree.integral integerTurn := by
  apply SpecialLinearGroup.ext
  intro i j
  change dyadicToRat (integerTurn i j : DyadicRing) = (integerTurn i j : ℚ)
  exact map_intCast _ _

private theorem inverse_two_image {R : Type*} [CommRing R] (f : DyadicRing →+* R)
    (v : R) (hv : (2 : R) * v = 1) : f ((Mennicke.twoUnit⁻¹ : DyadicRingˣ) : DyadicRing) = v := by
  apply left_inv_eq_right_inv _ hv
  simpa [map_ofNat] using congrArg f Mennicke.twoUnit.inv_mul

theorem dyadicSLToRat_dilation :
    dyadicSLToRat (Mennicke.diagonal Mennicke.twoUnit) =
      (DyadicTree.integral integerTurn)⁻¹ * DyadicTree.twisted integerTurn := by
  have h := inverse_two_image dyadicToRat (1/2 : ℚ) (by norm_num)
  have hword : (DyadicTree.integral integerTurn)⁻¹ * DyadicTree.twisted integerTurn =
      (.mk !![2,0;0,1/2] (by norm_num) : Mennicke.SL ℚ) := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, DyadicTree.twisted_coe, DyadicTree.integral, integerTurn,
      SpecialLinearGroup.SL2_inv_expl]
  rw [hword]
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Mennicke.diagonal, h, map_ofNat]

/-- The odd-level reduction homomorphism on dyadic matrices. -/
noncomputable abbrev dyadicGroupReduction (m : ℕ) (hm : Odd m) :
    Mennicke.SL DyadicRing →* CongruenceGroup m := SpecialLinearGroup.map (dyadicReduction m hm)

theorem dyadic_reduce_lower (m : ℕ) (hm : Odd m) :
    dyadicGroupReduction m hm (Mennicke.lower 1) = congruenceShear m := by
  apply SpecialLinearGroup.ext
  intro i j
  change dyadicReduction m hm ((Mennicke.lower (1 : DyadicRing)) i j) = _
  fin_cases i <;> fin_cases j <;> norm_num [Mennicke.lower, congruenceShear]

theorem dyadic_reduce_turn (m : ℕ) (hm : Odd m) :
    dyadicGroupReduction m hm dyadicTurn = congruenceTurn m := by
  apply SpecialLinearGroup.ext
  intro i j
  change dyadicReduction m hm (integerTurn i j : DyadicRing) = _
  rw [map_intCast]
  fin_cases i <;> fin_cases j <;> norm_num [integerTurn, congruenceTurn]

theorem dyadic_reduce_dilation (m : ℕ) (hm : Odd m) :
    dyadicGroupReduction m hm (Mennicke.diagonal Mennicke.twoUnit) = congruenceDilation m hm := by
  have h := inverse_two_image (dyadicReduction m hm) ((2:ZMod m)⁻¹)
    (by simpa using ZMod.coe_mul_inv_eq_one 2 hm.coprime_two_left)
  apply SpecialLinearGroup.ext
  intro i j
  change dyadicReduction m hm ((Mennicke.diagonal Mennicke.twoUnit) i j) = _
  fin_cases i <;> fin_cases j <;> norm_num [Mennicke.diagonal, congruenceDilation, h, map_ofNat]

theorem dyadic_reduce_surjective (m : ℕ) (hm : Odd m) :
    Function.Surjective (dyadicGroupReduction m hm) := by
  have : NeZero m := ⟨by obtain ⟨k,hk⟩ := hm; omega⟩
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← congruenceGroup_generators m, Subgroup.closure_le]
  intro x hx
  rcases hx with h | h
  · exact ⟨_, h ▸ dyadic_reduce_lower m hm⟩
  · obtain rfl : x = congruenceTurn m := h
    exact ⟨_, dyadic_reduce_turn m hm⟩

end MathMiner.SAIR0034
