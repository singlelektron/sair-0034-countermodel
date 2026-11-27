module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

public section

namespace MathMiner.SAIR0034

open Matrix

/-- The special linear group at the finite congruence level. -/
abbrev CongruenceGroup (m : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod m)

/-- The lower unipotent generator with entry one. -/
@[expose] def congruenceShear (m : ℕ) : CongruenceGroup m :=
  .mk !![1, 0; 1, 1] (by simp)

/-- The determinant-one quarter turn, with positive top right entry. -/
@[expose] def congruenceTurn (m : ℕ) : CongruenceGroup m :=
  .mk !![0, 1; -1, 0] (by simp)

private theorem two_mul_half (m : ℕ) (hm : Odd m) : (2 : ZMod m) * 2⁻¹ = 1 := by
  simpa using ZMod.coe_mul_inv_eq_one 2 hm.coprime_two_left

/-- The dilation by two in the first coordinate and by its inverse in the second. -/
@[expose] noncomputable def congruenceDilation (m : ℕ) (hm : Odd m) : CongruenceGroup m :=
  .mk !![2, 0; 0, 2⁻¹] (by simp [two_mul_half m hm])

/-- The existence part of the universal property of presentation (3) of Nyberg-Brodda,
with the additional level relation from Mennicke's normal-closure theorem. The three
matrices are specified, so the assertion fixes which homomorphism is needed. -/
@[expose] def OddCongruencePresentation (m : ℕ) (hm : Odd m) (G : Type*) [Group G] : Prop :=
  ∀ (a b d : G), b ^ 4 = 1 → b ^ 2 = (b * d) ^ 2 → b ^ 2 = (b * a) ^ 3 →
    b ^ 2 = (b * d * a ^ 2) ^ 3 → d⁻¹ * a * d = a ^ 4 → a ^ m = 1 →
    ∃ π : CongruenceGroup m →* G, π (congruenceShear m) = a ∧
      π (congruenceTurn m) = b ∧ π (congruenceDilation m hm) = d

/-- The fourth power of the quarter turn is the identity matrix. -/
theorem congruenceTurn_pow_four (m : ℕ) : congruenceTurn m ^ 4 = 1 := by
  apply Subtype.ext
  norm_num [pow_succ, congruenceTurn, Matrix.mul_fin_two, Matrix.one_fin_two]
  exact Matrix.one_fin_two.symm

/-- The square of the quarter turn equals the cube of the turn followed by the shear. -/
theorem congruenceTurn_shear_cube (m : ℕ) :
    congruenceTurn m ^ 2 = (congruenceTurn m * congruenceShear m) ^ 3 := by
  apply Subtype.ext
  norm_num [pow_succ, congruenceTurn, congruenceShear, Matrix.mul_fin_two, Matrix.one_fin_two]

/-- Conjugation by the diagonal matrix sends the shear to its fourth power. -/
theorem congruenceDilation_shear (m : ℕ) (hm : Odd m) :
    (congruenceDilation m hm)⁻¹ * congruenceShear m * congruenceDilation m hm =
      congruenceShear m ^ 4 := by
  apply Subtype.ext
  norm_num [pow_succ, congruenceDilation, congruenceShear, Matrix.adjugate_fin_two,
    Matrix.mul_fin_two, Matrix.one_fin_two, two_mul_half m hm, mul_comm (2 : ZMod m)⁻¹ 2]

/-- The lower-left entry is the exponent of the shear, reduced modulo the level. -/
theorem congruenceShear_pow (m n : ℕ) :
    ((congruenceShear m ^ n : CongruenceGroup m) : Matrix (Fin 2) (Fin 2) (ZMod m)) =
      !![1, 0; (n : ZMod m), 1] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    simp [congruenceShear]

/-- The shear has exact order equal to the level, including the one-element level. -/
theorem congruenceShear_order (m : ℕ) : orderOf (congruenceShear m) = m := by
  apply eq_of_forall_dvd
  intro n
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have eqn := congruenceShear_pow m n
    rw [h, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two] at eqn
    exact (congrArg (fun a : Matrix (Fin 2) (Fin 2) (ZMod m) ↦ a 1 0) eqn).symm
  · intro h
    apply Subtype.ext
    exact ((congruenceShear_pow m n).trans (by rw [h])).trans Matrix.one_fin_two.symm

/-- The common value of the square and cube relation is minus the identity. -/
theorem congruenceTurn_sq (m : ℕ) : congruenceTurn m ^ 2 = -1 := by
  apply Subtype.ext
  norm_num [pow_succ, congruenceTurn, Matrix.mul_fin_two, Matrix.one_fin_two]
  change !![-1, 0; 0, -1] = -(1 : Matrix (Fin 2) (Fin 2) (ZMod m))
  rw [Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The first additional square relation in the three-generator presentation. -/
theorem congruenceTurn_dilation_sq (m : ℕ) (hm : Odd m) :
    congruenceTurn m ^ 2 = (congruenceTurn m * congruenceDilation m hm) ^ 2 := by
  apply Subtype.ext
  norm_num [pow_succ, congruenceTurn, congruenceDilation, Matrix.mul_fin_two,
    Matrix.one_fin_two, two_mul_half m hm, mul_comm (2 : ZMod m)⁻¹ 2]

/-- The additional cube relation in the three-generator presentation. -/
theorem congruenceTurn_dilation_shear_cube (m : ℕ) (hm : Odd m) :
    congruenceTurn m ^ 2 =
      (congruenceTurn m * congruenceDilation m hm * congruenceShear m ^ 2) ^ 3 := by
  apply Subtype.ext
  norm_num [pow_succ, congruenceTurn, congruenceShear, congruenceDilation, Matrix.mul_fin_two,
    Matrix.one_fin_two, two_mul_half m hm, mul_comm (2 : ZMod m)⁻¹ 2]

end MathMiner.SAIR0034
