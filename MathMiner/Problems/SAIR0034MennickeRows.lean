module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

public section

namespace MathMiner.SAIR0034.Mennicke

open Matrix

abbrev SL (R : Type*) [CommRing R] := SpecialLinearGroup (Fin 2) R

variable {R H : Type*} [CommRing R] [Group H]

@[expose] def lower (x : R) : SL R := .mk !![1, 0; x, 1] (by simp)

@[expose] def upper (x : R) : SL R := .mk !![1, x; 0, 1] (by simp)

@[expose] def diagonal (u : Rˣ) : SL R :=
  .mk !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] (by simp)

@[expose] def diagonalHom : Rˣ →* SL R where
  toFun := diagonal
  map_one' := by apply Subtype.ext; simp [diagonal, Matrix.one_fin_two]
  map_mul' u v := by apply Subtype.ext; simp [diagonal, mul_comm]

private theorem determinant (X : SL R) : X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 :=
  (Matrix.det_fin_two X.val).symm.trans X.det_coe

/-- For two congruence matrices with the same first row, the ratio is a lower
level transvection. It suffices that the lower left entries vanish modulo `m`. -/
theorem map_eq_of_top_row (π : SL R →* H) (m : R)
    (kill : ∀ t, π (lower (m * t)) = 1) (X Y : SL R)
    (a : X 0 0 = Y 0 0) (b : X 0 1 = Y 0 1)
    (cx : m ∣ X 1 0) (cy : m ∣ Y 1 0) : π X = π Y := by
  obtain ⟨x, hx⟩ := cx
  obtain ⟨y, hy⟩ := cy
  have factor : X * Y⁻¹ = lower (m * (x * Y 1 1 - X 1 1 * y)) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lower, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [a, b]
      linear_combination determinant Y
    · rw [a, b]
      ring
    · rw [hx, hy]
      ring
    · rw [← a, ← b]
      linear_combination determinant X
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul, factor, kill]

private theorem upper_top_right (X : SL R) (t : R) :
    (X * upper t) 0 1 = X 0 0 * t + X 0 1 := by
  simp [upper, Matrix.mul_apply, Fin.sum_univ_two]

/-- Mennicke's row move `a ↦ a + b m² t` comes from multiplying on
the right by a lower transvection at level `m`. -/
theorem shift_column (π : SL R →* H) {m : R} (kill : ∀ t, π (lower (m * t)) = 1)
    (X : SL R) {a b : R} (ha : X 0 0 = a) (hb : X 0 1 = b * m)
    (hc : m ∣ X 1 0) (t : R) :
    ∃ Y : SL R, π Y = π X ∧ Y 0 0 = a + b * m ^ 2 * t ∧
      Y 0 1 = b * m ∧ m ∣ Y 1 0 := by
  refine ⟨X * lower (m*t), ?_, ?_, ?_, ?_⟩
  · simp [kill]
  · simp [lower, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    ring
  · simp [lower, Matrix.mul_apply, Fin.sum_univ_two, hb]
  · obtain ⟨c,hc⟩ := hc
    refine ⟨c + X 1 1 * t, ?_⟩
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two, hc]
    ring

/-- If `a` divides `u² − 1`, conjugation by `diag(u,u⁻¹)` preserves the image
of a matrix with first entry `a` and both off-diagonal entries at level `m`. -/
theorem diagonal_fixes_of_dvd (π : SL R →* H) {m : R}
    (lo : ∀ t, π (lower (m*t)) = 1) (up : ∀ t, π (upper (m*t)) = 1)
    (X : SL R) (hb : m ∣ X 0 1) (hc : m ∣ X 1 0)
    (v : Rˣ) (div : X 0 0 ∣ (v : R)^2 - 1) :
    π (diagonal v * X * (diagonal v)⁻¹) = π X := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  obtain ⟨s, hs⟩ := div
  let Y := X * upper (m * (b * s))
  have h : π (diagonal v * X * (diagonal v)⁻¹) = π Y := by
    apply map_eq_of_top_row π m lo
    · simp [Y, diagonal, upper, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, mul_right_comm]
    · rw [upper_top_right]
      simp [diagonal, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb]
      linear_combination m * b * hs
    · refine ⟨((v⁻¹ : Rˣ) : R)^2*c, ?_⟩
      simp [diagonal, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc]
      ring
    · refine ⟨c, ?_⟩
      simp [Y, upper, Matrix.mul_apply, Fin.sum_univ_two, hc]
  simpa [Y, up] using h

end MathMiner.SAIR0034.Mennicke
