module

public import MathMiner.Problems.SAIR0034DyadicPrimitive
public import MathMiner.Problems.SAIR0034MennickeRows

public section

namespace MathMiner.SAIR0034.Mennicke

open Matrix

variable {R Q : Type*} [CommRing R] [Group Q]

private def lowerAddHom : Multiplicative R →* SL R where
  toFun x := lower x.toAdd
  map_one' := by
    apply Subtype.ext
    simp [lower, Matrix.one_fin_two]
  map_mul' x y := by
    apply Subtype.ext
    simp [lower]

private theorem lower_scale_conj (v : Rˣ) (x : R) :
    (diagonal v)⁻¹ * lower x * diagonal v = lower ((v : R)^2*x) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, diagonal, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, pow_two, mul_assoc, mul_comm, mul_left_comm]

private def quarterTurn : SL R := .mk !![0, 1; -1, 0] (by simp)

private theorem lower_conj_upper (x : R) :
    quarterTurn * lower (-x) * (quarterTurn : SL R)⁻¹ = upper x := by
  apply Subtype.ext
  simp [lower, upper, quarterTurn, Matrix.adjugate_fin_two]

/-- Killing the level power of a single lower shear kills both root subgroups
at that level. Conjugation by the diagonal square clears dyadic denominators. -/
theorem levelShears_of_power (φ : SL DyadicRing →* Q) (m : ℕ)
    (hm : (φ (lower 1))^m = 1) :
    (∀ t, φ (lower ((m : DyadicRing) * t)) = 1) ∧
    (∀ t, φ (upper ((m : DyadicRing) * t)) = 1) := by
  have powM : lower (m : DyadicRing) = (lower 1)^m := by
    have h := map_pow (lowerAddHom (R := DyadicRing)) (Multiplicative.ofAdd (1 : DyadicRing)) m
    change lower (m • (1 : DyadicRing)) = (lower 1)^m at h
    simpa only [nsmul_eq_mul, mul_one] using h
  have int (k : ℤ) : φ (lower ((m : DyadicRing) * k)) = 1 := by
    have pw := map_zpow (lowerAddHom (R := DyadicRing))
      (Multiplicative.ofAdd (m : DyadicRing)) k
    change lower (k • (m : DyadicRing)) = (lower (m : DyadicRing))^k at pw
    rw [zsmul_eq_mul, mul_comm] at pw
    rw [pw, map_zpow, powM, map_pow, hm, one_zpow]
  have allLower (t : DyadicRing) : φ (lower ((m : DyadicRing) * t)) = 1 := by
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (2 : ℤ) t
    obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := DyadicRing) (2 : ℤ) n
    have scale : (v : DyadicRing)^2 * (m*t) = (m : DyadicRing) * ((2^n*z : ℤ) : DyadicRing) := by
      simp only [map_ofNat] at hv hz
      have hz' : t * 2 ^ n = (z : DyadicRing) := hz.trans (by
        simpa only [Int.cast_id] using map_intCast (algebraMap ℤ DyadicRing) z)
      rw [hv, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← hz']
      ring
    have hx := int (2^n*z)
    rw [← scale, ← lower_scale_conj, map_mul, map_mul, map_inv] at hx
    have hy := congrArg (fun w ↦ φ (diagonal v) * w * (φ (diagonal v))⁻¹) hx
    simpa [mul_assoc] using hy
  refine ⟨allLower, fun t ↦ ?_⟩
  have neg : -((m : DyadicRing)*t) = m*(-t) := by ring
  rw [← lower_conj_upper, neg, map_mul, map_mul, allLower, map_inv, mul_one, mul_inv_cancel]

end MathMiner.SAIR0034.Mennicke
