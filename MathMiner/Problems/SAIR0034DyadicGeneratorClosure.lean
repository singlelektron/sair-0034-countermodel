module

public import MathMiner.Problems.SAIR0034DyadicGenerators

public section

namespace MathMiner.SAIR0034

open Matrix DyadicTree
open scoped MatrixGroups

private theorem integer_range_le {V : Type*} [Group V] (f : SL(2, ℤ) →* V) (H : Subgroup V)
    (l : f integerShear ∈ H) (s : f integerTurn ∈ H) : f.range ≤ H := by
  have all : (⊤ : Subgroup SL(2, ℤ)) ≤ H.comap f := by
    rw [← integer_turn_rot_generators, Subgroup.closure_le]
    rintro x (rfl | hx)
    · exact s
    · rcases hx with rfl
      change f (integerTurn * integerShear) ∈ H
      rw [map_mul]
      exact H.mul_mem s l
  rintro _ ⟨x, rfl⟩
  exact all (Subgroup.mem_top x)

/-- The lower shear, quarter turn and dyadic dilation generate the dyadic modular group. -/
theorem dyadicGenerators :
    Subgroup.closure ({Mennicke.lower (1 : DyadicRing), dyadicTurn, Mennicke.diagonal Mennicke.twoUnit} :
      Set (Mennicke.SL DyadicRing)) = ⊤ := by
  let K := Subgroup.closure
    ({Mennicke.lower (1 : DyadicRing), dyadicTurn, Mennicke.diagonal Mennicke.twoUnit} :
      Set (Mennicke.SL DyadicRing))
  let H := K.map dyadicSLToRat
  have hl : integral integerShear ∈ H :=
    ⟨_, Subgroup.subset_closure (by simp), dyadicSLToRat_lower_one⟩
  have hs : integral integerTurn ∈ H :=
    ⟨_, Subgroup.subset_closure (by simp), dyadicSLToRat_turn⟩
  have hd : (integral integerTurn)⁻¹ * twisted integerTurn ∈ H :=
    ⟨_, Subgroup.subset_closure (by simp), dyadicSLToRat_dilation⟩
  have htl : twisted integerShear ∈ H := by
    rw [(twisted_eq_integral_iff _ (integerShear ^ 2)).mpr (by decide), map_pow]
    exact H.pow_mem hl _
  have hts : twisted integerTurn ∈ H := by
    simpa only [mul_inv_cancel_left] using H.mul_mem hs hd
  have hsub : dyadicSubgroup ≤ H :=
    sup_le (integer_range_le integral H hl hs) (integer_range_le twisted H htl hts)
  apply top_unique
  intro g _
  have hg : dyadicSLToRat g ∈ dyadicSubgroup := dyadicSLToRat_range ▸ ⟨g, rfl⟩
  obtain ⟨k, hk, eq⟩ := hsub hg
  exact dyadicSLToRat_injective eq ▸ hk

/-- Conjugating the lower shear by the dyadic dilation multiplies its parameter by four. -/
theorem dyadic_dilate_lower :
    (Mennicke.diagonal Mennicke.twoUnit)⁻¹ * Mennicke.lower (1 : DyadicRing) *
      Mennicke.diagonal Mennicke.twoUnit = Mennicke.lower 1 ^ 4 := by
  have scale (v : DyadicRingˣ) : (Mennicke.diagonal v)⁻¹ * Mennicke.lower 1 *
      Mennicke.diagonal v = Mennicke.lower ((v : DyadicRing)^2) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Mennicke.lower, Mennicke.diagonal, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, pow_two, mul_assoc, mul_comm]
  rw [scale, Mennicke.twoUnit_val]
  apply Subtype.ext
  norm_num [Mennicke.lower, pow_succ, Matrix.one_fin_two]

/-- The square of the quarter turn is the cube of its product with the lower shear. -/
theorem dyadic_turn_cube : dyadicTurn ^ 2 = (dyadicTurn * Mennicke.lower (1 : DyadicRing)) ^ 3 := by
  apply dyadicSLToRat_injective
  simp only [map_pow, map_mul, dyadicSLToRat_turn, dyadicSLToRat_lower_one]
  rw [← map_pow, ← map_mul, ← map_pow]
  exact congrArg integral (show integerTurn ^ 2 = (integerTurn * integerShear)^3 by decide)

end MathMiner.SAIR0034
