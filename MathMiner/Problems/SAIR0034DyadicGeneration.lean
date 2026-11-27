module

public import MathMiner.Problems.SAIR0034DyadicTree
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

public section

namespace MathMiner.SAIR0034

open Matrix
open scoped MatrixGroups

/-- The canonical embedding of the binary localization of the integers in the rationals. -/
noncomputable def dyadicToRat : Localization.Away (2 : ℤ) →+* ℚ :=
  Localization.awayLift (Int.castRingHom ℚ) 2 (by norm_num)

theorem dyadicToRat_injective : Function.Injective dyadicToRat := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (2 : ℤ))]
  intro x y
  refine ⟨congrArg dyadicToRat, fun h ↦ ?_⟩
  have eq : x = y := by simpa only [eq_intCast, map_intCast, Int.cast_inj] using h
  rw [eq]

/-- The dyadic special linear group viewed as rational matrices. -/
noncomputable abbrev dyadicSLToRat : SL(2, Localization.Away (2 : ℤ)) →* SL(2, ℚ) :=
  SpecialLinearGroup.map dyadicToRat

@[simp] theorem dyadicSLToRat_apply (g : SL(2, Localization.Away (2 : ℤ))) (i j : Fin 2) :
    (dyadicSLToRat g) i j = dyadicToRat (g i j) := rfl

theorem dyadicSLToRat_injective : Function.Injective dyadicSLToRat := by
  intro g h eq
  exact SpecialLinearGroup.ext _ _ fun i j ↦ dyadicToRat_injective <|
    congrArg (fun (v : SL(2, ℚ)) ↦ v i j) eq

namespace DyadicTree

private abbrev R := Localization.Away (2 : ℤ)

private def upper {K : Type*} [CommRing K] (b : K) : SL(2, K) := .mk !![1,b;0,1] (by simp)
private def lower {K : Type*} [CommRing K] (b : K) : SL(2, K) := .mk !![1,0;b,1] (by simp)
private def quarter {K : Type*} [CommRing K] : SL(2, K) := .mk !![0,-1;1,0] (by simp)

private theorem belongs_integral (g : SL(2, ℤ)) : integral g ∈ dyadicSubgroup :=
  (le_sup_left : integral.range ≤ dyadicSubgroup) ⟨g, rfl⟩

private theorem belongs_twisted (g : SL(2, ℤ)) : twisted g ∈ dyadicSubgroup :=
  (le_sup_right : twisted.range ≤ dyadicSubgroup) ⟨g, rfl⟩

private def dilate : SL(2, ℚ) := .mk !![2,0;0,1/2] (by norm_num)

private theorem dilate_mem : dilate ∈ dyadicSubgroup := by
  have formula : dilate = integral (quarter : SL(2, ℤ))⁻¹ * twisted quarter := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [dilate, integral, twisted_coe, quarter, Matrix.mul_apply, Fin.sum_univ_two,
        SpecialLinearGroup.SL2_inv_expl]
  rw [formula]
  exact dyadicSubgroup.mul_mem (belongs_integral _) (belongs_twisted _)

private theorem upper_div_four {q : ℚ} (hq : upper q ∈ dyadicSubgroup) :
    upper (q/4) ∈ dyadicSubgroup := by
  have formula : upper (q/4) = dilate⁻¹ * upper q * dilate := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [dilate, upper, Matrix.mul_apply, Fin.sum_univ_two,
        SpecialLinearGroup.SL2_inv_expl]
    ring
  rw [formula]
  exact dyadicSubgroup.mul_mem (dyadicSubgroup.mul_mem (dyadicSubgroup.inv_mem dilate_mem) hq)
    dilate_mem

private theorem upper_mem (v : R) : upper (dyadicToRat v) ∈ dyadicSubgroup := by
  obtain ⟨k, a, hk⟩ := IsLocalization.Away.surj (2 : ℤ) v
  have value : dyadicToRat v * 2 ^ k = (a : ℚ) := by
    simpa only [map_mul, map_pow, map_intCast, Int.cast_ofNat, eq_intCast, map_ofNat] using
      congrArg dyadicToRat hk
  have all (n : ℕ) (z : ℤ) : upper ((z : ℚ) / 4^n) ∈ dyadicSubgroup := by
    induction n with
    | zero =>
      simp only [pow_zero, div_one]
      have eq : upper (z : ℚ) = integral (upper z) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [upper, integral]
      rw [eq]
      exact belongs_integral _
    | succ n ih => simpa only [pow_succ, div_mul_eq_div_div] using upper_div_four (ih)
  have heq : dyadicToRat v = (((2 : ℤ)^k * a : ℤ) : ℚ) / 4^k := by
    apply (eq_div_iff (by positivity : (4 : ℚ)^k ≠ 0)).2
    push_cast
    rw [show (4 : ℚ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, ← mul_assoc, value, mul_comm]
  rw [heq]
  exact all k _

private theorem lower_mem (v : R) : lower (dyadicToRat v) ∈ dyadicSubgroup := by
  let t := integral (quarter : SL(2, ℤ))
  have formula : lower (dyadicToRat v) = t * upper (dyadicToRat (-v)) * t⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [t, integral, quarter, upper, lower, Matrix.mul_apply, Fin.sum_univ_two,
        SpecialLinearGroup.SL2_inv_expl]
  rw [formula]
  exact dyadicSubgroup.mul_mem (dyadicSubgroup.mul_mem (belongs_integral _) (upper_mem _))
    (dyadicSubgroup.inv_mem (belongs_integral _))

private theorem eliminate (g : SL(2, ℚ)) :
    ∃ k : SL(2, ℤ), (integral k * g) 1 0 = 0 := by
  by_cases hc : g 1 0 = 0
  · exact ⟨1, by simpa using hc⟩
  let t := g 0 0 / g 1 0
  obtain ⟨k, h₀, h₁⟩ := t.isCoprime_num_den.symm.neg_right.exists_SL2_row 1
  refine ⟨k, ?_⟩
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  change (k 1 0 : ℚ) * g 0 0 + (k 1 1 : ℚ) * g 1 0 = 0
  have ratio : (t.num : ℚ) * g 1 0 = g 0 0 * t.den := by
    have e : (t.num : ℚ) / (t.den : ℚ) = g 0 0 / g 1 0 := t.num_div_den
    exact (div_eq_div_iff (by exact_mod_cast t.den_ne_zero) hc).mp e
  rw [h₀, h₁, Int.cast_neg, Int.cast_natCast]
  linear_combination -ratio

private theorem range_of_entries (g : SL(2, ℚ))
    (h : ∀ i j, g i j ∈ dyadicToRat.range) : g ∈ dyadicSLToRat.range := by
  choose f eq using h
  let F : Matrix (Fin 2) (Fin 2) R := Matrix.of f
  have matrix : dyadicToRat.mapMatrix F = g.val := Matrix.ext fun i j ↦ eq i j
  have det : F.det = 1 := dyadicToRat_injective <| by
    rw [dyadicToRat.map_det, matrix, g.det_coe, map_one]
  exact ⟨.mk F det, Subtype.ext matrix⟩

private theorem integral_in_range (k : SL(2, ℤ)) : integral k ∈ dyadicSLToRat.range := by
  apply range_of_entries
  exact fun i j ↦ ⟨(k i j : R), map_intCast dyadicToRat _⟩

private theorem triangular_mem (g : SL(2, ℚ)) (source : g ∈ dyadicSLToRat.range)
    (zero : g 1 0 = 0) : g ∈ dyadicSubgroup := by
  obtain ⟨h, rfl⟩ := source
  let g := dyadicSLToRat h
  let a := h 0 0
  let b := h 0 1
  let d := h 1 1
  have ad : dyadicToRat a * dyadicToRat d = 1 := by
    have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hd
    change g 1 0 = 0 at zero
    rw [zero, mul_zero, sub_zero] at hd
    exact hd
  have quarter_mem : (quarter : SL(2, ℚ)) ∈ dyadicSubgroup := by
    have eq : (quarter : SL(2, ℚ)) = integral (quarter : SL(2, ℤ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [integral, quarter]
    rw [eq]
    exact belongs_integral _
  have fact : g = upper (dyadicToRat a) * lower (dyadicToRat (-d)) *
      upper (dyadicToRat a) * quarter * upper (dyadicToRat (d*b)) := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, upper, lower, quarter,
        map_mul, map_neg] <;>
      first | change dyadicToRat a = _ | change dyadicToRat b = _ | change dyadicToRat d = _ |
        change g 1 0 = _
    all_goals try rw [zero]
    all_goals grind
  change g ∈ dyadicSubgroup
  rw [fact]
  exact dyadicSubgroup.mul_mem (dyadicSubgroup.mul_mem
    (dyadicSubgroup.mul_mem (dyadicSubgroup.mul_mem (upper_mem _) (lower_mem _)) (upper_mem _))
    quarter_mem) (upper_mem _)

private theorem image_le : dyadicSLToRat.range ≤ dyadicSubgroup := by
  intro g hg
  obtain ⟨k, zero⟩ := eliminate g
  exact (dyadicSubgroup.mul_mem_cancel_left (belongs_integral k)).mp <|
    triangular_mem _ (dyadicSLToRat.range.mul_mem (integral_in_range k) hg) zero

private theorem twisted_in_range (k : SL(2, ℤ)) : twisted k ∈ dyadicSLToRat.range := by
  let half := IsLocalization.Away.invSelf (S := R) (2 : ℤ)
  have hhalf : dyadicToRat half = 1 / 2 := by
    have hh := congrArg dyadicToRat (IsLocalization.Away.mul_invSelf (S := R) (2 : ℤ))
    have : (2 : ℚ) * dyadicToRat half = 1 := by
      simpa only [half, map_mul, eq_intCast, map_intCast, Int.cast_ofNat, map_ofNat, map_one] using hh
    linarith
  apply range_of_entries
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨(k 0 0 : R), map_intCast _ _⟩
  · refine ⟨(k 0 1 : R) * half, ?_⟩
    change dyadicToRat _ = (k 0 1 : ℚ) / 2
    rw [map_mul, map_intCast, hhalf]; ring
  · refine ⟨2 * (k 1 0 : R), ?_⟩
    change dyadicToRat _ = 2 * (k 1 0 : ℚ)
    rw [map_mul, map_ofNat, map_intCast]
  · exact ⟨(k 1 1 : R), map_intCast _ _⟩

end DyadicTree

/-- The rational image of the dyadic modular group is generated by the two
adjacent integral matrix groups. -/
theorem dyadicSLToRat_range : dyadicSLToRat.range = DyadicTree.dyadicSubgroup := by
  apply le_antisymm DyadicTree.image_le
  apply sup_le
  · rintro _ ⟨k, rfl⟩
    exact DyadicTree.integral_in_range k
  · rintro _ ⟨k, rfl⟩
    exact DyadicTree.twisted_in_range k

/-- Identifies matrices over the localized ring with the subgroup generated
by the two copies inside the rational special linear group. -/
@[expose] noncomputable def dyadicSLToSubgroup : SL(2, Localization.Away (2 : ℤ)) ≃* DyadicTree.dyadicSubgroup :=
  (MonoidHom.ofInjective dyadicSLToRat_injective).trans (MulEquiv.subgroupCongr dyadicSLToRat_range)

@[simp] theorem dyadicSLToSubgroup_apply (g : SL(2, Localization.Away (2 : ℤ))) :
    (dyadicSLToSubgroup g : SL(2, ℚ)) = dyadicSLToRat g := by
  simp [dyadicSLToSubgroup, MonoidHom.ofInjective_apply]

end MathMiner.SAIR0034
