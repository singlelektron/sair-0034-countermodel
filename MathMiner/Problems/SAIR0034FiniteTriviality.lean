module

public import MathMiner.Problems.SAIR0034CentralExtension
public import MathMiner.Problems.SAIR0034Congruence
public import MathMiner.Problems.SAIR0034Modular
import Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace MathMiner.SAIR0034

/-- The odd-level presentation and the central-kernel consequence of the Schur
multiplier calculation bound the central element in every finite modular action. -/
theorem DyadicModularRelations.central_square_of_congruence
    {G : Type} [Group G] [Finite G] {J U A C : G} (h : DyadicModularRelations J U A C)
    (presentation : ∀ (m : ℕ), 1 < m → ∀ (hm : Odd m) (Q : Type) [Group Q],
      OddCongruencePresentation m hm Q)
    (comparison : ∀ (m : ℕ), 1 < m → Odd m → CentralKernelComparison (CongruenceGroup m)) :
    C ^ 2 = 1 := by
  let H := Subgroup.centralizer ({C} : Set G)
  let j : H := ⟨J, Subgroup.mem_centralizer_singleton_iff.mpr h.central_turn.symm⟩
  let u : H := ⟨U, Subgroup.mem_centralizer_singleton_iff.mpr h.central_shear.symm⟩
  let a : H := ⟨A, Subgroup.mem_centralizer_singleton_iff.mpr h.central_dilate.symm⟩
  let c : H := ⟨C, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl C)⟩
  have rel : DyadicModularRelations j u a c :=
    ⟨Subtype.ext h.turn_sq, Subtype.ext h.turn_shear_cube, Subtype.ext h.conjugate_shear,
      Subtype.ext h.dilate_turn_sq, Subtype.ext h.central_turn.eq, Subtype.ext h.central_shear.eq,
      Subtype.ext h.central_dilate.eq⟩
  let ρ := QuotientGroup.mk' (Subgroup.center H)
  have killed : ρ c = 1 := (QuotientGroup.eq_one_iff c).mpr <| Subgroup.mem_center_iff.mpr <|
    fun k ↦ Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp k.property).eq
  let m := orderOf u
  have hm : Odd m := rel.odd_shear_order
  by_cases small : m = 1
  · have hu : u = 1 := orderOf_eq_one_iff.mp small
    have hj : j ^ 2 = j ^ 3 := by
      simpa only [hu, mul_one] using rel.turn_sq.trans rel.turn_shear_cube.symm
    have trivial : j = 1 := mul_left_cancel (a := j ^ 2)
      ((pow_succ j 2).symm.trans (hj.symm.trans (mul_one _).symm))
    have hc : c = 1 := by simpa only [trivial, one_pow] using rel.turn_sq.symm
    exact congrArg Subtype.val (show c ^ 2 = 1 by rw [hc, one_pow])
  have large : 1 < m := by have : 0 < m := orderOf_pos u; omega
  obtain ⟨four, turnD, turnU, turnDU, dil⟩ := rel.projective_relators ρ killed
  have level : (ρ u) ^ m = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  obtain ⟨π, liftU, liftJ, liftD⟩ :=
    presentation m large hm (H ⧸ Subgroup.center H) (ρ u) (ρ j) ((ρ a)^2)
      four turnD turnU turnDU dil level
  have dilation : (a ^ 2)⁻¹ * u * a ^ 2 = u ^ 4 := calc
    (a ^ 2)⁻¹ * u * a ^ 2 = a⁻¹ * (a⁻¹ * u * a) * a := by simp [pow_two, mul_assoc]
    _ = a⁻¹ * u ^ 2 * a := by rw [rel.conjugate_shear]
    _ = (a⁻¹ * u * a) ^ 2 := by simp [pow_two, mul_assoc]
    _ = u ^ 4 := by rw [rel.conjugate_shear, ← pow_mul]
  have bounded : c ^ 2 = 1 := pullback_modular_square ρ π
    (QuotientGroup.mk'_surjective _) (by rw [QuotientGroup.ker_mk']) (comparison m large hm)
    j u (a^2) c (congruenceTurn m) (congruenceShear m) (congruenceDilation m hm)
    liftJ.symm liftU.symm ((map_pow ρ a 2).trans liftD.symm)
    (rel.turn_sq.trans rel.turn_shear_cube.symm) dilation (congruenceTurn_shear_cube m)
    (congruenceDilation_shear m hm) (congruenceTurn_pow_four m) rel.turn_sq
  exact congrArg Subtype.val bounded

/-- Every finite E13102 magma is subsingleton, assuming the two displayed
odd-modulus theorems about special linear groups. The carrier may be empty. -/
theorem finiteModel_subsingleton_of_congruence
    (presentation : ∀ (m : ℕ), 1 < m → ∀ (hm : Odd m) (Q : Type) [Group Q],
      OddCongruencePresentation m hm Q)
    (comparison : ∀ (m : ℕ), 1 < m → Odd m → CentralKernelComparison (CongruenceGroup m))
    {M : Type} [Finite M] (p : M → M → M) (law : Law13102 p) : Subsingleton M :=
  finiteModel_subsingleton_of_modular_bound
    (fun _ _ _ _ _ _ _ h ↦ h.central_square_of_congruence presentation comparison) p law

end MathMiner.SAIR0034
