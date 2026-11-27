module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith

public section

namespace MathMiner.SAIR0034

open Matrix
open scoped MatrixGroups Pointwise

/-- The lower elementary shear over the integers. -/
@[expose] def integerShear : SL(2, ℤ) := .mk !![1, 0; 1, 1] (by simp)

/-- The quarter turn with positive top-right entry. -/
@[expose] def integerTurn : SL(2, ℤ) := .mk !![0, 1; -1, 0] (by simp)

/-- The subgroup of scalar matrices of determinant one over the integers. -/
@[expose] def integerSigns : Subgroup SL(2, ℤ) where
  carrier := {g | g = 1 ∨ g = -1}
  one_mem' := Or.inl rfl
  inv_mem' := by rintro _ (rfl | rfl) <;> decide
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> decide

instance : integerSigns.Normal := by
  apply Subgroup.normal_of_le_center
  rintro g (rfl | rfl) <;> apply Subgroup.mem_center_iff.mpr <;> intro h
  · simp
  · apply Subtype.ext
    simp

/-- The projective integer modular group as the scalar quotient. -/
abbrev IntegerProjectiveGroup := SL(2, ℤ) ⧸ integerSigns

private abbrev project := QuotientGroup.mk' integerSigns

private theorem project_turn_sq : project integerTurn ^ 2 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (Or.inr (by decide))

private theorem project_rot_cube : project (integerTurn * integerShear) ^ 3 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (Or.inr (by decide))

private def cyclicMap {G : Type*} [Group G] {n : ℕ} [NeZero n] (x : G) (h : x ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun k := x ^ k.toAdd.val
  map_one' := by change x ^ (0 : ZMod n).val = 1; simp
  map_mul' a b := by
    change x ^ (a.toAdd + b.toAdd).val = x ^ a.toAdd.val * x ^ b.toAdd.val
    rw [ZMod.val_add, ← pow_add, ← pow_mod_orderOf,
      Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one h), pow_mod_orderOf]

/-- Two cyclic groups of orders two and three, indexed by the two Booleans. -/
abbrev integerCyclicFactor (i : Bool) := Multiplicative (ZMod (if i then 3 else 2))

private instance (i : Bool) : NeZero (if i then 3 else 2 : ℕ) := by cases i <;> exact ⟨by decide⟩

private def factorsMap {G : Type*} [Group G] (s r : G) (s2 : s ^ 2 = 1) (r3 : r ^ 3 = 1) :
    ∀ i, integerCyclicFactor i →* G
  | false => cyclicMap s s2
  | true => cyclicMap r r3

/-- The canonical map from the free product of the two cyclic factors. -/
def integerProjectiveEvaluation : Monoid.CoprodI integerCyclicFactor →* IntegerProjectiveGroup :=
  Monoid.CoprodI.lift (factorsMap _ _ project_turn_sq project_rot_cube)

private def cone (i : Bool) : Set IntegerProjectiveGroup :=
  {z | ∃ g : SL(2, ℤ), project g = z ∧
    (if i then g 0 0 * g 1 0 < 0 else 0 < g 0 0 * g 1 0)}

private theorem cone_nonempty (i : Bool) : (cone i).Nonempty := by
  cases i
  · exact ⟨_, integerShear, rfl, by decide⟩
  · exact ⟨_, integerTurn * integerShear, rfl, by decide⟩

private theorem cone_disjoint : Disjoint (cone false) (cone true) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨g, rfl, hg⟩ ⟨h, heq, hh⟩
  obtain ⟨k, hk, hk'⟩ := (QuotientGroup.mk'_eq_mk' _).mp heq
  rcases hk with rfl | rfl
  · simp at hk'
    subst g
    exact (not_lt_of_gt hg) hh
  · have hneg : ∀ i j, g i j = -h i j := by
      intro i j
      rw [← hk']
      change (h.val * (-1)) i j = _
      simp
    change 0 < g 0 0 * g 1 0 at hg
    change h 0 0 * h 1 0 < 0 at hh
    rw [hneg, hneg] at hg
    simpa using (not_lt_of_gt hg) (by simpa using hh)

private theorem turn_cone {g : SL(2, ℤ)} (hg : g 0 0 * g 1 0 < 0) :
    0 < (integerTurn * g) 0 0 * (integerTurn * g) 1 0 := by
  change 0 < (integerTurn.val * g.val) 0 0 * (integerTurn.val * g.val) 1 0
  simpa [integerTurn, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hg

private theorem rot_cone {g : SL(2, ℤ)} (hg : 0 < g 0 0 * g 1 0) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    ((integerTurn * integerShear) ^ k * g) 0 0 * ((integerTurn * integerShear) ^ k * g) 1 0 <
      0 := by
  have r : (integerTurn * integerShear).val = !![1, 1; -1, 0] := by decide
  have rr : ((integerTurn * integerShear)^2).val = !![0, 1; -1, -1] := by decide
  rcases hk with rfl | rfl
  · rw [pow_one]
    change (((integerTurn * integerShear).val * g.val) 0 0) *
      (((integerTurn * integerShear).val * g.val) 1 0) < 0
    simp [r, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith [sq_nonneg (g 0 0)]
  · change ((((integerTurn * integerShear)^2).val * g.val) 0 0) *
      ((((integerTurn * integerShear)^2).val * g.val) 1 0) < 0
    simp [rr, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith [sq_nonneg (g 1 0)]

/-- The two projective transformations play ping-pong on the sign of the slope of the
first column. Consequently no nonempty reduced free-product word is scalar. -/
theorem integerProjectiveEvaluation_injective : Function.Injective integerProjectiveEvaluation := by
  refine Monoid.CoprodI.lift_injective_of_ping_pong _ ?_ cone cone_nonempty ?_ ?_
  · right
    refine ⟨true, ?_⟩
    rw [Cardinal.mk_fintype]
    have hd : Fintype.card (integerCyclicFactor true) = 3 := by decide
    rw [hd]
    rfl
  · intro i j hij
    cases i <;> cases j <;>
      first | exact (hij rfl).elim | exact cone_disjoint | exact cone_disjoint.symm
  · intro i j hij k hk
    apply Set.smul_set_subset_iff.mpr
    rintro z ⟨g,rfl,hg⟩
    cases i <;> cases j
    · exact (hij rfl).elim
    · have k1 : k = Multiplicative.ofAdd (1 : ZMod 2) := by
        revert hk
        decide +revert
      subst k
      exact ⟨integerTurn * g, by change project _ = project integerTurn ^ 1 * project g; simp,
        turn_cone hg⟩
    · have kk : k.toAdd.val = 1 ∨ k.toAdd.val = 2 := by
        revert hk
        decide +revert
      exact ⟨(integerTurn * integerShear)^k.toAdd.val * g, by
        change project _ = project (integerTurn * integerShear) ^ k.toAdd.val * project g
        simp, rot_cone hg kk⟩
    · exact (hij rfl).elim

private abbrev intRot := integerTurn * integerShear

/-- The quarter turn and its product with the shear generate the integral group. -/
theorem integer_turn_rot_generators :
    Subgroup.closure ({integerTurn, integerTurn * integerShear} : Set SL(2, ℤ)) = ⊤ := by
  let K := Subgroup.closure ({integerTurn, intRot} : Set SL(2, ℤ))
  have s : integerTurn ∈ K := Subgroup.subset_closure (by simp)
  have r : intRot ∈ K := Subgroup.subset_closure (by simp)
  have a : integerShear ∈ K := by
    have := K.mul_mem (K.inv_mem s) r
    simpa only [intRot, inv_mul_cancel_left] using this
  apply top_unique
  rw [← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro g (rfl | hg)
  · exact (show integerTurn⁻¹ = ModularGroup.S by decide) ▸ K.inv_mem s
  · rcases hg with rfl
    exact (show integerTurn * integerShear⁻¹ * integerTurn⁻¹ = ModularGroup.T by decide) ▸
      K.mul_mem (K.mul_mem s (K.inv_mem a)) (K.inv_mem s)

private abbrev cTwo : integerCyclicFactor false := Multiplicative.ofAdd 1
private abbrev cThree : integerCyclicFactor true := Multiplicative.ofAdd 1

private theorem factorsMap_two {G : Type*} [Group G] {s r : G} (s2 : s ^ 2 = 1) (r3 : r ^ 3 = 1) :
    (factorsMap s r s2 r3 false) cTwo = s := pow_one s

private theorem factorsMap_three {G : Type*} [Group G] {s r : G} (s2 : s ^ 2 = 1) (r3 : r ^ 3 = 1) :
    (factorsMap s r s2 r3 true) cThree = r := pow_one r

private theorem eval_two : integerProjectiveEvaluation (.of cTwo) = project integerTurn :=
  (Monoid.CoprodI.lift_of _ _).trans (factorsMap_two ..)
private theorem eval_three : integerProjectiveEvaluation (.of cThree) = project intRot :=
  (Monoid.CoprodI.lift_of _ _).trans (factorsMap_three ..)

/-- The two finite cyclic factors generate the entire projective modular group. -/
theorem integerProjectiveEvaluation_surjective :
    Function.Surjective integerProjectiveEvaluation := by
  intro z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective integerSigns z
  have h : Subgroup.closure ({integerTurn, intRot} : Set SL(2, ℤ)) ≤
      integerProjectiveEvaluation.range.comap project := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | h)
    · exact ⟨_, eval_two⟩
    · rcases h with rfl
      exact ⟨_, eval_three⟩
  rw [integer_turn_rot_generators] at h
  exact h (Subgroup.mem_top g)

private theorem projective_lift {G : Type*} [Group G] (s r : G) (s2 : s ^ 2 = 1)
    (r3 : r ^ 3 = 1) : ∃ f : IntegerProjectiveGroup →* G,
      f (project integerTurn) = s ∧ f (project intRot) = r := by
  let e := MulEquiv.ofBijective integerProjectiveEvaluation
    ⟨integerProjectiveEvaluation_injective, integerProjectiveEvaluation_surjective⟩
  let f := Monoid.CoprodI.lift (factorsMap s r s2 r3)
  refine ⟨f.comp e.symm.toMonoidHom, ?_, ?_⟩
  · change f (e.symm (project integerTurn)) = s
    rw [← show e (.of cTwo) = _ from eval_two, e.symm_apply_apply]
    exact (Monoid.CoprodI.lift_of _ _).trans (factorsMap_two ..)
  · change f (e.symm (project intRot)) = r
    rw [← show e (.of cThree) = _ from eval_three, e.symm_apply_apply]
    exact (Monoid.CoprodI.lift_of _ _).trans (factorsMap_three ..)

private def involutionSubgroup {G : Type*} [Group G] (t : G) (square : t * t = 1) :
    Subgroup G where
  carrier := {g | g = 1 ∨ g = t}
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro _ (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_left square)
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [square]

private theorem integer_lift_central {G : Type*} [Group G] (s r : G)
    (s4 : s ^ 4 = 1) (cube : s ^ 2 = r ^ 3) (central : s ^ 2 ∈ Subgroup.center G) :
    ∃ f : SL(2, ℤ) →* G, f integerTurn = s ∧ f intRot = r := by
  -- In this quotient a pair with first coordinate one is trivial exactly when its
  -- second coordinate is one. This detects the central sign lost in the projective action.
  let t : SL(2, ℤ) × G := (-1, s ^ 2)
  have tsq : t * t = 1 := by
    apply Prod.ext
    · exact (by decide : (-1 : SL(2, ℤ)) * (-1) = 1)
    · change s ^ 2 * s ^ 2 = 1
      rw [← pow_add]; exact s4
  let N := involutionSubgroup t tsq
  have ncenter : N ≤ Subgroup.center (SL(2, ℤ) × G) := by
    rintro v (rfl | rfl) <;> apply Subgroup.mem_center_iff.mpr <;> intro u
    · simp
    · apply Prod.ext
      · change u.1 * (-1) = (-1) * u.1
        apply Subtype.ext
        simp
      · exact Subgroup.mem_center_iff.mp central u.2
  let : N.Normal := Subgroup.normal_of_le_center ncenter
  let bar := QuotientGroup.mk' N
  have b2 : (bar (integerTurn, s)) ^ 2 = 1 := by
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Or.inr (Prod.ext (by decide : integerTurn ^ 2 = -1) rfl)
  have r3 : (bar (intRot, r)) ^ 3 = 1 := by
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Or.inr (Prod.ext (by decide : intRot ^ 3 = -1) cube.symm)
  obtain ⟨h, hs, hr⟩ := projective_lift _ _ b2 r3
  let matrices (i : Bool) := if i then intRot else integerTurn
  let target (i : Bool) := if i then r else s
  let F := FreeGroup.lift matrices
  let K := FreeGroup.lift target
  have diagram : (h.comp project).comp F = bar.comp (F.prod K) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, MonoidHom.prod_apply, F, K, FreeGroup.lift_apply_of]
    cases i
    · exact hs
    · exact hr
  have surj : Function.Surjective F := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    suffices Set.range matrices = {integerTurn, intRot} by
      rw [this]; exact integer_turn_rot_generators
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i <;> simp [matrices]
    · rintro (rfl | hx)
      · exact ⟨false, rfl⟩
      · rcases hx with rfl
        exact ⟨true, rfl⟩
  have kernel : F.ker ≤ K.ker := by
    intro w hw
    change F w = 1 at hw
    have pair := DFunLike.congr_fun diagram w
    change h (project (F w)) = bar (F w, K w) at pair
    rw [hw, map_one, map_one] at pair
    have incl := (QuotientGroup.eq_one_iff _).mp pair.symm
    change (1, K w) = 1 ∨ (1, K w) = t at incl
    rcases incl with eq | eq
    · exact congrArg Prod.snd eq
    · have impossible : (1 : SL(2, ℤ)) = -1 := congrArg Prod.fst eq
      exact False.elim ((by decide : (1 : SL(2, ℤ)) ≠ -1) impossible)
  let f := F.liftOfSurjective surj ⟨K, kernel⟩
  have evaluated (i : Bool) : f (matrices i) = target i := by
    have heq : f (F (FreeGroup.of i)) = K (FreeGroup.of i) :=
      MonoidHom.liftOfRightInverse_comp_apply ..
    simpa [F,K] using heq
  exact ⟨f, evaluated false, evaluated true⟩

/-- The two relations of the integral modular group suffice to extend any assignment
of the lower shear and quarter turn to a group homomorphism. -/
theorem integerModular_lift {G : Type*} [Group G] (a b : G)
    (b4 : b ^ 4 = 1) (cubic : b ^ 2 = (b * a) ^ 3) :
    ∃ f : SL(2, ℤ) →* G, f integerShear = a ∧ f integerTurn = b := by
  let H := Subgroup.centralizer ({b ^ 2} : Set G)
  let s : H := ⟨b, Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl b).pow_right 2)⟩
  let r : H := ⟨b * a, Subgroup.mem_centralizer_singleton_iff.mpr
    (cubic ▸ (Commute.refl (b * a)).pow_right 3)⟩
  have z : s ^ 2 ∈ Subgroup.center H := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property).eq
  obtain ⟨f, hs, hr⟩ := integer_lift_central s r (Subtype.ext b4) (Subtype.ext cubic) z
  let g := H.subtype.comp f
  have gb : g integerTurn = b := congrArg Subtype.val hs
  have gr : g intRot = b * a := congrArg Subtype.val hr
  rw [intRot, map_mul, gb, mul_right_inj] at gr
  exact ⟨g,gr,gb⟩

/-- A homomorphism out of the integral modular group is determined by the two generators. -/
theorem integerModular_hom_ext {G : Type*} [Group G] {f g : SL(2, ℤ) →* G}
    (ha : f integerShear = g integerShear) (hb : f integerTurn = g integerTurn) : f = g := by
  apply MonoidHom.eq_of_eqOn_dense integer_turn_rot_generators
  rintro _ (rfl | h)
  · exact hb
  · rcases h with rfl
    rw [map_mul, map_mul, ha, hb]

end MathMiner.SAIR0034
