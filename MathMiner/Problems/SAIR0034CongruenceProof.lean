module

public import MathMiner.Problems.SAIR0034Congruence
public import MathMiner.Problems.SAIR0034CentralExtension
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.Tactic.LinearCombination

public section

namespace MathMiner.SAIR0034

open Matrix

/-- Over a finite commutative ring, a multiple of the second entry of a unimodular
column can be added to the first to obtain a unit. -/
private theorem unit_pivot {R : Type*} [CommRing R] [Finite R] (a c : R) (h : IsCoprime a c) :
    ∃ z : R, IsUnit (a + z * c) := by
  obtain ⟨i, j, hij, period⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ ↦ a ^ n) (fun _ ↦ Set.mem_univ _)
  refine ⟨1 - a ^ (j - i), ?_⟩
  by_contra hn
  obtain ⟨I, hI, hzero⟩ := exists_max_ideal_of_mem_nonunits hn
  let f := Ideal.Quotient.mk I
  have vanish : f (a + (1 - a ^ (j - i)) * c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hzero
  rw [map_add, map_mul, map_sub, map_one, map_pow] at vanish
  by_cases ha : f a = 0
  · have hc : f c = 0 := by simpa [ha, Nat.sub_ne_zero_of_lt hij] using vanish
    obtain ⟨r, s, hrs⟩ := h
    have bad := congrArg f hrs
    simp [map_add, map_mul, ha, hc] at bad
  · have period' : f a ^ i = f a ^ i * f a ^ (j-i) := by
      simpa only [map_pow, ← pow_add, Nat.add_sub_of_le hij.le] using congrArg f period
    have one : f a ^ (j-i) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero i ha)
      simpa only [mul_one] using period'.symm
    exact ha (by simpa [one] using vanish)

private def lower {m : ℕ} (x : ZMod m) : CongruenceGroup m :=
  .mk !![1, 0; x, 1] (by simp)

private def upper {m : ℕ} (x : ZMod m) : CongruenceGroup m :=
  .mk !![1, x; 0, 1] (by simp)

private def diagonalUnit {m : ℕ} (u : (ZMod m)ˣ) : CongruenceGroup m :=
  .mk !![(u : ZMod m), 0; 0, (↑u⁻¹ : ZMod m)] (by simp)

private theorem unit_diagonal_word {m : ℕ} (u : (ZMod m)ˣ) :
    diagonalUnit u = upper (u : ZMod m) * lower (-(↑u⁻¹ : ZMod m)) *
      upper (u : ZMod m) * (congruenceTurn m)⁻¹ := by
  apply Subtype.ext
  simp [diagonalUnit, upper, lower, congruenceTurn, Matrix.adjugate_fin_two]

private theorem unit_pivot_factorization {m : ℕ} (g : CongruenceGroup m)
    (u : (ZMod m)ˣ) (hu : (u : ZMod m) = g 0 0) :
    g = lower (g 1 0 * (↑u⁻¹ : ZMod m)) * diagonalUnit u * upper ((↑u⁻¹ : ZMod m) * g 0 1) := by
  have hd := Matrix.det_fin_two g.val
  rw [g.det_coe] at hd
  change 1 = g 0 0 * g 1 1 - g 0 1 * g 1 0 at hd
  have last : g 1 1 = g 1 0 * (↑u⁻¹ : ZMod m) * g 0 1 + ↑u⁻¹ := by
    calc
      g 1 1 = (↑u⁻¹ : ZMod m) * (↑u * g 1 1) := by simp
      _ = _ := by
        rw [hu]
        linear_combination (↑u⁻¹ : ZMod m) * hd.symm
  apply Subtype.ext
  rw [Matrix.eta_fin_two g.val]
  simp [lower, upper, diagonalUnit, mul_assoc, ← hu, last]

/-- At every positive level, the lower shear and quarter turn generate all of the
special linear group. Gaussian elimination here also works when neither initial entry
of the first column is a unit modulo the level. -/
theorem congruenceGroup_generators (m : ℕ) [NeZero m] :
    Subgroup.closure ({congruenceShear m, congruenceTurn m} : Set (CongruenceGroup m)) = ⊤ := by
  let K := Subgroup.closure ({congruenceShear m, congruenceTurn m} : Set (CongruenceGroup m))
  have hs : congruenceShear m ∈ K := Subgroup.subset_closure (by simp)
  have hj : congruenceTurn m ∈ K := Subgroup.subset_closure (by simp)
  have lo (x : ZMod m) : lower x ∈ K := by
    have hpow : congruenceShear m ^ x.val = lower x := by
      apply Subtype.ext
      change _ = !![1, 0; x, 1]
      simpa only [ZMod.natCast_zmod_val] using congruenceShear_pow m x.val
    exact hpow ▸ K.pow_mem hs _
  have up (x : ZMod m) : upper x ∈ K := by
    have heq : (congruenceTurn m)⁻¹ * lower (-x) * congruenceTurn m = upper x := by
      apply Subtype.ext
      simp [congruenceTurn, lower, upper, Matrix.adjugate_fin_two]
    exact heq ▸ K.mul_mem (K.mul_mem (K.inv_mem hj) (lo _)) hj
  have di (u : (ZMod m)ˣ) : diagonalUnit u ∈ K := by
    rw [unit_diagonal_word]
    exact K.mul_mem (K.mul_mem (K.mul_mem (up _) (lo _)) (up _)) (K.inv_mem hj)
  apply top_unique
  intro g _
  obtain ⟨z, hp⟩ := unit_pivot (g 0 0) (g 1 0) (g.isCoprime_col 0)
  let g' := upper z * g
  have at00 : g' 0 0 = g 0 0 + z * g 1 0 := by
    change (upper z * g).val 0 0 = _
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨u, hu⟩ := hp
  have hg' : g' ∈ K := by
    rw [unit_pivot_factorization g' u (hu.trans at00.symm)]
    exact K.mul_mem (K.mul_mem (lo _) (di _)) (up _)
  exact (K.mul_mem_cancel_left (up z)).mp hg'

/-- The six relator words of Behr and Mennicke's (2.4), indexed by the congruence
level. The indices 0, 1, and 2 denote the shear, quarter turn, and dilation. -/
@[expose] def oddLevelRelators (m : ℕ) : Set (FreeGroup (Fin 3)) :=
  let a := FreeGroup.of (0 : Fin 3)
  let b := FreeGroup.of (1 : Fin 3)
  let d := FreeGroup.of (2 : Fin 3)
  {b ^ 4, b ^ 2 * ((b * d) ^ 2)⁻¹, b ^ 2 * ((b * a) ^ 3)⁻¹,
    b ^ 2 * ((b * d * a ^ 2) ^ 3)⁻¹, d⁻¹ * a * d * (a ^ 4)⁻¹, a ^ m}

private theorem eval_relators {G : Type*} [Group G] (m : ℕ) (a b d : G)
    (b4 : b ^ 4 = 1) (bt : b ^ 2 = (b * d) ^ 2) (ba : b ^ 2 = (b * a) ^ 3)
    (bda : b ^ 2 = (b * d * a ^ 2) ^ 3) (da : d⁻¹ * a * d = a ^ 4) (am : a ^ m = 1) :
    ∀ w ∈ oddLevelRelators m, FreeGroup.lift ![a, b, d] w = 1 := by
  intro w hw
  simp only [oddLevelRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [b4, ← bt, ← ba, ← bda, da, am]

/-- The natural evaluation from the explicitly presented group to determinant-one
matrices. Surjectivity is proved below by elimination over the finite residue ring. -/
noncomputable def oddLevelEvaluation (m : ℕ) (hm : Odd m) :
    PresentedGroup (oddLevelRelators m) →* CongruenceGroup m :=
  PresentedGroup.toGroup (eval_relators m _ _ _ (congruenceTurn_pow_four m)
    (congruenceTurn_dilation_sq m hm) (congruenceTurn_shear_cube m)
    (congruenceTurn_dilation_shear_cube m hm) (congruenceDilation_shear m hm)
    (by simpa only [congruenceShear_order m] using pow_orderOf_eq_one (congruenceShear m)))

private theorem oddLevelEvaluation_of (m : ℕ) (hm : Odd m) (i : Fin 3) :
    oddLevelEvaluation m hm (.of i) =
      ![congruenceShear m, congruenceTurn m, congruenceDilation m hm] i :=
  PresentedGroup.toGroup.of _

theorem oddLevelEvaluation_surjective (m : ℕ) (hm : Odd m) :
    Function.Surjective (oddLevelEvaluation m hm) := by
  have : NeZero m := ⟨by obtain ⟨k, rfl⟩ := hm; omega⟩
  apply MonoidHom.range_eq_top.mp
  rw [eq_top_iff, ← congruenceGroup_generators m, Subgroup.closure_le]
  intro x hx
  rcases hx with (rfl | hx)
  · exact ⟨.of 0, oddLevelEvaluation_of m hm 0⟩
  · rcases hx with rfl
    exact ⟨.of 1, oddLevelEvaluation_of m hm 1⟩

/-- Injectivity of the single concrete presentation map at level `m` suffices for
the presentation's universal property in every target group. -/
theorem oddCongruencePresentation_of_injective (m : ℕ) (hm : Odd m)
    (hinj : Function.Injective (oddLevelEvaluation m hm)) (G : Type*) [Group G] :
    OddCongruencePresentation m hm G := by
  intro a b d b4 bt ba bda da am
  let e := MulEquiv.ofBijective (oddLevelEvaluation m hm)
    ⟨hinj, oddLevelEvaluation_surjective m hm⟩
  let f := PresentedGroup.toGroup (eval_relators m a b d b4 bt ba bda da am)
  refine ⟨f.comp e.symm.toMonoidHom, ?_, ?_, ?_⟩
  · change f (e.symm (congruenceShear m)) = _
    rw [← show e (.of 0) = congruenceShear m from oddLevelEvaluation_of m hm 0,
      e.symm_apply_apply]
    exact PresentedGroup.toGroup.of _
  · change f (e.symm (congruenceTurn m)) = _
    rw [← show e (.of 1) = congruenceTurn m from oddLevelEvaluation_of m hm 1,
      e.symm_apply_apply]
    exact PresentedGroup.toGroup.of _
  · change f (e.symm (congruenceDilation m hm)) = _
    rw [← show e (.of 2) = congruenceDilation m hm from oddLevelEvaluation_of m hm 2,
      e.symm_apply_apply]
    exact PresentedGroup.toGroup.of _

/-- The exponent of the lower shear in the abelian quotient of the level-three group.
For nonzero entries of the field of three elements, inversion fixes both units. -/
private def digit (a b c d : ZMod 3) : ZMod 3 := if a = 0 then -d*c else (c-b)*a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem digit_mul (a b c d e f g h : ZMod 3)
    (ha : a*d - b*c = 1) (hb : e*h - f*g = 1) :
    digit (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) =
      digit a b c d + digit e f g h := by decide +revert
private def char3 : CongruenceGroup 3 →* Multiplicative (ZMod 3) where
  toFun x := .ofAdd (digit (x 0 0) (x 0 1) (x 1 0) (x 1 1))
  map_one' := by decide
  map_mul' := by
    intro x y
    apply congrArg Multiplicative.ofAdd
    have hx := (Matrix.det_fin_two x.val).symm.trans x.det_coe
    have hy := (Matrix.det_fin_two y.val).symm.trans y.det_coe
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      (digit_mul _ _ _ _ _ _ _ _ hx hy)



private def threePow {G : Type*} [Group G] (a : G) (ha : a ^ 3 = 1) :
    Multiplicative (ZMod 3) →* G :=
  AddMonoidHom.toMultiplicativeLeft <| ZMod.lift 3
    ⟨zmultiplesHom (Additive G) (Additive.ofMul a), by
      change a ^ (3 : ℤ) = 1
      simpa using ha⟩

private theorem threePow_one {G : Type*} [Group G] (a : G) (ha : a ^ 3 = 1) :
    threePow a ha (Multiplicative.ofAdd (1 : ZMod 3)) = a := by
  change Additive.toMul ((ZMod.lift 3 _) ((1 : ℤ) : ZMod 3)) = a
  rw [ZMod.lift_coe]
  change a ^ (1 : ℤ) = a
  simp

private theorem char_reduction (m : ℕ) (hm : Odd m) (h3 : 3 ∣ m) :
    ∃ f : CongruenceGroup m →* Multiplicative (ZMod 3),
      f (congruenceShear m) = Multiplicative.ofAdd 1 ∧
      f (congruenceTurn m) = 1 ∧ f (congruenceDilation m hm) = 1 := by
  let red : CongruenceGroup m →* CongruenceGroup 3 :=
    Matrix.SpecialLinearGroup.map (ZMod.castHom h3 (ZMod 3))
  refine ⟨char3.comp red, ?_, ?_, ?_⟩
  all_goals apply Multiplicative.toAdd.injective
  all_goals
    simp [char3, digit, red, congruenceShear, congruenceTurn, congruenceDilation,
      Matrix.SpecialLinearGroup.map, ZMod.cast_one h3]

/-- All odd-level presentation maps into abelian groups exist unconditionally. -/
theorem oddCongruencePresentation_abelian (m : ℕ) (hm : Odd m)
    (G : Type*) [CommGroup G] : OddCongruencePresentation m hm G := by
  intro a b d _ hbd hba hbda hda ham
  have ha4 : a = a ^ 4 := by simpa [mul_right_comm] using hda
  have ha3 : a ^ 3 = 1 := by
    apply mul_right_cancel (b := a)
    rw [← pow_succ, one_mul]
    exact ha4.symm
  have hb1 : b = 1 := by
    have h : b ^ 2 = b ^ 3 := by simpa only [mul_pow, ha3, mul_one] using hba
    apply mul_left_cancel (a := b ^ 2)
    rw [mul_one, ← pow_succ]
    exact h.symm
  subst b
  have hd2 : d ^ 2 = 1 := by simpa using hbd.symm
  have ha23 : (a ^ 2) ^ 3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ha3, one_pow]
  have hd3 : d ^ 3 = 1 := by simpa [mul_pow, ha23] using hbda.symm
  have hd1 : d = 1 := by simpa using (pow_gcd_eq_one.mpr ⟨hd2, hd3⟩)
  subst d
  by_cases h3 : 3 ∣ m
  · obtain ⟨f, f_l, f_s, f_t⟩ := char_reduction m hm h3
    exact ⟨(threePow a ha3).comp f, by simpa [f_l] using threePow_one a ha3,
      by simp [f_s], by simp [f_t]⟩
  · have hcop := Nat.prime_three.coprime_iff_not_dvd.mpr h3
    have ha := pow_gcd_eq_one.mpr ⟨ha3,ham⟩
    rw [hcop.gcd_eq_one, pow_one] at ha
    exact ⟨1, ha.symm, rfl, rfl⟩


/-- No element of the kernel of the concrete presentation map survives in the
abelianization of the presented group. -/
theorem oddLevelEvaluation_ker_le_commutator (m : ℕ) (hm : Odd m) :
    (oddLevelEvaluation m hm).ker ≤ commutator (PresentedGroup (oddLevelRelators m)) := by
  let P := PresentedGroup (oddLevelRelators m)
  let ab : P →* Group.Abelianization P := Group.Abelianization.of
  let f := ab.comp (PresentedGroup.mk (oddLevelRelators m))
  have h : ∀ w ∈ oddLevelRelators m, f w = 1 := fun w hw ↦ by
    change ab (PresentedGroup.mk _ _) = 1
    rw [PresentedGroup.one_of_mem hw, map_one]
  simp only [oddLevelRelators, Set.forall_mem_insert, Set.forall_mem_singleton, map_pow,
    map_mul, map_inv, mul_inv_eq_one] at h
  obtain ⟨π, hl, hs, ht⟩ := oddCongruencePresentation_abelian m hm (Group.Abelianization P)
    _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have eqn : π.comp (oddLevelEvaluation m hm) = ab := by
    apply PresentedGroup.ext
    intro i
    fin_cases i <;> simp only [MonoidHom.comp_apply, oddLevelEvaluation_of]
    · exact hl
    · exact hs
    · exact ht
  intro x hx
  rw [← Group.Abelianization.ker_of]
  change ab x = 1
  rw [← eqn, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]

/-- In the presence of the same Schur-multiplier input used by the endgame,
the only additional arithmetic assertion required for injectivity is centrality
of the congruence kernel. -/
theorem oddLevelEvaluation_injective_of_central (m : ℕ) (hm : Odd m)
    (compare : CentralKernelComparison (CongruenceGroup m))
    (central : (oddLevelEvaluation m hm).ker ≤ Subgroup.center _) :
    Function.Injective (oddLevelEvaluation m hm) := by
  apply (oddLevelEvaluation m hm).ker_eq_bot_iff.mp
  have h := compare (oddLevelEvaluation m hm) (oddLevelEvaluation_surjective m hm) central
  rwa [inf_eq_left.mpr (oddLevelEvaluation_ker_le_commutator m hm)] at h

/-- At levels coprime to three, Mennicke's single-dilation centralizer assertion
already implies that the whole kernel of the abstract evaluation is central.
This implication uses only the six defining group relations. -/
theorem oddLevelEvaluation_ker_central_of_dilation (m : ℕ) (hm : Odd m)
    (h3 : Nat.Coprime 3 m)
    (dil : PresentedGroup.of (rels := oddLevelRelators m) (2 : Fin 3) ∈
      Subgroup.centralizer ((oddLevelEvaluation m hm).ker : Set _)) :
    (oddLevelEvaluation m hm).ker ≤ Subgroup.center _ := by
  let P := PresentedGroup (oddLevelRelators m)
  let Z : Subgroup P := Subgroup.centralizer ((oddLevelEvaluation m hm).ker : Set P)
  have : Z.Normal := Subgroup.normal_centralizer
  let q := QuotientGroup.mk' Z
  let f := q.comp (PresentedGroup.mk (oddLevelRelators m))
  have h : ∀ w ∈ oddLevelRelators m, f w = 1 := fun w hw ↦ by
    change q (PresentedGroup.mk _ _) = 1
    rw [PresentedGroup.one_of_mem hw, map_one]
  simp only [oddLevelRelators, Set.forall_mem_insert, Set.forall_mem_singleton, map_pow,
    map_mul, map_inv, mul_inv_eq_one] at h
  have d : f (FreeGroup.of 2) = 1 := (QuotientGroup.eq_one_iff _).mpr dil
  have ha4 : f (FreeGroup.of 0) = f (FreeGroup.of 0) ^ 4 := by
    simpa only [d, inv_one, one_mul, mul_one] using h.2.2.2.2.1
  have ha3 : f (FreeGroup.of 0) ^ 3 = 1 := by
    apply mul_right_cancel (b := f (FreeGroup.of 0))
    rw [← pow_succ, one_mul]
    exact ha4.symm
  have a : f (FreeGroup.of 0) = 1 := by
    simpa only [h3.gcd_eq_one, pow_one] using pow_gcd_eq_one.mpr ⟨ha3,h.2.2.2.2.2⟩
  have b : f (FreeGroup.of 1) = 1 := by
    have hb : f (FreeGroup.of 1) ^ 2 = f (FreeGroup.of 1) ^ 3 := by
      simpa only [a, mul_one] using h.2.2.1
    apply mul_left_cancel (a := f (FreeGroup.of 1) ^ 2)
    rw [← pow_succ, mul_one]
    exact hb.symm
  apply Subgroup.centralizer_eq_top_iff_subset.mp
  apply top_unique
  intro x _
  apply PresentedGroup.generated_by _ Z _ x
  intro i
  apply (QuotientGroup.eq_one_iff _).mp
  fin_cases i
  · exact a
  · exact b
  · exact d

end MathMiner.SAIR0034
