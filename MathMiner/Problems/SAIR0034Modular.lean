module

public import MathMiner.Problems.SAIR0034Finite
public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

public section

namespace MathMiner.SAIR0034

/-- The relations among the quarter turn, shear, dilation, and central element acting
on ordered pairs from a finite E13102 model. Products act from right to left. -/
structure DyadicModularRelations {G : Type*} [Group G] (J U A C : G) : Prop where
  turn_sq : J ^ 2 = C
  turn_shear_cube : (J * U) ^ 3 = C
  conjugate_shear : A⁻¹ * U * A = U ^ 2
  dilate_turn_sq : (A * J) ^ 2 = C⁻¹
  central_turn : Commute C J
  central_shear : Commute C U
  central_dilate : Commute C A

/-- Conjugacy to its square forces the shear to have odd order in a finite group. -/
theorem DyadicModularRelations.odd_shear_order {G : Type*} [Group G] [Finite G]
    {J U A C : G} (h : DyadicModularRelations J U A C) : Odd (orderOf U) := by
  have sem : SemiconjBy A⁻¹ U (U ^ 2) := calc
    A⁻¹ * U = (A⁻¹ * U * A) * A⁻¹ := by group
    _ = U ^ 2 * A⁻¹ := by rw [h.conjugate_shear]
  have orders := SemiconjBy.orderOf_eq _ sem
  by_contra hn
  have hd : 2 ∣ orderOf U := (Nat.not_odd_iff_even.mp hn).two_dvd
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) hd] at orders
  have := orderOf_pos U
  omega

/-- After killing the central element, the images of the shear, quarter turn, and
squared dilation satisfy Nyberg-Brodda's presentation (3) of SL₂(ℤ[1/2]). -/
theorem DyadicModularRelations.projective_relators {G Q : Type*} [Group G] [Group Q]
    {J U A C : G} (h : DyadicModularRelations J U A C) (f : G →* Q) (killed : f C = 1) :
    let s := f J
    let l := f U
    let t := (f A) ^ 2
    s ^ 4 = 1 ∧ s ^ 2 = (s * t) ^ 2 ∧ s ^ 2 = (s * l) ^ 3 ∧
      s ^ 2 = (s * t * l ^ 2) ^ 3 ∧ t⁻¹ * l * t = l ^ 4 := by
  let s := f J
  let l := f U
  let a := f A
  change s ^ 4 = 1 ∧ s ^ 2 = (s * a ^ 2) ^ 2 ∧ s ^ 2 = (s * l) ^ 3 ∧
    s ^ 2 = (s * a ^ 2 * l ^ 2) ^ 3 ∧ (a ^ 2)⁻¹ * l * a ^ 2 = l ^ 4
  have s2 : s ^ 2 = 1 := by simpa [s, killed] using congrArg f h.turn_sq
  have sl3 : (s * l) ^ 3 = 1 := by
    simpa [s, l, killed] using congrArg f h.turn_shear_cube
  have as2 : (a * s) ^ 2 = 1 := by
    simpa [a, s, killed] using congrArg f h.dilate_turn_sq
  have shear : a⁻¹ * l * a = l ^ 2 := by
    simpa [a, l] using congrArg f h.conjugate_shear
  have turn : a * s * a = s := by
    apply mul_right_cancel (b := s)
    calc
      a * s * a * s = (a * s) ^ 2 := by simp [pow_two, mul_assoc]
      _ = 1 := as2
      _ = s * s := by simpa [pow_two] using s2.symm
  have st : s * a ^ 2 = a⁻¹ * s * a := calc
    s * a ^ 2 = a⁻¹ * (a * s * a) * a := by simp [pow_two, mul_assoc]
    _ = a⁻¹ * s * a := by rw [turn]
  have stl : s * a ^ 2 * l ^ 2 = a⁻¹ * (s * l) * a := by
    rw [st, ← shear]
    group
  have conj (v : Q) (n : ℕ) : (a⁻¹ * v * a) ^ n = a⁻¹ * v ^ n * a := by
    simpa only [inv_inv] using (conj_pow (a := a⁻¹) (b := v) (i := n))
  refine ⟨?_, ?_, s2.trans sl3.symm, ?_, ?_⟩
  · calc
      s ^ 4 = (s ^ 2) ^ 2 := (pow_mul s 2 2)
      _ = 1 := by simp [s2]
  · rw [st, conj, s2]
    simp
  · rw [stl, conj, sl3, s2]
    simp
  · calc
      (a ^ 2)⁻¹ * l * a ^ 2 = a⁻¹ * (a⁻¹ * l * a) * a := by simp [pow_two, mul_assoc]
      _ = a⁻¹ * l ^ 2 * a := by rw [shear]
      _ = (a⁻¹ * l * a) ^ 2 := (conj l 2).symm
      _ = l ^ 4 := by rw [shear, ← pow_mul]

/-- The modular action with its two coordinatewise dilations exhibited explicitly. -/
theorem loop_modular_action_explicit {M : Type} (q : M → M → M) (e : M) (B : M ≃ M)
    (unit : ∀ x, q e x = x ∧ q x e = x) (latin : ∀ x, Function.Bijective (q x))
    (autom : ∀ x y, B (q x y) = q (B x) (B y))
    (square : ∀ x, q x x = B.symm (B.symm x))
    (cross : ∀ x y, q (q x y) (B x) = y)
    (alt : ∀ x y, q (q x x) y = q x (q x y)) :
    ∃ (J U A C : Equiv.Perm (M × M)), DyadicModularRelations J U A C ∧
      (∀ x y, A (x,y) = (B.symm (B.symm x), y)) ∧
      (∀ x y, ((C ^ 2)⁻¹ : Equiv.Perm (M × M)) (x,y) =
        (B.symm (B.symm x), B.symm (B.symm y))) ∧
      (C ^ 2 = 1 → Subsingleton M) := by
  classical
  let θ : Equiv.Perm M := B.symm * B.symm
  let J : Equiv.Perm (M × M) := (Equiv.prodComm M M).trans ((Equiv.refl M).prodCongr B)
  let L (x : M) : Equiv.Perm M := Equiv.ofBijective (q x) (latin x)
  let U : Equiv.Perm (M × M) := Equiv.prodCongrRight L
  let A : Equiv.Perm (M × M) := θ.prodCongr (Equiv.refl M)
  let C : Equiv.Perm (M × M) := B.prodCongr B
  refine ⟨J, U, A, C, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  · apply Equiv.ext
    rintro ⟨x, y⟩
    rfl
  · apply Equiv.ext
    rintro ⟨x, y⟩
    change (q (q (q x y) (B x)) (B (q x y)), B (q (q x y) (B x))) = (B x, B y)
    rw [cross x y, ← cross (q x y) (B x), cross x y]
  · apply Equiv.ext
    rintro ⟨x, y⟩
    change (B (B (B.symm (B.symm x))), q (B.symm (B.symm x)) y) = (x, q x (q x y))
    rw [B.apply_symm_apply, B.apply_symm_apply, ← square, alt x y]
  · apply Equiv.ext
    rintro ⟨x, y⟩
    change (B.symm (B.symm (B x)), B (B.symm (B.symm y))) = (B.symm x, B.symm y)
    rw [B.symm_apply_apply, B.apply_symm_apply]
  · apply Equiv.ext
    rintro ⟨x, y⟩
    rfl
  · apply Equiv.ext
    rintro ⟨x, y⟩
    change (B x, B (q x y)) = (B x, q (B x) (B y))
    rw [autom]
  · apply Equiv.ext
    rintro ⟨x, y⟩
    change (B (B.symm (B.symm x)), B y) = (B.symm (B.symm (B x)), B y)
    rw [B.apply_symm_apply, B.symm_apply_apply]
  · intro hc
    have inv (x : M) : B.symm (B.symm x) = x := by
      have h := congrArg (fun f : Equiv.Perm (M × M) ↦ (f (B.symm (B.symm x), e)).1) hc
      change B (B (B.symm (B.symm x))) = B.symm (B.symm x) at h
      simpa using h.symm
    have fixed (x : M) : x = e :=
      (latin x).1 ((square x).trans ((inv x).trans (unit x).2.symm))
    exact ⟨fun x y ↦ (fixed x).trans (fixed y).symm⟩

/-- The four relations hold in a finite permutation group. If its central element squares
to the identity, the original model is trivial. -/
theorem finiteModel_modular_action {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (law : Law13102 p) :
    ∃ (J U A C : Equiv.Perm (M × M)),
      DyadicModularRelations J U A C ∧ (C ^ 2 = 1 → Subsingleton M) := by
  obtain ⟨q, e, B, unit, latin, _, autom, square, cross, alt, _⟩ := finiteModel_loop p law
  obtain ⟨J, U, A, C, rel, _, _, h⟩ := loop_modular_action_explicit q e B unit
    (fun x ↦ (latin x).1) autom square cross (fun x y ↦ (alt x y).1)
  exact ⟨J, U, A, C, rel, h⟩

/-- A finite-group bound on the central element in this presentation would settle
the finite-model question for E13102. The bound is an explicit hypothesis. -/
theorem finiteModel_subsingleton_of_modular_bound
    (bound : ∀ (G : Type) [Group G] [Finite G] (J U A C : G),
      DyadicModularRelations J U A C → C ^ 2 = 1)
    {M : Type} [Finite M] (p : M → M → M) (law : Law13102 p) : Subsingleton M := by
  cases isEmpty_or_nonempty M with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨J, U, A, C, rels, collapse⟩ := finiteModel_modular_action p law
    exact collapse (bound _ J U A C rels)

end MathMiner.SAIR0034
