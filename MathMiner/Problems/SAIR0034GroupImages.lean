module

public import MathMiner.Problems.SAIR0034Finite
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

public section

namespace MathMiner.SAIR0034

/-- A multiplicative map from the associated loop to any group has trivial image.
The square and right-inverse identities already suffice for this conclusion. -/
theorem trivial_group_image {M G : Type*} [Group G] (q : M → M → M) (e : M) (b : M ≃ M)
    (unit : q e e = e) (rightInv : ∀ x, q x (b x) = e)
    (square : ∀ x, q x x = b.symm (b.symm x))
    (f : M → G) (map : ∀ x y, f (q x y) = f x * f y) (x : M) : f x = 1 := by
  have one : f e = 1 := by
    have h := map e e
    rw [unit] at h
    exact (mul_left_cancel (show f e * f e = f e * 1 by simpa using h.symm))
  have inv (y : M) : f (b y) = (f y)⁻¹ := by
    apply mul_left_cancel (a := f y)
    rw [← map, rightInv, one, mul_inv_cancel]
  have twice (y : M) : f (b (b y)) = f y := by rw [inv, inv, inv_inv]
  have h := twice (b.symm (b.symm x))
  simp only [b.apply_symm_apply] at h
  apply mul_left_cancel (a := f x)
  rw [← map, square, ← h, mul_one]

/-- No nontrivial finite E13102 operation is isotopic to the multiplication of a group,
including a nonabelian group. The three coordinate bijections may be chosen independently. -/
theorem finiteModel_group_isotope_subsingleton {M : Type} [Finite M] [Nonempty M]
    {G : Type*} [Group G] (p : M → M → M) (law : Law13102 p)
    (a d c : M ≃ G) (isotope : ∀ x y, c (p x y) = a x * d y) : Subsingleton M := by
  obtain ⟨q, e, b, unit, latin, undo, _, square, cross, _, _⟩ := finiteModel_loop p law
  have recover (x y : M) : p x y = q y (b x) := by
    obtain ⟨z, rfl⟩ := (latin x).1.surjective y
    exact (undo x z).trans (cross x z).symm
  have product (x y : M) : c (q x y) = a (b.symm y) * d x := by
    simpa only [recover, b.apply_symm_apply] using isotope (b.symm y) x
  have l (y : M) : c y = a (b.symm y) * d e := (congrArg c (unit y).1).symm.trans (product e y)
  have r (x : M) : c x = a (b.symm e) * d x := (congrArg c (unit x).2).symm.trans (product x e)
  let f (x : M) := (c x)⁻¹ * c e
  have map (x y : M) : f (q x y) = f x * f y := by
    change (c (q x y))⁻¹ * c e = ((c x)⁻¹ * c e) * ((c y)⁻¹ * c e)
    rw [product, r x, l y, l e]
    group
  have trivial (x : M) := trivial_group_image q e b (unit e).1
    (fun y ↦ by simpa only [(unit y).2] using cross y e) square f map x
  have unique (x : M) : x = e := c.injective (by
    have h : (c x)⁻¹ * c e = 1 := trivial x
    exact inv_mul_eq_one.mp h)
  exact ⟨fun x y ↦ (unique x).trans (unique y).symm⟩

end MathMiner.SAIR0034
