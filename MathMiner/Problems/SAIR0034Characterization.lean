module

public import MathMiner.Problems.SAIR0034Finite
public import MathMiner.Problems.SAIR0034OrbitObstruction
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

public section

namespace MathMiner.SAIR0034

/-- A right alternative operation with the displayed crossed-inverse and square identities
generates an E13102 magma. This direction also applies to infinite carriers. -/
theorem law13102_of_crossedInverse {M : Type} (q : M → M → M) (b : M ≃ M)
    (cross : ∀ x y, q (q x y) (b x) = y)
    (rightAlt : ∀ y x, q (q y x) x = q y (q x x))
    (square : ∀ x, q (b x) (b x) = b.symm x) :
    Law13102 (fun x y ↦ q y (b x)) := by
  intro x y z
  change x = q (q y (b (q (q (q z (b x)) (b x)) (b z)))) (b y)
  rw [cross, rightAlt, square, cross, b.apply_symm_apply]

/-- A nonempty finite magma satisfies E13102 precisely when its operation is recovered
from a right alternative crossed-inverse loop whose right-inverse permutation has inverse
square equal to the loop squaring map. -/
theorem finiteModel_iff_crossedInverse {M : Type} [Finite M] [Nonempty M] (p : M → M → M) :
    Law13102 p ↔ ∃ (q : M → M → M) (o : M) (b : M ≃ M),
      (∀ x, q o x = x ∧ q x o = x) ∧
      (∀ x, Function.Bijective (q x) ∧ Function.Bijective (fun y ↦ q y x)) ∧
      (∀ x y, q (q x y) (b x) = y) ∧
      (∀ y x, q (q y x) x = q y (q x x)) ∧
      (∀ x, q (b x) (b x) = b.symm x) ∧
      p = fun x y ↦ q y (b x) := by
  constructor
  · intro law
    obtain ⟨q, o, b, unit, bij, undo, _, square, cross, alt, _⟩ := finiteModel_loop p law
    refine ⟨q, o, b, unit, bij, cross, fun y x ↦ (alt x y).2.symm, ?_, ?_⟩
    · intro x
      simpa only [b.symm_apply_apply] using square (b x)
    · funext x y
      obtain ⟨t, rfl⟩ := (bij x).1.surjective y
      exact (undo x t).trans (cross x t).symm
  · rintro ⟨q, _, b, _, _, cross, rightAlt, square, rfl⟩
    exact law13102_of_crossedInverse q b cross rightAlt square

/-- The common square is the unique fixed point of an odd power of the
right-inverse permutation whose order is a power of two. Consequently every nonempty
finite E13102 model has odd cardinality. -/
theorem finiteModel_odd_card {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (law : Law13102 p) : Odd (Nat.card M) := by
  classical
  let := Fintype.ofFinite M
  obtain ⟨e, diag, obstruction⟩ := finiteModel_orbit_obstruction p law
  obtain ⟨q, o, b, unit, _, cross, _, _, rfl⟩ := (finiteModel_iff_crossedInverse p).mp law
  have bo : b o = o := by simpa only [(unit o).1, (unit (b o)).1] using cross o o
  have eo : e = o := (diag o).symm.trans ((unit (b o)).1.trans bo)
  subst e
  have eqb : (fun v ↦ q o (b v)) = (b : M → M) := funext fun v ↦ (unit (b v)).1
  obtain ⟨k, m, ⟨j, hj⟩, horder⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos b).ne'
  have hpow : (b ^ m) ^ 2 ^ k = 1 := by
    rw [← pow_mul, Nat.mul_comm, ← horder, pow_orderOf_eq_one]
  have fixed : (b ^ m) o = o := by
    simpa only [Equiv.Perm.coe_pow, Function.IsFixedPt] using
      (show Function.IsFixedPt b o from bo).iterate m
  rw [Nat.card_eq_fintype_card]
  by_contra hn
  obtain ⟨x, hx, hxo⟩ := Equiv.Perm.exists_fixed_point_of_prime'
    (Nat.not_odd_iff_even.mp hn).two_dvd hpow fixed
  have forbid := (obstruction x hxo).2 j
  rw [eqb, ← hj] at forbid
  exact forbid (by simpa only [Equiv.Perm.coe_pow] using hx)

/-- On a finite E13102 magma, the consequent of SAIR 0034 holds exactly when
the carrier has at most one element. This includes the empty carrier. -/
theorem finiteModel_law12294_iff_subsingleton {M : Type} [Finite M]
    (p : M → M → M) (law : Law13102 p) : Law12294 p ↔ Subsingleton M := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    let : Nonempty M := ⟨x⟩
    obtain ⟨q, o, b, unit, _, cross, _, _, rfl⟩ := (finiteModel_iff_crossedInverse p).mp law
    have bo : b o = o := by simpa only [(unit o).1, (unit (b o)).1] using cross o o
    have constant (z : M) : o = b (b (b z)) := by
      simpa only [bo, (unit o).1, (unit _).1, (unit _).2] using h o o z
    exact b.injective (b.injective (b.injective ((constant x).symm.trans (constant y))))
  · intro h _ _ _
    exact h.allEq _ _

end MathMiner.SAIR0034
