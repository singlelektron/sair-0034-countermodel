module

public import MathMiner.Problems.SAIR0034Finite
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic

public section

namespace MathMiner.SAIR0034

/-- In the left-division loop of a finite E13102 model, squaring conjugates every
left translation to its square. All left translations have odd order. For every point on
every translation cycle, its return after `2^j - 1` steps detects precisely whether
the index of the translation returns after `j` squarings. -/
theorem finiteModel_translation_obstruction {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (law : Law13102 p) :
    ∃ (e : M) (L : M → Equiv.Perm M) (θ : Equiv.Perm M),
      (∀ x y, p x (L x y) = y) ∧ (∀ x, L x e = x) ∧ (∀ x, θ x = L x x) ∧
      (∀ x, SemiconjBy θ (L x) (L x ^ 2)) ∧
      (∀ x (j : ℕ), L ((θ ^ j) x) = L x ^ (2 ^ j)) ∧
      (∀ x, Odd (orderOf (L x))) ∧ (∀ x y, L x y = y ↔ x = e) ∧
      (∀ x y (j : ℕ), (θ ^ j) x = x ↔ (L x ^ (2 ^ j - 1)) y = y) := by
  obtain ⟨q, e, b, unit, latin, recover, autom, square, _, alt, _⟩ := finiteModel_loop p law
  let L (x : M) : Equiv.Perm M := Equiv.ofBijective (q x) (latin x).1
  let θ : Equiv.Perm M := b.symm * b.symm
  have hθ (x : M) : θ x = q x x := (square x).symm
  have symm_map (x y : M) : b.symm (q x y) = q (b.symm x) (b.symm y) := by
    apply b.injective
    simp [autom]
  have map (x y : M) : θ (q x y) = q (θ x) (θ y) := by
    change b.symm (b.symm (q x y)) = _
    rw [symm_map, symm_map]
    rfl
  have step (x : M) : L (θ x) = L x ^ 2 := by
    ext y
    change q (θ x) y = q x (q x y)
    rw [hθ, (alt x y).1]
  have conj (x : M) : SemiconjBy θ (L x) (L x ^ 2) := by
    rw [← step]
    ext y
    exact map x y
  have tower (x : M) (j : ℕ) : L ((θ ^ j) x) = L x ^ (2 ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' θ, Equiv.Perm.mul_apply, step, ih, ← pow_mul, Nat.pow_succ]
  refine ⟨e, L, θ, recover, fun x ↦ (unit x).2, hθ, conj, tower, ?_, ?_, ?_⟩
  · intro x
    have h := SemiconjBy.orderOf_eq θ (conj x)
    by_contra hn
    have hd : 2 ∣ orderOf (L x) := (Nat.not_odd_iff_even.mp hn).two_dvd
    rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) hd] at h
    have := orderOf_pos (L x)
    omega
  · intro x y
    constructor
    · intro h
      exact (latin y).2.1 (h.trans (unit y).1.symm)
    · rintro rfl
      exact (unit y).1
  · intro x y j
    have add : 2 ^ j - 1 + 1 = 2 ^ j := by
      have := Nat.two_pow_pos j
      omega
    have eval : (L x) ((L x ^ (2 ^ j - 1)) y) = (L ((θ ^ j) x)) y := by
      rw [tower]
      conv_rhs => rw [← add, pow_succ']
      rfl
    constructor
    · intro h
      apply (L x).injective
      rw [eval, h]
    · intro h
      apply (latin y).2.1
      exact (eval.symm.trans (congrArg (L x) h))

/-- Every cycle length of a particular left translation gives the same multiplicative order
of two. It is exactly the length of the squaring orbit of the row index. -/
theorem finiteModel_translation_cycle_order {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (law : Law13102 p) :
    ∃ (L : M → Equiv.Perm M) (θ : Equiv.Perm M),
      (∀ x y, p x (L x y) = y) ∧ (∀ x, θ x = L x x) ∧
      ∀ x y, Function.minimalPeriod θ x =
        orderOf (2 : ZMod (Function.minimalPeriod (L x) y)) := by
  obtain ⟨_, L, θ, recover, _, hθ, _, _, _, _, returns⟩ :=
    finiteModel_translation_obstruction p law
  refine ⟨L, θ, recover, hθ, fun x y ↦ ?_⟩
  apply eq_of_forall_dvd
  intro j
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, orderOf_dvd_iff_pow_eq_one]
  have hr : Function.IsPeriodicPt θ j x ↔ Function.IsPeriodicPt (L x) (2 ^ j - 1) y := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
      using returns x y j
  rw [hr, Function.isPeriodicPt_iff_minimalPeriod_dvd, ← Nat.modEq_iff_dvd' (Nat.two_pow_pos j),
    ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

end MathMiner.SAIR0034
