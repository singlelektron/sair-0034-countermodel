module

public import Lean

@[expose] public section

/-!
# A countermodel for SAIR Stage 2 research problem 0034

The operation is Bruno Le Floch's rational model of Equation 13102, announced on
November 9, 2025. The fixed external problem and the judge replay are documented
in the repository README.
-/

namespace MathMiner.SAIR0034

/-- The antecedent and consequent use the same binary operation throughout. -/
def Law13102 {G : Type} (m : G → G → G) : Prop :=
  ∀ x y z, x = m y (m (m z (m x (m x z))) y)

def Law12294 {G : Type} (m : G → G → G) : Prop :=
  ∀ x y z, x = m y (m (m (m z y) x) (m x y))

/-- Le Floch's operation. The formulas agree on the boundaries of the regions. -/
def diamond (x y : Rat) : Rat :=
  if 0 ≤ y ∧ y ≤ x then (y - x) / 2
  else if y ≤ 0 ∧ 0 ≤ x then y - x / 2
  else y - x

private def b (x : Rat) := if x ≤ 0 then -x else -x / 2
private def q (x : Rat) := if x ≤ 0 then -2 * x else -x

private theorem cancel_one (x y : Rat) : diamond y (diamond x y) = b x := by
  unfold diamond b
  grind

private theorem cancel_two (x y : Rat) : diamond y (diamond x (diamond x y)) = q x := by
  unfold diamond q
  grind

private theorem b_q (x : Rat) : b (q x) = x := by
  unfold b q
  grind

theorem satisfies : Law13102 diamond := by
  intro x y z
  rw [cancel_two, cancel_one, b_q]

/-- The right side of Equation 12294 at (0, 0, 1). -/
theorem witness_value :
    diamond 0 (diamond (diamond (diamond 1 0) 0) (diamond 0 0)) = -1 / 4 := by
  unfold diamond
  grind

theorem violates : ¬ Law12294 diamond := by
  intro h
  have bad := h 0 0 1
  rw [witness_value] at bad
  grind

theorem solution : ∃ (G : Type) (m : G → G → G), Law13102 m ∧ ¬ Law12294 m :=
  ⟨Rat, diamond, satisfies, violates⟩

end MathMiner.SAIR0034
