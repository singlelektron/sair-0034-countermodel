module

public import MathMiner.Problems.SAIR0034DyadicGeneratorClosure
public import MathMiner.Problems.SAIR0034RelativeCenter
public import MathMiner.Problems.SAIR0034MennickeDilation
public import MathMiner.Problems.SAIR0034LevelShears

public section

namespace MathMiner.SAIR0034

/-- At odd levels coprime to three, killing the level shear makes the entire
congruence kernel central in the image of a dyadic representation. -/
theorem dyadic_reduction_central {Q : Type*} [Group Q] (m : ℕ) (hm : Odd m)
    (cop : m.Coprime 3) (φ : Mennicke.SL DyadicRing →* Q)
    (level : φ (Mennicke.lower 1) ^ m = 1)
    (z : Mennicke.SL DyadicRing) (hz : z ∈ (dyadicGroupReduction m hm).ker)
    (w : Mennicke.SL DyadicRing) : Commute (φ z) (φ w) := by
  obtain ⟨lo, up⟩ := Mennicke.levelShears_of_power φ m level
  exact (centralizes_level_kernel φ (dyadicGroupReduction m hm) _ _ _ dyadicGenerators
    dyadic_dilate_lower dyadic_turn_cube level cop
    (Mennicke.dilation_centralizes_kernel φ m hm lo up) z w hz).symm

end MathMiner.SAIR0034
