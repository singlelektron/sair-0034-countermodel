module

public import MathMiner.Problems.SAIR0034DyadicPrimitive

public section

namespace MathMiner.SAIR0034.Mennicke

private theorem two_isUnit : IsUnit (2 : DyadicRing) := by
  simpa using (IsLocalization.Away.algebraMap_isUnit (S := DyadicRing) (2 : ℤ))

noncomputable def twoUnit : DyadicRingˣ := two_isUnit.unit

@[simp] theorem twoUnit_val : (twoUnit : DyadicRing) = 2 := two_isUnit.unit_spec

end MathMiner.SAIR0034.Mennicke
