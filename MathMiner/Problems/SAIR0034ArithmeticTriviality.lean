module

public import MathMiner.Problems.SAIR0034CongruenceProof
public import MathMiner.Problems.SAIR0034CongruenceSylow
public import MathMiner.Problems.SAIR0034Transfer

public section

namespace MathMiner.SAIR0034

/-- The injectivity assertion in the odd-level presentation of Behr and Mennicke
implies that every finite E13102 model has at most one element. The evaluation
map sends the three specified generators to the shear, turn and dilation
matrices in SL₂(ℤ/mℤ). -/
theorem finiteModel_subsingleton_of_oddLevelEvaluation_injective
    (injectivity : ∀ (m : ℕ), 1 < m → ∀ hm : Odd m, Function.Injective (oddLevelEvaluation m hm))
    {M : Type} [Finite M] (p : M → M → M) (law : Law13102 p) : Subsingleton M := by
  apply finiteModel_subsingleton_of_congruence_sylow ?_ ?_ p law
  · intro m large odd Q group
    exact oddCongruencePresentation_of_injective m odd (injectivity m large odd) Q
  · intro m r prime large _ oddPrime coprime
    exact primeToLevelSylowLifts_of_not_dvd m r large oddPrime coprime

end MathMiner.SAIR0034
