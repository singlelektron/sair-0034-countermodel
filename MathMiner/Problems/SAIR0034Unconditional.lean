module

public import MathMiner.Problems.SAIR0034DyadicEndgame
public import MathMiner.Problems.SAIR0034DyadicReductionCenter
public import MathMiner.Problems.SAIR0034DyadicRepresentation

public section

namespace MathMiner.SAIR0034

/-- Every finite magma satisfying E13102 satisfies E2. The hypothesis displays
the original three-variable identity and the carrier can belong to any universe. -/
theorem finiteModel_subsingleton {M : Type u} [Finite M] (p : M → M → M)
    (law : ∀ x y z, x = p y (p (p z (p x (p x z))) y)) : Subsingleton M := by
  classical
  let _ := Fintype.ofFinite M
  let f := Fintype.equivFin M
  let q (x y : Fin (Fintype.card M)) := f (p (f.symm x) (f.symm y))
  have law' : Law13102 q := by
    intro x y z
    simpa only [q, f.symm_apply_apply, f.apply_symm_apply] using
      congrArg f (law (f.symm x) (f.symm y) (f.symm z))
  have result := finiteModel_subsingleton_of_relative_center
    (Mennicke.lower 1) dyadicTurn (Mennicke.diagonal Mennicke.twoUnit)
    dyadicGroupReduction (fun m hm _ ↦ dyadic_reduce_surjective m hm)
    dyadic_reduce_lower dyadic_reduce_turn dyadic_reduce_dilation
    (fun h ρ killed ↦ exists_dyadic_modular_hom h ρ killed)
    (fun m hm _ cop φ level ↦ dyadic_reduction_central m hm cop φ level) q law'
  exact ⟨fun x y ↦ f.injective (result.allEq (f x) (f y))⟩

/-- Every finite magma satisfying E33273 satisfies E2, by reversing the operation.
The explicit dual corollary follows the AI-assisted independent audit by
raunak2007 in https://github.com/teorth/equational_theories/issues/1533#issuecomment-7243891295.
This adaptation is AI-generated. -/
theorem finiteModel_dual_subsingleton {M : Type u} [Finite M] (p : M → M → M)
    (law : ∀ x y z, x = p (p y (p (p (p z x) x) z)) y) : Subsingleton M :=
  finiteModel_subsingleton (fun u v => p v u) law

end MathMiner.SAIR0034
