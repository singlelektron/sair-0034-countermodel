module

public import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace MathMiner.SAIR0034

/-- The modular relation and conjugation by a fourth-power dilation force the
lift of the modular generator into the commutator subgroup. -/
theorem modularLift_mem_commutator {G : Type*} [Group G] (j u d : G)
    (modular : j ^ 2 = (j * u) ^ 3) (dilation : d⁻¹ * u * d = u ^ 4) :
    j ∈ commutator G := by
  let f : G →* Group.Abelianization G := Group.Abelianization.of
  have hu : f u = f u ^ 4 := by
    simpa only [map_mul, map_inv, map_pow, mul_right_comm (f d)⁻¹ (f u) (f d),
      inv_mul_cancel, one_mul] using congrArg f dilation
  have hu3 : f u ^ 3 = 1 := by
    apply mul_right_cancel (b := f u)
    rw [← pow_succ, one_mul]
    exact hu.symm
  have hj : f j ^ 2 = f j ^ 3 := by
    simpa only [map_pow, map_mul, mul_pow, hu3, mul_one] using congrArg f modular
  rw [← Group.Abelianization.ker_of]
  change f j = 1
  apply mul_left_cancel (a := f j ^ 2)
  rw [mul_one, ← pow_succ]
  exact hj.symm

/-- For a projection injective on its commutator subgroup, fourth-power triviality
of the projected modular generator lifts back to the group. -/
theorem modularLift_fourth_power {G H : Type*} [Group G] [Group H]
    (π : G →* H) (compare : π.ker ⊓ commutator G = ⊥) (j u d : G)
    (modular : j ^ 2 = (j * u) ^ 3) (dilation : d⁻¹ * u * d = u ^ 4)
    (proj : (π j) ^ 4 = 1) : j ^ 4 = 1 := by
  have hcomm := modularLift_mem_commutator j u d modular dilation
  have hmem : j ^ 4 ∈ π.ker ⊓ commutator G :=
    ⟨MonoidHom.mem_ker.mpr ((map_pow π j 4).trans proj), (commutator G).pow_mem hcomm 4⟩
  rwa [compare, Subgroup.mem_bot] at hmem

universe u

/-- The conclusion of the homology five-term exact sequence when the second
integral homology of the base group vanishes. -/
@[expose] def CentralKernelComparison (L : Type u) [Group L] : Prop :=
  ∀ {E : Type u} [Group E] (π : E →* L), Function.Surjective π →
    π.ker ≤ Subgroup.center E → π.ker ⊓ commutator E = ⊥

/-- Injectivity of a kernel's map into the abelianization is precisely enough
to kill its intersection with the commutator subgroup. -/
theorem kernel_inter_commutator_of_injOn {E L : Type*} [Group E] [Group L]
    (π : E →* L) (inj : Set.InjOn (Group.Abelianization.of : E →* _)
      (π.ker : Set E)) : π.ker ⊓ commutator E = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply inj ha.1 π.ker.one_mem
  rw [map_one]
  have hc : a ∈ commutator E := ha.2
  rwa [← Group.Abelianization.ker_of, MonoidHom.mem_ker] at hc

variable {H L Q : Type u} [Group H] [Group L] [Group Q]

/-- The fiber product of two homomorphisms as a subgroup of the direct product. -/
@[expose] def modularPullback (ρ : H →* Q) (σ : L →* Q) : Subgroup (H × L) where
  carrier := {z | ρ z.1 = σ z.2}
  one_mem' := (map_one ρ).trans (map_one σ).symm
  mul_mem' ha hb := (map_mul ρ _ _).trans ((congrArg₂ _ ha hb).trans (map_mul σ _ _).symm)
  inv_mem' ha := (map_inv ρ _).trans ((congrArg Inv.inv ha).trans (map_inv σ _).symm)

/-- The projection of the fiber product onto its second coordinate. -/
@[expose] def modularPullback_snd (ρ : H →* Q) (σ : L →* Q) : modularPullback ρ σ →* L :=
  (MonoidHom.snd H L).comp (modularPullback ρ σ).subtype

theorem modularPullback_snd_surjective (ρ : H →* Q) (σ : L →* Q)
    (sur : Function.Surjective ρ) : Function.Surjective (modularPullback_snd ρ σ) := by
  intro z
  obtain ⟨h, hh⟩ := sur (σ z)
  exact ⟨⟨(h, z), hh⟩, rfl⟩

theorem modularPullback_snd_kernel_central (ρ : H →* Q) (σ : L →* Q)
    (central : ρ.ker ≤ Subgroup.center H) :
    (modularPullback_snd ρ σ).ker ≤ Subgroup.center (modularPullback ρ σ) := by
  intro a ha
  have ident : a.val.2 = 1 := ha
  have aker : a.val.1 ∈ ρ.ker :=
    a.property.trans ((congrArg σ ident).trans (map_one σ))
  apply Subgroup.mem_center_iff.mpr
  intro z
  apply Subtype.ext
  apply Prod.ext
  · exact Subgroup.mem_center_iff.mp (central aker) z.val.1
  · change z.val.2 * a.val.2 = a.val.2 * z.val.2
    rw [ident, mul_one, one_mul]

/-- Pulling a central extension back along a map from `L` transfers fourth-power
triviality to the first coordinate of a modular lift. The only hypothesis
about the homology of `L` is the explicitly supplied kernel comparison. -/
theorem pullback_modular_square (ρ : H →* Q) (σ : L →* Q)
    (sur : Function.Surjective ρ) (central : ρ.ker ≤ Subgroup.center H)
    (compare : CentralKernelComparison L) (J U D C : H) (s l t : L)
    (liftJ : ρ J = σ s) (liftU : ρ U = σ l) (liftD : ρ D = σ t)
    (relH : J^2 = (J*U)^3) (dilH : D⁻¹*U*D = U^4)
    (relL : s^2 = (s*l)^3) (dilL : t⁻¹*l*t = l^4) (s4 : s^4 = 1)
    (squareJ : J^2 = C) : C^2 = 1 := by
  let E := modularPullback ρ σ
  let j : E := ⟨(J,s), liftJ⟩
  let u : E := ⟨(U,l), liftU⟩
  let d : E := ⟨(D,t), liftD⟩
  have modular : j^2 = (j*u)^3 := Subtype.ext (Prod.ext relH relL)
  have dilation : d⁻¹*u*d = u^4 := Subtype.ext (Prod.ext dilH dilL)
  let π := modularPullback_snd ρ σ
  have hk := compare π (modularPullback_snd_surjective ρ σ sur)
    (modularPullback_snd_kernel_central ρ σ central)
  have j4 := modularLift_fourth_power π hk j u d modular dilation s4
  have first : J^4 = 1 := congrArg (fun z : E ↦ z.val.1) j4
  rw [← squareJ, ← pow_mul]
  exact first

end MathMiner.SAIR0034
