module

public import MathMiner.Problems.SAIR0034DoubleCentral
public import MathMiner.Problems.SAIR0034Transfer

public section

namespace MathMiner.SAIR0034

/-- A finite graph of two homomorphisms replaces an infinite dyadic source. Centrality of
the image of the reduction kernel, rather than its triviality, suffices for transfer. -/
theorem graphPullback_modular_not_dvd {H D Q L : Type} [Group H] [Group D] [Group Q] [Group L]
    [Finite H] [Finite L] {m r : ℕ} [Fact r.Prime] (cop : m.Coprime 3)
    (ρ : H →* Q) (sur : Function.Surjective ρ) (central : ρ.ker ≤ Subgroup.center H)
    (φ : D →* Q) (red : D →* L) (onto : Function.Surjective red)
    (kernel : ∀ z ∈ red.ker, ∀ w, Commute (φ z) (φ w))
    (perfect : commutator L = ⊤)
    (lifts : ∀ {X : Type} [Group X] [Finite X] (π : X →* L), Function.Surjective π →
      π.ker ≤ Subgroup.center X → ∃ P : Sylow r L, IsMulCommutative ((P : Subgroup L).comap π))
    (J U A C : H) (j₀ u₀ a₀ : D)
    (liftJ : ρ J = φ j₀) (liftU : ρ U = φ u₀) (liftA : ρ A = φ a₀)
    (modH : J^2 = (J*U)^3) (dilH : A⁻¹*U*A = U^4) (annH : U^m=1) (sqH : J^2=C)
    (modL : (red j₀)^2 = (red j₀ * red u₀)^3)
    (dilL : (red a₀)⁻¹ * red u₀ * red a₀ = (red u₀)^4)
    (annL : (red u₀)^m=1) (fourL : (red j₀)^4=1) :
    ¬ r ∣ orderOf (C^2) := by
  classical
  have : Finite Q := Finite.of_surjective ρ sur
  let graph := φ.prod red
  let F := graph.range
  let σ : F →* Q := (MonoidHom.fst Q L).comp F.subtype
  let g : F →* L := (MonoidHom.snd Q L).comp F.subtype
  have gsur : Function.Surjective g := by
    intro z
    obtain ⟨a, rfl⟩ := onto z
    exact ⟨graph.rangeRestrict a, rfl⟩
  have gc : g.ker ≤ Subgroup.center F := by
    intro x hx
    obtain ⟨z, hz⟩ := x.property
    have k : z ∈ red.ker := (congrArg Prod.snd hz).trans (show g x = 1 from hx)
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨w, hw⟩ := y.property
    apply Subtype.ext
    change y.val * x.val = x.val * y.val
    rw [← hz, ← hw]
    refine Prod.ext (kernel z k w).symm.eq ?_
    change red w * red z = red z * red w
    rw [show red z = 1 from k, mul_one, one_mul]
  let E := modularPullback ρ σ
  let f := modularPullback_snd ρ σ
  let π := g.comp f
  let fst : E →* H := (MonoidHom.fst H F).comp E.subtype
  let lift (h : H) (z : D) (ok : ρ h = φ z) : E := ⟨(h,graph.rangeRestrict z),ok⟩
  let j := lift J j₀ liftJ
  let u := lift U u₀ liftU
  let d := lift A a₀ liftA
  have ext {v w : E} (h : fst v = fst w) (l : π v = π w) : v = w := by
    apply Subtype.ext
    apply Prod.ext h
    apply Subtype.ext
    exact Prod.ext (v.property.symm.trans ((congrArg ρ h).trans w.property)) l
  have fj : fst j = J := rfl
  have fu : fst u = U := rfl
  have fd : fst d = A := rfl
  have pj : π j = red j₀ := rfl
  have pu : π u = red u₀ := rfl
  have pd : π d = red a₀ := rfl
  have modE : j^2=(j*u)^3 := ext (by simpa only [map_pow, map_mul, fj, fu] using modH)
    (by simpa only [map_pow, map_mul, pj, pu] using modL)
  have dilE : d⁻¹*u*d=u^4 := ext (by simpa only [map_inv, map_mul, map_pow, fd, fu] using dilH)
    (by simpa only [map_inv, map_mul, map_pow, pd, pu] using dilL)
  have annE : u^m=1 := ext (by simpa only [map_pow, map_one, fu] using annH)
    (by simpa only [map_pow, map_one, pu] using annL)
  have psur : Function.Surjective π := gsur.comp (modularPullback_snd_surjective ρ σ sur)
  have fc := modularPullback_snd_kernel_central ρ σ central
  let j' : commutator E := ⟨j, modularLift_mem_commutator j u d modE dilE⟩
  let π' := π.comp (commutator E).subtype
  have good := twoCentral_restrict f g psur fc gc perfect
  have second := twoCentral_turn_mem_second_derived f g psur fc gc perfect j u d cop annE modE dilE
  have fourth : j'^4 ∈ π'.ker := by
    change π' (j'^4) = 1
    exact (map_pow π' j' 4).trans fourL
  obtain ⟨P, abelian⟩ := lifts π' good.1 good.2
  have forbidden := central_commutator_not_dvd_of_comap_sylow π' good.1 P
    (good.2 fourth) ((commutator (commutator E)).pow_mem second 4)
  let proj := fst.comp (commutator E).subtype
  have first : proj (j'^4) = C^2 := by
    rw [map_pow]
    change J^4=C^2
    rw [← sqH, ← pow_mul]
  rw [← first]
  exact fun h ↦ forbidden (h.trans (orderOf_map_dvd proj (j'^4)))

end MathMiner.SAIR0034
