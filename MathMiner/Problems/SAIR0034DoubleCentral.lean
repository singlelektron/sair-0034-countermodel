module

public import MathMiner.Problems.SAIR0034CentralExtension
public import MathMiner.Problems.SAIR0034CongruenceProof

public section

namespace MathMiner.SAIR0034

open scoped commutatorElement

/-- The kernel of a composite of two central extensions commutes with the first derived
subgroup of the domain. This is the three-subgroups lemma for the two copies of the domain
and this kernel. -/
theorem twoCentral_ker_le_centralizer_commutator {E D L : Type*} [Group E] [Group D] [Group L]
    (f : E →* D) (g : D →* L) (hf : f.ker ≤ Subgroup.center E)
    (hg : g.ker ≤ Subgroup.center D) :
    (g.comp f).ker ≤ Subgroup.centralizer (commutator E : Set E) := by
  let K := (g.comp f).ker
  have hc : ⁅(⊤ : Subgroup E), K⁆ ≤ Subgroup.center E := by
    apply Subgroup.commutator_le.mpr
    intro x _ y hy
    apply hf
    change f ⁅x,y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hg hy) (f x))
  have trivial : ⁅⁅(⊤ : Subgroup E), K⁆, (⊤ : Subgroup E)⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (fun z hz ↦ Subgroup.mem_centralizer_iff.mpr
      (fun x _ ↦ Subgroup.mem_center_iff.mp (hc hz) x))
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  rw [Subgroup.commutator_comm, commutator_def]
  exact Subgroup.commutator_commutator_eq_bot_of_rotate trivial
    (by rwa [Subgroup.commutator_comm K ⊤])

/-- Restriction to the derived subgroup turns a composite of central extensions into a
single central extension whenever the target is perfect. -/
theorem twoCentral_restrict {E D L : Type*} [Group E] [Group D] [Group L]
    (f : E →* D) (g : D →* L) (sur : Function.Surjective (g.comp f))
    (hf : f.ker ≤ Subgroup.center E) (hg : g.ker ≤ Subgroup.center D)
    (perfect : commutator L = ⊤) :
    let π := (g.comp f).comp (commutator E).subtype
    Function.Surjective π ∧ π.ker ≤ Subgroup.center (commutator E) := by
  have hmap := map_commutator_of_surjective sur
  rw [perfect] at hmap
  refine ⟨fun z ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨x, hx, he⟩ := hmap.ge (Subgroup.mem_top z)
    exact ⟨⟨x,hx⟩,he⟩
  · apply Subgroup.mem_center_iff.mpr
    intro v
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp
      (twoCentral_ker_le_centralizer_commutator f g hf hg hk)) v v.property)

/-- A shear of order dividing a level prime to 3 belongs to the derived subgroup
whenever it is conjugate to its fourth power. -/
theorem shear_mem_commutator_of_coprime_three {E : Type*} [Group E] (u d : E)
    {m : ℕ} (hm : m.Coprime 3) (ann : u^m=1) (dilate : d⁻¹ * u * d = u^4) :
    u ∈ commutator E := by
  let ab := Group.Abelianization.of (G := E)
  have rel : ab u = ab u^4 := by
    simpa only [map_mul, map_inv, map_pow, mul_right_comm (ab d)⁻¹ (ab u) (ab d), inv_mul_cancel,
      one_mul] using congrArg ab dilate
  have cube : ab u ^ 3 = 1 := by
    apply mul_right_cancel (b := ab u)
    rw [← pow_succ, one_mul]
    exact rel.symm
  have d1 := orderOf_dvd_of_pow_eq_one ((map_pow ab u m).symm.trans ((congrArg ab ann).trans (map_one ab)))
  have d2 := orderOf_dvd_of_pow_eq_one cube
  have done := Nat.dvd_gcd d1 d2
  rw [hm.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at done
  rw [← Group.Abelianization.ker_of]
  exact done

/-- At levels prime to six, the congruence group is perfect. -/
theorem congruence_commutator_eq_top {m : ℕ} [NeZero m] (odd : Odd m) (cop : m.Coprime 3) :
    commutator (CongruenceGroup m) = ⊤ := by
  apply top_unique
  rw [← congruenceGroup_generators m]
  apply (Subgroup.closure_le _).mpr
  intro z hz
  rcases (Set.mem_insert_iff.mp hz) with rfl | h
  · apply shear_mem_commutator_of_coprime_three _ _ cop _ (congruenceDilation_shear m odd)
    simpa only [congruenceShear_order] using pow_orderOf_eq_one (congruenceShear m)
  · obtain rfl : z = congruenceTurn m := h
    exact modularLift_mem_commutator _ _ _ (congruenceTurn_shear_cube m) (congruenceDilation_shear m odd)

/-- In a composite of central extensions onto a perfect group, the modular turn lifts
to the second derived subgroup. Its relation can be tested inside the first derived subgroup
because the shear is perfect there up to conjugation by another lift of the dilation. -/
theorem twoCentral_turn_mem_second_derived {E D L : Type*} [Group E] [Group D] [Group L]
    (f : E →* D) (g : D →* L) (sur : Function.Surjective (g.comp f))
    (hf : f.ker ≤ Subgroup.center E) (hg : g.ker ≤ Subgroup.center D)
    (perfect : commutator L = ⊤) (j u d : E) {m : ℕ} (cop : m.Coprime 3) (ann : u^m=1)
    (modular : j^2=(j*u)^3) (dilate : d⁻¹*u*d=u^4) :
    (⟨j, modularLift_mem_commutator j u d modular dilate⟩ : commutator E) ∈
      commutator (commutator E) := by
  let F := commutator E
  let J : F := ⟨j, modularLift_mem_commutator j u d modular dilate⟩
  let U : F := ⟨u, shear_mem_commutator_of_coprime_three u d cop ann dilate⟩
  obtain ⟨v, hv⟩ := (twoCentral_restrict f g sur hf hg perfect).1 (g (f d))
  have eq : g (f (v : E)) = g (f d) := hv
  let k := d * (v : E)⁻¹
  have hk : k ∈ (g.comp f).ker := by
    change g (f (d * (v : E)⁻¹)) = 1
    rw [map_mul, map_inv, map_mul, map_inv, eq, mul_inv_cancel]
  have comm : u * k = k * u := Subgroup.mem_centralizer_iff.mp
    (twoCentral_ker_le_centralizer_commutator f g hf hg hk) u U.property
  have cancel : k⁻¹ * u * k = u := by rw [mul_assoc, comm, inv_mul_cancel_left]
  apply modularLift_mem_commutator J U v (Subtype.ext modular)
  apply Subtype.ext
  change (v : E)⁻¹ * u * v = u ^ 4
  calc
    (v : E)⁻¹ * u * v = (v : E)⁻¹ * (k⁻¹ * u * k) * v := by rw [cancel]
    _ = d⁻¹ * u * d := by dsimp [k]; group
    _ = u ^ 4 := dilate

end MathMiner.SAIR0034
