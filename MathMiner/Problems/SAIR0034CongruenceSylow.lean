module

public import MathMiner.Problems.SAIR0034LocalFactors
public import MathMiner.Problems.SAIR0034LocalSylow
public import MathMiner.Problems.SAIR0034ProductExtension
public import MathMiner.Problems.SAIR0034Transfer

public section

namespace MathMiner.SAIR0034

/-- Every odd-primary subgroup of the modular group, at a level prime to that
prime, has abelian full preimage in every central extension. -/
theorem congruence_pSubgroup_comap_isMulCommutative {E : Type*} [Group E] {m p : ℕ}
    [Fact p.Prime] (hm : 1 < m) (hp : p ≠ 2) (hpm : ¬ p ∣ m)
    (π : E →* CongruenceGroup m) (sur : Function.Surjective π)
    (central : π.ker ≤ Subgroup.center E) (P : Subgroup (CongruenceGroup m))
    (hP : IsPGroup p P) : IsMulCommutative (P.comap π) := by
  classical
  let e := congruenceLocalEquiv m (by omega)
  let f := e.toMonoidHom.comp π
  have fsur : Function.Surjective f := e.surjective.comp sur
  have fc : f.ker ≤ Subgroup.center E := by
    intro z hz
    apply central
    apply e.injective
    exact (show e (π z) = 1 from hz).trans (map_one e).symm
  let exp (i : m.primeFactors) := congruenceLocalLevel i
  let S (i : m.primeFactors) : Set (CongruenceGroup (exp i)) :=
    {congruenceShear (exp i), congruenceUpperShear (exp i)}
  have gen (i : m.primeFactors) : Subgroup.closure (S i) = ⊤ := by
    have : NeZero (exp i) := ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors i.property).ne_zero⟩
    exact congruenceShears_generate _
  have ann (i : m.primeFactors) (g : CongruenceGroup (exp i)) (hg : g ∈ S i) : g ^ exp i = 1 := by
    rcases (Set.mem_insert_iff.mp hg) with rfl | h
    · simpa only [congruenceShear_order] using pow_orderOf_eq_one (congruenceShear (exp i))
    · obtain rfl : g = congruenceUpperShear (exp i) := h
      simpa only [congruenceUpperShear_order] using pow_orderOf_eq_one (congruenceUpperShear (exp i))
  let P' := P.map e.toMonoidHom
  have cyc (i : m.primeFactors) :
      IsCyclic (P'.map (Pi.evalMonoidHom (fun j ↦ CongruenceGroup (exp j)) i)) := by
    have : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    have hne : p ≠ i.val := fun h ↦ hpm (h ▸ Nat.dvd_of_mem_primeFactors i.property)
    apply isCyclic_slTwo_zmod_prime_pow_of_isPGroup hp hne
    exact (hP.map e.toMonoidHom).map _
  have ab := isMulCommutative_comap_of_cyclic_coordinates f fsur fc S exp gen
    ann (congruenceLocalLevel_pairwise m) P' cyc
  have hsub : P.comap π ≤ P'.comap f := fun z hz ↦ ⟨π z, hz, rfl⟩
  exact IsMulCommutative.of_setLike_mul_comm (fun x hx y hy ↦
    isMulCommutative_iff_of_setLike.mp ab x (hsub hx) y (hsub hy))

/-- The full preimage of any Sylow subgroup supplies the transfer input. -/
theorem primeToLevelSylowLifts_of_not_dvd (m r : ℕ) [Fact r.Prime] (hm : 1 < m)
    (hr : r ≠ 2) (h : ¬ r ∣ m) : PrimeToLevelSylowLifts m r := by
  intro E _ _ π sur cen
  let P := Classical.choice (inferInstance : Nonempty (Sylow r (CongruenceGroup m)))
  exact ⟨P, congruence_pSubgroup_comap_isMulCommutative hm hr h π sur cen P P.isPGroup⟩

end MathMiner.SAIR0034
