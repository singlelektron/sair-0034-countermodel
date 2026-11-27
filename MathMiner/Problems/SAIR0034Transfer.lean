module

public import MathMiner.Problems.SAIR0034CentralExtension
public import MathMiner.Problems.SAIR0034Congruence
public import MathMiner.Problems.SAIR0034Uniform
import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Transfer

public section

namespace MathMiner.SAIR0034

open scoped IsMulCommutative

/-- Transfer to an abelian subgroup detects central elements of the commutator subgroup:
their orders divide the subgroup index. -/
theorem central_commutator_orderOf_dvd_index {E : Type*} [Group E] (D : Subgroup E)
    [D.FiniteIndex] [IsMulCommutative D] {c : E} (central : c ∈ Subgroup.center E)
    (derived : c ∈ commutator E) : orderOf c ∣ D.index := by
  let tr : E →* D := MonoidHom.transfer (MonoidHom.id D)
  have killed : tr c = 1 := Group.Abelianization.commutator_le_ker tr derived
  have key (k : ℕ) (g : E) (_ : g⁻¹ * c ^ k * g ∈ D) : g⁻¹ * c ^ k * g = c ^ k :=
    Commute.inv_mul_cancel (Subgroup.mem_center_iff.mp ((Subgroup.center E).pow_mem central k) g)
  have value := MonoidHom.transfer_eq_pow (MonoidHom.id D) c key
  exact orderOf_dvd_of_pow_eq_one ((congrArg Subtype.val value.symm).trans
    (congrArg Subtype.val killed))

/-- In a central extension of a finite group, the order of a central-kernel
element in the commutator subgroup divides the index of every cyclic subgroup
of the quotient. The extension group itself may be infinite. -/
theorem central_commutator_order_dvd_cyclic_index {E Q : Type*} [Group E] [Group Q]
    [Finite Q] (π : E →* Q) (sur : Function.Surjective π) (central : π.ker ≤ Subgroup.center E)
    (H : Subgroup Q) [IsCyclic H] {z : E} (hz : z ∈ π.ker ⊓ commutator E) :
    orderOf z ∣ H.index := by
  let K := H.comap π
  let f := π.subgroupComap H
  have kc : f.ker ≤ Subgroup.center K := by
    intro x hx
    have hx' : π x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp (central hx') y.val)
  let : CommGroup K := commGroupOfCyclicCenterQuotient f kc
  have bound := central_commutator_orderOf_dvd_index K (central hz.1) hz.2
  rwa [Subgroup.index_comap_of_surjective _ sur] at bound

/-- A base group with an abelian preimage of a Sylow subgroup excludes the corresponding
prime from the order of any central element of the derived subgroup. -/
theorem central_commutator_not_dvd_of_comap_sylow {E L : Type*} [Group E] [Group L]
    [Finite E] [Finite L] {p : ℕ} [Fact p.Prime] (π : E →* L) (sur : Function.Surjective π)
    (S : Sylow p L) [IsMulCommutative ((S : Subgroup L).comap π)] {c : E}
    (central : c ∈ Subgroup.center E) (derived : c ∈ commutator E) : ¬ p ∣ orderOf c := by
  have h := central_commutator_orderOf_dvd_index ((S : Subgroup L).comap π) central derived
  rw [Subgroup.index_comap_of_surjective _ sur] at h
  exact fun hp ↦ S.not_dvd_index (hp.trans h)

universe u

/-- With an abelian Sylow preimage in the pullback, transfer excludes its prime from the
order of the square of the central permutation. -/
theorem pullback_modular_square_not_dvd {H L Q : Type u} [Group H] [Group L] [Group Q]
    [Finite H] [Finite L] {p : ℕ} [Fact p.Prime] (ρ : H →* Q) (σ : L →* Q)
    (sur : Function.Surjective ρ) (central : ρ.ker ≤ Subgroup.center H)
    (S : Sylow p L) [IsMulCommutative ((S : Subgroup L).comap (modularPullback_snd ρ σ))]
    (J U D C : H) (s l t : L)
    (liftJ : ρ J = σ s) (liftU : ρ U = σ l) (liftD : ρ D = σ t)
    (relH : J^2 = (J*U)^3) (dilH : D⁻¹*U*D = U^4)
    (relL : s^2 = (s*l)^3) (dilL : t⁻¹*l*t = l^4) (s4 : s^4 = 1)
    (squareJ : J^2 = C) : ¬ p ∣ orderOf (C^2) := by
  let E := modularPullback ρ σ
  let j : E := ⟨(J, s), liftJ⟩
  let u : E := ⟨(U, l), liftU⟩
  let d : E := ⟨(D, t), liftD⟩
  let π := modularPullback_snd ρ σ
  have modular : j^2 = (j*u)^3 := Subtype.ext (Prod.ext relH relL)
  have dilation : d⁻¹*u*d = u^4 := Subtype.ext (Prod.ext dilH dilL)
  have derived := (commutator E).pow_mem (modularLift_mem_commutator j u d modular dilation) 4
  have mem : j^4 ∈ π.ker := s4
  have cen := modularPullback_snd_kernel_central ρ σ central mem
  have ex := central_commutator_not_dvd_of_comap_sylow π
    (modularPullback_snd_surjective ρ σ sur) S cen derived
  let fst : E →* H := (MonoidHom.fst H L).comp E.subtype
  have first : fst (j^4) = C^2 := by
    change J ^ 4 = C ^ 2
    rw [← squareJ, ← pow_mul]
  rw [← first]
  exact fun hp ↦ ex (hp.trans (orderOf_map_dvd fst (j^4)))

/-- The prime-local condition used by transfer. It only concerns central extensions
of the finite congruence group at one level and one prime. -/
@[expose] def PrimeToLevelSylowLifts (m r : ℕ) [Fact r.Prime] : Prop :=
  ∀ {E : Type} [Group E] [Finite E] (π : E →* CongruenceGroup m), Function.Surjective π →
    π.ker ≤ Subgroup.center E → ∃ P : Sylow r (CongruenceGroup m),
      IsMulCommutative ((P : Subgroup _).comap π)

/-- A selected prime in the square of the central permutation is incompatible with
the odd-level presentation and an abelian Sylow preimage at the shear level. -/
theorem DyadicModularRelations.central_square_not_dvd_of_congruence_sylow
    {G : Type} [Group G] [Finite G] {J U A C : G} (h : DyadicModularRelations J U A C)
    {r : ℕ} [hr : Fact r.Prime] (hrU : ¬ r ∣ orderOf U)
    (presentation : ∀ (m : ℕ), 1 < m → ∀ (hm : Odd m) (Q : Type) [Group Q],
      OddCongruencePresentation m hm Q)
    (lifts : ∀ (m : ℕ), 1 < m → Odd m → ¬ r ∣ m → PrimeToLevelSylowLifts m r) :
    ¬ r ∣ orderOf (C^2) := by
  let H := Subgroup.centralizer ({C} : Set G)
  let j : H := ⟨J, Subgroup.mem_centralizer_singleton_iff.mpr h.central_turn.symm⟩
  let u : H := ⟨U, Subgroup.mem_centralizer_singleton_iff.mpr h.central_shear.symm⟩
  let a : H := ⟨A, Subgroup.mem_centralizer_singleton_iff.mpr h.central_dilate.symm⟩
  let c : H := ⟨C, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl C)⟩
  have rel : DyadicModularRelations j u a c :=
    ⟨Subtype.ext h.turn_sq, Subtype.ext h.turn_shear_cube, Subtype.ext h.conjugate_shear,
      Subtype.ext h.dilate_turn_sq, Subtype.ext h.central_turn.eq, Subtype.ext h.central_shear.eq,
      Subtype.ext h.central_dilate.eq⟩
  let ρ := QuotientGroup.mk' (Subgroup.center H)
  have killed : ρ c = 1 := (QuotientGroup.eq_one_iff c).mpr <| Subgroup.mem_center_iff.mpr <|
    fun k ↦ Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp k.property).eq
  let m := orderOf U
  have hm : Odd m := h.odd_shear_order
  by_cases small : m = 1
  · have hu : U = 1 := orderOf_eq_one_iff.mp small
    have hj : J ^ 2 = J ^ 3 := by
      simpa only [hu, mul_one] using h.turn_sq.trans h.turn_shear_cube.symm
    have trivial : J = 1 := mul_left_cancel (a := J ^ 2)
      ((pow_succ J 2).symm.trans (hj.symm.trans (mul_one _).symm))
    have hc : C = 1 := by simpa only [trivial, one_pow] using h.turn_sq.symm
    simpa [hc] using hr.out.not_dvd_one
  have large : 1 < m := by have : 0 < m := orderOf_pos U; omega
  let : NeZero m := ⟨by omega⟩
  obtain ⟨four, turnD, turnU, turnDU, dil⟩ := rel.projective_relators ρ killed
  have orderU : orderOf u = m := Subgroup.orderOf_mk U _
  have level : (ρ u) ^ m = 1 := by rw [← map_pow, ← orderU, pow_orderOf_eq_one, map_one]
  obtain ⟨σ, liftU, liftJ, liftD⟩ :=
    presentation m large hm (H ⧸ Subgroup.center H) (ρ u) (ρ j) ((ρ a)^2)
      four turnD turnU turnDU dil level
  have dilation : (a ^ 2)⁻¹ * u * a ^ 2 = u ^ 4 := calc
    (a ^ 2)⁻¹ * u * a ^ 2 = a⁻¹ * (a⁻¹ * u * a) * a := by simp [pow_two, mul_assoc]
    _ = a⁻¹ * u ^ 2 * a := by rw [rel.conjugate_shear]
    _ = (a⁻¹ * u * a) ^ 2 := by simp [pow_two, mul_assoc]
    _ = u ^ 4 := by rw [rel.conjugate_shear, ← pow_mul]
  have sur := QuotientGroup.mk'_surjective (Subgroup.center H)
  have central : ρ.ker ≤ Subgroup.center H := by rw [QuotientGroup.ker_mk']
  let π := modularPullback_snd ρ σ
  obtain ⟨P, hP⟩ := lifts m large hm hrU π (modularPullback_snd_surjective ρ σ sur)
    (modularPullback_snd_kernel_central ρ σ central)
  have no := pullback_modular_square_not_dvd ρ σ sur central P
    j u (a^2) c (congruenceTurn m) (congruenceShear m) (congruenceDilation m hm)
    liftJ.symm liftU.symm ((map_pow ρ a 2).trans liftD.symm)
    (rel.turn_sq.trans rel.turn_shear_cube.symm) dilation (congruenceTurn_shear_cube m)
    (congruenceDilation_shear m hm) (congruenceTurn_pow_four m) rel.turn_sq
  exact (Subgroup.orderOf_coe (c^2)) ▸ no

/-- The prime chosen by a hypothetical nontrivial finite model rules it out as soon as
the odd-level presentation and prime-to-level Sylow lift conditions are available. -/
theorem finiteModel_subsingleton_of_congruence_sylow
    (presentation : ∀ (m : ℕ), 1 < m → ∀ (hm : Odd m) (Q : Type) [Group Q],
      OddCongruencePresentation m hm Q)
    (lifts : ∀ (m r : ℕ) [Fact r.Prime], 1 < m → Odd m → r ≠ 2 → ¬ r ∣ m →
      PrimeToLevelSylowLifts m r)
    {M : Type} [Finite M] (p : M → M → M) (law : Law13102 p) : Subsingleton M := by
  by_contra h
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨N, fin, J, U, A, C, r, rel, prime, odd, yes, no⟩ :=
    finiteModel_prime_modular_action p law
  have : Fact r.Prime := ⟨prime⟩
  exact rel.central_square_not_dvd_of_congruence_sylow no presentation
    (fun m large hm hdiv ↦ lifts m r large hm odd hdiv) yes

end MathMiner.SAIR0034
