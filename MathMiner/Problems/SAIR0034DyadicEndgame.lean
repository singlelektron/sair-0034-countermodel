module

public import MathMiner.Problems.SAIR0034GraphPullback
public import MathMiner.Problems.SAIR0034CongruenceSylow

public section

namespace MathMiner.SAIR0034

/-- For a fixed source group with designated shear, turn and dilation, it suffices to
extend projective actions and centralize the kernel of reduction at the shear's level. -/
theorem finiteModel_subsingleton_of_relative_center {D : Type} [Group D] (l s t : D)
    (red : ∀ (m : ℕ), Odd m → D →* CongruenceGroup m)
    (sur : ∀ m hm, 1 < m → Function.Surjective (red m hm))
    (lower : ∀ m hm, red m hm l = congruenceShear m)
    (turn : ∀ m hm, red m hm s = congruenceTurn m)
    (diagonal : ∀ m hm, red m hm t = congruenceDilation m hm)
    (extend : ∀ {G Q : Type} [Group G] [Group Q] {j u a c : G},
      DyadicModularRelations j u a c → ∀ (f : G →* Q), f c = 1 →
        ∃ φ : D →* Q, φ l = f u ∧ φ s = f j ∧ φ t = (f a)^2)
    (centralize : ∀ {Q : Type} [Group Q] [Finite Q] (m : ℕ) (hm : Odd m),
      1 < m → m.Coprime 3 → ∀ φ : D →* Q, (φ l)^m = 1 →
        ∀ z ∈ (red m hm).ker, ∀ w, Commute (φ z) (φ w))
    {M : Type} [Finite M] (p : M → M → M) (law : Law13102 p) : Subsingleton M := by
  classical
  by_contra hM
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
  obtain ⟨N, finite, J, U, A, C, r, h, prime, notTwo, divides, away, cop⟩ :=
    finiteModel_prime_modular_action_no_three p law
  have : Fact r.Prime := ⟨prime⟩
  let H := Subgroup.centralizer ({C} : Set (Equiv.Perm N))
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
  have odd : Odd m := h.odd_shear_order
  have large : 1 < m := by
    by_contra! hm
    have one : m = 1 := by have := orderOf_pos U; omega
    have hu : U = 1 := orderOf_eq_one_iff.mp one
    have hj : J ^ 2 = J ^ 3 := by
      simpa only [hu, mul_one] using h.turn_sq.trans h.turn_shear_cube.symm
    have trivial : J = 1 := mul_left_cancel (a := J ^ 2)
      ((pow_succ J 2).symm.trans (hj.symm.trans (mul_one _).symm))
    have hc : C = 1 := by simpa only [trivial, one_pow] using h.turn_sq.symm
    exact prime.not_dvd_one (by simpa [hc] using divides)
  have : NeZero m := ⟨by omega⟩
  have ann : u^m=1 := by
    rw [show m = orderOf u from (Subgroup.orderOf_mk U _).symm, pow_orderOf_eq_one]
  have dilation : (a ^ 2)⁻¹ * u * a ^ 2 = u ^ 4 := calc
    (a ^ 2)⁻¹ * u * a ^ 2 = a⁻¹ * (a⁻¹ * u * a) * a := by simp [pow_two, mul_assoc]
    _ = a⁻¹ * u ^ 2 * a := by rw [rel.conjugate_shear]
    _ = (a⁻¹ * u * a) ^ 2 := by simp [pow_two, mul_assoc]
    _ = u ^ 4 := by rw [rel.conjugate_shear, ← pow_mul]
  obtain ⟨φ, lo, jmap, dmap⟩ := extend rel ρ killed
  have level : (φ l)^m=1 := by rw [lo, ← map_pow, ann, map_one]
  have impossible := graphPullback_modular_not_dvd cop ρ (QuotientGroup.mk'_surjective _)
    (by rw [QuotientGroup.ker_mk']) φ (red m odd) (sur m odd large)
    (centralize m odd large cop φ level) (congruence_commutator_eq_top odd cop)
    (primeToLevelSylowLifts_of_not_dvd m r large notTwo away)
    j u (a^2) c s l t jmap.symm lo.symm ((map_pow ρ a 2).trans dmap.symm)
    (rel.turn_sq.trans rel.turn_shear_cube.symm) dilation ann rel.turn_sq
    (by rw [turn, lower]; exact congruenceTurn_shear_cube m)
    (by rw [diagonal, lower]; exact congruenceDilation_shear m odd)
    (by rw [lower]; simpa only [congruenceShear_order] using pow_orderOf_eq_one (congruenceShear m))
    (by rw [turn]; exact congruenceTurn_pow_four m)
  exact impossible (by rwa [← Subgroup.orderOf_coe (c^2)])

end MathMiner.SAIR0034
