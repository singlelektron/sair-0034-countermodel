module

public import MathMiner.Problems.SAIR0034Modular
public import MathMiner.Problems.SAIR0034OrbitObstruction
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace MathMiner.SAIR0034

open Function

/-- The least prime dividing an odd exponent cannot divide the corresponding Mersenne number. -/
theorem minFac_not_dvd_two_pow_sub_one {n : ℕ} (hn : 1 < n) (odd : Odd n) :
    ¬ n.minFac ∣ 2 ^ n - 1 := by
  let p := n.minFac
  have prime : Nat.Prime p := Nat.minFac_prime hn.ne'
  have hp2 : p ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr odd)
    (even_iff_two_dvd.mpr (h ▸ Nat.minFac_dvd n))
  have : Fact p.Prime := ⟨prime⟩
  have gt : 2 < p := lt_of_le_of_ne prime.two_le hp2.symm
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have horder := ZMod.orderOf_dvd_card_sub_one two
  intro hdvd
  have poweq : (2 : ZMod p) ^ n = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^n-1) p).mpr hdvd
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at h
    exact h
  have dn := orderOf_dvd_of_pow_eq_one poweq
  let k := orderOf (2 : ZMod p)
  have kpos : 0 < k := Nat.pos_of_dvd_of_pos horder (by omega)
  have kne : k ≠ 1 := by
    intro he
    have heq : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp he
    have hh : (1 : ZMod p) = 0 := by linear_combination heq
    exact one_ne_zero hh
  have kmin := Nat.minFac_le_of_dvd (by omega : 2 ≤ k) dn
  have kup := Nat.le_of_dvd (by omega : 0 < p-1) horder
  change p ≤ k at kmin
  omega

/-- On the shortest orbit of a nonidentity square, the period is odd and exceeds one.
An involution on a hypothetical even orbit would fix the product of opposite points. -/
theorem least_square_period {M : Type} [Finite M] [Nontrivial M]
    (q : M → M → M) (o : M) (S : Equiv.Perm M)
    (unit : ∀ x, q x o = x) (cancel : ∀ x, Injective (q x))
    (square : ∀ x, S x = q x x)
    (map : ∀ x y, S (q x y) = q (S x) (S y))
    (alt : ∀ x y, q (q x x) y = q x (q x y))
    (twoSided : ∀ x y, q x y = o → q y x = o → x = o) :
    ∃ (k : ℕ) (x : M), 1 < k ∧ Odd k ∧ x ≠ o ∧ minimalPeriod S x = k ∧
      ∀ y, y ≠ o → k ≤ minimalPeriod S y := by
  classical
  let pred (i : ℕ) := ∃ x : M, x ≠ o ∧ minimalPeriod S x = i
  obtain ⟨u, hu⟩ := exists_ne o
  have somePeriod : ∃ i, pred i := ⟨_, u, hu, rfl⟩
  let k := Nat.find somePeriod
  obtain ⟨x, hx, hper⟩ := Nat.find_spec somePeriod
  change minimalPeriod S x = k at hper
  have least (y : M) (hy : y ≠ o) : k ≤ minimalPeriod S y :=
    Nat.find_min' somePeriod ⟨y, hy, rfl⟩
  have kp : 0 < k := hper ▸ minimalPeriod_pos_of_mem_periodicPts (S.injective.mem_periodicPts x)
  have kne : k ≠ 1 := by
    intro eq
    have fixed : S x = x := minimalPeriod_eq_one_iff_isFixedPt.mp (hper.trans eq)
    exact hx (cancel x ((square x).symm.trans (fixed.trans (unit x).symm)))
  have tower (j : ℕ) : q (S^[j] x) = (q x)^[2^j] := by
    have hs : (fun v ↦ q v v) = (S : M → M) := (funext square).symm
    simpa only [hs] using square_translation q alt x j
  have smap (j : ℕ) (u v : M) : S^[j] (q u v) = q (S^[j] u) (S^[j] v) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ih, map, iterate_succ_apply', iterate_succ_apply']
  refine ⟨k, x, by omega, ?_, hx, hper, least⟩
  by_contra h
  obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
  have ret : S^[j] (S^[j] x) = x := by
    rw [← iterate_add_apply, ← hj, ← hper]
    exact isPeriodicPt_minimalPeriod S x
  let y := S^[j] x
  have ypow : y = (q x)^[2^j] o := (unit y).symm.trans (congrFun (tower j) o)
  have commute : q y x = q x y := by
    change q (S^[j] x) x = q x y
    rw [tower, ypow]
    exact (congrArg ((q x)^[2^j]) (unit x).symm).trans
      ((iterate_succ_apply (q x) (2^j) o).symm.trans (iterate_succ_apply' _ _ _))
  have fixed : IsPeriodicPt S j (q x y) := (smap j x y).trans (by rw [show S^[j] y = x from ret, commute])
  have atUnit : q x y = o := by
    by_contra hn
    have lower := least _ hn
    have upper := fixed.minimalPeriod_le (by omega : 0 < j)
    omega
  exact hx (twoSided x y atUnit (commute.trans atUnit))

/-- A dilation of finite order bounds the order of the shear it doubles. -/
theorem shear_order_dvd_mersenne {G : Type*} [Group G] {u a : G}
    (double : a⁻¹ * u * a = u^2) {k : ℕ} (ret : a^k = 1) :
    orderOf u ∣ 2^k - 1 := by
  have powers (i : ℕ) : (a^i)⁻¹ * u * a^i = u ^ (2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        (a ^ (i + 1))⁻¹ * u * a ^ (i + 1) = (a^i)⁻¹ * (a⁻¹*u*a) * a^i := by group
        _ = ((a^i)⁻¹ * u * a^i)^2 := by rw [double, pow_two, pow_two]; group
        _ = u ^ (2 ^ (i + 1)) := by rw [ih, ← pow_mul, Nat.pow_succ]
  have eq := powers k
  rw [ret] at eq
  have mul : u ^ (2^k - 1) * u = 1 * u := by
    rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
    simpa using eq.symm
  exact orderOf_dvd_of_pow_eq_one (mul_right_cancel mul)

/-- A hypothetical nontrivial finite model induces a finite modular action with
an odd prime dividing the squared central element and coprime to the shear order. -/
theorem finiteModel_prime_modular_action_no_three {M : Type} [Finite M] [Nontrivial M]
    (p : M → M → M) (law : Law13102 p) :
    ∃ N : Type, Finite N ∧ ∃ (J U A C : Equiv.Perm N) (r : ℕ),
      DyadicModularRelations J U A C ∧ r.Prime ∧ r ≠ 2 ∧
      r ∣ orderOf (C^2) ∧ (¬ r ∣ orderOf U) ∧ (orderOf U).Coprime 3 := by
  classical
  obtain ⟨q, o, b, unit, latin, _, autom, square, cross, alt, twoSided⟩ := finiteModel_loop p law
  let S : Equiv.Perm M := b.symm * b.symm
  have sq (x : M) : S x = q x x := (square x).symm
  have smap (x y : M) : S (q x y) = q (S x) (S y) := by
    have inv (a d : M) : b.symm (q a d) = q (b.symm a) (b.symm d) := by
      apply b.injective
      simp [autom]
    change b.symm (b.symm (q x y)) = _
    rw [inv, inv]
    rfl
  obtain ⟨k, x, hk, kodd, _, period, _⟩ := least_square_period q o S
    (fun z ↦ (unit z).2) (fun z ↦ (latin z).1.1) sq smap
    (fun z y ↦ (alt z y).1) twoSided
  let K := {z : M // IsPeriodicPt S k z}
  let O : K := ⟨o, (show IsFixedPt S o from (sq o).trans (unit o).1).iterate k⟩
  let X : K := ⟨x, isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_of_eq period)⟩
  have imap (i : ℕ) (v w : M) : S^[i] (q v w) = q (S^[i] v) (S^[i] w) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', ih, smap, iterate_succ_apply', iterate_succ_apply']
  let Q (v w : K) : K := ⟨q v w, (imap k v w).trans (congrArg₂ q v.property w.property)⟩
  have bc : Function.Commute b S := by
    intro y
    change b (b.symm (b.symm y)) = b.symm (b.symm (b y))
    simp
  let B : K ≃ K := b.subtypeEquiv (fun y ↦ show S^[k] y = y ↔ S^[k] (b y) = b y by
    rw [← bc.iterate_right k y, b.injective.eq_iff])
  have bval (v : K) : (B.symm (B.symm v) : M) = S v := rfl
  obtain ⟨J, U, A, C, rel, actA, actC, _⟩ := loop_modular_action_explicit Q O B
    (fun v ↦ ⟨Subtype.ext (unit v).1, Subtype.ext (unit v).2⟩)
    (fun v ↦ Finite.injective_iff_bijective.mp (fun y z h ↦
      Subtype.ext ((latin (v : M)).1.1 (congrArg Subtype.val h))))
    (fun v w ↦ Subtype.ext (autom v w)) (fun v ↦ Subtype.ext (square v))
    (fun v w ↦ Subtype.ext (cross v w)) (fun v w ↦ Subtype.ext (alt v w).1)
  have apow (j : ℕ) (v w : K) :
      (((A^j) (v,w)).1 : M) = S^[j] v ∧ ((A^j) (v,w)).2 = w := by
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← @Prod.mk.eta K K ((A^j) (v,w)), actA]
      exact ⟨(bval _).trans ((congrArg S ih.1).trans (iterate_succ_apply' _ _ _).symm), ih.2⟩
  have aret : A^k = 1 := by
    apply Equiv.ext
    rintro ⟨v,w⟩
    exact Prod.ext (Subtype.ext ((apow k v w).1.trans v.property)) (apow k v w).2
  have cpow (j : ℕ) (v w : K) : (((((C^2)⁻¹)^j) (v,w)).1 : M) = S^[j] v := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← @Prod.mk.eta K K (((C^2)⁻¹ ^ j) (v,w)), actC]
      exact (bval _).trans ((congrArg S ih).trans (iterate_succ_apply' _ _ _).symm)
  have cret := (cpow (orderOf (C^2)⁻¹) X O).symm
  rw [pow_orderOf_eq_one, orderOf_inv] at cret
  have kd : k ∣ orderOf (C^2) := period ▸
    (show IsPeriodicPt S (orderOf (C^2)) x from cret).minimalPeriod_dvd
  refine ⟨K × K, inferInstance, J, U, A, C, k.minFac, rel, Nat.minFac_prime hk.ne', ?_,
    (Nat.minFac_dvd _).trans kd, ?_, ?_⟩
  · intro he
    exact Nat.not_even_iff_odd.mpr kodd (even_iff_two_dvd.mpr (he ▸ Nat.minFac_dvd k))
  · exact fun hd ↦ minFac_not_dvd_two_pow_sub_one hk kodd
      (hd.trans (shear_order_dvd_mersenne rel.conjugate_shear aret))

  · apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have hd := h.trans (shear_order_dvd_mersenne rel.conjugate_shear aret)
    have ht := (ZMod.natCast_eq_zero_iff (2^k-1) 3).mpr hd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      show (2 : ZMod 3) = -1 by decide, kodd.neg_one_pow] at ht
    exact (by decide : (-1 - 1 : ZMod 3) ≠ 0) ht

/-- The odd prime of a reduced action is coprime to the shear order. -/
theorem finiteModel_prime_modular_action {M : Type} [Finite M] [Nontrivial M]
    (p : M → M → M) (law : Law13102 p) :
    ∃ N : Type, Finite N ∧ ∃ (J U A C : Equiv.Perm N) (r : ℕ),
      DyadicModularRelations J U A C ∧ r.Prime ∧ r ≠ 2 ∧
      r ∣ orderOf (C^2) ∧ ¬ r ∣ orderOf U := by
  obtain ⟨N, hN, J, U, A, C, r, rel, hp, h2, hc, hu, _⟩ :=
    finiteModel_prime_modular_action_no_three p law
  exact ⟨N, hN, J, U, A, C, r, rel, hp, h2, hc, hu⟩

end MathMiner.SAIR0034
