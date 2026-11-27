module

public import MathMiner.Problems.SAIR0034OrbitObstruction
public import Mathlib.GroupTheory.Perm.Cycle.Type

public section

namespace MathMiner.SAIR0034

open Function

/-- A cycle of length prime to three also returns after some number of steps congruent
to two modulo six. -/
private theorem exists_return_exponent (n : ℕ) (hn : ¬ 3 ∣ n) :
    ∃ k, n ∣ 6 * k + 2 := by
  by_cases h : n % 3 = 1
  · exact ⟨n / 3, 2, by omega⟩
  · exact ⟨2 * (n / 3) + 1, 4, by omega⟩

/-- Every nonempty finite model of E13102 has cardinality prime to three. -/
theorem finiteModel_three_not_dvd_card {M : Type} [Fintype M] [Nonempty M]
    (p : M → M → M) (h : Law13102 p) : ¬ 3 ∣ Fintype.card M := by
  classical
  obtain ⟨q, e, B, unit, latin, pq, map, sq, cip, alt, _⟩ := finiteModel_loop p h
  let s (x : M) := q x x
  have cancel (k : ℕ) (x : M) : (B : M → M)^[2*k] (s^[k] x) = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, iterate_add_apply, iterate_succ_apply' s]
      simpa only [s, sq, iterate_succ_apply, iterate_zero_apply, B.apply_symm_apply] using ih
  have smap (x y : M) : s (q x y) = q (s x) (s y) := by
    have invmap (v w : M) : B.symm (q v w) = q (B.symm v) (B.symm w) := by
      apply B.injective
      simp [map]
    simp only [s, sq, invmap]
  have smap_pow (k : ℕ) (x y : M) : s^[k] (q x y) = q (s^[k] x) (s^[k] y) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply', ih, smap]
  have bo : B e = e := by simpa only [(unit _).1] using cip e e
  have zero : p e e = e := by simpa only [(unit e).2] using pq e e
  -- The third power acts by B on both coordinates, by the crossed-inverse law.
  let T (v : M × M) := (q v.1 v.2, B v.1)
  have cube (v : M × M) : T^[3] v = (B v.1, B v.2) := by
    rcases v with ⟨x, y⟩
    change (q (q (q x y) (B x)) (B (q x y)), B (q (q x y) (B x))) = _
    have next : q y (B (q x y)) = B x := by simpa only [cip x y] using cip (q x y) (B x)
    simp only [cip x y, next]
  have triple (k : ℕ) (v : M × M) :
      T^[3*k] v = ((B : M → M)^[k] v.1, (B : M → M)^[k] v.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, cube, ih]
      simp only [iterate_succ_apply']
  have unique (k : ℕ) (v : M × M) (ret : T^[6*k+2] v = v) : v = (e, e) := by
    obtain ⟨x, y⟩ := v
    have step : T^[3*(2*k+1)] (x, y) = T (x, y) := by
      rw [show 3*(2*k+1) = (6*k+2)+1 by omega, iterate_succ_apply', ret]
    rw [triple] at step
    have first : (B : M → M)^[2*k+1] x = q x y := congrArg Prod.fst step
    have second : (B : M → M)^[2*k] y = x :=
      B.injective ((iterate_succ_apply' (B : M → M) _ y).symm.trans (congrArg Prod.snd step))
    have hy : y = s^[k] x := B.injective.iterate (2*k) (second.trans (cancel k x).symm)
    have hz : B x = s^[k] (q x y) := B.injective.iterate (2*k) <|
      (iterate_succ_apply (B : M → M) (2*k) x).symm.trans (first.trans (cancel k _).symm)
    have row (j : ℕ) : q (s^[j] x) = (q x)^[2^j] :=
      square_translation q (fun u v ↦ (alt u v).1) x j
    have vertex (j : ℕ) : s^[j] x = (q x)^[2^j] e :=
      ((unit _).2).symm.trans (congrFun (row j) e)
    have hbx : B x = (q x)^[2^k + 2^(k+k)] e := by
      rw [hz, smap_pow, hy, ← iterate_add_apply, vertex (k+k), row k, iterate_add_apply]
    have hinv : q x (B x) = e := by simpa only [(unit x).2] using cip x e
    -- The return has three power-of-two summands. Doubling splits the final summand
    -- into two ones, to apply the four-summand obstruction for the original operation.
    have qret : (q x)^[2^k + 2^(k+k) + 1] e = e := by
      rw [iterate_succ_apply', ← hbx, hinv]
    have two : IsPeriodicPt (q x) ((2^k + 2^(k+k) + 1) * 2) e :=
      (show IsPeriodicPt (q x) _ e from qret).trans_dvd (dvd_mul_right _ _)
    let E := 2^(k+1) + 2^(k+k+1) + (2^0 + 2^0)
    have heq : E = (2^k + 2^(k+k) + 1)*2 := by
      dsimp [E]
      rw [pow_succ, pow_succ]
      omega
    have left : LeftInverse (p x) (q x) := pq x
    have pfix : (p x)^[E] e = e := by
      rw [heq]
      exact (congrArg ((p x)^[_]) two.eq.symm).trans (left.iterate _ e)
    have hx : x = e := by
      have div : minimalPeriod (p x) (p e e) ∣ E := by
        rw [zero, ← isPeriodicPt_iff_minimalPeriod_dvd]
        exact pfix
      exact (finiteModel_orbit_four_powers p h x e (k+1) (k+k+1) 0 0 div).trans zero
    exact Prod.ext hx (hy.trans ((congrArg (s^[k]) hx).trans (iterate_fixed (f := s) (unit e).1 k)))
  have neutral : T (e, e) = (e, e) := Prod.ext (unit e).1 bo
  have inj : Injective T := by
    rintro ⟨x, y⟩ ⟨z, w⟩ heq
    have h1 : x = z := B.injective (congrArg Prod.snd heq)
    subst z
    exact Prod.ext rfl ((latin x).1.1 (congrArg Prod.fst heq))
  let P : Equiv.Perm (M × M) := Equiv.ofBijective T (Finite.injective_iff_bijective.mp inj)
  -- Count moved pairs by summing the lengths of the nontrivial permutation cycles.
  have primeCycles : 3 ∣ P.cycleType.sum := by
    apply Multiset.dvd_sum
    intro n hn
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hn
    have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    obtain ⟨v,hv⟩ := hcycle.nonempty_support
    change 3 ∣ c.support.card
    by_contra hn'
    obtain ⟨k,hk⟩ := exists_return_exponent c.support.card hn'
    have cp : c ^ (6*k+2) = 1 := orderOf_dvd_iff_pow_eq_one.mp (hcycle.orderOf.symm ▸ hk)
    have hp : (P ^ (6*k+2)) v = v := by
      rw [← Equiv.Perm.cycleOf_pow_apply_self, ← Equiv.Perm.cycle_is_cycleOf hv hc, cp]
      rfl
    rw [Equiv.Perm.coe_pow] at hp
    change T^[6*k+2] v = v at hp
    have v0 := unique k v hp
    have moved := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 v hv
    exact (Equiv.Perm.mem_support.mp hv) (moved.trans (v0 ▸ neutral))
  have support : P.support = Finset.univ.erase (e, e) := by
    ext v
    simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · exact fun hv h0 ↦ hv (h0 ▸ neutral)
    · intro hv hfix
      exact hv (unique 0 v (iterate_fixed (f := T) hfix 2))
  rw [Equiv.Perm.sum_cycleType, support, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_prod] at primeCycles
  rintro ⟨n,hn⟩
  rw [hn] at primeCycles
  have pos := Fintype.card_pos (α := M)
  rw [hn] at pos
  have hprod : (3*n)*(3*n) = 3*(3*n*n) := by ring
  rw [hprod] at primeCycles
  have : 0 < 3*n*n := Nat.mul_pos pos (by omega)
  omega

end MathMiner.SAIR0034
