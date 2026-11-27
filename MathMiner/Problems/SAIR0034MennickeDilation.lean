module

public import MathMiner.Problems.SAIR0034DyadicUnit
public import MathMiner.Problems.SAIR0034MennickeRows
public import MathMiner.Problems.SAIR0034SignedPrimes
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic

/-! The argument follows Mennicke, *On Ihara’s modular group* (1967), §2, pp. 204–205. -/

public section

namespace MathMiner.SAIR0034.Mennicke

open Function

private theorem iterate_inner {H : Type*} [Group H] (g z : H) (n : ℕ) :
    (fun x ↦ g * x * g⁻¹)^[n] z = g ^ n * z * (g ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    group

private theorem fermat_dvd {q : ℕ} (hq : q.Prime) (h2 : 2 < q) :
    (q : DyadicRing) ∣ 2^(q-1) - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have nz : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h2
  have z : (q : ℤ) ∣ (2 : ℤ)^(q-1) - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [ZMod.pow_card_sub_one_eq_one nz])
  exact_mod_cast map_dvd (Int.castRingHom DyadicRing) z

private theorem signed_return {H : Type*} [Group H] (π : SL DyadicRing →* H) {m : ℕ}
    (lo : ∀ t, π (lower ((m:DyadicRing)*t)) = 1) (up : ∀ t, π (upper ((m:DyadicRing)*t)) = 1)
    (X : SL DyadicRing) (u : DyadicRingˣ) (A B : ℤ)
    (ha : X 0 0 = u * (A : DyadicRing)) (hb : X 0 1 = (u * (B : DyadicRing)) * m)
    (hc : (m : DyadicRing) ∣ X 1 0) (q : ℕ) (hq : q.Prime) (h2 : 2 < q) (z : ℤ)
    (hz : z = q ∨ z = -(q : ℤ)) (hmq : z ≡ A [ZMOD (B*(m:ℤ)^2).natAbs]) :
    IsPeriodicPt (fun y ↦ π (diagonal twoUnit) * y * (π (diagonal twoUnit))⁻¹)
      ((q - 1) / 2) (π X) := by
  have eqmod := (Int.modEq_natAbs.mp hmq).symm
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp eqmod
  obtain ⟨Y, im, row, off, cY⟩ := shift_column π lo X ha hb hc (k : DyadicRing)
  have top : Y 0 0 = (u : DyadicRing) * (z : DyadicRing) := by
    have cast : (z : DyadicRing) - (A : DyadicRing) = (B : DyadicRing) * (m:DyadicRing)^2*k :=
      by simpa using congrArg (Int.castRingHom DyadicRing) hk
    rw [row]
    linear_combination -(u : DyadicRing) * cast
  let n := (q-1)/2
  have even : n*2 = q-1 := by
    obtain ⟨j, hj⟩ := hq.odd_of_ne_two (by omega)
    dsimp [n]
    omega
  have dvd : (z : DyadicRing) ∣ (twoUnit^n : DyadicRingˣ).val ^ 2 - 1 := by
    simp only [Units.val_pow_eq_pow_val, twoUnit_val, ← pow_mul, even]
    rcases hz with rfl | rfl
    · simpa using fermat_dvd hq h2
    · rw [Int.cast_neg, Int.cast_natCast]
      exact (fermat_dvd hq h2).neg_left
  have ua : Y 0 0 ∣ (twoUnit^n : DyadicRingˣ).val ^ 2 - 1 := by
    obtain ⟨w, hw⟩ := dvd
    refine ⟨↑u⁻¹ * w, ?_⟩
    rw [hw, top]
    calc
      (z : DyadicRing) * w = (↑u * ↑u⁻¹) * ((z : DyadicRing) * w) := by simp
      _ = _ := by ring
  have fixes := diagonal_fixes_of_dvd π lo up Y (off ▸ dvd_mul_left _ _) cY (twoUnit^n)
    ua
  change (fun y ↦ π (diagonal twoUnit) * y * (π (diagonal twoUnit))⁻¹)^[n] (π X) = π X
  rw [iterate_inner, ← im]
  change π (diagonalHom (twoUnit^n) * Y * (diagonalHom (twoUnit^n))⁻¹) = π Y at fixes
  simpa only [map_pow, map_mul, map_inv, diagonalHom, MonoidHom.coe_mk, OneHom.coe_mk] using fixes

/-- Mennicke's Lemma 2.1 for the dyadic group: the dilation centralizes the
image of the principal congruence kernel after the level shears are killed. -/
theorem dilation_centralizes_kernel {H : Type*} [Group H] (π : SL DyadicRing →* H)
    (m : ℕ) (hm : Odd m) (lo : ∀ t, π (lower ((m:DyadicRing)*t)) = 1)
    (up : ∀ t, π (upper ((m:DyadicRing)*t)) = 1) (X : SL DyadicRing)
    (hX : Matrix.SpecialLinearGroup.map (dyadicReduction m hm) X = 1) :
    Commute (π (diagonal twoUnit)) (π X) := by
  let ρ := dyadicReduction m hm
  have entry (i j : Fin 2) : ρ (X i j) = (1 : SL (ZMod m)) i j :=
    congrArg (fun Y : SL (ZMod m) ↦ Y i j) hX
  have aa : ρ (X 0 0) = 1 := by simpa using entry 0 0
  have blevel : (m : DyadicRing) ∣ X 0 1 := (dyadicReduction_eq_zero_iff m hm _).mp
    (by simpa using entry 0 1)
  have clevel : (m : DyadicRing) ∣ X 1 0 := (dyadicReduction_eq_zero_iff m hm _).mp
    (by simpa using entry 1 0)
  obtain ⟨b, hb⟩ := blevel
  have ab : IsCoprime (X 0 0) b := by
    refine ⟨X 1 1, -((m : DyadicRing) * X 1 0), ?_⟩
    have d := (Matrix.det_fin_two X.val).symm.trans X.det_coe
    rw [hb] at d
    linear_combination d
  obtain ⟨u, A, B, hAB, ha, huB⟩ := dyadicPrimitive ab
  have upperRow : X 0 1 = (u * (B : DyadicRing)) * m := by rw [hb, huB, mul_comm]
  have chooseEnd (h : π (diagonal twoUnit * X * (diagonal twoUnit)⁻¹) = π X) :
      Commute (π (diagonal twoUnit)) (π X) := by
    apply mul_inv_eq_iff_eq_mul.mp
    simpa only [map_mul, map_inv] using h
  by_cases hB : B = 0
  · apply chooseEnd
    apply diagonal_fixes_of_dvd π lo up X ⟨b, hb⟩ clevel
    have bb : b = 0 := by simp [huB, hB]
    exact (isCoprime_zero_right.mp (bb ▸ ab)).dvd
  let n := (B * (m : ℤ)^2).natAbs
  have mpos : 0 < m := by obtain ⟨r, hr⟩ := hm; omega
  have npos : 0 < n := by simpa [n] using mul_ne_zero hB (pow_ne_zero 2 (Int.natCast_ne_zero.mpr mpos.ne'))
  have hmA : IsCoprime A (m:ℤ) := dyadic_isCoprime_level_of_factor (by rw [aa]; exact isUnit_one) ha
  have hAn : IsCoprime A (n:ℤ) := by
    have h : IsCoprime A (B * (m:ℤ)^2) := hAB.mul_right hmA.pow_right
    rcases Int.natAbs_eq (B * (m:ℤ)^2) with hsign | hsign
    · simpa only [n, ← hsign] using h
    · simpa only [n, ← neg_eq_iff_eq_neg.mpr hsign, IsCoprime.neg_right_iff] using h
  let f := fun y ↦ π (diagonal twoUnit) * y * (π (diagonal twoUnit))⁻¹
  let N := minimalPeriod f (π X)
  have half (q : ℕ) (prime : q.Prime) (gt : 2 < q)
      (cls : (q:ℤ) ≡ A [ZMOD n] ∨ -(q:ℤ) ≡ A [ZMOD n]) : N ∣ (q-1)/2 := by
    apply isPeriodicPt_iff_minimalPeriod_dvd.mp
    rcases cls with pos | neg
    · exact signed_return π lo up X u A B ha upperRow clevel q prime gt _ (Or.inl rfl) pos
    · exact signed_return π lo up X u A B ha upperRow clevel q prime gt _ (Or.inr rfl) neg
  obtain ⟨q, gt, prime, cls⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 npos.ne' hAn
  have Npos : 0 < N := Nat.pos_of_dvd_of_pos (half q prime gt (Or.inl cls)) (by omega)
  have one : N = 1 := period_eq_one_of_signed_prime_residues Npos npos hAn (by
    intro r prime gt cls
    have h := Nat.mul_dvd_mul_left 2 (half r prime gt cls)
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two (by omega)
    simpa only [show 2 * ((r-1)/2) = r-1 by omega] using h)
  have fixed := isPeriodicPt_minimalPeriod f (π X)
  change IsPeriodicPt f N (π X) at fixed
  rw [one] at fixed
  apply mul_inv_eq_iff_eq_mul.mp
  exact fixed

end MathMiner.SAIR0034.Mennicke
