module

public import Mathlib.NumberTheory.LSeries.PrimesInAP

public section

namespace MathMiner.SAIR0034

/-- The two choices of primes in Mennicke's first-row argument. If an integer N
imposes the same period on primes in both opposite residue classes, then N is one. -/
theorem period_eq_one_of_signed_prime_residues {N n : ℕ} {a : ℤ}
    (hN : 0 < N) (hn : 0 < n) (ha : IsCoprime a (n : ℤ))
    (hper : ∀ q : ℕ, q.Prime → 2 < q →
      ((q : ℤ) ≡ a [ZMOD n] ∨ -(q : ℤ) ≡ a [ZMOD n]) → 2 * N ∣ q - 1) : N = 1 := by
  obtain ⟨p, hpl, hpp, hp⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 hn.ne' ha
  have one_mod {t : ℕ} (ht : 2 < t) (dvd : 2 * N ∣ t - 1) :
      (t : ℤ) ≡ 1 [ZMOD (2 * N : ℕ)] := by
    exact_mod_cast ((Nat.modEq_iff_dvd' (show 1 ≤ t by omega)).mpr dvd).symm
  have hpone := one_mod hpl (hper p hpp hpl (Or.inl hp))
  have hcp : IsCoprime (p : ℤ) (n : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hp.symm
    rw [hk]
    simpa using ha
  have hcperiod : IsCoprime (p : ℤ) ((2 * N : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hpone.symm
    rw [hk]
    simpa using (isCoprime_one_left : IsCoprime (1 : ℤ) ((2 * N : ℕ) : ℤ))
  have hc : IsCoprime (-(p : ℤ)) ((n * (2 * N) : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact (hcp.mul_right hcperiod).neg_left
  obtain ⟨q, hql, hqp, hq⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by positivity) hc
  have hqclass : -(q : ℤ) ≡ a [ZMOD n] := by
    have h := hq.of_dvd (show (n : ℤ) ∣ ((n * (2 * N) : ℕ) : ℤ) by simp)
    exact (by simpa using h.neg : -(q : ℤ) ≡ p [ZMOD n]).trans hp
  have hqone := one_mod hql (hper q hqp hql (Or.inr hqclass))
  have hminus : (1 : ℤ) ≡ -1 [ZMOD (2 * N : ℕ)] :=
    hqone.symm.trans ((hq.of_dvd (by simp)).trans hpone.neg)
  have htwo : ((2 * N : ℕ) : ℤ) ∣ 2 := by
    simpa using (Int.modEq_iff_dvd.mp hminus.symm)
  have hd : 2 * N ∣ 2 := by exact_mod_cast htwo
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

end MathMiner.SAIR0034
