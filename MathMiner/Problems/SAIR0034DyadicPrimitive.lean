module

public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Primitive dyadic rows

J. Mennicke, *On Ihara's modular group* (1967), §2, p. 205, reduces the
first-row calculation to relatively prime integral coordinates. The proof
below makes the common dyadic unit in that normalization explicit.

https://doi.org/10.1007/BF01425756
-/

public section

namespace MathMiner.SAIR0034

/-- The ring of dyadic rational numbers. -/
abbrev DyadicRing := Localization.Away (2 : ℤ)

/-- Reduction of dyadic rationals modulo an odd level. -/
noncomputable def dyadicReduction (m : ℕ) (hm : Odd m) : DyadicRing →+* ZMod m :=
  Localization.awayLift (Int.castRingHom (ZMod m)) 2 (by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr hm.coprime_two_left)

/-- A unimodular dyadic row has primitive integer coordinates up to a common unit. -/
theorem dyadicPrimitive {a b : DyadicRing} (h : IsCoprime a b) :
    ∃ (u : DyadicRingˣ) (A B : ℤ), IsCoprime A B ∧
      a = (u : DyadicRing) * (A : DyadicRing) ∧ b = (u : DyadicRing) * (B : DyadicRing) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (2 : ℤ))
    (fun i : Bool ↦ if i then b else a)
  obtain ⟨x, hx⟩ := hd false
  obtain ⟨y, hy⟩ := hd true
  simp [Algebra.smul_def] at hx hy
  obtain ⟨v, hv⟩ := IsLocalization.map_units DyadicRing d
  obtain ⟨A, B, hA, hB, hAB⟩ := extract_gcd x y
  let c : DyadicRing := (v⁻¹ : DyadicRingˣ) * ((gcd x y : ℤ) : DyadicRing)
  have unscale (z : DyadicRing) (w t : ℤ) (hw : (w : DyadicRing) = (d.val : DyadicRing) * z)
      (ht : w = gcd x y * t) : z = c * (t : DyadicRing) := by
    simpa only [c, mul_assoc, ← Int.cast_mul, ← ht] using
      ((v.inv_mul_eq_iff_eq_mul (b := (w : DyadicRing)) (c := z)).mpr (by simpa [hv] using hw)).symm
  have ha := unscale a x A hx hA
  have hb := unscale b y B hy hB
  obtain ⟨u, hu⟩ := h.isUnit_of_dvd' ⟨_, ha⟩ ⟨_, hb⟩
  exact ⟨u, A, B, (gcd_isUnit_iff _ _).mp hAB, hu ▸ ha, hu ▸ hb⟩

/-- The kernel of reduction at an odd level consists of its dyadic multiples. -/
theorem dyadicReduction_eq_zero_iff (m : ℕ) (hm : Odd m) (z : DyadicRing) :
    dyadicReduction m hm z = 0 ↔ (m : DyadicRing) ∣ z := by
  constructor
  · intro hz
    obtain ⟨d, x, hx⟩ := IsLocalization.exists_integer_multiple' (Submonoid.powers (2 : ℤ)) z
    have hx0 : (x : ZMod m) = 0 := by simpa [hz] using congrArg (dyadicReduction m hm) hx
    obtain ⟨k, hk⟩ := (CharP.intCast_eq_zero_iff (ZMod m) m x).mp hx0
    obtain ⟨u, hu⟩ := IsLocalization.map_units DyadicRing d
    refine ⟨(k : DyadicRing) * ↑u⁻¹, ?_⟩
    simpa [hk, ← hu, mul_assoc] using (congrArg (· * (↑u⁻¹ : DyadicRing)) hx).symm
  · rintro ⟨k, rfl⟩
    simp

/-- If a row entry reduces to a unit, each integer factor of that entry is coprime
to the level. In particular this holds for the first primitive coordinate. -/
theorem dyadic_isCoprime_level_of_factor {m : ℕ} {hm : Odd m} {a c : DyadicRing} {A : ℤ}
    (h : IsUnit (dyadicReduction m hm a)) (ha : a = c * (A : DyadicRing)) :
    IsCoprime A (m : ℤ) := by
  rw [ha, map_mul, map_intCast] at h
  exact ((ZMod.isUnit_intCast_iff_isCoprime A m).mp (isUnit_of_mul_isUnit_right h)).symm

end MathMiner.SAIR0034
