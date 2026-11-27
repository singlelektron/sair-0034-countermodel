module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Noncancellation for reduced words in the dyadic modular group

In the adjacent integral matrix group a letter has top-right entry divided by two.
Clearing this denominator sends a letter outside the intersection to the matrix
unit in position (0,1) modulo two. Every intervening integral letter has odd
bottom-left entry and preserves this residue in the alternating product.
-/

public section

namespace MathMiner.SAIR0034.DyadicTree

open Matrix
open scoped MatrixGroups

/-- The integral copy in the rational special linear group. -/
@[expose] def integral : SL(2, ℤ) →* SL(2, ℚ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)

/-- The adjacent integral copy, obtained by conjugation by diag(1,2). -/
@[expose] def twisted : SL(2, ℤ) →* SL(2, ℚ) where
  toFun g := .mk !![(g 0 0 : ℚ), (g 0 1 : ℚ) / 2; 2 * (g 1 0 : ℚ), (g 1 1 : ℚ)] (by
    have hd := Matrix.det_fin_two g.val
    rw [g.det_coe] at hd
    have h : (1 : ℤ) = g 0 0 * g 1 1 - g 0 1 * g 1 0 := hd
    have h' := congrArg (fun z : ℤ ↦ (z : ℚ)) h
    push_cast at h'
    simp [Matrix.det_fin_two_of]
    linear_combination -h')
  map_one' := Subtype.ext <| by norm_num [Matrix.one_fin_two]; exact Matrix.one_fin_two.symm
  map_mul' a b := Subtype.ext <| by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    constructor <;> constructor <;> ring

/-- The two copies generate the subgroup on which reduced words are evaluated. -/
@[expose] def dyadicSubgroup : Subgroup (SL(2, ℚ)) := integral.range ⊔ twisted.range

theorem twisted_coe (b : SL(2, ℤ)) : ((twisted b).val) =
    !![(b 0 0 : ℚ), (b 0 1 : ℚ) / 2; 2 * (b 1 0 : ℚ), (b 1 1 : ℚ)] := rfl

/-- A reduced sequence beginning and ending in the adjacent copy. -/
inductive Interior where
  | last (b : SL(2, ℤ)) (hb : Odd (b 0 1))
  | cons (b : SL(2, ℤ)) (hb : Odd (b 0 1)) (a : SL(2, ℤ)) (ha : Odd (a 1 0))
      (tail : Interior)

/-- Evaluate a reduced sequence against any two homomorphisms out of the integral group. -/
@[expose] def Interior.eval {G : Type*} [Group G] (w : Interior) (x y : SL(2, ℤ) →* G) : G :=
  match w with
  | .last b _ => y b
  | .cons b _ a _ tail => y b * x a * tail.eval x y

/-- Entrywise identification of the two copies on their common subgroup. -/
theorem twisted_eq_integral_iff (b a : SL(2, ℤ)) :
    twisted b = integral a ↔ b 0 0 = a 0 0 ∧ b 0 1 = 2 * a 0 1 ∧
      2 * b 1 0 = a 1 0 ∧ b 1 1 = a 1 1 := by
  have he (i j : Fin 2) : integral a i j = (a i j : ℚ) := rfl
  constructor
  · intro h
    have h00 := congrArg (fun z : SL(2, ℚ) ↦ z 0 0) h
    have h01 := congrArg (fun z : SL(2, ℚ) ↦ z 0 1) h
    have h10 := congrArg (fun z : SL(2, ℚ) ↦ z 1 0) h
    have h11 := congrArg (fun z : SL(2, ℚ) ↦ z 1 1) h
    change (b 0 0 : ℚ) = (a 0 0 : ℚ) at h00
    change (b 0 1 : ℚ) / 2 = (a 0 1 : ℚ) at h01
    change 2 * (b 1 0 : ℚ) = (a 1 0 : ℚ) at h10
    change (b 1 1 : ℚ) = (a 1 1 : ℚ) at h11
    have off : (b 0 1 : ℚ) = 2 * (a 0 1 : ℚ) := by linarith
    exact ⟨by exact_mod_cast h00, by exact_mod_cast off,
      by exact_mod_cast h10, by exact_mod_cast h11⟩
  · rintro ⟨h00, h01, h10, h11⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rw [he]
    · change (b 0 0 : ℚ) = _; rw [h00]; rfl
    · change (b 0 1 : ℚ) / 2 = _; rw [h01]; push_cast; ring
    · change 2 * (b 1 0 : ℚ) = _; exact_mod_cast h10
    · change (b 1 1 : ℚ) = _; rw [h11]; rfl

/-- An adjacent-copy matrix lies in the integral copy if its top-right
entry before conjugation is even. -/
theorem exists_integral_of_even (b : SL(2, ℤ)) (h : Even (b 0 1)) :
    ∃ a : SL(2, ℤ), twisted b = integral a := by
  obtain ⟨k, hk⟩ := h
  let a : SL(2, ℤ) := .mk !![b 0 0, k; 2 * b 1 0, b 1 1] (by
    have hd : b 0 0 * b 1 1 - b 0 1 * b 1 0 = 1 := (det_fin_two b.val).symm.trans b.det_coe
    simp [det_fin_two_of]
    rw [hk] at hd
    linear_combination hd)
  exact ⟨a, (twisted_eq_integral_iff b a).mpr ⟨rfl, by change b 0 1 = 2 * k; omega, rfl, rfl⟩⟩

/-- An integral matrix lies in the adjacent copy if its bottom-left entry is even. -/
theorem exists_twisted_of_even (a : SL(2, ℤ)) (h : Even (a 1 0)) :
    ∃ b : SL(2, ℤ), integral a = twisted b := by
  obtain ⟨k, hk⟩ := h
  let b : SL(2, ℤ) := .mk !![a 0 0, 2 * a 0 1; k, a 1 1] (by
    have hd : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := (det_fin_two a.val).symm.trans a.det_coe
    simp [det_fin_two_of]
    rw [hk] at hd
    linear_combination hd)
  exact ⟨b, ((twisted_eq_integral_iff b a).mpr ⟨rfl, rfl, by change 2 * k = a 1 0; omega, rfl⟩).symm⟩

private abbrev castQ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ :=
  (Int.castRingHom ℚ).mapMatrix
private abbrev modTwo : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  (Int.castRingHom (ZMod 2)).mapMatrix
private abbrev marker : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]

private def doubled (b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2 * b 0 0, b 0 1; 4 * b 1 0, 2 * b 1 1]

private theorem doubled_rat (b : SL(2, ℤ)) :
    castQ (doubled b) = (2 : ℚ) • (twisted b).val := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubled, twisted_coe, castQ, RingHom.mapMatrix_apply]
  <;> ring

private theorem doubled_mod (b : SL(2, ℤ)) (hb : Odd (b 0 1)) :
    modTwo (doubled b) = marker := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubled, marker, modTwo, RingHom.mapMatrix_apply, hb.intCast_zmod_two,
      show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide]

private theorem marker_step (a : SL(2, ℤ)) (ha : Odd (a 1 0)) :
    marker * modTwo a.val * marker = marker := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [marker, modTwo, RingHom.mapMatrix_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      ha.intCast_zmod_two]

private theorem Interior.cleared (w : Interior) :
    ∃ (n : ℕ) (N : Matrix (Fin 2) (Fin 2) ℤ),
      castQ N = (2 : ℚ) ^ (n + 1) • (w.eval integral twisted).val ∧ modTwo N = marker := by
  induction w with
  | last b hb =>
    exact ⟨0, doubled b, by simpa [Interior.eval] using doubled_rat b, doubled_mod b hb⟩
  | cons b hb a ha w ih =>
    obtain ⟨n, N, hN, hmod⟩ := ih
    refine ⟨n + 1, doubled b * a.val * N, ?_, ?_⟩
    · rw [map_mul, map_mul, doubled_rat, hN]
      change (2 : ℚ) • (twisted b).val * (integral a).val *
        ((2 : ℚ) ^ (n + 1) • (w.eval integral twisted).val) =
        (2 : ℚ) ^ (n + 1 + 1) • ((twisted b).val * (integral a).val * (w.eval integral twisted).val)
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
          pow_succ (2 : ℚ) (n + 1), mul_comm 2]
    · rw [map_mul, map_mul, doubled_mod b hb, hmod, marker_step a ha]

/-- A reduced alternating sequence containing an adjacent-copy letter cannot
represent an integral matrix. -/
theorem Interior.not_integral (w : Interior) (a : SL(2, ℤ)) :
    w.eval integral twisted ≠ integral a := by
  intro heq
  obtain ⟨n, N, hN, hmod⟩ := w.cleared
  rw [heq] at hN
  have h := congrArg (fun v : Matrix (Fin 2) (Fin 2) ℚ ↦ v 0 1) hN
  change (N 0 1 : ℚ) = (2 : ℚ) ^ (n + 1) * (a 0 1 : ℚ) at h
  have hi : N 0 1 = (2 : ℤ) ^ (n + 1) * a 0 1 := by exact_mod_cast h
  have hodd := congrArg (fun v : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ v 0 1) hmod
  change (N 0 1 : ZMod 2) = 1 at hodd
  rw [hi] at hodd
  simp [pow_succ, show (2 : ZMod 2) = 0 by decide] at hodd

end MathMiner.SAIR0034.DyadicTree
