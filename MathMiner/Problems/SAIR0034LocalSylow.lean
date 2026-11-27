module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic

/-!
# Cross-characteristic odd subgroups of SL₂ over a residue ring

Reduction modulo the residue prime is faithful on the given subgroup.
After extension to a finite field of cardinality congruent to one modulo
the subgroup prime, the split diagonal torus has index prime to it.
-/

public section

namespace MathMiner.SAIR0034

open Matrix
open scoped MatrixGroups

private noncomputable def splitTorus (F : Type*) [Field F] : Fˣ →* SL(2, F) where
  toFun u := SpecialLinearGroup.diag2 (u : F) u.ne_zero
  map_one' := Subtype.ext <| by simp [SpecialLinearGroup.diag2_coe, ← Matrix.diagonal_one]
  map_mul' u v := Subtype.ext <| by
    simp [SpecialLinearGroup.diag2_coe, Matrix.diagonal_mul_diagonal, mul_comm]

private theorem splitTorus_injective (F : Type*) [Field F] :
    Function.Injective (splitTorus F) := by
  intro u v h
  apply Units.ext
  exact congrArg (fun g : SL(2, F) ↦ g 0 0) h

/-- The coset action conjugates a p-subgroup into any subgroup of prime-to-p index. -/
private theorem cyclic_of_cyclic_index {G P : Type*} [Group G] [Group P] {p : ℕ}
    [Fact p.Prime] (hp : IsPGroup p P) (f : P →* G) (hf : Function.Injective f)
    (D : Subgroup G) [IsCyclic D] (hindex : ¬ p ∣ D.index) : IsCyclic P := by
  let : MulAction P (G ⧸ D) := MulAction.compHom _ f
  obtain ⟨q, hq⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ D) hindex
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  let φ := (MulAut.conj g⁻¹).toMonoidHom.comp f
  have hm (x : P) : φ x ∈ D := by
    have h := (hq x).symm
    change (QuotientGroup.mk g : G ⧸ D) = QuotientGroup.mk (f x * g) at h
    simpa [φ, mul_assoc] using QuotientGroup.eq.mp h
  exact isCyclic_of_injective (φ.codRestrict D hm)
    (fun _ _ h ↦ hf ((MulAut.conj g⁻¹).injective (congrArg Subtype.val h)))

private theorem splitTorus_index (F : Type*) [Field F] [Fintype F] :
    (splitTorus F).range.index = Fintype.card F * (Fintype.card F + 1) := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hr : Nat.card (splitTorus F).range = q - 1 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective (splitTorus_injective F)).toEquiv]
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  have hc := (splitTorus F).range.index_mul_card
  rw [hr, Matrix.card_SL_field, Fin.prod_univ_two] at hc
  change _ * (q - 1) = ((q ^ 2 - q ^ 0) * (q ^ 2 - q ^ 1)) / (q - 1) at hc
  obtain ⟨k, hk⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  change _ = q * (q + 1)
  rw [hk] at hc ⊢
  have h1 : (k + 2) ^ 2 - (k + 2) ^ 0 = (k + 1) * (k + 3) := by
    apply Nat.sub_eq_of_eq_add; ring
  have h2 : (k + 2) ^ 2 - (k + 2) ^ 1 = (k + 2) * (k + 1) := by
    apply Nat.sub_eq_of_eq_add; ring
  have h3 : (k + 2) - 1 = k + 1 := by omega
  rw [h1, h2, h3, show (k + 1) * (k + 3) * ((k + 2) * (k + 1)) =
    (k + 2) * (k + 3) * (k + 1) * (k + 1) by ring, Nat.mul_div_cancel _ (by omega)] at hc
  exact Nat.eq_of_mul_eq_mul_right (by omega) hc

/-- A matrix congruent to one modulo the residue prime and of prime-to-residue
order has invertible geometric sum, so the matrix equals one. -/
private theorem primePower_reduction_injective {p l a : ℕ} [hp : Fact p.Prime]
    [hl : Fact l.Prime] (hne : p ≠ l) (ha : 0 < a)
    (P : Subgroup (SL(2, ZMod (l ^ a)))) (hP : IsPGroup p P) :
    Function.Injective ((SpecialLinearGroup.map
      (ZMod.castHom (dvd_pow_self l ha.ne') (ZMod l))).comp P.subtype) := by
  let f := ZMod.castHom (dvd_pow_self l ha.ne') (ZMod l)
  let ρ := (SpecialLinearGroup.map f).comp P.subtype
  change Function.Injective ρ
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  obtain ⟨k, hk⟩ := hP z
  let X : Matrix (Fin 2) (Fin 2) (ZMod (l ^ a)) := z.val.val
  let S := ∑ i ∈ Finset.range (p ^ k), X ^ i
  have hX : f.mapMatrix X = 1 := congrArg Subtype.val hz
  have hXpow : X ^ (p ^ k) = 1 := by
    simpa [X, SpecialLinearGroup.coe_pow] using
      congrArg (fun z : P ↦ (z.val : Matrix (Fin 2) (Fin 2) (ZMod (l ^ a)))) hk
  have hS : f.mapMatrix S = (p ^ k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) := by
    simp only [S, map_sum, map_pow, hX, one_pow, Finset.sum_const, Finset.card_range]
  have hn : (p : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ hne ((Nat.dvd_prime hp.out).mp hd |>.resolve_left hl.out.ne_one).symm
  have hdet : f S.det ≠ 0 := by
    rw [f.map_det, hS]
    rw [← Nat.cast_smul_eq_nsmul (ZMod l), Matrix.det_smul]
    simp [hn]
  have hunit : IsUnit S.det := by
    let : NeZero (l ^ a) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
    have hb := ZMod.natCast_zmod_val S.det
    rw [← hb] at hdet ⊢
    rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hdet
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hl.out ha).mpr hdet
  have hzero : (X - 1) * S = 0 := by
    rw [show (X - 1) * S = X ^ (p ^ k) - 1 from mul_geom_sum .., hXpow, sub_self]
  have he : X - 1 = 0 := ((Matrix.isUnit_iff_isUnit_det S).mpr hunit).mul_right_cancel
    (by simpa using hzero)
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp he))

/-- A subgroup of prime-power order in SL₂ over a finite prime-power residue
ring is cyclic if its prime is odd and differs from the residue characteristic. -/
theorem isCyclic_slTwo_zmod_prime_pow_of_isPGroup {p l a : ℕ} [hp : Fact p.Prime]
    [hl : Fact l.Prime] (hp2 : p ≠ 2) (hne : p ≠ l)
    (P : Subgroup (SL(2, ZMod (l ^ a)))) (hP : IsPGroup p P) : IsCyclic P := by
  classical
  cases a with
  | zero =>
    have : Subsingleton (ZMod (l ^ 0)) := by simp only [pow_zero]; infer_instance
    have : Subsingleton (SL(2, ZMod (l ^ 0))) := ⟨fun x y ↦
      Matrix.SpecialLinearGroup.ext x y (fun _ _ ↦ Subsingleton.elim ..)⟩
    infer_instance
  | succ a =>
    let K := GaloisField l (p - 1)
    let : Fintype K := Fintype.ofFinite K
    let red := (SpecialLinearGroup.map
      (ZMod.castHom (dvd_pow_self l (Nat.succ_ne_zero a)) (ZMod l))).comp P.subtype
    let incl := SpecialLinearGroup.map (n := Fin 2) (algebraMap (ZMod l) K)
    have hred : Function.Injective red := primePower_reduction_injective hne (by omega) P hP
    have hincl : Function.Injective incl := by
      intro x y h
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      exact (algebraMap (ZMod l) K).injective (congrArg (fun z : SL(2, K) ↦ z i j) h)
    have : IsCyclic (splitTorus K).range :=
      isCyclic_of_surjective _ (splitTorus K).rangeRestrict_surjective
    apply cyclic_of_cyclic_index hP (incl.comp red) (hincl.comp hred) (splitTorus K).range
    have hexp : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
    rw [splitTorus_index, ← Nat.card_eq_fintype_card, GaloisField.card l _ hexp]
    have hcp : l.Coprime p := (Nat.coprime_primes hl.out hp.out).mpr hne.symm
    have hq := Nat.ModEq.pow_card_sub_one_eq_one hp.out hcp
    intro hd
    have h2 : p ∣ 2 := ((hq.mul (hq.add_right 1)).dvd_iff (dvd_refl p)).mp hd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.out.ne_one)

end MathMiner.SAIR0034
