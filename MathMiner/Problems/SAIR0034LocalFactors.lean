module

public import MathMiner.Problems.SAIR0034CongruenceProof
public import Mathlib.Data.ZMod.QuotientRing

public section

namespace MathMiner.SAIR0034

/-- The prime power dividing the level exactly at the indicated prime. -/
abbrev congruenceLocalLevel {m : ℕ} (q : m.primeFactors) :=
  (q : ℕ) ^ m.factorization q

/-- Chinese remaindering, applied to each matrix entry, splits the determinant-one
group as a product of the groups at the exact prime powers of the level. -/
noncomputable def congruenceLocalEquiv (m : ℕ) (hm : m ≠ 0) :
    CongruenceGroup m ≃* ∀ q : m.primeFactors, CongruenceGroup (congruenceLocalLevel q) :=
  (Matrix.SpecialLinearGroup.mapEquiv (Fin 2) (ZMod.equivPi m hm)).trans
    (Matrix.SpecialLinearGroup.piEquiv (Fin 2) _)

theorem congruenceLocalLevel_pairwise (m : ℕ) :
    Pairwise (fun i j : m.primeFactors ↦ (congruenceLocalLevel i).Coprime (congruenceLocalLevel j)) :=
  m.pairwise_coprime_pow_primeFactors_factorization

theorem congruenceLocalLevel_dvd {m : ℕ} (q : m.primeFactors) : congruenceLocalLevel q ∣ m :=
  Nat.ordProj_dvd _ _

/-- The upper unipotent with top right entry one. -/
@[expose] def congruenceUpperShear (m : ℕ) : CongruenceGroup m :=
  .mk !![1, 1; 0, 1] (by simp)

private theorem upperShear_conj (m : ℕ) :
    congruenceUpperShear m = (MulAut.conj (congruenceTurn m)⁻¹) (congruenceShear m)⁻¹ := by
  apply Subtype.ext
  simp [congruenceUpperShear, congruenceTurn, congruenceShear, Matrix.adjugate_fin_two]

theorem congruenceUpperShear_order (m : ℕ) : orderOf (congruenceUpperShear m) = m := by
  rw [upperShear_conj, MulEquiv.orderOf_eq, orderOf_inv, congruenceShear_order]

/-- Two elementary matrices, both of order the level, generate the whole group. -/
theorem congruenceShears_generate (m : ℕ) [NeZero m] :
    Subgroup.closure ({congruenceShear m, congruenceUpperShear m} : Set (CongruenceGroup m)) = ⊤ := by
  let K := Subgroup.closure ({congruenceShear m, congruenceUpperShear m} : Set (CongruenceGroup m))
  have hl : congruenceShear m ∈ K := Subgroup.subset_closure (by simp)
  have hu : congruenceUpperShear m ∈ K := Subgroup.subset_closure (by simp)
  have hturn : congruenceTurn m = congruenceUpperShear m * (congruenceShear m)⁻¹ *
      congruenceUpperShear m := by
    apply Subtype.ext
    simp [congruenceUpperShear, congruenceShear, congruenceTurn, Matrix.adjugate_fin_two]
  rw [eq_top_iff, ← congruenceGroup_generators m, Subgroup.closure_le]
  intro g hg
  change g ∈ K
  rcases (Set.mem_insert_iff.mp hg) with h | h
  · simpa only [h] using hl
  · have heq : g = congruenceTurn m := h
    rw [heq, hturn]
    exact K.mul_mem (K.mul_mem hu (K.inv_mem hl)) hu

end MathMiner.SAIR0034
