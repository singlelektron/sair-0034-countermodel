module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

public section

namespace MathMiner.SAIR0034

/-- For levels prime to three, centralizing the image of the congruence kernel by the
diagonal generator already implies that this image commutes with the whole group. -/
theorem centralizes_level_kernel {D Q L : Type*} [Group D] [Group Q] [Group L]
    (f : D →* Q) (red : D →* L) (l s d : D) {m : ℕ}
    (gen : Subgroup.closure ({l, s, d} : Set D) = ⊤)
    (dilate : d⁻¹ * l * d = l ^ 4) (rotate : s ^ 2 = (s * l) ^ 3)
    (level : f l ^ m = 1) (cop : m.Coprime 3)
    (diagonal : ∀ x : D, red x = 1 → Commute (f d) (f x)) :
    ∀ x y : D, red x = 1 → Commute (f y) (f x) := by
  let F := f.rangeRestrict
  let N := red.ker.map F
  have : N.Normal := (red.normal_ker).map F f.rangeRestrict_surjective
  let K := (Subgroup.centralizer (N : Set f.range)).comap F
  let proj := QuotientGroup.mk' K
  have hdK : d ∈ K := by
    change F d ∈ Subgroup.centralizer (N : Set f.range)
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact Subtype.ext (diagonal x hx).symm.eq
  have hd : proj d = 1 := (QuotientGroup.eq_one_iff _).mpr hdK
  have h3 : proj l ^ 3 = 1 := by
    have h : proj l = proj l ^ 4 := by simpa [hd] using congrArg proj dilate
    apply mul_right_cancel (b := proj l)
    rw [← pow_succ, one_mul, ← h]
  have hm : proj l ^ m = 1 := by
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    change F (l ^ m) ∈ Subgroup.centralizer (N : Set f.range)
    have zero : F (l ^ m) = 1 := Subtype.ext (by simpa [F] using level)
    rw [zero]
    exact Subgroup.one_mem _
  have hl : proj l = 1 := by
    apply orderOf_eq_one_iff.mp
    exact Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm)
      (orderOf_dvd_of_pow_eq_one h3))
  have hs : proj s = 1 := by
    have h : proj s ^ 2 = proj s ^ 3 := by simpa [hl] using congrArg proj rotate
    apply mul_left_cancel (a := proj s ^ 2)
    simpa [← pow_succ] using h.symm
  have full : K = ⊤ := by
    apply top_unique
    rw [← gen, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact (QuotientGroup.eq_one_iff _).mp hl
    · exact (QuotientGroup.eq_one_iff _).mp hs
    · exact hdK
  intro x y hx
  have hy : y ∈ K := full ▸ Subgroup.mem_top _
  have hxy := (Subgroup.mem_centralizer_iff.mp hy) (F x) (show F x ∈ N from ⟨x, hx, rfl⟩)
  exact (congrArg Subtype.val hxy).symm

end MathMiner.SAIR0034
