module

public import MathMiner.Problems.SAIR0034Finite
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Abel

public section

namespace MathMiner.SAIR0034

open Function

/-- In every nontrivial finite E13102 model, each nonidentity row and the row indexed
by its value at the common square belong to a triple of pairwise noncommuting rows. -/
theorem finiteModel_noncommuting_rows {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (law : Law13102 p) :
    ∃ e, (∀ z, p z z = e) ∧ ∀ x, x ≠ e →
      ¬ Function.Commute (p x) (p (p x e)) ∧
      ∃ z, ¬ Function.Commute (p z) (p x) ∧ ¬ Function.Commute (p z) (p (p x e)) := by
  obtain ⟨q, e, b, unit, latin, undo, autom, square, cross, alt, _⟩ := finiteModel_loop p law
  have row (a y : M) : p a y = q y (b a) := by
    obtain ⟨v, rfl⟩ := (latin a).1.surjective y
    exact (undo a v).trans (cross a v).symm
  have leftUnit (y : M) : p e y = y := by
    simpa only [(unit y).1] using undo e y
  have diag (a : M) : p a a = e := by
    simpa only [(unit a).2] using undo a e
  have atZero (a : M) : p a e = b a := (row a e).trans (unit (b a)).1
  have be : b e = e := (atZero e).symm.trans (diag e)
  have inj (a : M) : Injective (p a) := by
    simpa only [funext (row a)] using (latin (b a)).2.injective
  have cip (a y : M) : p y (p a y) = b a := by
    rw [row y, row a, cross]
  have acting (a : M) : Semiconj b (p a) (p (b a)) := by
    intro y
    rw [row a, row (b a), autom]
  have twice (a y : M) : p (b a) (p (b a) y) = p (b.symm a) y := by
    rw [row (b a), row (b a), row (b.symm a), ← (alt _ _).2, square]
    simp
  refine ⟨e, diag, ?_⟩
  intro x hx
  rw [atZero]
  let t := p x
  let u := p (b x)
  have tZero : t e = b x := atZero x
  have uStart : u (b x) = e := diag (b x)
  have forward : Semiconj b t u := acting x
  have back : Semiconj b (u^[2]) t := by
    intro y
    change b (p (b x) (p (b x) y)) = p x (b y)
    rw [twice, acting (b.symm x) y, b.apply_symm_apply]
  let v (i : ℕ) := t^[i] e
  let good (i : ℕ) := u^[i] (v i) = e
  have index (i : ℕ) : b (v i) = u^[i] e := by
    simpa only [v, be] using forward.iterate_right i e
  -- At an index where both orbits meet, a commuting row would fix its own index at zero.
  have conflict (i : ℕ) (hi : good i) (hc : Function.Commute (p (v i)) t) : v i = e := by
    have self : t^[i] (b (v i)) = e :=
      (congrArg (t^[i]) (atZero (v i)).symm).trans
        (((hc.iterate_right i e).symm).trans (diag (v i)))
    have ret : u^[2 * i] (v i) = e := by
      apply b.injective
      rw [iterate_mul, back.iterate_right i, self, be]
    rw [two_mul, iterate_add_apply, hi] at ret
    exact (inj (b x)).iterate i (hi.trans ret.symm)
  have first : good 1 := by simpa [good, v, tZero] using uStart
  have firstRow : v 1 = b x := by simpa [v] using tZero
  have noncomm : ¬ Function.Commute u t := by
    intro hc
    have h := conflict 1 first (firstRow ▸ hc)
    exact hx (b.injective ((firstRow.symm.trans h).trans be.symm))
  refine ⟨fun h ↦ noncomm h.symm, ?_⟩
  by_contra! missing
  have next (i : ℕ) (hi : good i) : good (i + 1) := by
    have hc : Function.Commute (p (v i)) u := by
      by_cases h : v i = e
      · rw [h, funext leftUnit]
        exact Commute.id_left
      · exact missing (v i) (fun hcomm ↦ h (conflict i hi hcomm))
    apply inj (v i)
    calc
      p (v i) (u^[i + 1] (v (i + 1))) = u^[i + 1] (p (v i) (t (v i))) := by
        rw [← iterate_succ_apply' t]
        exact hc.iterate_right (i + 1) _
      _ = u^[i + 1] (b x) := congrArg (u^[i + 1]) (cip x (v i))
      _ = u^[i] e := by rw [iterate_succ_apply, uStart]
      _ = p (v i) e := (index i).symm.trans (atZero (v i)).symm
  have allGood : ∀ i, good i := Nat.rec (by rfl) next
  have periodic : x ∈ periodicPts t := by
    rw [injective_iff_periodicPts_eq_univ.mp (inj x)]
    trivial
  obtain ⟨k, hk, ret⟩ := mem_periodicPts.mp periodic
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have last : v i = x := by
    simpa only [IsPeriodicPt, IsFixedPt, iterate_succ_apply, t, diag] using ret
  exact hx (last ▸ conflict i (allGood i) (last ▸ Function.Commute.refl t))


/-- A finite E13102 model in which every triple of rows contains a commuting pair is trivial. -/
private theorem subsingleton_of_commuting_pair {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (h : Law13102 p)
    (pairs : ∀ x y z, Function.Commute (p x) (p y) ∨
      Function.Commute (p z) (p x) ∨ Function.Commute (p z) (p y)) : Subsingleton M := by
  obtain ⟨e, _, triangle⟩ := finiteModel_noncommuting_rows p h
  have unique (x : M) : x = e := by
    by_contra hx
    obtain ⟨hxy, z, hzx, hzy⟩ := triangle x hx
    exact (pairs x (p x e) z).elim hxy (fun h ↦ h.elim hzx hzy)
  exact ⟨fun x y ↦ (unique x).trans (unique y).symm⟩

/-- The coordinate change that turns positive rational rows into translations. -/
private def chart (v : Rat) : Rat := if 0 ≤ v then v else 2 * v

private theorem diamond_same_sign (x y : Rat)
    (h : (x ≤ 0 ∧ y ≤ 0) ∨ (0 ≤ x ∧ 0 ≤ y)) : Function.Commute (diamond x) (diamond y) := by
  intro z
  rcases h with h | h
  · have shift (a t : Rat) (ha : a ≤ 0) : diamond a t = t - a := by
      unfold diamond
      split_ifs <;> grind
    rw [shift _ _ h.1, shift _ _ h.2, shift _ _ h.2, shift _ _ h.1]
    grind
  · have one (a t : Rat) (ha : 0 ≤ a) : chart (diamond a t) = chart t - a := by
      unfold chart diamond
      split_ifs <;> grind
    have inj : Injective chart := by
      intro a b hab
      unfold chart at hab
      split_ifs at hab <;> grind
    apply inj
    rw [one _ _ h.1, one _ _ h.2, one _ _ h.2, one _ _ h.1]
    grind

/-- Every finite homomorphic image of a nonempty submagma of Le Floch's rational
model is trivial. This applies to the full rational model and its dyadic submagma. -/
theorem rational_submagma_finite_image {S M : Type} [Nonempty S] [Finite M]
    (s : S → S → S) (i : S → Rat) (injective : Injective i)
    (embed : ∀ a b, i (s a b) = diamond (i a) (i b))
    (p : M → M → M) (f : S → M) (onto : Surjective f)
    (hom : ∀ a b, f (s a b) = p (f a) (f b)) : Subsingleton M := by
  have : Nonempty M := Nonempty.map f inferInstance
  have slaw : Law13102 s := by
    intro x y z
    apply injective
    simpa only [embed] using satisfies (i x) (i y) (i z)
  have plaw : Law13102 p := by
    rintro a b c
    obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    obtain ⟨z, rfl⟩ := onto c
    simpa only [hom] using congrArg f (slaw x y z)
  have pair (x y : S) (h : (i x ≤ 0 ∧ i y ≤ 0) ∨ (0 ≤ i x ∧ 0 ≤ i y)) :
      Function.Commute (p (f x)) (p (f y)) := by
    intro z
    obtain ⟨w, rfl⟩ := onto z
    have comm : s x (s y w) = s y (s x w) := by
      apply injective
      simpa only [embed] using diamond_same_sign (i x) (i y) h (i w)
    simpa only [hom] using congrArg f comm
  apply subsingleton_of_commuting_pair p plaw
  intro a b c
  obtain ⟨x, rfl⟩ := onto a
  obtain ⟨y, rfl⟩ := onto b
  obtain ⟨z, rfl⟩ := onto c
  rcases le_total (i x) 0 with hx | hx <;> rcases le_total (i y) 0 with hy | hy <;>
    rcases le_total (i z) 0 with hz | hz <;>
    first | exact Or.inl (pair x y (by tauto)) | exact Or.inr (Or.inl (pair z x (by tauto))) |
      exact Or.inr (Or.inr (pair z y (by tauto)))

/-- An alternative loop, affine in each variable over an abelian group, is flexible. -/
private theorem flexible_of_affine {M : Type} [AddCommGroup M] (q : M → M → M) (e : M)
    (unit : ∀ x, q e x = x ∧ q x e = x)
    (alt : ∀ x y, q (q x x) y = q x (q x y) ∧ q y (q x x) = q (q y x) x)
    (left : ∀ a x y z, q a (x - y + z) = q a x - q a y + q a z)
    (right : ∀ a x y z, q (x - y + z) a = q x a - q y a + q z a) :
    ∀ x y, q (q x y) x = q x (q y x) := by
  let A (x y z : M) := q (q x y) z - q x (q y z)
  have map₁ (x y z a b : M) : A (x - y + z) a b = A x a b - A y a b + A z a b := by
    dsimp [A]
    rw [right, right, right]
    abel
  have map₂ (x y z a b : M) : A a (x - y + z) b = A a x b - A a y b + A a z b := by
    dsimp [A]
    rw [left, right, right, left]
    abel
  have e₁ (a b : M) : A e a b = 0 := by simp [A, (unit _).1]
  have e₂ (a b : M) : A a e b = 0 := by simp [A, (unit _).1, (unit _).2]
  have zero₁ (a b : M) : A a a b = 0 := sub_eq_zero.mpr (alt a b).1
  have zero₂ (a b : M) : A b a a = 0 := sub_eq_zero.mpr (alt a b).2.symm
  intro x y
  have diag := zero₁ (x - e + y) x
  rw [map₁, e₁, map₂, map₂, e₂, e₂, zero₁, zero₁, zero₂] at diag
  exact sub_eq_zero.mp (by simpa using diag : A x y x = 0)

/-- No nontrivial finite E13102 model has all its rows affine over a fixed abelian group.
The linear parts of the rows may vary arbitrarily with their indices. An affine map
is expressed intrinsically by preservation of the ternary operation x - y + z. -/
theorem finiteModel_affine_rows_subsingleton {M : Type} [AddCommGroup M] [Finite M]
    (p : M → M → M) (law : Law13102 p)
    (affine : ∀ a x y z, p a (x - y + z) = p a x - p a y + p a z) : Subsingleton M := by
  obtain ⟨q, e, b, unit, latin, undo, _, _, cross, alt, twoSided⟩ := finiteModel_loop p law
  have reverse (a y : M) : q a (p a y) = y := by
    obtain ⟨v, rfl⟩ := (latin a).1.surjective y
    rw [undo]
  have pinj (a : M) : Injective (p a) := (show LeftInverse (q a) (p a) from reverse a).injective
  have left (a x y z : M) : q a (x - y + z) = q a x - q a y + q a z := by
    apply pinj a
    rw [undo, affine, undo, undo, undo]
  have other (a x : M) : q x a = p (b.symm a) x := by
    simpa only [reverse, b.apply_symm_apply] using cross (b.symm a) (p (b.symm a) x)
  have right (a x y z : M) : q (x - y + z) a = q x a - q y a + q z a := by
    simpa only [other] using affine (b.symm a) x y z
  have flex := flexible_of_affine q e unit alt left right
  have unique (x : M) : x = e := by
    have xr : q x (b x) = e := by simpa only [(unit x).2] using cross x e
    apply twoSided x (b x) xr
    apply (latin x).1.injective
    rw [← flex, xr, (unit x).1, (unit x).2]
  exact ⟨fun x y ↦ (unique x).trans (unique y).symm⟩

end MathMiner.SAIR0034
