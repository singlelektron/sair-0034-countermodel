module

public import Mathlib.Data.Fintype.Card
public import MathMiner.Problems.SAIR0034

public section

namespace MathMiner.SAIR0034

/-- Left division in a nonempty finite model of E13102 defines a loop on the same carrier.
Its two alternative identities are displayed in the penultimate conjunct. The last conjunct
says that a two-sided inverse can exist only at the identity element. -/
theorem finiteModel_loop {M : Type} [Finite M] [Nonempty M] (p : M → M → M) (law : Law13102 p) :
    ∃ (q : M → M → M) (o : M) (b : M ≃ M),
      (∀ y, q o y = y ∧ q y o = y) ∧
      (∀ y, Function.Bijective (q y) ∧ Function.Bijective (fun x ↦ q x y)) ∧
      (∀ x y, p x (q x y) = y) ∧
      (∀ x y, b (q x y) = q (b x) (b y)) ∧
      (∀ x, q x x = b.symm (b.symm x)) ∧
      (∀ x y, q (q x y) (b x) = y) ∧
      (∀ x y, q (q x x) y = q x (q x y) ∧ q y (q x x) = q (q y x) x) ∧
      (∀ x y, q x y = o → q y x = o → x = o) := by
  classical
  let k : M := Classical.choice ‹Nonempty M›
  -- The law says that every row map a y is a left inverse of every map c z.
  let a (y x : M) := p y (p x y)
  let c (z x : M) := p z (p x (p x z))
  have ac (y z : M) : Function.LeftInverse (a y) (c z) := fun x ↦ (law x y z).symm
  have cSur (z : M) : Function.Surjective (c z) :=
    Finite.injective_iff_surjective.mp (ac k z).injective
  have aInj (y : M) : Function.Injective (a y) :=
    Finite.injective_iff_surjective.mpr (ac y k).surjective
  let b : M ≃ M := Equiv.ofBijective (a k) ⟨aInj k, (ac k k).surjective⟩
  have ident (y x : M) : p y (p x y) = b x := by
    obtain ⟨v, rfl⟩ := cSur k x
    exact (ac y k v).trans (ac k k v).symm
  have lsur (y : M) : Function.Surjective (p y) := by
    intro v
    obtain ⟨x, h⟩ := b.surjective v
    exact ⟨p x y, (ident y x).trans h⟩
  have lb (y : M) : Function.Bijective (p y) := Finite.surjective_iff_bijective.mp (lsur y)
  have rb (y : M) : Function.Bijective (fun x ↦ p x y) := by
    apply Finite.injective_iff_bijective.mp
    intro x z h
    exact aInj y (congrArg (p y) h)
  have cinv (z x : M) : c z x = b.symm x :=
    b.injective ((ac k z x).trans (b.apply_symm_apply x).symm)
  have sq (x y : M) : p x (p x y) = p (b.symm (b.symm x)) y :=
    (lb y).1 ((cinv y x).trans ((ident y _).trans (b.apply_symm_apply _)).symm)
  -- Finiteness gives division on both sides. All squares have the same value o.
  obtain ⟨o, ho⟩ := (rb k).2 k
  have ofix : b.symm (b.symm o) = o := (rb k).1 (by simpa only [ho] using (sq o k).symm)
  have oid (y : M) : p o y = y := (lb o).1 (by simpa only [ofix] using sq o y)
  have bo : b o = o := (ident o o).symm.trans ((congrArg (p o) (oid o)).trans (oid o))
  have diag (x : M) : p x x = o := by simpa only [oid, bo] using ident x o
  have map (x y : M) : p (b x) (b y) = b (p x y) := by
    have h : p (p x y) (b x) = b y := by simpa only [ident] using ident (p x y) y
    simpa only [h] using ident (b x) (p x y)
  -- Use left division in the original magma as the new multiplication.
  let l (x : M) : M ≃ M := Equiv.ofBijective (p x) (lb x)
  let q (x y : M) := (l x).symm y
  have pq (x y : M) : p x (q x y) = y := (l x).apply_symm_apply y
  have qp (x y : M) : q x (p x y) = y := (l x).symm_apply_apply y
  have qid (x : M) : q o x = x ∧ q x o = x :=
    ⟨(lb o).1 ((pq o x).trans (oid x).symm), (lb x).1 ((pq x o).trans (diag x).symm)⟩
  have qri (y : M) : Function.Injective (fun x ↦ q x y) := by
    intro x z hx
    exact (rb (q x y)).1 ((pq x y).trans (by simpa only [hx] using (pq z y).symm))
  -- The crossed-inverse identity for the new operation identifies its right inverses.
  have cip (x y : M) : q (q x y) (b x) = y := by
    apply (lb (q x y)).1
    simpa only [pq] using (ident (q x y) x).symm
  have qsq (x y : M) : q x (q x y) = q (b.symm (b.symm x)) y := by
    apply (lb (b.symm (b.symm x))).1
    rw [← sq, pq, pq, pq]
  have splitSq (x : M) : q x x = b.symm (b.symm x) := by
    simpa only [(qid x).2, (qid _).2] using qsq x o
  have q2 (x y : M) : q y x = p (b.symm x) y := by
    have h := cip (b.symm x) (p (b.symm x) y)
    simpa only [qp, b.apply_symm_apply] using h
  refine ⟨q, o, b, qid, fun y ↦ ⟨(l y).symm.bijective,
    Finite.injective_iff_bijective.mp (qri y)⟩, pq, ?_, splitSq, cip, ?_, ?_⟩
  · intro x y
    apply (lb (b x)).1
    rw [map, pq, pq]
  · intro x y
    constructor
    · rw [splitSq, ← qsq]
    · rw [splitSq, q2 (b.symm (b.symm x)) y, q2 x (q y x), q2 x y, sq]
  · intro x y hxy hyx
    have h : b x = y := ((qid (b x)).1).symm.trans (by simpa only [hxy] using cip x y)
    have h' : b y = x := ((qid (b y)).1).symm.trans (by simpa only [hyx] using cip y x)
    have ix : b.symm x = y := (congrArg b.symm h').symm.trans (b.symm_apply_apply y)
    have iy : b.symm y = x := (congrArg b.symm h).symm.trans (b.symm_apply_apply x)
    have b2 : b.symm (b.symm x) = x := (congrArg b.symm ix).trans iy
    have lfix : p x (p x o) = p x o := by simpa only [b2] using sq x o
    exact (rb o).1 (((lb x).1 lfix).trans (oid o).symm)

/-- A loop has an identity and uniquely solvable left and right division.
An alternative loop also satisfies both displayed associativity laws with a repeated input. -/
def IsAlternativeLoop {M : Type} (q : M → M → M) (e : M) : Prop :=
  (∀ x, q e x = x ∧ q x e = x) ∧
  (∀ x, Function.Bijective (q x) ∧ Function.Bijective (fun y ↦ q y x)) ∧
  (∀ x y, q (q x x) y = q x (q x y) ∧ q y (q x x) = q (q y x) x)

/-- A nontrivial finite source model would witness the failure of two-sided inverses
in a finite alternative loop on exactly the same set. -/
theorem finiteModel_missing_inverse {M : Type} [Finite M] [Nontrivial M]
    (p : M → M → M) (h : Law13102 p) :
    ∃ (q : M → M → M) (e : M), IsAlternativeLoop q e ∧
      ∃ x, ¬ ∃ y, q x y = e ∧ q y x = e := by
  obtain ⟨q, e, _, unit, latin, _, _, _, _, alt, onlyUnit⟩ := finiteModel_loop p h
  obtain ⟨x, hx⟩ := exists_ne e
  refine ⟨q, e, ⟨unit, latin, alt⟩, x, ?_⟩
  rintro ⟨y, hxy, hyx⟩
  exact hx (onlyUnit x y hxy hyx)

end MathMiner.SAIR0034
