module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.ZMod.Basic
public import MathMiner.Problems.SAIR0034Finite

public section

namespace MathMiner.SAIR0034

open Function

/-- Repeated squaring gives exactly the power-of-two iterates of a left translation. -/
theorem square_translation {M : Type} (q : M → M → M)
    (alt : ∀ x y, q (q x x) y = q x (q x y)) (x : M) (j : ℕ) :
    q ((fun v ↦ q v v)^[j] x) = (q x)^[2 ^ j] := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', pow_succ, Nat.mul_two, iterate_add, ← ih]
    exact funext (alt _)

/-- At the common square, the cycle length of every other row fails to divide
`2^j + 1` for every `j`. Right translation by that square has no odd cycles
outside its fixed identity. -/
theorem finiteModel_orbit_obstruction {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (h : Law13102 p) :
    ∃ e, (∀ x, p x x = e) ∧
      ∀ x, x ≠ e →
        (∀ j : ℕ, ¬ minimalPeriod (p x) e ∣ 2 ^ j + 1) ∧
        (∀ j : ℕ, (fun v ↦ p v e)^[2 * j + 1] x ≠ x) := by
  obtain ⟨q, e, b, unit, latin, pq, _, square, cip, alt, twoSided⟩ := finiteModel_loop p h
  have qinverse (x : M) : q x (b x) = e := by
    simpa only [(unit x).2] using cip x e
  have beq (x : M) : p x e = b x := (congrArg (p x) (qinverse x)).symm.trans (pq x (b x))
  have qpower (x : M) (j : ℕ) := square_translation q (fun a c ↦ (alt a c).1) x j
  have forbidden (x : M) (j : ℕ) (hx : x ≠ e) :
      (fun v ↦ q v v)^[j] x ≠ b x := by
    intro heq
    apply hx
    apply twoSided x (b x) (qinverse x)
    have hh := qpower x j
    rw [heq] at hh
    calc
      q (b x) x = (q x)^[2 ^ j] (q x e) := by rw [hh, (unit x).2]
      _ = q x ((q x)^[2 ^ j] e) :=
        (iterate_succ_apply (q x) (2 ^ j) e).symm.trans (iterate_succ_apply' _ _ _)
      _ = e := by rw [← hh, (unit _).2, qinverse]
  have undo (x : M) (j : ℕ) :
      (b : M → M)^[2 * j] ((fun v ↦ q v v)^[j] x) = x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, iterate_add_apply, iterate_succ_apply' (fun v ↦ q v v), square]
      simpa only [iterate_succ_apply, iterate_zero_apply, b.apply_symm_apply] using ih
  refine ⟨e, (fun x ↦ by simpa only [(unit x).2] using pq x e), ?_⟩
  intro x hx
  constructor
  · intro j hdvd
    have ret : (p x)^[2 ^ j + 1] e = e :=
      isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd
    have right : LeftInverse (q x) (p x) := by
      intro y
      obtain ⟨z, rfl⟩ := (latin x).1.2 y
      rw [pq]
    have ret' : (q x)^[2 ^ j + 1] e = e := by
      exact (congrArg ((q x)^[2 ^ j + 1]) ret.symm).trans (right.iterate _ e)
    apply forbidden x j hx
    apply (latin x).1.1
    rw [qinverse, ← ret', iterate_succ_apply']
    congr 1
    rw [← qpower, (unit _).2]
  · intro j hperiod
    have bf : (fun v ↦ p v e) = (b : M → M) := funext beq
    rw [bf] at hperiod
    apply forbidden x j hx
    apply b.injective.iterate (2 * j)
    rw [undo]
    exact (iterate_succ_apply (b : M → M) (2 * j) x ▸ hperiod).symm

/-- If a sum of four powers of two is a multiple of the distinguished row period,
the row comes from the common square. -/
theorem finiteModel_orbit_four_powers {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (h : Law13102 p) (x y : M) (a b c d : ℕ)
    (divides : minimalPeriod (p x) (p y y) ∣ 2^a + 2^b + (2^c + 2^d)) :
    x = p y y := by
  obtain ⟨q, e, B, unit, latin, pq, map, square, cip, alt, twoSided⟩ := finiteModel_loop p h
  have common : p y y = e := by simpa only [(unit y).2] using pq y e
  rw [common] at divides ⊢
  have inv (z : M) : q z (B z) = e := by simpa only [(unit z).2] using cip z e
  let v (i : ℕ) := (q x)^[i] e
  have addv (i j : ℕ) : v (i+j) = (q x)^[i] (v j) := iterate_add_apply ..
  have row (i : ℕ) : q (v (2^i)) = (q x)^[2^i] := by
    have t := square_translation q (fun m n ↦ (alt m n).1) x i
    have vertex : (fun z ↦ q z z)^[i] x = v (2^i) :=
      ((unit _).2).symm.trans (congrFun t e)
    rwa [vertex] at t
  have addPow (i j : ℕ) : v (2^i + 2^j) = q (v (2^i)) (v (2^j)) := by
    rw [addv, row]
  -- The inverse of either a power-of-two index or a sum of two such indices
  -- is sent to the identity by the translation at the corresponding exponent.
  have reflect (i j : ℕ) : (q x)^[2^i + 2^j] (B (v (2^i + 2^j))) = e := by
    rw [iterate_add_apply, ← row i, ← row j]
    have step : q (v (2^j)) (B (v (2^i + 2^j))) = B (v (2^i)) := by
      apply (latin (B (v (2^j)))).2.1
      exact (cip _ _).trans ((congrArg B (addPow i j)).trans (map _ _))
    rw [step, inv]
  let k := 2^a + 2^b
  let l := 2^c + 2^d
  have ret : (p x)^[k+l] e = e := isPeriodicPt_iff_minimalPeriod_dvd.mpr divides
  have right : LeftInverse (q x) (p x) := by
    intro t
    obtain ⟨z, rfl⟩ := (latin x).1.2 t
    rw [pq]
  have atZero : v (k+l) = e :=
    (congrArg ((q x)^[k+l]) ret.symm).trans (right.iterate _ e)
  have invK : B (v k) = v l := (latin x).1.1.iterate k <|
    (reflect a b).trans ((addv k l).symm.trans atZero).symm
  have invL : B (v l) = v k := (latin x).1.1.iterate l <|
    (reflect c d).trans ((addv l k).symm.trans ((congrArg v (Nat.add_comm l k)).trans atZero)).symm
  -- At opposite indices the right inverses are mutual, forcing both to be the identity.
  have zeroK : v k = e := twoSided _ _ (invK ▸ inv (v k)) (invL ▸ inv (v l))
  have zeroPower : v (2^a) = e := twoSided _ _ ((addPow a b).symm.trans zeroK)
    ((addPow b a).symm.trans ((congrArg v (Nat.add_comm _ _)).trans zeroK))
  let s (z : M) := q z z
  have sinj : Injective s := by
    intro m n hmn
    exact B.symm.injective (B.symm.injective ((square m).symm.trans (hmn.trans (square n))))
  have vertex : s^[a] x = v (2^a) := ((unit _).2).symm.trans
    (congrFun (square_translation q (fun m n ↦ (alt m n).1) x a) e)
  exact sinj.iterate a ((vertex.trans zeroPower).trans (iterate_fixed (f := s) (unit e).1 a).symm)

/-- For a row other than the identity row, the cycle through the common square
has at least 31 elements. -/
theorem finiteModel_orbit_minimalPeriod_ge_31 {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (h : Law13102 p) (x y : M) (hx : x ≠ p y y) :
    31 ≤ minimalPeriod (p x) (p y y) := by
  by_contra! hsmall
  obtain ⟨q, _, _, _, _, pq, _⟩ := finiteModel_loop p h
  have sur : Surjective (p x) := fun z ↦ ⟨q x z, pq x z⟩
  have pos := minimalPeriod_pos_of_mem_periodicPts
    ((Finite.injective_iff_surjective.mpr sur).mem_periodicPts (p y y))
  have small : ∀ m : Fin 31, 0 < m.val → ∃ a b c d : Fin 6,
      m.val ∣ 2^a.val + 2^b.val + (2^c.val + 2^d.val) := by decide +kernel
  obtain ⟨a, b, c, d, hd⟩ := small ⟨_, hsmall⟩ pos
  exact hx (finiteModel_orbit_four_powers p h x y a b c d hd)

/-- The distinguished orbit and its image under the right-inverse map, indexed
cyclically. The two parametrizations are individually injective and may overlap. -/
structure ModelOrbit {M : Type} (p : M → M → M) (m : ℕ) where
  v : ZMod m → M
  w : ZMod m → M
  b : M → M
  θ : M → M
  v_inj : Injective v
  w_inj : Injective w
  b_v : ∀ i, b (v i) = w i
  b_w : ∀ i j, 2 * j = i → b (w i) = v j
  theta_v : ∀ i, θ (v i) = v (2 * i)
  theta_w : ∀ i, θ (w i) = w (2 * i)
  row_v : ∀ (k : ℕ) j, p (v (-(2^k))) (v j) = v (j+2^k)
  row_w : ∀ (k : ℕ) j, p (w (-(2^k))) (w j) = w (j+2^k)
  rotate : ∀ x y, p y (p x y) = b x
  square : ∀ x y, p x (p x y) = p (θ x) y
  left_inj : ∀ x, Injective (p x)
  right_inj : ∀ y, Injective (fun x ↦ p x y)
  b_map : ∀ x y, b (p x y) = p (b x) (b y)
  zero_vw : v 0 = w 0
  unit : ∀ x, p (v 0) x = x
  diag : ∀ x, p x x = v 0
  inverse : ∀ x, p x (v 0) = b x

/-- Every distinguished cycle in a finite E13102 model gives this orbit structure. -/
theorem finiteModel_modelOrbit {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (h : Law13102 p) (x y : M) {m : ℕ}
    (hm : minimalPeriod (p x) (p y y) = m) : Nonempty (ModelOrbit p m) := by
  obtain ⟨q, e, B, unit, latin, pq, map, sq, cip, alt, _⟩ := finiteModel_loop p h
  have pinj (z : M) : Injective (p z) :=
    Finite.injective_iff_surjective.mpr (fun t ↦ ⟨q z t, pq z t⟩)
  have qp (a z : M) : q a (p a z) = z := pinj a (pq a (p a z))
  have diag (z : M) : p z z = e := by simpa only [(unit z).2] using pq z e
  rw [diag] at hm
  have pos := minimalPeriod_pos_of_mem_periodicPts ((pinj x).mem_periodicPts e)
  have : NeZero m := ⟨by omega⟩
  have rinj (z : M) : Injective (fun a ↦ p a z) := by
    intro a c hac
    apply (latin (p c z)).2.1
    exact ((congrArg (q a) hac).symm.trans (qp a z)).trans (qp c z).symm
  have bmap (a z : M) : B (p a z) = p (B a) (B z) := by
    apply (latin (B a)).1.1
    rw [← map, qp, qp]
  have rot (a z : M) : p z (p a z) = B a := by
    have hc := cip a (p a z)
    rw [qp] at hc
    rw [← hc, pq]
  have pe (z : M) : p e z = z := by
    simpa only [(unit z).1] using pq e z
  have be : B e = e := (rot e e).symm.trans (by rw [pe, pe])
  let θ (z : M) := B.symm (B.symm z)
  have invmap (a z : M) : B.symm (p a z) = p (B.symm a) (B.symm z) := by
    apply B.injective
    simp only [bmap, B.apply_symm_apply]
  have tmap (a z : M) : θ (p a z) = p (θ a) (θ z) := by
    dsimp [θ]; rw [invmap, invmap]
  have square (a z : M) : p a (p a z) = p (θ a) z := by
    apply (latin (θ a)).1.1
    change q (B.symm (B.symm a)) _ = _
    rw [← sq, (alt _ _).1, qp, qp, qp]
  have tower (a : M) (j : ℕ) : p (θ^[j] a) = (p a)^[2^j] := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', pow_succ, Nat.mul_two, iterate_add, ← ih]
      exact funext fun z ↦ (square _ z).symm
  let v (i : ZMod m) := (p x)^[i.val] e
  have vnat (i : ℕ) : v i = (p x)^[i] e := by
    dsimp only [v]; rw [ZMod.val_natCast, ← hm, iterate_mod_minimalPeriod_eq]
  have vzero : v 0 = e := by simpa only [Nat.cast_zero, iterate_zero_apply] using vnat 0
  have vinj : Injective v := by
    intro i j hij
    have eqv : i.val = j.val := (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (hm ▸ i.val_lt) (hm ▸ j.val_lt)).mp hij
    exact (ZMod.natCast_zmod_val i).symm.trans ((congrArg Nat.cast eqv).trans (ZMod.natCast_zmod_val j))
  have walk (n : ℕ) (i : ZMod m) : (p x)^[n] (v i) = v (i + n) := by
    conv_rhs => rw [← ZMod.natCast_zmod_val i, ← Nat.cast_add, vnat]
    rw [Nat.add_comm, iterate_add_apply]
  have bs : B.symm e = e := B.injective ((B.apply_symm_apply e).trans be.symm)
  have vdNat (i : ℕ) : θ ((p x)^[i] e) = (p x)^[2*i] e := by
    induction i with
    | zero => simp only [Nat.mul_zero, iterate_zero_apply, θ, bs]
    | succ i ih =>
      rw [iterate_succ_apply', tmap, ← square, ih, Nat.mul_succ, Nat.add_comm (2 * i),
        iterate_add_apply]; rfl
  have vd (i : ZMod m) : θ (v i) = v (2*i) := by
    change θ ((p x)^[i.val] e) = _
    conv_rhs => rw [← ZMod.natCast_zmod_val i, ← Nat.cast_ofNat, ← Nat.cast_mul, vnat]
    exact vdNat _
  have wrow (k : ℕ) (i : ZMod m) : p (v (-(2^k))) (v i) = v (i+2^k) := by
    let n := 2^k
    have back : (p x)^[n] (v (-(n : ZMod m))) = e := by rw [walk, neg_add_cancel, vzero]
    have idRow : v (-(n : ZMod m)) = θ^[k] x :=
      (pinj x).iterate n (back.trans (by simpa only [tower] using (diag (θ^[k] x)).symm))
    simpa only [n, Nat.cast_pow, Nat.cast_ofNat] using
      (show p (v (-(n : ZMod m))) (v i) = v (i+n) by rw [idRow, tower, walk])
  refine ⟨⟨v, fun i ↦ B (v i), B, θ, vinj, B.injective.comp vinj, fun _ ↦ rfl,
    ?_, vd, ?_, wrow, ?_, rot, square, pinj, rinj, bmap, ?_, ?_, ?_, ?_⟩⟩
  · rintro i j rfl
    rw [← vd]; simp only [θ, B.apply_symm_apply]
  · intro i; rw [← vd]; simp only [θ, B.symm_apply_apply, B.apply_symm_apply]
  · intro k j; rw [← bmap, wrow]
  · rw [vzero, be]
  · rw [vzero]; exact pe
  · rw [vzero]; exact diag
  · intro a; rw [vzero, ← rot a e, pe]

/-- Every distinguished cycle in this model has odd length, since doubling is
injective on its cyclic indices. -/
theorem ModelOrbit.period_odd {M : Type} {p : M → M → M} {m : ℕ}
    (o : ModelOrbit p m) (hm : 0 < m) : Odd m := by
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have twice : 2 * (k : ZMod m) = 0 := by
    rw [two_mul, ← Nat.cast_add, ← hk, ZMod.natCast_self]
  have vk : (k : ZMod m) = 0 := o.v_inj
    ((o.b_w 0 k twice).symm.trans (o.b_w 0 0 (mul_zero _)))
  have dvd := (ZMod.natCast_eq_zero_iff k m).mp vk
  have := Nat.le_of_dvd (show 0 < k by omega) dvd
  omega

/-- Candidate periods below 527 retained for the separate orbit certificates. -/
@[expose] def orbitCandidatesUnder527 : List ℕ :=
  [31, 63, 93, 127, 155, 189, 217, 255, 279, 315, 341, 381, 399, 403, 441, 455, 465, 511]

/-- These triples supply a multiple of each remaining odd period below 527 in
the form 1 + 2^a + 2^b + 2^c. One triple can cover several divisors. -/
private def fourPowerWitnesses : List (ℕ × ℕ × ℕ) :=
  [(7,22,25), (9,18,27), (5,15,30), (17,20,21), (22,29,31), (1,10,23), (3,17,26),
    (5,9,24), (11,24,29), (13,22,27), (7,10,21), (0,25,29), (2,4,22), (4,7,19),
    (1,16,25), (2,13,23), (15,18,21), (15,19,28), (0,6,17), (0,9,29), (6,11,29),
    (9,15,31), (0,3,21), (0,3,28), (0,5,12), (0,5,15), (0,5,18), (0,14,22),
    (0,14,25), (2,3,30), (2,4,17), (2,4,21), (3,15,28), (4,7,17), (4,7,21),
    (4,13,21), (5,10,17), (5,18,25), (5,24,31), (6,15,25), (6,16,17), (7,15,22),
    (8,11,21), (9,11,31), (10,16,22), (13,20,29), (21,24,31), (0,3,10), (0,5,11),
    (0,5,21), (0,7,14), (0,7,17), (0,9,12), (0,10,13), (0,11,23), (0,11,25),
    (0,11,30), (0,15,19), (0,17,21), (0,18,20), (0,22,31), (0,26,27), (1,3,9),
    (1,7,25), (1,7,27), (2,3,26), (2,21,31)]

private def fourPowerSum (t : ℕ × ℕ × ℕ) : ℕ :=
  1 + 2^t.1 + (2^t.2.1 + 2^t.2.2)

set_option maxRecDepth 50000 in
private theorem checked_small_periods : ∀ m : Fin 527, m.val % 2 = 0 ∨
    m.val ∈ orbitCandidatesUnder527 ∨ fourPowerWitnesses.any
      (fun t ↦ decide (m.val ∣ fourPowerSum t)) = true := by decide +kernel

/-- Below 527, each nonidentity row in a finite E13102 model has a distinguished
period in the displayed list. -/
theorem finiteModel_orbit_candidates_under527 {M : Type} [Finite M] [Nonempty M]
    (p : M → M → M) (h : Law13102 p) (x y : M) (hx : x ≠ p y y)
    (hlt : minimalPeriod (p x) (p y y) < 527) :
    minimalPeriod (p x) (p y y) ∈ orbitCandidatesUnder527 := by
  let m := minimalPeriod (p x) (p y y)
  obtain ⟨o⟩ := finiteModel_modelOrbit p h x y (m := m) rfl
  have h31 : 31 ≤ m := finiteModel_orbit_minimalPeriod_ge_31 p h x y hx
  obtain he | hin | hfour := checked_small_periods ⟨m, hlt⟩
  · have ho : Odd m := o.period_odd (by omega)
    have := Nat.odd_iff.mp ho
    change m % 2 = 0 at he
    omega
  · exact hin
  · obtain ⟨⟨a,b,c⟩, _, hdiv⟩ := List.any_eq_true.mp hfour
    apply False.elim (hx _)
    apply finiteModel_orbit_four_powers p h x y 0 a b c
    exact of_decide_eq_true hdiv

end MathMiner.SAIR0034
