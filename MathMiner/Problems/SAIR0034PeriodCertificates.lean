module

public import MathMiner.Problems.SAIR0034OrbitObstruction

/-!
# Finite E13102 distinguished-period certificates

Each numbered proof derives a collision between two points of the same injectively
indexed orbit. The only search inputs are the identities of `ModelOrbit`. For the search
program, the independent trace checker and the mathematical inference rules, see
`finite/atp/README.md`.
-/

public section

namespace MathMiner.SAIR0034

variable {M : Type} {p : M → M → M} {m : ℕ}

private theorem rotateRow (o : ModelOrbit p m) {x y z d : M}
    (h : p x y = z) (hb : o.b x = d) : p y z = d := by
  rw [← h, o.rotate, hb]

private theorem squareRow (o : ModelOrbit p m) {x y z d a : M}
    (h : p x y = z) (g : p x z = d) (ha : o.θ x = a) : p a y = d := by
  rw [← ha, ← o.square, h, g]

private theorem imageRow (o : ModelOrbit p m) {x y z d a : M}
    (h : p x y = z) (g : p a y = d) (ha : o.θ x = a) : p x z = d := by
  rw [← h, o.square, ha, g]

private theorem preimageRow (o : ModelOrbit p m) {x y z b a : M}
    (h : p x y = z) (g : p a b = z) (ha : o.θ x = a) : p x b = y := by
  apply o.left_inj x
  rw [o.square, ha, g, h]


/-- The finite E13102 orbit relations exclude distinguished translation period 31. -/
theorem noModelOrbit31 (o : ModelOrbit p 31) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 23) (W 12) = W 20 := o.row_w 3 12
  have h1 : p (W 12) (W 20) = V 27 := rotateRow o h0 (o.b_w 23 27 (by decide))
  have h2 : p (W 23) (W 24) = W 1 := o.row_w 3 24
  have h3 : p (W 24) (W 1) = V 27 := rotateRow o h2 (o.b_w 23 27 (by decide))
  have h4 : p (W 12) (W 1) = W 20 := preimageRow o h1 h3 (o.theta_w 12)
  have h5 : p (W 1) (W 20) = V 6 := rotateRow o h4 (o.b_w 12 6 (by decide))
  have h6 : p (W 15) (W 2) = W 18 := o.row_w 4 2
  have h7 : p (W 2) (W 18) = V 23 := rotateRow o h6 (o.b_w 15 23 (by decide))
  have h8 : p (W 15) (W 4) = W 20 := o.row_w 4 4
  have h9 : p (W 4) (W 20) = V 23 := rotateRow o h8 (o.b_w 15 23 (by decide))
  have h10 : p (W 2) (W 20) = W 18 := preimageRow o h7 h9 (o.theta_w 2)
  have h11 : p (W 1) (V 6) = W 18 := imageRow o h5 h10 (o.theta_w 1)
  have h12 : p (V 29) (V 9) = V 11 := o.row_v 1 9
  have h13 : p (V 9) (V 11) = W 29 := rotateRow o h12 (o.b_v 29)
  have h14 : p (V 29) (V 7) = V 9 := o.row_v 1 7
  have h15 : p (V 7) (V 9) = W 29 := rotateRow o h14 (o.b_v 29)
  have h16 : p (V 9) (W 29) = W 7 := rotateRow o h15 (o.b_v 7)
  have h17 : p (V 18) (V 11) = W 7 := squareRow o h13 h16 (o.theta_v 9)
  have h18 : p (V 30) (V 5) = V 6 := o.row_v 0 5
  have h19 : p (V 5) (V 6) = W 30 := rotateRow o h18 (o.b_v 30)
  have h20 : p (V 30) (V 10) = V 11 := o.row_v 0 10
  have h21 : p (V 10) (V 11) = W 30 := rotateRow o h20 (o.b_v 30)
  have h22 : p (V 5) (V 11) = V 6 := preimageRow o h19 h21 (o.theta_v 5)
  have h23 : p (V 18) (W 7) = V 6 := imageRow o h17 h22 (o.theta_v 18)
  have h24 : p (W 7) (V 6) = W 18 := rotateRow o h23 (o.b_v 18)
  have clash := o.w_inj ((o.right_inj (V 6)) (h11.trans h24.symm))
  exact (by decide : (1 : ZMod 31) ≠ 7) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 63. -/
theorem noModelOrbit63 (o : ModelOrbit p 63) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 18) (W 18) = V 0 := o.diag (W 18)
  have h1 : p (W 18) (V 0) = V 9 := (o.inverse (W 18)).trans (o.b_w 18 9 (by decide))
  have h2 : p (W 36) (W 18) = V 9 := squareRow o h0 h1 (o.theta_w 18)
  have h3 : p (W 9) (V 0) = V 36 := (o.inverse (W 9)).trans (o.b_w 9 36 (by decide))
  have h4 : p (W 9) (V 36) = V 9 := imageRow o h3 h1 (o.theta_w 9)
  have h5 : p (W 36) (V 36) = W 18 := preimageRow o h2 h4 (o.theta_w 36)
  have h6 : p (V 9) (V 9) = V 0 := o.diag (V 9)
  have h7 : p (V 9) (V 0) = W 9 := (o.inverse (V 9)).trans (o.b_v 9)
  have h8 : p (V 18) (V 9) = W 9 := squareRow o h6 h7 (o.theta_v 9)
  have h9 : p (V 36) (V 0) = W 36 := (o.inverse (V 36)).trans (o.b_v 36)
  have h10 : p (V 36) (W 36) = W 9 := imageRow o h9 h7 (o.theta_v 36)
  have h11 : p (V 18) (W 36) = V 9 := preimageRow o h8 h10 (o.theta_v 18)
  have h12 : p (W 36) (V 9) = W 18 := rotateRow o h11 (o.b_v 18)
  have clash := o.v_inj ((o.left_inj (W 36)) (h5.trans h12.symm))
  exact (by decide : (36 : ZMod 63) ≠ 9) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 93. -/
theorem noModelOrbit93 (o : ModelOrbit p 93) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 29) (W 39) = W 10 := o.row_w 6 39
  have h1 : p (W 39) (W 10) = V 61 := rotateRow o h0 (o.b_w 29 61 (by decide))
  have h2 : p (W 29) (W 68) = W 39 := o.row_w 6 68
  have h3 : p (W 68) (W 39) = V 61 := rotateRow o h2 (o.b_w 29 61 (by decide))
  have h4 : p (W 39) (V 61) = V 34 := rotateRow o h3 (o.b_w 68 34 (by decide))
  have h5 : p (W 78) (W 10) = V 34 := squareRow o h1 h4 (o.theta_w 39)
  have h6 : p (W 23) (W 63) = W 40 := o.row_w 8 63
  have h7 : p (W 63) (W 40) = V 58 := rotateRow o h6 (o.b_w 23 58 (by decide))
  have h8 : p (W 23) (W 33) = W 10 := o.row_w 8 33
  have h9 : p (W 33) (W 10) = V 58 := rotateRow o h8 (o.b_w 23 58 (by decide))
  have h10 : p (W 63) (W 10) = W 40 := preimageRow o h7 h9 (o.theta_w 63)
  have h11 : p (W 78) (V 34) = W 40 := imageRow o h5 h10 (o.theta_w 78)
  have h12 : p (V 92) (V 20) = V 21 := o.row_v 0 20
  have h13 : p (V 20) (V 21) = W 92 := rotateRow o h12 (o.b_v 92)
  have h14 : p (V 92) (V 19) = V 20 := o.row_v 0 19
  have h15 : p (V 19) (V 20) = W 92 := rotateRow o h14 (o.b_v 92)
  have h16 : p (V 20) (W 92) = W 19 := rotateRow o h15 (o.b_v 19)
  have h17 : p (V 40) (V 21) = W 19 := squareRow o h13 h16 (o.theta_v 20)
  have h18 : p (V 46) (V 80) = V 34 := o.row_v 9 80
  have h19 : p (V 80) (V 34) = W 46 := rotateRow o h18 (o.b_v 46)
  have h20 : p (V 46) (V 67) = V 21 := o.row_v 9 67
  have h21 : p (V 67) (V 21) = W 46 := rotateRow o h20 (o.b_v 46)
  have h22 : p (V 80) (V 21) = V 34 := preimageRow o h19 h21 (o.theta_v 80)
  have h23 : p (V 40) (W 19) = V 34 := imageRow o h17 h22 (o.theta_v 40)
  have h24 : p (W 19) (V 34) = W 40 := rotateRow o h23 (o.b_v 40)
  have clash := o.w_inj ((o.right_inj (V 34)) (h11.trans h24.symm))
  exact (by decide : (78 : ZMod 93) ≠ 19) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 127. -/
theorem noModelOrbit127 (o : ModelOrbit p 127) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (V 126) (V 58) = V 59 := o.row_v 0 58
  have h1 : p (V 58) (V 59) = W 126 := rotateRow o h0 (o.b_v 126)
  have h2 : p (V 59) (W 126) = W 58 := rotateRow o h1 (o.b_v 58)
  have h3 : p (V 126) (V 117) = V 118 := o.row_v 0 117
  have h4 : p (V 117) (V 118) = W 126 := rotateRow o h3 (o.b_v 126)
  have h5 : p (V 118) (W 126) = W 117 := rotateRow o h4 (o.b_v 117)
  have h6 : p (V 59) (W 58) = W 117 := imageRow o h2 h5 (o.theta_v 59)
  have h7 : p (W 123) (W 54) = W 58 := o.row_w 2 54
  have h8 : p (W 54) (W 58) = V 125 := rotateRow o h7 (o.b_w 123 125 (by decide))
  have h9 : p (W 123) (W 50) = W 54 := o.row_w 2 50
  have h10 : p (W 50) (W 54) = V 125 := rotateRow o h9 (o.b_w 123 125 (by decide))
  have h11 : p (W 54) (V 125) = V 25 := rotateRow o h10 (o.b_w 50 25 (by decide))
  have h12 : p (W 108) (W 58) = V 25 := squareRow o h8 h11 (o.theta_w 54)
  have h13 : p (W 126) (W 88) = W 89 := o.row_w 0 88
  have h14 : p (W 88) (W 89) = V 63 := rotateRow o h13 (o.b_w 126 63 (by decide))
  have h15 : p (W 89) (V 63) = V 44 := rotateRow o h14 (o.b_w 88 44 (by decide))
  have h16 : p (W 126) (W 50) = W 51 := o.row_w 0 50
  have h17 : p (W 50) (W 51) = V 63 := rotateRow o h16 (o.b_w 126 63 (by decide))
  have h18 : p (W 51) (V 63) = V 25 := rotateRow o h17 (o.b_w 50 25 (by decide))
  have h19 : p (W 89) (V 44) = V 25 := imageRow o h15 h18 (o.theta_w 89)
  have h20 : p (W 108) (V 44) = W 58 := preimageRow o h12 h19 (o.theta_w 108)
  have h21 : p (V 44) (W 58) = V 54 := rotateRow o h20 (o.b_w 108 54 (by decide))
  have h22 : p (V 95) (V 22) = V 54 := o.row_v 5 22
  have h23 : p (V 22) (V 54) = W 95 := rotateRow o h22 (o.b_v 95)
  have h24 : p (V 95) (V 117) = V 22 := o.row_v 5 117
  have h25 : p (V 117) (V 22) = W 95 := rotateRow o h24 (o.b_v 95)
  have h26 : p (V 22) (W 95) = W 117 := rotateRow o h25 (o.b_v 117)
  have h27 : p (V 44) (V 54) = W 117 := squareRow o h23 h26 (o.theta_v 22)
  have h28 : p (V 88) (W 58) = W 117 := squareRow o h21 h27 (o.theta_v 44)
  have clash := o.v_inj ((o.right_inj (W 58)) (h6.trans h28.symm))
  exact (by decide : (59 : ZMod 127) ≠ 88) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 155. -/
theorem noModelOrbit155 (o : ModelOrbit p 155) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 151) (W 37) = W 41 := o.row_w 2 37
  have h1 : p (W 37) (W 41) = V 153 := rotateRow o h0 (o.b_w 151 153 (by decide))
  have h2 : p (W 151) (W 74) = W 78 := o.row_w 2 74
  have h3 : p (W 74) (W 78) = V 153 := rotateRow o h2 (o.b_w 151 153 (by decide))
  have h4 : p (W 37) (W 78) = W 41 := preimageRow o h1 h3 (o.theta_w 37)
  have h5 : p (W 78) (W 41) = V 96 := rotateRow o h4 (o.b_w 37 96 (by decide))
  have h6 : p (W 116) (W 1) = W 40 := o.row_w 18 1
  have h7 : p (W 1) (W 40) = V 58 := rotateRow o h6 (o.b_w 116 58 (by decide))
  have h8 : p (W 116) (W 2) = W 41 := o.row_w 18 2
  have h9 : p (W 2) (W 41) = V 58 := rotateRow o h8 (o.b_w 116 58 (by decide))
  have h10 : p (W 1) (W 41) = W 40 := preimageRow o h7 h9 (o.theta_w 1)
  have h11 : p (W 78) (V 96) = W 40 := imageRow o h5 h10 (o.theta_w 78)
  have h12 : p (V 154) (V 20) = V 21 := o.row_v 0 20
  have h13 : p (V 20) (V 21) = W 154 := rotateRow o h12 (o.b_v 154)
  have h14 : p (V 154) (V 19) = V 20 := o.row_v 0 19
  have h15 : p (V 19) (V 20) = W 154 := rotateRow o h14 (o.b_v 154)
  have h16 : p (V 20) (W 154) = W 19 := rotateRow o h15 (o.b_v 19)
  have h17 : p (V 40) (V 21) = W 19 := squareRow o h13 h16 (o.theta_v 20)
  have h18 : p (V 139) (V 80) = V 96 := o.row_v 4 80
  have h19 : p (V 80) (V 96) = W 139 := rotateRow o h18 (o.b_v 139)
  have h20 : p (V 139) (V 5) = V 21 := o.row_v 4 5
  have h21 : p (V 5) (V 21) = W 139 := rotateRow o h20 (o.b_v 139)
  have h22 : p (V 80) (V 21) = V 96 := preimageRow o h19 h21 (o.theta_v 80)
  have h23 : p (V 40) (W 19) = V 96 := imageRow o h17 h22 (o.theta_v 40)
  have h24 : p (W 19) (V 96) = W 40 := rotateRow o h23 (o.b_v 40)
  have clash := o.w_inj ((o.right_inj (V 96)) (h11.trans h24.symm))
  exact (by decide : (78 : ZMod 155) ≠ 19) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 189. -/
theorem noModelOrbit189 (o : ModelOrbit p 189) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 54) (W 54) = V 0 := o.diag (W 54)
  have h1 : p (W 54) (V 0) = V 27 := (o.inverse (W 54)).trans (o.b_w 54 27 (by decide))
  have h2 : p (W 108) (W 54) = V 27 := squareRow o h0 h1 (o.theta_w 54)
  have h3 : p (W 27) (V 0) = V 108 := (o.inverse (W 27)).trans (o.b_w 27 108 (by decide))
  have h4 : p (W 27) (V 108) = V 27 := imageRow o h3 h1 (o.theta_w 27)
  have h5 : p (W 108) (V 108) = W 54 := preimageRow o h2 h4 (o.theta_w 108)
  have h6 : p (V 27) (V 27) = V 0 := o.diag (V 27)
  have h7 : p (V 27) (V 0) = W 27 := (o.inverse (V 27)).trans (o.b_v 27)
  have h8 : p (V 54) (V 27) = W 27 := squareRow o h6 h7 (o.theta_v 27)
  have h9 : p (V 108) (V 0) = W 108 := (o.inverse (V 108)).trans (o.b_v 108)
  have h10 : p (V 108) (W 108) = W 27 := imageRow o h9 h7 (o.theta_v 108)
  have h11 : p (V 54) (W 108) = V 27 := preimageRow o h8 h10 (o.theta_v 54)
  have h12 : p (W 108) (V 27) = W 54 := rotateRow o h11 (o.b_v 54)
  have clash := o.v_inj ((o.left_inj (W 108)) (h5.trans h12.symm))
  exact (by decide : (108 : ZMod 189) ≠ 27) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 217. -/
theorem noModelOrbit217 (o : ModelOrbit p 217) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 62) (W 62) = V 0 := o.diag (W 62)
  have h1 : p (W 62) (V 0) = V 31 := (o.inverse (W 62)).trans (o.b_w 62 31 (by decide))
  have h2 : p (W 124) (W 62) = V 31 := squareRow o h0 h1 (o.theta_w 62)
  have h3 : p (W 31) (V 0) = V 124 := (o.inverse (W 31)).trans (o.b_w 31 124 (by decide))
  have h4 : p (W 31) (V 124) = V 31 := imageRow o h3 h1 (o.theta_w 31)
  have h5 : p (W 124) (V 124) = W 62 := preimageRow o h2 h4 (o.theta_w 124)
  have h6 : p (V 31) (V 31) = V 0 := o.diag (V 31)
  have h7 : p (V 31) (V 0) = W 31 := (o.inverse (V 31)).trans (o.b_v 31)
  have h8 : p (V 62) (V 31) = W 31 := squareRow o h6 h7 (o.theta_v 31)
  have h9 : p (V 124) (V 0) = W 124 := (o.inverse (V 124)).trans (o.b_v 124)
  have h10 : p (V 124) (W 124) = W 31 := imageRow o h9 h7 (o.theta_v 124)
  have h11 : p (V 62) (W 124) = V 31 := preimageRow o h8 h10 (o.theta_v 62)
  have h12 : p (W 124) (V 31) = W 62 := rotateRow o h11 (o.b_v 62)
  have clash := o.v_inj ((o.left_inj (W 124)) (h5.trans h12.symm))
  exact (by decide : (124 : ZMod 217) ≠ 31) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 255. -/
theorem noModelOrbit255 (o : ModelOrbit p 255) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 247) (W 118) = W 126 := o.row_w 3 118
  have h1 : p (W 118) (W 126) = V 251 := rotateRow o h0 (o.b_w 247 251 (by decide))
  have h2 : p (W 247) (W 110) = W 118 := o.row_w 3 110
  have h3 : p (W 110) (W 118) = V 251 := rotateRow o h2 (o.b_w 247 251 (by decide))
  have h4 : p (W 118) (V 251) = V 55 := rotateRow o h3 (o.b_w 110 55 (by decide))
  have h5 : p (W 236) (W 126) = V 55 := squareRow o h1 h4 (o.theta_w 118)
  have h6 : p (W 126) (V 55) = V 118 := rotateRow o h5 (o.b_w 236 118 (by decide))
  have h7 : p (V 191) (V 246) = V 55 := o.row_v 6 246
  have h8 : p (V 246) (V 55) = W 191 := rotateRow o h7 (o.b_v 191)
  have h9 : p (V 191) (V 182) = V 246 := o.row_v 6 182
  have h10 : p (V 182) (V 246) = W 191 := rotateRow o h9 (o.b_v 191)
  have h11 : p (V 246) (W 191) = W 182 := rotateRow o h10 (o.b_v 182)
  have h12 : p (V 237) (V 55) = W 182 := squareRow o h8 h11 (o.theta_v 246)
  have h13 : p (V 254) (V 218) = V 219 := o.row_v 0 218
  have h14 : p (V 218) (V 219) = W 254 := rotateRow o h13 (o.b_v 254)
  have h15 : p (V 219) (W 254) = W 218 := rotateRow o h14 (o.b_v 218)
  have h16 : p (V 254) (V 182) = V 183 := o.row_v 0 182
  have h17 : p (V 182) (V 183) = W 254 := rotateRow o h16 (o.b_v 254)
  have h18 : p (V 183) (W 254) = W 182 := rotateRow o h17 (o.b_v 182)
  have h19 : p (V 219) (W 218) = W 182 := imageRow o h15 h18 (o.theta_v 219)
  have h20 : p (V 237) (W 218) = V 55 := preimageRow o h12 h19 (o.theta_v 237)
  have h21 : p (W 218) (V 55) = W 237 := rotateRow o h20 (o.b_v 237)
  have h22 : p (W 254) (W 236) = W 237 := o.row_w 0 236
  have h23 : p (W 236) (W 237) = V 127 := rotateRow o h22 (o.b_w 254 127 (by decide))
  have h24 : p (W 254) (W 217) = W 218 := o.row_w 0 217
  have h25 : p (W 217) (W 218) = V 127 := rotateRow o h24 (o.b_w 254 127 (by decide))
  have h26 : p (W 236) (W 218) = W 237 := preimageRow o h23 h25 (o.theta_w 236)
  have h27 : p (W 218) (W 237) = V 118 := rotateRow o h26 (o.b_w 236 118 (by decide))
  have h28 : p (W 181) (V 55) = V 118 := squareRow o h21 h27 (o.theta_w 218)
  have clash := o.w_inj ((o.right_inj (V 55)) (h6.trans h28.symm))
  exact (by decide : (126 : ZMod 255) ≠ 181) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 279. -/
theorem noModelOrbit279 (o : ModelOrbit p 279) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (V 61) (V 220) = V 159 := o.row_v 25 220
  have h1 : p (V 220) (V 159) = W 61 := rotateRow o h0 (o.b_v 61)
  have h2 : p (V 159) (W 61) = W 220 := rotateRow o h1 (o.b_v 220)
  have h3 : p (V 61) (V 39) = V 257 := o.row_v 25 39
  have h4 : p (V 39) (V 257) = W 61 := rotateRow o h3 (o.b_v 61)
  have h5 : p (V 178) (V 78) = V 179 := o.row_v 13 78
  have h6 : p (V 78) (V 179) = W 178 := rotateRow o h5 (o.b_v 178)
  have h7 : p (V 178) (V 156) = V 257 := o.row_v 13 156
  have h8 : p (V 156) (V 257) = W 178 := rotateRow o h7 (o.b_v 178)
  have h9 : p (V 78) (V 257) = V 179 := preimageRow o h6 h8 (o.theta_v 78)
  have h10 : p (V 39) (W 61) = V 179 := imageRow o h4 h9 (o.theta_v 39)
  have h11 : p (V 159) (W 220) = V 179 := imageRow o h2 h10 (o.theta_v 159)
  have h12 : p (V 139) (V 159) = V 20 := o.row_v 29 159
  have h13 : p (V 159) (V 20) = W 139 := rotateRow o h12 (o.b_v 139)
  have h14 : p (V 139) (V 39) = V 179 := o.row_v 29 39
  have h15 : p (V 39) (V 179) = W 139 := rotateRow o h14 (o.b_v 139)
  have h16 : p (V 159) (V 179) = V 20 := preimageRow o h13 h15 (o.theta_v 159)
  have h17 : p (V 39) (W 220) = V 20 := squareRow o h11 h16 (o.theta_v 159)
  have h18 : p (W 278) (W 20) = W 21 := o.row_w 0 20
  have h19 : p (W 20) (W 21) = V 139 := rotateRow o h18 (o.b_w 278 139 (by decide))
  have h20 : p (W 278) (W 19) = W 20 := o.row_w 0 19
  have h21 : p (W 19) (W 20) = V 139 := rotateRow o h20 (o.b_w 278 139 (by decide))
  have h22 : p (W 20) (V 139) = V 149 := rotateRow o h21 (o.b_w 19 149 (by decide))
  have h23 : p (W 40) (W 21) = V 149 := squareRow o h19 h22 (o.theta_w 20)
  have h24 : p (W 139) (W 80) = W 220 := o.row_w 29 80
  have h25 : p (W 80) (W 220) = V 209 := rotateRow o h24 (o.b_w 139 209 (by decide))
  have h26 : p (W 139) (W 160) = W 21 := o.row_w 29 160
  have h27 : p (W 160) (W 21) = V 209 := rotateRow o h26 (o.b_w 139 209 (by decide))
  have h28 : p (W 80) (W 21) = W 220 := preimageRow o h25 h27 (o.theta_w 80)
  have h29 : p (W 40) (V 149) = W 220 := imageRow o h23 h28 (o.theta_w 40)
  have h30 : p (V 149) (W 220) = V 20 := rotateRow o h29 (o.b_w 40 20 (by decide))
  have clash := o.v_inj ((o.right_inj (W 220)) (h17.trans h30.symm))
  exact (by decide : (39 : ZMod 279) ≠ 149) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 315. -/
theorem noModelOrbit315 (o : ModelOrbit p 315) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 90) (W 90) = V 0 := o.diag (W 90)
  have h1 : p (W 90) (V 0) = V 45 := (o.inverse (W 90)).trans (o.b_w 90 45 (by decide))
  have h2 : p (W 180) (W 90) = V 45 := squareRow o h0 h1 (o.theta_w 90)
  have h3 : p (W 45) (V 0) = V 180 := (o.inverse (W 45)).trans (o.b_w 45 180 (by decide))
  have h4 : p (W 45) (V 180) = V 45 := imageRow o h3 h1 (o.theta_w 45)
  have h5 : p (W 180) (V 180) = W 90 := preimageRow o h2 h4 (o.theta_w 180)
  have h6 : p (V 45) (V 45) = V 0 := o.diag (V 45)
  have h7 : p (V 45) (V 0) = W 45 := (o.inverse (V 45)).trans (o.b_v 45)
  have h8 : p (V 90) (V 45) = W 45 := squareRow o h6 h7 (o.theta_v 45)
  have h9 : p (V 180) (V 0) = W 180 := (o.inverse (V 180)).trans (o.b_v 180)
  have h10 : p (V 180) (W 180) = W 45 := imageRow o h9 h7 (o.theta_v 180)
  have h11 : p (V 90) (W 180) = V 45 := preimageRow o h8 h10 (o.theta_v 90)
  have h12 : p (W 180) (V 45) = W 90 := rotateRow o h11 (o.b_v 90)
  have clash := o.v_inj ((o.left_inj (W 180)) (h5.trans h12.symm))
  exact (by decide : (180 : ZMod 315) ≠ 45) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 341. -/
theorem noModelOrbit341 (o : ModelOrbit p 341) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 277) (W 266) = W 330 := o.row_w 6 266
  have h1 : p (W 266) (W 330) = V 309 := rotateRow o h0 (o.b_w 277 309 (by decide))
  have h2 : p (W 277) (W 202) = W 266 := o.row_w 6 202
  have h3 : p (W 202) (W 266) = V 309 := rotateRow o h2 (o.b_w 277 309 (by decide))
  have h4 : p (W 266) (V 309) = V 101 := rotateRow o h3 (o.b_w 202 101 (by decide))
  have h5 : p (W 191) (W 330) = V 101 := squareRow o h1 h4 (o.theta_w 266)
  have h6 : p (W 330) (V 101) = V 266 := rotateRow o h5 (o.b_w 191 266 (by decide))
  have h7 : p (V 340) (V 193) = V 194 := o.row_v 0 193
  have h8 : p (V 193) (V 194) = W 340 := rotateRow o h7 (o.b_v 340)
  have h9 : p (V 194) (W 340) = W 193 := rotateRow o h8 (o.b_v 193)
  have h10 : p (V 340) (V 46) = V 47 := o.row_v 0 46
  have h11 : p (V 46) (V 47) = W 340 := rotateRow o h10 (o.b_v 340)
  have h12 : p (V 47) (W 340) = W 46 := rotateRow o h11 (o.b_v 46)
  have h13 : p (V 194) (W 193) = W 46 := imageRow o h9 h12 (o.theta_v 194)
  have h14 : p (V 337) (V 97) = V 101 := o.row_v 2 97
  have h15 : p (V 97) (V 101) = W 337 := rotateRow o h14 (o.b_v 337)
  have h16 : p (V 337) (V 93) = V 97 := o.row_v 2 93
  have h17 : p (V 93) (V 97) = W 337 := rotateRow o h16 (o.b_v 337)
  have h18 : p (V 97) (W 337) = W 93 := rotateRow o h17 (o.b_v 93)
  have h19 : p (V 194) (V 101) = W 93 := squareRow o h15 h18 (o.theta_v 97)
  have h20 : p (V 340) (V 93) = V 94 := o.row_v 0 93
  have h21 : p (V 93) (V 94) = W 340 := rotateRow o h20 (o.b_v 340)
  have h22 : p (V 94) (W 340) = W 93 := rotateRow o h21 (o.b_v 93)
  have h23 : p (V 47) (W 46) = W 93 := imageRow o h12 h22 (o.theta_v 47)
  have h24 : p (V 194) (W 46) = V 101 := preimageRow o h19 h23 (o.theta_v 194)
  have h25 : p (V 47) (W 193) = V 101 := squareRow o h13 h24 (o.theta_v 194)
  have h26 : p (W 193) (V 101) = W 47 := rotateRow o h25 (o.b_v 47)
  have h27 : p (W 339) (W 193) = W 195 := o.row_w 1 193
  have h28 : p (W 193) (W 195) = V 340 := rotateRow o h27 (o.b_w 339 340 (by decide))
  have h29 : p (W 339) (W 45) = W 47 := o.row_w 1 45
  have h30 : p (W 45) (W 47) = V 340 := rotateRow o h29 (o.b_w 339 340 (by decide))
  have h31 : p (W 193) (W 47) = W 195 := preimageRow o h28 h30 (o.theta_w 193)
  have h32 : p (W 45) (V 101) = W 195 := squareRow o h26 h31 (o.theta_w 193)
  have h33 : p (W 339) (W 191) = W 193 := o.row_w 1 191
  have h34 : p (W 191) (W 193) = V 340 := rotateRow o h33 (o.b_w 339 340 (by decide))
  have h35 : p (W 193) (V 340) = V 266 := rotateRow o h34 (o.b_w 191 266 (by decide))
  have h36 : p (W 45) (W 195) = V 266 := squareRow o h28 h35 (o.theta_w 193)
  have h37 : p (W 90) (V 101) = V 266 := squareRow o h32 h36 (o.theta_w 45)
  have clash := o.w_inj ((o.right_inj (V 101)) (h6.trans h37.symm))
  exact (by decide : (330 : ZMod 341) ≠ 90) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 381. -/
theorem noModelOrbit381 (o : ModelOrbit p 381) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (V 380) (V 58) = V 59 := o.row_v 0 58
  have h1 : p (V 58) (V 59) = W 380 := rotateRow o h0 (o.b_v 380)
  have h2 : p (V 59) (W 380) = W 58 := rotateRow o h1 (o.b_v 58)
  have h3 : p (V 380) (V 117) = V 118 := o.row_v 0 117
  have h4 : p (V 117) (V 118) = W 380 := rotateRow o h3 (o.b_v 380)
  have h5 : p (V 118) (W 380) = W 117 := rotateRow o h4 (o.b_v 117)
  have h6 : p (V 59) (W 58) = W 117 := imageRow o h2 h5 (o.theta_v 59)
  have h7 : p (W 250) (W 308) = W 58 := o.row_w 9 308
  have h8 : p (W 308) (W 58) = V 125 := rotateRow o h7 (o.b_w 250 125 (by decide))
  have h9 : p (W 250) (W 177) = W 308 := o.row_w 9 177
  have h10 : p (W 177) (W 308) = V 125 := rotateRow o h9 (o.b_w 250 125 (by decide))
  have h11 : p (W 308) (V 125) = V 279 := rotateRow o h10 (o.b_w 177 279 (by decide))
  have h12 : p (W 235) (W 58) = V 279 := squareRow o h8 h11 (o.theta_w 308)
  have h13 : p (W 380) (W 88) = W 89 := o.row_w 0 88
  have h14 : p (W 88) (W 89) = V 190 := rotateRow o h13 (o.b_w 380 190 (by decide))
  have h15 : p (W 89) (V 190) = V 44 := rotateRow o h14 (o.b_w 88 44 (by decide))
  have h16 : p (W 380) (W 177) = W 178 := o.row_w 0 177
  have h17 : p (W 177) (W 178) = V 190 := rotateRow o h16 (o.b_w 380 190 (by decide))
  have h18 : p (W 178) (V 190) = V 279 := rotateRow o h17 (o.b_w 177 279 (by decide))
  have h19 : p (W 89) (V 44) = V 279 := imageRow o h15 h18 (o.theta_w 89)
  have h20 : p (W 235) (V 44) = W 58 := preimageRow o h12 h19 (o.theta_w 235)
  have h21 : p (V 44) (W 58) = V 308 := rotateRow o h20 (o.b_w 235 308 (by decide))
  have h22 : p (V 95) (V 22) = V 308 := o.row_v 12 22
  have h23 : p (V 22) (V 308) = W 95 := rotateRow o h22 (o.b_v 95)
  have h24 : p (V 95) (V 117) = V 22 := o.row_v 12 117
  have h25 : p (V 117) (V 22) = W 95 := rotateRow o h24 (o.b_v 95)
  have h26 : p (V 22) (W 95) = W 117 := rotateRow o h25 (o.b_v 117)
  have h27 : p (V 44) (V 308) = W 117 := squareRow o h23 h26 (o.theta_v 22)
  have h28 : p (V 88) (W 58) = W 117 := squareRow o h21 h27 (o.theta_v 44)
  have clash := o.v_inj ((o.right_inj (W 58)) (h6.trans h28.symm))
  exact (by decide : (59 : ZMod 381) ≠ 88) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 399. -/
theorem noModelOrbit399 (o : ModelOrbit p 399) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 114) (W 114) = V 0 := o.diag (W 114)
  have h1 : p (W 114) (V 0) = V 57 := (o.inverse (W 114)).trans (o.b_w 114 57 (by decide))
  have h2 : p (W 228) (W 114) = V 57 := squareRow o h0 h1 (o.theta_w 114)
  have h3 : p (W 57) (V 0) = V 228 := (o.inverse (W 57)).trans (o.b_w 57 228 (by decide))
  have h4 : p (W 57) (V 228) = V 57 := imageRow o h3 h1 (o.theta_w 57)
  have h5 : p (W 228) (V 228) = W 114 := preimageRow o h2 h4 (o.theta_w 228)
  have h6 : p (V 57) (V 57) = V 0 := o.diag (V 57)
  have h7 : p (V 57) (V 0) = W 57 := (o.inverse (V 57)).trans (o.b_v 57)
  have h8 : p (V 114) (V 57) = W 57 := squareRow o h6 h7 (o.theta_v 57)
  have h9 : p (V 228) (V 0) = W 228 := (o.inverse (V 228)).trans (o.b_v 228)
  have h10 : p (V 228) (W 228) = W 57 := imageRow o h9 h7 (o.theta_v 228)
  have h11 : p (V 114) (W 228) = V 57 := preimageRow o h8 h10 (o.theta_v 114)
  have h12 : p (W 228) (V 57) = W 114 := rotateRow o h11 (o.b_v 114)
  have clash := o.v_inj ((o.left_inj (W 228)) (h5.trans h12.symm))
  exact (by decide : (228 : ZMod 399) ≠ 57) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 403. -/
theorem noModelOrbit403 (o : ModelOrbit p 403) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 246) (W 39) = W 196 := o.row_w 36 39
  have h1 : p (W 39) (W 196) = V 123 := rotateRow o h0 (o.b_w 246 123 (by decide))
  have h2 : p (W 246) (W 285) = W 39 := o.row_w 36 285
  have h3 : p (W 285) (W 39) = V 123 := rotateRow o h2 (o.b_w 246 123 (by decide))
  have h4 : p (W 39) (V 123) = V 344 := rotateRow o h3 (o.b_w 285 344 (by decide))
  have h5 : p (W 78) (W 196) = V 344 := squareRow o h1 h4 (o.theta_w 39)
  have h6 : p (W 116) (W 156) = W 40 := o.row_w 48 156
  have h7 : p (W 156) (W 40) = V 58 := rotateRow o h6 (o.b_w 116 58 (by decide))
  have h8 : p (W 116) (W 312) = W 196 := o.row_w 48 312
  have h9 : p (W 312) (W 196) = V 58 := rotateRow o h8 (o.b_w 116 58 (by decide))
  have h10 : p (W 156) (W 196) = W 40 := preimageRow o h7 h9 (o.theta_w 156)
  have h11 : p (W 78) (V 344) = W 40 := imageRow o h5 h10 (o.theta_w 78)
  have h12 : p (V 402) (V 20) = V 21 := o.row_v 0 20
  have h13 : p (V 20) (V 21) = W 402 := rotateRow o h12 (o.b_v 402)
  have h14 : p (V 402) (V 19) = V 20 := o.row_v 0 19
  have h15 : p (V 19) (V 20) = W 402 := rotateRow o h14 (o.b_v 402)
  have h16 : p (V 20) (W 402) = W 19 := rotateRow o h15 (o.b_v 19)
  have h17 : p (V 40) (V 21) = W 19 := squareRow o h13 h16 (o.theta_v 20)
  have h18 : p (V 139) (V 80) = V 344 := o.row_v 14 80
  have h19 : p (V 80) (V 344) = W 139 := rotateRow o h18 (o.b_v 139)
  have h20 : p (V 139) (V 160) = V 21 := o.row_v 14 160
  have h21 : p (V 160) (V 21) = W 139 := rotateRow o h20 (o.b_v 139)
  have h22 : p (V 80) (V 21) = V 344 := preimageRow o h19 h21 (o.theta_v 80)
  have h23 : p (V 40) (W 19) = V 344 := imageRow o h17 h22 (o.theta_v 40)
  have h24 : p (W 19) (V 344) = W 40 := rotateRow o h23 (o.b_v 40)
  have clash := o.w_inj ((o.right_inj (V 344)) (h11.trans h24.symm))
  exact (by decide : (78 : ZMod 403) ≠ 19) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 441. -/
theorem noModelOrbit441 (o : ModelOrbit p 441) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 126) (W 126) = V 0 := o.diag (W 126)
  have h1 : p (W 126) (V 0) = V 63 := (o.inverse (W 126)).trans (o.b_w 126 63 (by decide))
  have h2 : p (W 252) (W 126) = V 63 := squareRow o h0 h1 (o.theta_w 126)
  have h3 : p (W 63) (V 0) = V 252 := (o.inverse (W 63)).trans (o.b_w 63 252 (by decide))
  have h4 : p (W 63) (V 252) = V 63 := imageRow o h3 h1 (o.theta_w 63)
  have h5 : p (W 252) (V 252) = W 126 := preimageRow o h2 h4 (o.theta_w 252)
  have h6 : p (V 63) (V 63) = V 0 := o.diag (V 63)
  have h7 : p (V 63) (V 0) = W 63 := (o.inverse (V 63)).trans (o.b_v 63)
  have h8 : p (V 126) (V 63) = W 63 := squareRow o h6 h7 (o.theta_v 63)
  have h9 : p (V 252) (V 0) = W 252 := (o.inverse (V 252)).trans (o.b_v 252)
  have h10 : p (V 252) (W 252) = W 63 := imageRow o h9 h7 (o.theta_v 252)
  have h11 : p (V 126) (W 252) = V 63 := preimageRow o h8 h10 (o.theta_v 126)
  have h12 : p (W 252) (V 63) = W 126 := rotateRow o h11 (o.b_v 126)
  have clash := o.v_inj ((o.left_inj (W 252)) (h5.trans h12.symm))
  exact (by decide : (252 : ZMod 441) ≠ 63) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 455. -/
theorem noModelOrbit455 (o : ModelOrbit p 455) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 130) (W 130) = V 0 := o.diag (W 130)
  have h1 : p (W 130) (V 0) = V 65 := (o.inverse (W 130)).trans (o.b_w 130 65 (by decide))
  have h2 : p (W 260) (W 130) = V 65 := squareRow o h0 h1 (o.theta_w 130)
  have h3 : p (W 65) (V 0) = V 260 := (o.inverse (W 65)).trans (o.b_w 65 260 (by decide))
  have h4 : p (W 65) (V 260) = V 65 := imageRow o h3 h1 (o.theta_w 65)
  have h5 : p (W 260) (V 260) = W 130 := preimageRow o h2 h4 (o.theta_w 260)
  have h6 : p (V 65) (V 65) = V 0 := o.diag (V 65)
  have h7 : p (V 65) (V 0) = W 65 := (o.inverse (V 65)).trans (o.b_v 65)
  have h8 : p (V 130) (V 65) = W 65 := squareRow o h6 h7 (o.theta_v 65)
  have h9 : p (V 260) (V 0) = W 260 := (o.inverse (V 260)).trans (o.b_v 260)
  have h10 : p (V 260) (W 260) = W 65 := imageRow o h9 h7 (o.theta_v 260)
  have h11 : p (V 130) (W 260) = V 65 := preimageRow o h8 h10 (o.theta_v 130)
  have h12 : p (W 260) (V 65) = W 130 := rotateRow o h11 (o.b_v 130)
  have clash := o.v_inj ((o.left_inj (W 260)) (h5.trans h12.symm))
  exact (by decide : (260 : ZMod 455) ≠ 65) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 465. -/
theorem noModelOrbit465 (o : ModelOrbit p 465) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 209) (W 315) = W 106 := o.row_w 8 315
  have h1 : p (W 315) (W 106) = V 337 := rotateRow o h0 (o.b_w 209 337 (by decide))
  have h2 : p (W 209) (W 59) = W 315 := o.row_w 8 59
  have h3 : p (W 59) (W 315) = V 337 := rotateRow o h2 (o.b_w 209 337 (by decide))
  have h4 : p (W 315) (V 337) = V 262 := rotateRow o h3 (o.b_w 59 262 (by decide))
  have h5 : p (W 165) (W 106) = V 262 := squareRow o h1 h4 (o.theta_w 315)
  have h6 : p (W 89) (W 330) = W 241 := o.row_w 12 330
  have h7 : p (W 330) (W 241) = V 277 := rotateRow o h6 (o.b_w 89 277 (by decide))
  have h8 : p (W 89) (W 195) = W 106 := o.row_w 12 195
  have h9 : p (W 195) (W 106) = V 277 := rotateRow o h8 (o.b_w 89 277 (by decide))
  have h10 : p (W 330) (W 106) = W 241 := preimageRow o h7 h9 (o.theta_w 330)
  have h11 : p (W 165) (V 262) = W 241 := imageRow o h5 h10 (o.theta_w 165)
  have h12 : p (W 89) (W 165) = W 76 := o.row_w 12 165
  have h13 : p (W 165) (W 76) = V 277 := rotateRow o h12 (o.b_w 89 277 (by decide))
  have h14 : p (W 165) (W 241) = W 76 := preimageRow o h13 h7 (o.theta_w 165)
  have h15 : p (W 330) (V 262) = W 76 := squareRow o h11 h14 (o.theta_w 165)
  have h16 : p (W 89) (W 254) = W 165 := o.row_w 12 254
  have h17 : p (W 254) (W 165) = V 277 := rotateRow o h16 (o.b_w 89 277 (by decide))
  have h18 : p (W 165) (V 277) = V 127 := rotateRow o h17 (o.b_w 254 127 (by decide))
  have h19 : p (W 330) (W 76) = V 127 := squareRow o h13 h18 (o.theta_w 165)
  have h20 : p (W 195) (V 262) = V 127 := squareRow o h15 h19 (o.theta_w 330)
  have h21 : p (V 262) (V 127) = V 330 := rotateRow o h20 (o.b_w 195 330 (by decide))
  have h22 : p (W 418) (W 165) = W 212 := o.row_w 9 165
  have h23 : p (W 165) (W 212) = V 209 := rotateRow o h22 (o.b_w 418 209 (by decide))
  have h24 : p (W 418) (W 118) = W 165 := o.row_w 9 118
  have h25 : p (W 118) (W 165) = V 209 := rotateRow o h24 (o.b_w 418 209 (by decide))
  have h26 : p (W 165) (V 209) = V 59 := rotateRow o h25 (o.b_w 118 59 (by decide))
  have h27 : p (W 330) (W 212) = V 59 := squareRow o h23 h26 (o.theta_w 165)
  have h28 : p (W 178) (W 195) = W 17 := o.row_w 13 195
  have h29 : p (W 195) (W 17) = V 89 := rotateRow o h28 (o.b_w 178 89 (by decide))
  have h30 : p (W 178) (W 390) = W 212 := o.row_w 13 390
  have h31 : p (W 390) (W 212) = V 89 := rotateRow o h30 (o.b_w 178 89 (by decide))
  have h32 : p (W 195) (W 212) = W 17 := preimageRow o h29 h31 (o.theta_w 195)
  have h33 : p (W 330) (V 59) = W 17 := imageRow o h27 h32 (o.theta_w 330)
  have h34 : p (W 178) (W 330) = W 152 := o.row_w 13 330
  have h35 : p (W 330) (W 152) = V 89 := rotateRow o h34 (o.b_w 178 89 (by decide))
  have h36 : p (W 330) (W 17) = W 152 := preimageRow o h35 h29 (o.theta_w 330)
  have h37 : p (W 195) (V 59) = W 152 := squareRow o h33 h36 (o.theta_w 330)
  have h38 : p (V 59) (W 152) = V 330 := rotateRow o h37 (o.b_w 195 330 (by decide))
  have h39 : p (V 262) (W 152) = V 127 := preimageRow o h21 h38 (o.theta_v 262)
  have h40 : p (V 356) (V 305) = V 414 := o.row_v 14 305
  have h41 : p (V 305) (V 414) = W 356 := rotateRow o h40 (o.b_v 356)
  have h42 : p (V 414) (W 356) = W 305 := rotateRow o h41 (o.b_v 305)
  have h43 : p (V 356) (V 254) = V 363 := o.row_v 14 254
  have h44 : p (V 254) (V 363) = W 356 := rotateRow o h43 (o.b_v 356)
  have h45 : p (V 363) (W 356) = W 254 := rotateRow o h44 (o.b_v 254)
  have h46 : p (V 414) (W 305) = W 254 := imageRow o h42 h45 (o.theta_v 414)
  have h47 : p (V 356) (V 414) = V 58 := o.row_v 14 414
  have h48 : p (V 414) (V 58) = W 356 := rotateRow o h47 (o.b_v 356)
  have h49 : p (V 363) (V 58) = W 305 := squareRow o h48 h42 (o.theta_v 414)
  have h50 : p (V 464) (V 261) = V 262 := o.row_v 0 261
  have h51 : p (V 261) (V 262) = W 464 := rotateRow o h50 (o.b_v 464)
  have h52 : p (V 464) (V 57) = V 58 := o.row_v 0 57
  have h53 : p (V 57) (V 58) = W 464 := rotateRow o h52 (o.b_v 464)
  have h54 : p (V 261) (V 58) = V 262 := preimageRow o h51 h53 (o.theta_v 261)
  have h55 : p (V 363) (W 305) = V 262 := imageRow o h49 h54 (o.theta_v 363)
  have h56 : p (V 414) (W 254) = V 262 := imageRow o h46 h55 (o.theta_v 414)
  have h57 : p (W 254) (V 262) = W 414 := rotateRow o h56 (o.b_v 414)
  have h58 : p (V 262) (W 414) = V 127 := rotateRow o h57 (o.b_w 254 127 (by decide))
  have clash := o.w_inj ((o.left_inj (V 262)) (h39.trans h58.symm))
  exact (by decide : (152 : ZMod 465) ≠ 414) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 511. -/
theorem noModelOrbit511 (o : ModelOrbit p 511) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (W 146) (W 146) = V 0 := o.diag (W 146)
  have h1 : p (W 146) (V 0) = V 73 := (o.inverse (W 146)).trans (o.b_w 146 73 (by decide))
  have h2 : p (W 292) (W 146) = V 73 := squareRow o h0 h1 (o.theta_w 146)
  have h3 : p (W 73) (V 0) = V 292 := (o.inverse (W 73)).trans (o.b_w 73 292 (by decide))
  have h4 : p (W 73) (V 292) = V 73 := imageRow o h3 h1 (o.theta_w 73)
  have h5 : p (W 292) (V 292) = W 146 := preimageRow o h2 h4 (o.theta_w 292)
  have h6 : p (V 73) (V 73) = V 0 := o.diag (V 73)
  have h7 : p (V 73) (V 0) = W 73 := (o.inverse (V 73)).trans (o.b_v 73)
  have h8 : p (V 146) (V 73) = W 73 := squareRow o h6 h7 (o.theta_v 73)
  have h9 : p (V 292) (V 0) = W 292 := (o.inverse (V 292)).trans (o.b_v 292)
  have h10 : p (V 292) (W 292) = W 73 := imageRow o h9 h7 (o.theta_v 292)
  have h11 : p (V 146) (W 292) = V 73 := preimageRow o h8 h10 (o.theta_v 146)
  have h12 : p (W 292) (V 73) = W 146 := rotateRow o h11 (o.b_v 146)
  have clash := o.v_inj ((o.left_inj (W 292)) (h5.trans h12.symm))
  exact (by decide : (292 : ZMod 511) ≠ 73) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 1801. -/
theorem noModelOrbit1801 (o : ModelOrbit p 1801) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (V 1800) (V 1543) = V 1544 := o.row_v 0 1543
  have h1 : p (V 1543) (V 1544) = W 1800 := rotateRow o h0 (o.b_v 1800)
  have h2 : p (V 1800) (V 1542) = V 1543 := o.row_v 0 1542
  have h3 : p (V 1542) (V 1543) = W 1800 := rotateRow o h2 (o.b_v 1800)
  have h4 : p (V 1543) (W 1800) = W 1542 := rotateRow o h3 (o.b_v 1542)
  have h5 : p (V 1285) (V 1544) = W 1542 := squareRow o h1 h4 (o.theta_v 1543)
  have h6 : p (W 1799) (W 1544) = W 1546 := o.row_w 1 1544
  have h7 : p (W 1544) (W 1546) = V 1800 := rotateRow o h6 (o.b_w 1799 1800 (by decide))
  have h8 : p (W 1799) (W 1542) = W 1544 := o.row_w 1 1542
  have h9 : p (W 1542) (W 1544) = V 1800 := rotateRow o h8 (o.b_w 1799 1800 (by decide))
  have h10 : p (W 1544) (V 1800) = V 771 := rotateRow o h9 (o.b_w 1542 771 (by decide))
  have h11 : p (W 1287) (W 1546) = V 771 := squareRow o h7 h10 (o.theta_w 1544)
  have h12 : p (W 1799) (W 771) = W 773 := o.row_w 1 771
  have h13 : p (W 771) (W 773) = V 1800 := rotateRow o h12 (o.b_w 1799 1800 (by decide))
  have h14 : p (W 1799) (W 769) = W 771 := o.row_w 1 769
  have h15 : p (W 769) (W 771) = V 1800 := rotateRow o h14 (o.b_w 1799 1800 (by decide))
  have h16 : p (W 771) (V 1800) = V 1285 := rotateRow o h15 (o.b_w 769 1285 (by decide))
  have h17 : p (W 1542) (W 773) = V 1285 := squareRow o h13 h16 (o.theta_w 771)
  have h18 : p (W 773) (V 1285) = V 771 := rotateRow o h17 (o.b_w 1542 771 (by decide))
  have h19 : p (W 1287) (V 1285) = W 1546 := preimageRow o h11 h18 (o.theta_w 1287)
  have h20 : p (V 1285) (W 1546) = V 1544 := rotateRow o h19 (o.b_w 1287 1544 (by decide))
  have h21 : p (V 777) (V 1546) = V 769 := o.row_v 10 1546
  have h22 : p (V 1546) (V 769) = W 777 := rotateRow o h21 (o.b_v 777)
  have h23 : p (V 769) (W 777) = W 1546 := rotateRow o h22 (o.b_v 1546)
  have h24 : p (V 777) (V 514) = V 1538 := o.row_v 10 514
  have h25 : p (V 514) (V 1538) = W 777 := rotateRow o h24 (o.b_v 777)
  have h26 : p (V 1538) (W 777) = W 514 := rotateRow o h25 (o.b_v 514)
  have h27 : p (V 769) (W 1546) = W 514 := imageRow o h23 h26 (o.theta_v 769)
  have h28 : p (V 1285) (V 1544) = W 514 := imageRow o h20 h27 (o.theta_v 1285)
  have clash := o.w_inj (h5.symm.trans h28)
  exact (by decide : (1542 : ZMod 1801) ≠ 514) clash

/-- The finite E13102 orbit relations exclude distinguished translation period 2047. -/
theorem noModelOrbit2047 (o : ModelOrbit p 2047) : False := by
  let V := o.v
  let W := o.w
  have h0 : p (V 1919) (V 1617) = V 1745 := o.row_v 7 1617
  have h1 : p (V 1617) (V 1745) = W 1919 := rotateRow o h0 (o.b_v 1919)
  have h2 : p (V 1919) (V 1489) = V 1617 := o.row_v 7 1489
  have h3 : p (V 1489) (V 1617) = W 1919 := rotateRow o h2 (o.b_v 1919)
  have h4 : p (V 1617) (W 1919) = W 1489 := rotateRow o h3 (o.b_v 1489)
  have h5 : p (V 1187) (V 1745) = W 1489 := squareRow o h1 h4 (o.theta_v 1617)
  have h6 : p (V 2045) (V 883) = V 885 := o.row_v 1 883
  have h7 : p (V 883) (V 885) = W 2045 := rotateRow o h6 (o.b_v 2045)
  have h8 : p (V 2045) (V 881) = V 883 := o.row_v 1 881
  have h9 : p (V 881) (V 883) = W 2045 := rotateRow o h8 (o.b_v 2045)
  have h10 : p (V 883) (W 2045) = W 881 := rotateRow o h9 (o.b_v 881)
  have h11 : p (V 1766) (V 885) = W 881 := squareRow o h7 h10 (o.theta_v 883)
  have h12 : p (V 885) (W 881) = W 1766 := rotateRow o h11 (o.b_v 1766)
  have h13 : p (V 2039) (V 881) = V 889 := o.row_v 3 881
  have h14 : p (V 881) (V 889) = W 2039 := rotateRow o h13 (o.b_v 2039)
  have h15 : p (V 2039) (V 1762) = V 1770 := o.row_v 3 1762
  have h16 : p (V 1762) (V 1770) = W 2039 := rotateRow o h15 (o.b_v 2039)
  have h17 : p (V 881) (V 1770) = V 889 := preimageRow o h14 h16 (o.theta_v 881)
  have h18 : p (V 2039) (V 873) = V 881 := o.row_v 3 873
  have h19 : p (V 873) (V 881) = W 2039 := rotateRow o h18 (o.b_v 2039)
  have h20 : p (V 881) (W 2039) = W 873 := rotateRow o h19 (o.b_v 873)
  have h21 : p (V 1762) (V 889) = W 873 := squareRow o h14 h20 (o.theta_v 881)
  have h22 : p (V 2015) (V 873) = V 905 := o.row_v 5 873
  have h23 : p (V 873) (V 905) = W 2015 := rotateRow o h22 (o.b_v 2015)
  have h24 : p (V 2015) (V 1746) = V 1778 := o.row_v 5 1746
  have h25 : p (V 1746) (V 1778) = W 2015 := rotateRow o h24 (o.b_v 2015)
  have h26 : p (V 873) (V 1778) = V 905 := preimageRow o h23 h25 (o.theta_v 873)
  have h27 : p (V 2015) (V 841) = V 873 := o.row_v 5 841
  have h28 : p (V 841) (V 873) = W 2015 := rotateRow o h27 (o.b_v 2015)
  have h29 : p (V 873) (W 2015) = W 841 := rotateRow o h28 (o.b_v 841)
  have h30 : p (V 1746) (V 905) = W 841 := squareRow o h23 h29 (o.theta_v 873)
  have h31 : p (V 2046) (V 1444) = V 1445 := o.row_v 0 1444
  have h32 : p (V 1444) (V 1445) = W 2046 := rotateRow o h31 (o.b_v 2046)
  have h33 : p (V 2046) (V 1443) = V 1444 := o.row_v 0 1443
  have h34 : p (V 1443) (V 1444) = W 2046 := rotateRow o h33 (o.b_v 2046)
  have h35 : p (V 1444) (W 2046) = W 1443 := rotateRow o h34 (o.b_v 1443)
  have h36 : p (V 841) (V 1445) = W 1443 := squareRow o h32 h35 (o.theta_v 1444)
  have h37 : p (V 1445) (W 1443) = W 841 := rotateRow o h36 (o.b_v 841)
  have h38 : p (V 1746) (W 1443) = V 905 := preimageRow o h30 h37 (o.theta_v 1746)
  have h39 : p (V 873) (W 1443) = V 1778 := preimageRow o h26 h38 (o.theta_v 873)
  have h40 : p (V 2015) (V 1445) = V 1477 := o.row_v 5 1445
  have h41 : p (V 1445) (V 1477) = W 2015 := rotateRow o h40 (o.b_v 2015)
  have h42 : p (V 1746) (V 1477) = V 1778 := preimageRow o h25 h41 (o.theta_v 1746)
  have h43 : p (V 873) (V 1477) = W 1443 := preimageRow o h39 h42 (o.theta_v 873)
  have h44 : p (V 1477) (W 1443) = W 873 := rotateRow o h43 (o.b_v 873)
  have h45 : p (V 1762) (W 1443) = V 889 := preimageRow o h21 h44 (o.theta_v 1762)
  have h46 : p (V 881) (W 1443) = V 1770 := preimageRow o h17 h45 (o.theta_v 881)
  have h47 : p (W 1443) (V 1770) = W 881 := rotateRow o h46 (o.b_v 881)
  have h48 : p (V 1770) (W 881) = V 1745 := rotateRow o h47 (o.b_w 1443 1745 (by decide))
  have h49 : p (V 885) (W 1766) = V 1745 := imageRow o h12 h48 (o.theta_v 885)
  have h50 : p (V 2045) (V 1768) = V 1770 := o.row_v 1 1768
  have h51 : p (V 1768) (V 1770) = W 2045 := rotateRow o h50 (o.b_v 2045)
  have h52 : p (V 2045) (V 1766) = V 1768 := o.row_v 1 1766
  have h53 : p (V 1766) (V 1768) = W 2045 := rotateRow o h52 (o.b_v 2045)
  have h54 : p (V 1768) (W 2045) = W 1766 := rotateRow o h53 (o.b_v 1766)
  have h55 : p (V 1489) (V 1770) = W 1766 := squareRow o h51 h54 (o.theta_v 1768)
  have h56 : p (V 1770) (W 1766) = W 1489 := rotateRow o h55 (o.b_v 1489)
  have h57 : p (V 885) (V 1745) = W 1489 := imageRow o h49 h56 (o.theta_v 885)
  have clash := o.v_inj ((o.right_inj (V 1745)) (h5.trans h57.symm))
  exact (by decide : (1187 : ZMod 2047) ≠ 885) clash

/-- Every remaining entry in the finite arithmetic sieve contradicts the orbit identities. -/
theorem noModelOrbit_candidate (hm : m ∈ orbitCandidatesUnder527) (o : ModelOrbit p m) : False := by
  simp only [orbitCandidatesUnder527, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noModelOrbit31 o
  · exact noModelOrbit63 o
  · exact noModelOrbit93 o
  · exact noModelOrbit127 o
  · exact noModelOrbit155 o
  · exact noModelOrbit189 o
  · exact noModelOrbit217 o
  · exact noModelOrbit255 o
  · exact noModelOrbit279 o
  · exact noModelOrbit315 o
  · exact noModelOrbit341 o
  · exact noModelOrbit381 o
  · exact noModelOrbit399 o
  · exact noModelOrbit403 o
  · exact noModelOrbit441 o
  · exact noModelOrbit455 o
  · exact noModelOrbit465 o
  · exact noModelOrbit511 o

/-- In any finite model, every nonidentity row has distinguished period at least 527. -/
theorem finiteModel_orbit_minimalPeriod_ge_527 [Finite M] [Nonempty M]
    (h : Law13102 p) (x y : M) (hx : x ≠ p y y) :
    527 ≤ Function.minimalPeriod (p x) (p y y) := by
  by_contra! hsmall
  obtain ⟨o⟩ := finiteModel_modelOrbit p h x y rfl
  exact noModelOrbit_candidate (finiteModel_orbit_candidates_under527 p h x y hx hsmall) o

/-- A nontrivial finite model of E13102 has at least 527 elements. -/
theorem finiteModel_card_ge_527 [Fintype M] [Nontrivial M] (h : Law13102 p) :
    527 ≤ Fintype.card M := by
  let y : M := Classical.choice inferInstance
  obtain ⟨x, hx⟩ := exists_ne (p y y)
  exact (finiteModel_orbit_minimalPeriod_ge_527 h x y hx).trans Function.minimalPeriod_le_card

end MathMiner.SAIR0034
