import OMAStatements.S_mo_228732
open OMA.S_mo_228732
open Matrix Weil228732

namespace WeilProof
variable {F O A R : Type} [Field F] [CommRing O] [CommRing A] [CommRing R]
variable {n r s : ℕ} {D : Data F O A} {g h : Bundle A n}
  {a : Bundle A r} {c : Bundle A s}

lemma completeness (f : R →+* A) (u : Frame R n r s) :
    u.i.map f * u.t.map f + u.j.map f * u.p.map f = 1 := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add f (map_add f), u.total,
    Matrix.map_one f (map_zero f) (map_one f)]

lemma annihilate (f : R →+* A) (u : Frame R n r s) :
    u.p.map f * u.i.map f = 0 := by
  rw [← Matrix.map_mul, u.pi, Matrix.map_zero f (map_zero f)]

lemma sectionEq (f : R →+* A) (u : Frame R n r s) :
    u.p.map f * u.j.map f = 1 := by
  rw [← Matrix.map_mul, u.pj, Matrix.map_one f (map_zero f) (map_one f)]

lemma block_iff : Extension D g a c ↔ Block D g a c := by
  unfold Block
  simp only [fromCols_map, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero,
    add_zero, fromCols_ext_iff]
  constructor
  · rintro ⟨u, v, hi, hp⟩
    refine ⟨u, v, u.t.map D.rat * (g.val * v.j.map D.int), hi, ?_⟩
    have e := congrArg (fun z : M A n n => z * (g.val * v.j.map D.int))
      (completeness D.rat u)
    rw [Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc (u.j.map D.rat),
      ← Matrix.mul_assoc (u.p.map D.rat), hp, Matrix.mul_assoc c.val,
      sectionEq, Matrix.mul_one] at e
    exact e.symm
  · rintro ⟨u, v, b, hi, hj⟩
    refine ⟨u, v, hi, ?_⟩
    have e := congrArg (fun z : M A n n => u.p.map D.rat * (g.val * z))
      (completeness D.int v)
    rw [Matrix.mul_one, Matrix.mul_add, ← Matrix.mul_assoc g.val, hi,
      ← Matrix.mul_assoc g.val, hj, Matrix.mul_add, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, annihilate, Matrix.zero_mul, Matrix.zero_mul, zero_add,
      ← Matrix.mul_assoc, Matrix.mul_add, ← Matrix.mul_assoc, annihilate,
      Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, sectionEq, Matrix.one_mul] at e
    exact e.symm

lemma unitDet (x : Bundle R n) : IsUnit x.val.det :=
  (isUnit_iff_isUnit_det _).mp x.isUnit

lemma addOrder {x y : A} (hx : IsUnit x) (hy : IsUnit y) :
    D.ordSum (x * y) = D.ordSum x + D.ordSum y := by
  unfold Data.ordSum
  rw [D.mul hx hy, Finsupp.sum_add_index'] <;> simp [mul_add]

lemma integralOrder {x : O} (hx : IsUnit x) : D.ordSum (D.int x) = 0 := by
  simp [Data.ordSum, D.integralUnit hx]

lemma principalOrder {x : F} (hx : IsUnit x) : D.ordSum (D.rat x) = 0 :=
  D.principal hx

lemma basisUnit (u : Frame R n r s) (e : (Fin r ⊕ Fin s) ≃ Fin n) :
    IsUnit ((fromCols u.i u.j).submatrix e id).det := by
  apply Matrix.isUnit_det_of_right_inverse (B := (fromRows u.t u.p).submatrix id e)
  rw [← Equiv.coe_refl, submatrix_mul_equiv,
    fromCols_mul_fromRows, u.total, submatrix_one_equiv]

lemma blockOrder (he : n = r + s) (hb : Block D g a c) :
    Order D g = Order D a + Order D c := by
  subst n
  obtain ⟨u,v,b,H⟩ := hb
  let e : (Fin r ⊕ Fin s) ≃ Fin (r + s) := finSumFinEquiv
  have h := congrArg (fun z => Matrix.det (Matrix.submatrix z e id)) H
  rw [← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ (Equiv.refl _),
    det_mul, det_mul, det_submatrix_equiv_self, Equiv.coe_refl,
    submatrix_id_id, det_fromBlocks_zero₂₁] at h
  change g.val.det * (D.int.mapMatrix ((fromCols v.i v.j).submatrix e id)).det =
    (D.rat.mapMatrix ((fromCols u.i u.j).submatrix e id)).det * (a.val.det * c.val.det) at h
  rw [← RingHom.map_det, ← RingHom.map_det] at h
  have E := congrArg D.ordSum h
  rw [addOrder (unitDet g) (IsUnit.map D.int (basisUnit v e)),
    addOrder (IsUnit.map D.rat (basisUnit u e)) ((unitDet a).mul (unitDet c)),
    addOrder (unitDet a) (unitDet c), integralOrder (basisUnit v e),
    principalOrder (basisUnit u e), add_zero, zero_add] at E
  exact E

lemma compareSlope (hr : 0 < r) (hn : 0 < n) (b : Bool) :
    (if b then Slope D a < Slope D g else Slope D a ≤ Slope D g) ↔
    (if b then Order D g * r < Order D a * n else Order D g * r ≤ Order D a * n) := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  cases b <;> simp [Slope, div_lt_div_iff₀ hr' hn', div_le_div_iff₀ hr' hn',
    neg_mul] <;> norm_cast

lemma diagonalCompare (hr : 0 < r) (he : n = r + s) (hb : Block D g a c) (b : Bool) :
    (if b then Slope D a < Slope D g else Slope D a ≤ Slope D g) ↔
    (if b then Order D c * r < Order D a * s else Order D c * r ≤ Order D a * s) := by
  rw [compareSlope hr (by omega : 0 < n), blockOrder he hb]
  subst n
  cases b <;> simp [add_mul, mul_add]

lemma test_iff (b : Bool) : StableFor D b g ↔ Test D b g := by
  constructor
  · intro H r s hr hs he a c hb
    exact (diagonalCompare hr he hb b).mp
      (H r s hr hs he a c (block_iff.mpr hb))
  · intro H r s hr hs he a c hx
    exact (diagonalCompare hr he (block_iff.mp hx) b).mpr
      (H r s hr hs he a c (block_iff.mp hx))

lemma chain_iff (xs : List (ℕ × ℤ)) :
    Chain D (Extension D) (StableFor D false) xs g ↔
    Chain D (Block D) (Test D false) xs g := by
  induction xs generalizing n with
  | nil => simp only [Chain]
  | cons x xs ih => simp only [Chain, block_iff, test_iff, ih]

def change (l : Bundle R n) (u : Frame R n r s) : Frame R n r s where
  i := l.val * u.i
  p := u.p * l.inv
  t := u.t * l.inv
  j := l.val * u.j
  ti := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.inv, l.inv_val, Matrix.one_mul, u.ti]
  pi := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.inv, l.inv_val, Matrix.one_mul, u.pi]
  tj := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.inv, l.inv_val, Matrix.one_mul, u.tj]
  pj := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.inv, l.inv_val, Matrix.one_mul, u.pj]
  total := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc l.val, ← Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc u.j, ← Matrix.add_mul, u.total,
      Matrix.one_mul, l.val_inv]

lemma reverseChange (q : SameClass D g h) : SameClass D h g := by
  obtain ⟨l,k,e⟩ := q
  refine ⟨l⁻¹,k⁻¹,?_⟩
  change g.val * k.inv.map D.int = l.inv.map D.rat * h.val
  have H := congrArg (fun z : M A n n => l.inv.map D.rat * z * k.inv.map D.int) e
  rw [Matrix.mul_assoc, Matrix.mul_assoc h.val, ← Matrix.map_mul, k.val_inv,
      Matrix.map_one _ (map_zero D.int) (map_one D.int), Matrix.mul_one,
      ← Matrix.mul_assoc (l.inv.map D.rat) (l.val.map D.rat), ← Matrix.map_mul,
      l.inv_val, Matrix.map_one _ (map_zero D.rat) (map_one D.rat), Matrix.one_mul] at H
  exact H.symm

lemma transport (q : SameClass D g h) (H : Block D g a c) : Block D h a c := by
  obtain ⟨l,k,e⟩ := q
  obtain ⟨u,v,b,hb⟩ := H
  refine ⟨change l u, change k v, b, ?_⟩
  dsimp only [change]
  rw [← mul_fromCols, ← mul_fromCols, Matrix.map_mul, Matrix.map_mul,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc, hb, Matrix.mul_assoc]

lemma invariant (q : SameClass D g h) : Block D g a c ↔ Block D h a c :=
  ⟨transport q, transport (reverseChange q)⟩

lemma orderEq (q : SameClass D g h) : Order D g = Order D h := by
  obtain ⟨l,k,e⟩ := q
  have H := congrArg Matrix.det e
  rw [det_mul, det_mul] at H
  change h.val.det * (D.int.mapMatrix k.val).det =
    (D.rat.mapMatrix l.val).det * g.val.det at H
  rw [← RingHom.map_det, ← RingHom.map_det] at H
  have E := congrArg D.ordSum H
  rw [addOrder (unitDet h) (IsUnit.map D.int (unitDet k)),
    addOrder (IsUnit.map D.rat (unitDet l)) (unitDet g),
    integralOrder (unitDet k), principalOrder (unitDet l), add_zero, zero_add] at E
  exact E.symm

lemma testEq (q : SameClass D g h) (b : Bool) : Test D b g ↔ Test D b h := by
  simp only [Test, invariant q]

lemma hnEq (q : SameClass D g h) (xs : List (ℕ × ℤ)) :
    BlockHN D xs g ↔ BlockHN D xs h := by
  cases xs <;> simp only [BlockHN, Chain, invariant q]

end WeilProof

open WeilProof
theorem OMA.solution : type_of% @OMA.S_mo_228732.main := by
  intro F O A _ _ _ D n g
  refine ⟨fun _ _ => block_iff, fun _ _ => blockOrder, fun b => test_iff b, ?_, ?_⟩
  · intro xs
    exact and_congr_right fun _ => chain_iff xs
  · intro h q
    exact ⟨orderEq q, testEq q, hnEq q⟩
