import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R3

/-!
# A lower bound for the number of groups of order a power of two

Use central extensions of binary vector spaces with an upper triangular
bilinear multiplication term. The first few generators square to the standard
basis of the central space. Thus their images modulo that space determine
the images of all central elements. Recording the projected generators in a
representative of the isomorphism class then recovers the multiplication
parameters via squares and commutators.
-/

namespace OMA.BinaryExtensions

open OMA.R_Erdos1160_erdos_1160_R1

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Table (d r : ℕ) := Sym2 (Fin d) → V r

variable {d r : ℕ}

def unitVec (i : Fin d) : V d := Pi.single i 1

lemma twice (v : V d) : v + v = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (v i)

/-- Overwrite the first r diagonal positions to force the squares to span. -/
def entry (a : Table d r) (i j : Fin d) : V r :=
  if i < j then a s(i, j) else
  if i = j then (if h : i.val < r then unitVec ⟨i.val, h⟩ else a s(i, j))
  else 0

def form (a : Table d r) (x y : V d) : V r :=
  ∑ i, ∑ j, (x i * y j) • entry a i j

lemma form_left (a : Table d r) (x y z : V d) :
    form a (x + y) z = form a x z + form a y z := by
  simp only [form, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

lemma form_right (a : Table d r) (x y z : V d) :
    form a x (y + z) = form a x y + form a x z := by
  simp only [form, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

lemma form_unit (a : Table d r) (i j : Fin d) :
    form a (unitVec i) (unitVec j) = entry a i j := by
  simp [form, unitVec, Pi.single_apply, mul_ite, ite_smul]

structure Ext (a : Table d r) where
  x : V d
  z : V r

def coords (a : Table d r) : Ext a ≃ V d × V r where
  toFun g := (g.x, g.z)
  invFun p := ⟨p.1, p.2⟩

instance (a : Table d r) : Finite (Ext a) :=
  Finite.of_equiv _ (coords a).symm

lemma order (a : Table d r) : Nat.card (Ext a) = 2 ^ (d + r) := by
  rw [Nat.card_congr (coords a), Nat.card_prod, pow_add]
  simp only [V, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

def product {a : Table d r} (g h : Ext a) : Ext a :=
  ⟨g.x + h.x, g.z + h.z + form a g.x h.x⟩

instance (a : Table d r) : Group (Ext a) where
  mul := product
  one := ⟨0, 0⟩
  inv g := ⟨g.x, g.z + form a g.x g.x⟩
  mul_assoc g h k := by
    change product (product g h) k = product g (product h k)
    simp only [product, form_left, form_right, add_assoc, Ext.mk.injEq, true_and]
    ac_rfl
  one_mul g := by
    change product ⟨0, 0⟩ g = g
    simp [product, form]
  mul_one g := by
    change product g ⟨0, 0⟩ = g
    simp [product, form]
  inv_mul_cancel g := by
    change product ⟨g.x, g.z + form a g.x g.x⟩ g = ⟨0, 0⟩
    simp only [product, twice, add_right_comm g.z (form a g.x g.x) g.z, zero_add]

def central (a : Table d r) (v : V r) : Ext a := ⟨0, v⟩
def gen (a : Table d r) (i : Fin d) : Ext a := ⟨unitVec i, 0⟩

lemma central_add (a : Table d r) (v w : V r) :
    central a (v + w) = central a v * central a w := by
  change Ext.mk _ _ = Ext.mk (0 + 0) (v + w + form a 0 0)
  simp [form]

lemma square {a : Table d r} (g : Ext a) : g * g = central a (form a g.x g.x) := by
  change Ext.mk (g.x + g.x) (g.z + g.z + _) = _
  rw [twice, twice, zero_add]
  rfl

lemma gen_square (a : Table d r) (i : Fin d) :
    gen a i * gen a i = central a (entry a i i) := by
  rw [square, show (gen a i).x = unitVec i from rfl, form_unit]

lemma swap {a : Table d r} (g h : Ext a) :
    g * h = h * g * central a (form a g.x h.x + form a h.x g.x) := by
  change Ext.mk (g.x + h.x) (g.z + h.z + form a g.x h.x) =
    Ext.mk (h.x + g.x + 0) (h.z + g.z + form a h.x g.x +
      (form a g.x h.x + form a h.x g.x) + form a (h.x + g.x) 0)
  rw [show form a (h.x + g.x) 0 = 0 by simp [form], add_zero, add_zero,
    add_comm h.x, add_comm h.z, add_assoc (g.z + h.z), add_left_comm (form a h.x g.x),
    twice, add_zero]

lemma gen_swap (a : Table d r) {i j : Fin d} (h : i < j) :
    gen a i * gen a j = gen a j * gen a i * central a (a s(i, j)) := by
  rw [swap]
  simp only [gen, form_unit, entry, h, not_lt.mpr h.le, if_true, if_false, h.ne', add_zero]

variable {a b c : Table d r}

def projection (e : Ext a ≃* Ext c) (i : Fin d) : V d := (e (gen a i)).x

lemma map_diag (e : Ext a ≃* Ext c) (i : Fin d) :
    e (central a (entry a i i)) =
      central c (form c (projection e i) (projection e i)) := by
  rw [← gen_square, map_mul, square]
  rfl

lemma map_above (e : Ext a ≃* Ext c) {i j : Fin d} (h : i < j) :
    e (central a (a s(i, j))) = central c
      (form c (projection e i) (projection e j) + form c (projection e j) (projection e i)) := by
  apply mul_left_cancel (a := e (gen a j) * e (gen a i))
  rw [← map_mul, ← map_mul, ← gen_swap a h, map_mul, map_mul]
  exact swap _ _

lemma forced_diag (a : Table d r) (hr : r ≤ d) (k : Fin r) :
    entry a (Fin.castLE hr k) (Fin.castLE hr k) = unitVec k := by
  simp [entry, k.isLt]

lemma agree (hr : r ≤ d) (e : Ext a ≃* Ext c) (f : Ext b ≃* Ext c)
    (h : projection e = projection f) (v : V r) :
    e (central a v) = f (central b v) := by
  have hz : e (central a 0) = f (central b 0) := (map_one e).trans (map_one f).symm
  have hv : (∑ k, Pi.single k (v k) : V r) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hv]
  apply Finset.sum_induction _ (fun w => e (central a w) = f (central b w)) _ hz
  · intro k _
    have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases h01 (v k) with hk | hk
    · simpa [hk] using hz
    · rw [hk]
      change e (central a (unitVec k)) = f (central b (unitVec k))
      conv_lhs => rw [← forced_diag a hr k, map_diag, h]
      rw [← forced_diag b hr k, map_diag]
  · intro x y hx hy
    rw [central_add, central_add, map_mul, map_mul, hx, hy]

def saved (hr : r ≤ d) (a : Table d r) (k : Fin r) : V r :=
  a s(Fin.castLE hr k, Fin.castLE hr k)

lemma recover (hr : r ≤ d) (e : Ext a ≃* Ext c) (f : Ext b ≃* Ext c)
    (h : projection e = projection f) (hs : saved hr a = saved hr b) : a = b := by
  have detect (u v : V r) (hu : e (central a u) = f (central b v)) : u = v := by
    rw [← agree hr e f h] at hu
    exact congrArg Ext.z (e.injective hu)
  have above (i j : Fin d) (hij : i < j) : a s(i, j) = b s(i, j) := by
    apply detect
    rw [map_above e hij, map_above f hij, h]
  funext p
  induction p using Sym2.inductionOn with
  | _ i j =>
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact above i j hij
    · by_cases hi : i.val < r
      · exact congrFun hs ⟨i.val, hi⟩
      · have he : entry a i i = entry b i i := by
          apply detect
          rw [map_diag, map_diag, h]
        simpa [entry, hi] using he
    · rw [Sym2.eq_swap]
      exact above j i hji

abbrev IsoClass := Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})

def classOf (a : Table d r) : IsoClass :=
  Quotient.mk _ (FiniteGrp.of (Ext a))

lemma compare {c' : Table d r} (hr : r ≤ d) (hc : c = c')
    (e : Ext a ≃* Ext c) (f : Ext b ≃* Ext c')
    (h : projection e = projection f) (hs : saved hr a = saved hr b) : a = b := by
  subst c'
  exact recover hr e f h hs

/-- Count all tables, recording the overwritten entries as well as the projections
of the generators in a common representative for each class. -/
lemma count (hr : r ≤ d) :
    2 ^ (r * (d + 1).choose 2) ≤ Erdos1160.g (2 ^ (d + r)) * 2 ^ (d * d + r * r) := by
  classical
  let S := Set.range (classOf (d := d) (r := r))
  have hS : S ⊆ Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ (d + r)} := by
    rintro _ ⟨a, rfl⟩
    exact ⟨FiniteGrp.of (Ext a), order a, rfl⟩
  have hf := finite_groups_of_order (2 ^ (d + r))
  have : Finite S := (hf.subset hS).to_subtype
  let rep (y : S) : Table d r := Classical.choose y.property
  let q (t : Table d r) : S := ⟨classOf t, t, rfl⟩
  have iso (t : Table d r) : Nonempty (Ext t ≃* Ext (rep (q t))) := by
    have he : classOf (rep (q t)) = classOf t := Classical.choose_spec (q t).property
    obtain ⟨i⟩ := Quotient.exact he.symm
    exact mulEquiv_of_finiteGrp_iso i
  let e (t : Table d r) := Classical.choice (iso t)
  let encode (t : Table d r) : S × (Fin d → V d) × (Fin r → V r) :=
    (q t, projection (e t), saved hr t)
  have hinj : Function.Injective encode := by
    intro t u h
    obtain ⟨hq, hp, hs⟩ := (show q t = q u ∧ projection (e t) = projection (e u) ∧
      saved hr t = saved hr u by simpa only [encode, Prod.mk.injEq] using h)
    exact compare hr (congrArg rep hq) (e t) (e u) hp hs
  have hcard : Nat.card (Sym2 (Fin d)) = (d + 1).choose 2 := by
    rw [Nat.card_eq_fintype_card, Sym2.card, Fintype.card_fin]
  calc
    _ = Nat.card (Table d r) := by
      simp only [Table, V, Nat.card_fun, Nat.card_zmod, Nat.card_fin, hcard, pow_mul]
    _ ≤ Nat.card (S × (Fin d → V d) × (Fin r → V r)) :=
      Nat.card_le_card_of_injective _ hinj
    _ = S.ncard * 2 ^ (d * d + r * r) := by
      simp only [Nat.card_prod, Nat.card_coe_set_eq, V, Nat.card_fun, Nat.card_zmod,
        Nat.card_fin, pow_add, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Set.ncard_le_ncard hS hf)

lemma budget (d r : ℕ) (hr : 3 ≤ r) (hd : 2 * r ≤ d) (hd' : d ≤ 2 * r + 2) :
    (d + r) ^ 2 * (d + r - 6) / 24 + 1 + (d * d + r * r) ≤ r * (d + 1).choose 2 := by
  have hchoose : 2 * (d + 1).choose 2 = d * (d + 1) := by
    simpa [Nat.descFactorial_succ, Nat.factorial] using
      (Nat.descFactorial_eq_factorial_mul_choose (d + 1) 2).symm
  have hsize : (d + r) ^ 2 * (d + r - 6) + 24 * (1 + (d * d + r * r)) ≤
      12 * r * (d * (d + 1)) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr
    let s := d - 2 * r
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    have he : d + r - 6 = 3 * t + 3 + s := by omega
    have he' : d = 2 * r + s := by omega
    rw [he, he', ht]
    rcases hs with h | h | h <;> rw [h] <;>
      linarith only [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3)]
  rw [← hchoose, show 12 * r * (2 * (d + 1).choose 2) = 24 * (r * (d + 1).choose 2) by
    ring] at hsize
  omega

lemma lower (d r : ℕ) (hr : 3 ≤ r) (hd : 2 * r ≤ d) (hd' : d ≤ 2 * r + 2) :
    2 ^ ((d + r) ^ 2 * (d + r - 6) / 24 + 1) ≤ Erdos1160.g (2 ^ (d + r)) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (d * d + r * r) by positivity)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (budget d r hr hd hd')).trans
    (count (by omega : r ≤ d))

end OMA.BinaryExtensions

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H1_R3.H2 := by
  intro m hm
  have h := OMA.BinaryExtensions.lower (m - m / 3) (m / 3) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : m / 3 ≤ m)] at h
  have hle : m ≤ m ^ 2 * (m - 6) / 24 := by
    have hmul : 24 * m ≤ m ^ 2 * (m - 6) := by
      calc
        _ ≤ m ^ 2 * 3 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [pow_succ] at h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  omega
