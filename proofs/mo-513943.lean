import OMAStatements.S_mo_513943

namespace OMA.P513943

open OMA.S_mo_513943 Relation

/-! ### Classes of the gluing -/

instance : DecidableRel EndAdj := fun _ _ => by unfold EndAdj; infer_instance
instance : DecidableRel EdgeAdj := fun _ _ => by unfold EdgeAdj; infer_instance
instance : DecidableRel VertexAdj := fun _ _ => by unfold VertexAdj; infer_instance

lemma classify {X : Type} {n : ℕ} (R : X → X → Prop) (c : X → Fin n) (rep : Fin n → X)
    (dist : X → ℕ) (h1 : ∀ x y, R x y → c x = c y) (h2 : ∀ k, c (rep k) = k)
    (h3 : ∀ x, dist x = 0 → x = rep (c x))
    (h4 : ∀ x, dist x ≠ 0 → ∃ y, R x y ∧ dist y < dist x) :
    Function.Surjective c ∧ ∀ x y, c x = c y ↔ EqvGen R x y := by
  have key : ∀ m x, dist x ≤ m → EqvGen R x (rep (c x)) := by
    intro m
    induction m with
    | zero => intro x hx; rw [← h3 x (by omega)]; exact EqvGen.refl _
    | succ m ih =>
      intro x hx
      by_cases h0 : dist x = 0
      · exact ih x (by omega)
      · obtain ⟨y, hy, hd⟩ := h4 x h0
        rw [h1 x y hy]
        exact EqvGen.trans _ _ _ (EqvGen.rel _ _ hy) (ih y (by omega))
  refine ⟨fun k => ⟨rep k, h2 k⟩, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hx := key _ x le_rfl
    rw [h] at hx
    exact EqvGen.trans _ _ _ hx (EqvGen.symm _ _ (key _ y le_rfl))
  · induction h with
    | rel x y h => exact h1 x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

/-- The class of an edge end. -/
def cl (x : EdgeEnd) : Fin 6 :=
  (![![![0, 0, 1, 3], ![3, 0, 0, 2], ![4, 3, 0, 5], ![0, 5, 2, 0]],
    ![![0, 4, 0, 3], ![1, 0, 2, 0], ![3, 5, 0, 2], ![0, 3, 5, 0]],
    ![![0, 4, 3, 1], ![1, 0, 4, 0], ![0, 1, 0, 2], ![4, 3, 5, 0]]] :
    Fin 3 → Fin 4 → Fin 4 → Fin 6) x.1.1 x.1.2.1 x.1.2.2

/-- Number of gluings to the representative. -/
def dst (x : EdgeEnd) : ℕ :=
  (![![![0, 0, 0, 4], ![0, 0, 2, 0], ![0, 2, 0, 2], ![4, 0, 2, 0]],
    ![![0, 1, 1, 3], ![1, 0, 1, 1], ![1, 1, 0, 1], ![3, 1, 1, 0]],
    ![![0, 2, 3, 1], ![2, 0, 2, 2], ![3, 2, 0, 2], ![1, 2, 2, 0]]] :
    Fin 3 → Fin 4 → Fin 4 → ℕ) x.1.1 x.1.2.1 x.1.2.2

def rp : Fin 6 → EdgeEnd :=
  ![⟨(0, 0, 1), by decide⟩, ⟨(0, 0, 2), by decide⟩, ⟨(0, 1, 3), by decide⟩,
    ⟨(0, 1, 0), by decide⟩, ⟨(0, 2, 0), by decide⟩, ⟨(0, 3, 1), by decide⟩]

def cl3 (x : EdgeEnd) : Fin 3 := (![0, 1, 2, 0, 1, 2] : Fin 6 → Fin 3) (cl x)
def dst3 (x : EdgeEnd) : ℕ := if (cl x : ℕ) < 3 then dst x else 10
def rp3 (k : Fin 3) : EdgeEnd := rp ((![0, 1, 2] : Fin 3 → Fin 6) k)

lemma ends : Function.Surjective cl ∧ ∀ x y, cl x = cl y ↔ EqvGen EndAdj x y :=
  classify EndAdj cl rp dst (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma edges : Function.Surjective cl3 ∧ ∀ x y, cl3 x = cl3 y ↔ EqvGen EdgeAdj x y :=
  classify EdgeAdj cl3 rp3 dst3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def vd (x : Fin 3 × Fin 4) : ℕ :=
  (![![0, 2, 2, 3], ![1, 1, 3, 3], ![1, 2, 2, 2]] :
    Fin 3 → Fin 4 → ℕ) x.1 x.2

lemma verts : ∀ x y, EqvGen VertexAdj x y := by
  have h := classify VertexAdj (fun _ => (0 : Fin 1)) (fun _ => (0, 0)) vd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact fun x y => (h.2 x y).1 rfl

lemma pairing : ∀ t f, (nbr t f, glue t f f) ≠ (t, f) ∧ nbr (nbr t f) (glue t f f) = t ∧
      (∀ v, glue (nbr t f) (glue t f f) (glue t f v) = v) ∧
      ∃ s : Equiv.Perm (Fin 4), (∀ v, s v = glue t f v) ∧ Equiv.Perm.sign s = -1 := by
  decide +kernel

lemma turns : ∀ e, turn^[edgeDeg e] (edgeFlag e) = edgeFlag e ∧
      ∀ i, 0 < i → i < edgeDeg e → turn^[i] (edgeFlag e) ≠ edgeFlag e := by
  have h : ∀ e, turn^[edgeDeg e] (edgeFlag e) = edgeFlag e ∧
      ∀ i : Fin (edgeDeg e), 0 < (i : ℕ) → turn^[(i : ℕ)] (edgeFlag e) ≠ edgeFlag e := by
    decide +kernel
  exact fun e => ⟨(h e).1, fun i h0 h1 => (h e).2 ⟨i, h1⟩ h0⟩

/-! ### Word identities -/

lemma tw1 {G : Type} [Group G] (c f : G) (h : c * c * f * c * c * f⁻¹ * f⁻¹ * c * f⁻¹ * f⁻¹ = 1) :
    f⁻¹ * c * c * c * f⁻¹ * c * f⁻¹ * c * f * c⁻¹ * c⁻¹ * f⁻¹ * c⁻¹ * c⁻¹ * f * f * c⁻¹ * f * c⁻¹ * f * c⁻¹ * f * c⁻¹ * c⁻¹ * c⁻¹ * f = 1 := by
  have e : f⁻¹ * c * c * c * f⁻¹ * c * f⁻¹ * c * f * c⁻¹ * c⁻¹ * f⁻¹ * c⁻¹ * c⁻¹ * f * f * c⁻¹ * f * c⁻¹ * f * c⁻¹ * f * c⁻¹ * c⁻¹ * c⁻¹ * f = (f⁻¹ * c * c * c * f⁻¹ * c * f⁻¹ * c * f * c⁻¹ * c⁻¹ * f⁻¹ * c⁻¹ * c⁻¹) * (c * c * f * c * c * f⁻¹ * f⁻¹ * c * f⁻¹ * f⁻¹)⁻¹ * (f⁻¹ * c * c * c * f⁻¹ * c * f⁻¹ * c * f * c⁻¹ * c⁻¹ * f⁻¹ * c⁻¹ * c⁻¹)⁻¹ := by simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  rw [e, h]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma tw2 {G : Type} [Group G] (c f : G) (h : c * c * f * c * c * f⁻¹ * f⁻¹ * c * f⁻¹ * f⁻¹ = 1) :
    f⁻¹ * c * c * c * f⁻¹ * c * f⁻¹ * c * f⁻¹ * c * f⁻¹ * f⁻¹ * c * c * f * c * c * f⁻¹ * c⁻¹ * f * c⁻¹ * f * c⁻¹ * c⁻¹ * c⁻¹ * f = 1 := by
  have e : f⁻¹ * c * c * c * f⁻¹ * c * f⁻¹ * c * f⁻¹ * c * f⁻¹ * f⁻¹ * c * c * f * c * c * f⁻¹ * c⁻¹ * f * c⁻¹ * f * c⁻¹ * c⁻¹ * c⁻¹ * f = (f⁻¹ * c * c * c * f⁻¹ * c * f⁻¹ * c * f⁻¹ * c * f⁻¹ * f⁻¹) * (c * c * f * c * c * f⁻¹ * f⁻¹ * c * f⁻¹ * f⁻¹) * (f⁻¹ * c * c * c * f⁻¹ * c * f⁻¹ * c * f⁻¹ * c * f⁻¹ * f⁻¹)⁻¹ := by simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  rw [e, h]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma ww0 {G : Type} [Group G] (x y z : G) (h0 : z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y = 1) (h2 : z⁻¹ * y * z⁻¹ * y * z⁻¹ * y * z⁻¹ * y⁻¹ * z * y⁻¹ * z * y⁻¹ * z * y⁻¹ * x * z⁻¹ * x⁻¹ * z = 1) :
    z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * x * y * z * y⁻¹ * x * z * y⁻¹ * x * y⁻¹ * x⁻¹ * y * z⁻¹ * x⁻¹ * y * z⁻¹ * y⁻¹ * x⁻¹ * y * z⁻¹ * y⁻¹ * x⁻¹ * y * z⁻¹ * x⁻¹ * y * z⁻¹ * y⁻¹ * x⁻¹ * y * z⁻¹ * x⁻¹ * y * z⁻¹ = 1 := by
  have e : z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * x * y * z * y⁻¹ * x * z * y⁻¹ * x * y⁻¹ * x⁻¹ * y * z⁻¹ * x⁻¹ * y * z⁻¹ * y⁻¹ * x⁻¹ * y * z⁻¹ * y⁻¹ * x⁻¹ * y * z⁻¹ * x⁻¹ * y * z⁻¹ * y⁻¹ * x⁻¹ * y * z⁻¹ * x⁻¹ * y * z⁻¹ = (z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y) * (z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * z)⁻¹ * (z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * z * y⁻¹ * x * z * y⁻¹ * x * z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y)⁻¹ * (z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * z * y⁻¹ * x * z * y⁻¹ * x * z)⁻¹ * (z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * z * y⁻¹ * z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y) * (z * y⁻¹ * x * z * y⁻¹ * x * z * y⁻¹ * z * y⁻¹ * z)⁻¹ * (z * y⁻¹ * x * z * y⁻¹ * x * y * z * y⁻¹ * z * y⁻¹ * z * y⁻¹ * z) * (z⁻¹ * y * z⁻¹ * y * z⁻¹ * y * z⁻¹ * y⁻¹ * z * y⁻¹ * z * y⁻¹ * z * y⁻¹ * x * z⁻¹ * x⁻¹ * z) * (z * y⁻¹ * x * z * y⁻¹ * x * y * z * y⁻¹ * z * y⁻¹ * z * y⁻¹ * z)⁻¹ * (z * y⁻¹ * z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y) * (z * y⁻¹ * z)⁻¹ * (z * y⁻¹ * z * y⁻¹ * x * z * y⁻¹ * z * y⁻¹ * z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y)⁻¹ * (z * y⁻¹ * z * y⁻¹ * x * z * y⁻¹ * z * y⁻¹ * z)⁻¹ * (z * y⁻¹ * z * y⁻¹ * x * z * y⁻¹ * z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y)⁻¹ * (z * y⁻¹ * z * y⁻¹ * x * z * y⁻¹ * z)⁻¹ * (z * y⁻¹ * z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y)⁻¹ * (z * y⁻¹ * z)⁻¹ := by simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  rw [e, h0, h2]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma ww1 {G : Type} [Group G] (x y z : G) (h0 : z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y = 1) :
    z * y⁻¹ * x * y⁻¹ * x⁻¹ * y * z⁻¹ * x⁻¹ = 1 := by
  have e : z * y⁻¹ * x * y⁻¹ * x⁻¹ * y * z⁻¹ * x⁻¹ = (z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y)⁻¹ * (z)⁻¹ := by simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  rw [e, h0]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma ww3 {G : Type} [Group G] (x y z : G) (h0 : z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y = 1) :
    z * y⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y * z⁻¹ * y * z⁻¹ = 1 := by
  have e : z * y⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y * z⁻¹ * y * z⁻¹ = (z * y⁻¹ * z) * (z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y) * (z * y⁻¹ * z)⁻¹ := by simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  rw [e, h0]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

/-! ### The isomorphism -/

lemma word_eq (e : Fin 3) (l : List (Fin 3 × Fin 4 × Fin 4))
    (h : (List.range (edgeDeg e)).map (fun i => turn^[i] (edgeFlag e)) = l) :
    edgeWord e = (l.map fun x => crossFace x.1 x.2.1).prod := by
  rw [← h, List.map_map]; rfl

lemma word0 : edgeWord 0 = crossFace 0 2 * crossFace 1 3 * crossFace 2 2 * crossFace 2 1 *
    crossFace 0 2 * crossFace 1 2 * crossFace 0 0 * crossFace 1 2 := by
  rw [word_eq 0 [(0, 2, 3), (1, 3, 1), (2, 2, 0), (2, 1, 3), (0, 2, 1), (1, 2, 1), (0, 0, 3),
    (1, 2, 0)] (by decide +kernel)]
  simp [mul_assoc]

lemma word1 : edgeWord 1 = crossFace 0 1 * crossFace 2 2 * crossFace 2 2 * crossFace 2 0 *
    crossFace 1 2 := by
  rw [word_eq 1 [(0, 1, 3), (2, 2, 1), (2, 2, 3), (2, 0, 3), (1, 2, 3)] (by decide +kernel)]
  simp [mul_assoc]

lemma word2 : edgeWord 2 = crossFace 0 0 * crossFace 1 3 * crossFace 2 1 * crossFace 0 0 *
    crossFace 1 1 := by
  rw [word_eq 2 [(0, 0, 2), (1, 3, 0), (2, 1, 0), (0, 0, 1), (1, 1, 0)] (by decide +kernel)]
  simp [mul_assoc]

section twist
variable {G H : Type} [Group G] [Group H]

lemma twA (z x : G) : halfTwistInv^[2] (z⁻¹, x) =
    (z⁻¹ * x * z⁻¹ * x⁻¹ * z, z⁻¹ * x * z) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, halfTwistInv]
  refine Prod.ext ?_ ?_ <;> simp only <;> simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma tw_two (u v : G) : halfTwist^[2] (u, v) =
    ((u * v)⁻¹ * u * (u * v), (u * v)⁻¹ * v * (u * v)) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, halfTwist]
  refine Prod.ext ?_ ?_ <;> simp only <;> simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma twB (x y : G) : halfTwist^[3] (x⁻¹, y) =
    (y⁻¹ * x * y * x⁻¹ * y, y⁻¹ * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y) := by
  rw [Function.iterate_succ_apply', tw_two]
  simp only [halfTwist]
  refine Prod.ext ?_ ?_ <;> simp only <;> simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma tw_four (u v : G) : halfTwist^[4] (u, v) =
    ((u * v)⁻¹ * (u * v)⁻¹ * u * (u * v) * (u * v),
      (u * v)⁻¹ * (u * v)⁻¹ * v * (u * v) * (u * v)) := by
  rw [show 4 = 2 + 2 from rfl, Function.iterate_add_apply, tw_two, tw_two]
  refine Prod.ext ?_ ?_ <;> simp only <;> simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma tw_six (u v : G) : halfTwist^[6] (u, v) =
    ((u * v)⁻¹ * (u * v)⁻¹ * (u * v)⁻¹ * u * (u * v) * (u * v) * (u * v),
      (u * v)⁻¹ * (u * v)⁻¹ * (u * v)⁻¹ * v * (u * v) * (u * v) * (u * v)) := by
  rw [show 6 = 2 + 4 from rfl, Function.iterate_add_apply, tw_four, tw_two]
  refine Prod.ext ?_ ?_ <;> simp only <;> simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma twC (y z : G) : halfTwist^[7] (y⁻¹, z) =
    (z⁻¹ * y * z⁻¹ * y * z⁻¹ * y * z * y⁻¹ * z * y⁻¹ * z * y⁻¹ * z,
      z⁻¹ * y * z⁻¹ * y * z⁻¹ * y * z⁻¹ * y⁻¹ * z * y⁻¹ * z * y⁻¹ * z * y⁻¹ * z) := by
  rw [Function.iterate_succ_apply', tw_six]
  simp only [halfTwist]
  refine Prod.ext ?_ ?_ <;> simp only <;> simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

end twist

lemma pretzel_lift {G : Type} [Group G] (x y z : G)
    (h0 : z⁻¹ * x * z * y⁻¹ * x * y * x⁻¹ * y = 1)
    (h1 : y⁻¹ * x * y⁻¹ * x⁻¹ * y * x⁻¹ * y * z⁻¹ * y * z⁻¹ * y * z⁻¹ * y * z * y⁻¹ * z * y⁻¹ * z *
      y⁻¹ * z = 1)
    (h2 : z⁻¹ * y * z⁻¹ * y * z⁻¹ * y * z⁻¹ * y⁻¹ * z * y⁻¹ * z * y⁻¹ * z * y⁻¹ * x * z⁻¹ *
      x⁻¹ * z = 1) :
    ∀ r ∈ ({columnA.2 * columnB.1, columnB.2 * columnC.1, columnC.2 * columnA.1} :
      Set (FreeGroup (Fin 3))), FreeGroup.lift ![x, y, z] r = 1 := by
  rintro r (rfl | rfl | rfl)
  · rw [← h0]
    simp only [columnA, columnB, twA, twB, arc, map_mul, map_inv, FreeGroup.lift_apply_of]
    simp only [Matrix.cons_val]
    simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  · rw [← h1]
    simp only [columnC, columnB, twC, twB, arc, map_mul, map_inv, FreeGroup.lift_apply_of]
    simp only [Matrix.cons_val]
    simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  · rw [← h2]
    simp only [columnA, columnC, twA, twC, arc, map_mul, map_inv, FreeGroup.lift_apply_of]
    simp only [Matrix.cons_val]
    simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma mk_one {r : FreeGroup (Fin 3)} (h : r ∈ ({columnA.2 * columnB.1, columnB.2 * columnC.1,
    columnC.2 * columnA.1} : Set (FreeGroup (Fin 3)))) :
    (PresentedGroup.mk _ r : PretzelGroup) = 1 := PresentedGroup.one_of_mem h

lemma mer0 : (meridian 2)⁻¹ * meridian 0 * meridian 2 * (meridian 1)⁻¹ * meridian 0 *
    meridian 1 * (meridian 0)⁻¹ * meridian 1 = 1 := by
  have h := mk_one (r := columnA.2 * columnB.1) (by simp)
  simp only [columnA, columnB, twA, twB, arc, map_mul, map_inv] at h
  change (meridian 2)⁻¹ * meridian 0 * meridian 2 * ((meridian 1)⁻¹ * meridian 0 *
    meridian 1 * (meridian 0)⁻¹ * meridian 1) = 1 at h
  rw [← h]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma mer2 : (meridian 2)⁻¹ * meridian 1 * (meridian 2)⁻¹ * meridian 1 * (meridian 2)⁻¹ *
    meridian 1 * (meridian 2)⁻¹ * (meridian 1)⁻¹ * meridian 2 * (meridian 1)⁻¹ * meridian 2 *
    (meridian 1)⁻¹ * meridian 2 * (meridian 1)⁻¹ * meridian 0 * (meridian 2)⁻¹ *
      (meridian 0)⁻¹ * meridian 2 = 1 := by
  have h := mk_one (r := columnC.2 * columnA.1) (by simp)
  simp only [columnA, columnC, twA, twC, arc, map_mul, map_inv] at h
  change (meridian 2)⁻¹ * meridian 1 * (meridian 2)⁻¹ * meridian 1 * (meridian 2)⁻¹ *
    meridian 1 * (meridian 2)⁻¹ * (meridian 1)⁻¹ * meridian 2 * (meridian 1)⁻¹ * meridian 2 *
    (meridian 1)⁻¹ * meridian 2 * (meridian 1)⁻¹ * meridian 2 * ((meridian 2)⁻¹ * meridian 0 *
      (meridian 2)⁻¹ * (meridian 0)⁻¹ * meridian 2) = 1 at h
  rw [← h]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

/-- Images of the faces for given images of `(0, 2)` and `(2, 2)`. -/
def img {G : Type} [Group G] (c f : G) : Fin 3 → Fin 4 → G :=
  ![![1, 1, c, f * f * c⁻¹], ![1, c⁻¹, (f * f * c⁻¹)⁻¹, c], ![c⁻¹, 1, f, f⁻¹]]

lemma tri_lift {G : Type} [Group G] (c f : G)
    (h : c * c * f * c * c * f⁻¹ * f⁻¹ * c * f⁻¹ * f⁻¹ = 1) :
    ∀ r ∈ triRels, FreeGroup.lift (fun p : Fin 3 × Fin 4 => img c f p.1 p.2) r = 1 := by
  rintro r (⟨t, s, rfl⟩ | rfl | rfl | ⟨e, rfl⟩)
  · simp only [crossFace, map_mul, FreeGroup.lift_apply_of]
    fin_cases t <;> fin_cases s <;> simp [img, nbr, glue, mul_assoc]
  · simp [crossFace, img]
  · simp [crossFace, img]
  · fin_cases e
    · show FreeGroup.lift _ (edgeWord 0) = 1
      rw [word0, ← h]
      simp only [crossFace, map_mul, FreeGroup.lift_apply_of]
      simp only [img, Matrix.cons_val]
      simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
    · show FreeGroup.lift _ (edgeWord 1) = 1
      rw [word1]
      simp only [crossFace, map_mul, FreeGroup.lift_apply_of]
      simp only [img, Matrix.cons_val]
      simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
    · show FreeGroup.lift _ (edgeWord 2) = 1
      rw [word2]
      simp only [crossFace, map_mul, FreeGroup.lift_apply_of]
      simp only [img, Matrix.cons_val]
      simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma face_inv (t f) : face t f * face (nbr t f) (glue t f f) = 1 :=
  PresentedGroup.one_of_mem (rels := triRels) (x := crossFace t f * crossFace (nbr t f) (glue t f f))
    (Or.inl ⟨t, f, rfl⟩)

lemma face00 : face 0 0 = 1 :=
  PresentedGroup.one_of_mem (rels := triRels) (x := crossFace 0 0) (Or.inr (Or.inl rfl))
lemma face01 : face 0 1 = 1 :=
  PresentedGroup.one_of_mem (rels := triRels) (x := crossFace 0 1) (Or.inr (Or.inr (Or.inl rfl)))
lemma face10 : face 1 0 = 1 := by
  have h : face 0 0 * face 1 0 = 1 := face_inv 0 0
  rwa [face00, one_mul] at h
lemma face21 : face 2 1 = 1 := by
  have h : face 0 1 * face 2 1 = 1 := face_inv 0 1
  rwa [face01, one_mul] at h
lemma face11 : face 1 1 = (face 0 2)⁻¹ := (inv_eq_of_mul_eq_one_right (face_inv 0 2)).symm
lemma face12 : face 1 2 = (face 0 3)⁻¹ := (inv_eq_of_mul_eq_one_right (face_inv 0 3)).symm
lemma face20 : face 2 0 = (face 1 3)⁻¹ := (inv_eq_of_mul_eq_one_right (face_inv 1 3)).symm
lemma face23 : face 2 3 = (face 2 2)⁻¹ := (inv_eq_of_mul_eq_one_right (face_inv 2 2)).symm

lemma mk_edge (e) : (PresentedGroup.mk triRels (edgeWord e)) = 1 :=
  PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))

lemma face13 : face 1 3 = face 0 2 := by
  have h := mk_edge 2
  rw [word2] at h
  simp only [map_mul] at h
  change face 0 0 * face 1 3 * face 2 1 * face 0 0 * face 1 1 = 1 at h
  rw [face00, face21, face11] at h
  simpa [mul_inv_eq_one] using h

lemma face03 : face 0 3 = face 2 2 * face 2 2 * (face 0 2)⁻¹ := by
  have h := mk_edge 1
  rw [word1] at h
  simp only [map_mul] at h
  change face 0 1 * face 2 2 * face 2 2 * face 2 0 * face 1 2 = 1 at h
  rw [face01, face20, face12, face13, one_mul, mul_inv_eq_one] at h
  exact h.symm

lemma tri_rel : face 0 2 * face 0 2 * face 2 2 * face 0 2 * face 0 2 * (face 2 2)⁻¹ *
    (face 2 2)⁻¹ * face 0 2 * (face 2 2)⁻¹ * (face 2 2)⁻¹ = 1 := by
  have h := mk_edge 0
  rw [word0] at h
  simp only [map_mul] at h
  change face 0 2 * face 1 3 * face 2 2 * face 2 1 * face 0 2 * face 1 2 * face 0 0 *
    face 1 2 = 1 at h
  rw [face13, face21, face12, face00, face03] at h
  rw [← h]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma face_img (t f) : face t f = img (face 0 2) (face 2 2) t f := by
  fin_cases t <;> fin_cases f <;>
    simp [img, face00, face01, face03, face10, face11, face12, face13, face20, face21, face23]

/-- Images of the meridians. -/
lemma pretz_ok {G : Type} [Group G] (c f : G)
    (h : c * c * f * c * c * f⁻¹ * f⁻¹ * c * f⁻¹ * f⁻¹ = 1) :
    ∀ r ∈ ({columnA.2 * columnB.1, columnB.2 * columnC.1, columnC.2 * columnA.1} :
      Set (FreeGroup (Fin 3))),
      FreeGroup.lift ![c * f⁻¹ * c, c⁻¹ * c⁻¹ * f, f * c⁻¹ * c⁻¹ * c⁻¹ * f] r = 1 := by
  apply pretzel_lift
  · simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  · rw [← tw1 c f h]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]
  · rw [← tw2 c f h]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma pretz_rel : 
    (meridian 2 * (meridian 1)⁻¹ * meridian 0) * (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
    ((meridian 2 * (meridian 1)⁻¹ * meridian 0) * (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
      meridian 1) * (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
    (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
    ((meridian 2 * (meridian 1)⁻¹ * meridian 0) * (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
      meridian 1)⁻¹ *
    ((meridian 2 * (meridian 1)⁻¹ * meridian 0) * (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
      meridian 1)⁻¹ * (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
    ((meridian 2 * (meridian 1)⁻¹ * meridian 0) * (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
      meridian 1)⁻¹ *
    ((meridian 2 * (meridian 1)⁻¹ * meridian 0) * (meridian 2 * (meridian 1)⁻¹ * meridian 0) *
      meridian 1)⁻¹ = 1 := by
  rw [← ww0 (meridian 0) (meridian 1) (meridian 2) mer0 mer2]
  simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma map_img {G H : Type} [Group G] [Group H] (u : G →* H) (c f : G) (t s) :
    u (img c f t s) = img (u c) (u f) t s := by
  fin_cases t <;> fin_cases s <;> simp [img]

/-- The image of the face `(0, 2)`. -/
def cW : PretzelGroup := meridian 2 * (meridian 1)⁻¹ * meridian 0
/-- The image of the face `(2, 2)`. -/
def fW : PretzelGroup := cW * cW * meridian 1

def toP : TriGroup →* PretzelGroup :=
  PresentedGroup.toGroup (f := fun p : Fin 3 × Fin 4 => img cW fW p.1 p.2)
    (tri_lift cW fW pretz_rel)

def toT : PretzelGroup →* TriGroup :=
  PresentedGroup.toGroup (f := ![face 0 2 * (face 2 2)⁻¹ * face 0 2,
    (face 0 2)⁻¹ * (face 0 2)⁻¹ * face 2 2,
    face 2 2 * (face 0 2)⁻¹ * (face 0 2)⁻¹ * (face 0 2)⁻¹ * face 2 2])
    (pretz_ok (face 0 2) (face 2 2) tri_rel)

lemma toP_face (t f) : toP (face t f) = img cW fW t f := PresentedGroup.toGroup.of _

lemma toT0 : toT (meridian 0) = face 0 2 * (face 2 2)⁻¹ * face 0 2 :=
  PresentedGroup.toGroup.of _
lemma toT1 : toT (meridian 1) = (face 0 2)⁻¹ * (face 0 2)⁻¹ * face 2 2 :=
  PresentedGroup.toGroup.of _
lemma toT2 : toT (meridian 2) =
    face 2 2 * (face 0 2)⁻¹ * (face 0 2)⁻¹ * (face 0 2)⁻¹ * face 2 2 :=
  PresentedGroup.toGroup.of _

lemma toT_c : toT cW = face 0 2 := by
  simp only [cW, map_mul, map_inv, toT0, toT1, toT2]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma toT_f : toT fW = face 2 2 := by
  simp only [fW, map_mul, toT_c, toT1]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma toP02 : toP (face 0 2) = cW := toP_face 0 2
lemma toP22 : toP (face 2 2) = fW := toP_face 2 2

lemma back0 : cW * fW⁻¹ * cW = meridian 0 := by
  have h := ww1 (meridian 0) (meridian 1) (meridian 2) mer0
  rw [← one_mul (meridian 0), ← h]
  simp only [fW, cW]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma back1 : cW⁻¹ * cW⁻¹ * fW = meridian 1 := by
  simp only [fW]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

lemma back2 : fW * cW⁻¹ * cW⁻¹ * cW⁻¹ * fW = meridian 2 := by
  have h := ww3 (meridian 0) (meridian 1) (meridian 2) mer0
  rw [← one_mul (meridian 2), ← h]
  simp only [fW, cW]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left, inv_mul_cancel_left, mul_one,
    one_mul, mul_inv_cancel, inv_mul_cancel, inv_one]

def iso : TriGroup ≃* PretzelGroup :=
  MonoidHom.toMulEquiv toP toT
    (by
      refine PresentedGroup.ext fun p => ?_
      show toT (toP (face p.1 p.2)) = face p.1 p.2
      rw [toP_face, map_img, toT_c, toT_f, ← face_img])
    (by
      refine PresentedGroup.ext fun i => ?_
      show toP (toT (meridian i)) = meridian i
      fin_cases i
      · show toP (toT (meridian 0)) = meridian 0
        rw [toT0]; simp only [map_mul, map_inv, toP02, toP22]; exact back0
      · show toP (toT (meridian 1)) = meridian 1
        rw [toT1]; simp only [map_mul, map_inv, toP02, toP22]; exact back1
      · show toP (toT (meridian 2)) = meridian 2
        rw [toT2]; simp only [map_mul, map_inv, toP02, toP22]; exact back2)

/-! ### Shapes -/

lemma root_exists : ∃ w : ℂ, w ^ 3 - w ^ 2 + 1 = 0 ∧ w.im < 0 ∧ 0 < w.re := by
  obtain ⟨r, hr, h⟩ : ∃ r ∈ Set.Icc (-1 : ℝ) (-1 / 2), r ^ 3 - r ^ 2 + 1 = 0 := by
    have hc : ContinuousOn (fun r : ℝ => r ^ 3 - r ^ 2 + 1) (Set.Icc (-1) (-1 / 2)) := by
      fun_prop
    exact intermediate_value_Icc (by norm_num) hc ⟨by norm_num, by norm_num⟩
  obtain ⟨h1, h2⟩ := hr
  have hD : 0 < (r - 1) * (3 * r + 1) := by nlinarith
  set s := Real.sqrt ((r - 1) * (3 * r + 1)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hD
  have hs2 : s ^ 2 = (r - 1) * (3 * r + 1) := Real.sq_sqrt hD.le
  refine ⟨⟨(1 - r) / 2, -(s / 2)⟩, ?_, by simpa using hs0, by show 0 < (1 - r) / 2; linarith⟩
  apply Complex.ext
  · simp [pow_succ]
    linear_combination (-3 * (1 - r) / 8 + 1 / 4) * hs2 + h
  · simp [pow_succ]
    linear_combination (s / 8) * hs2

lemma arg_pos {z : ℂ} (h : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h0 => ?_,
    lt_of_le_of_ne (Complex.arg_le_pi z) fun h0 => ?_⟩
  · exact h.ne (Complex.arg_eq_zero_iff.1 h0.symm).2.symm
  · exact h.ne (Complex.arg_eq_pi_iff.1 h0).2.symm

lemma im1 {z : ℂ} (h : 0 < z.im) : 0 < (1 / (1 - z)).im := by
  have hz : 1 - z ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; exact h.ne' this
  rw [one_div, Complex.inv_im]
  apply div_pos _ (Complex.normSq_pos.2 hz)
  simpa using h

lemma im2 {z : ℂ} (h : 0 < z.im) : 0 < ((z - 1) / z).im := by
  have hz : z ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  rw [show (z - 1) / z = 1 - z⁻¹ by field_simp, Complex.sub_im, Complex.inv_im]
  have := div_pos h (Complex.normSq_pos.2 hz)
  simp only [Complex.one_im, neg_div]; linarith

lemma param_im {z : ℂ} (h : 0 < z.im) (f g) : 0 < (param z f g).im := by
  unfold param
  split_ifs
  exacts [h, im1 h, im2 h]

lemma angle_prod (n : ℕ) (u : ℕ → ℂ) (h : ∀ i, u i ≠ 0) :
    ((∑ i ∈ Finset.range n, (u i).arg : ℝ) : Real.Angle) =
      ((∏ i ∈ Finset.range n, u i).arg : Real.Angle) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Real.Angle.coe_add, ih,
      Complex.arg_mul_coe_angle (Finset.prod_ne_zero_iff.2 fun i _ => h i) (h n)]

lemma sum_mult (n : ℕ) (u : ℕ → ℂ) (h : ∀ i, 0 < (u i).im)
    (hp : ∏ i ∈ Finset.range n, u i = 1) (hn : 0 < n) :
    ∃ k : ℤ, 1 ≤ k ∧ ∑ i ∈ Finset.range n, (u i).arg = 2 * Real.pi * k := by
  have h1 := angle_prod n u (fun i h0 => by have := h i; rw [h0] at this; simp at this)
  rw [hp, Complex.arg_one, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h1
  obtain ⟨k, hk⟩ := h1
  rw [sub_zero] at hk
  refine ⟨k, ?_, hk⟩
  have h2 : 0 < ∑ i ∈ Finset.range n, (u i).arg :=
    Finset.sum_pos (fun i _ => (arg_pos (h i)).1) ⟨0, Finset.mem_range.2 hn⟩
  rw [hk] at h2
  have h3 : (0 : ℝ) < k := by
    by_contra h4
    have := mul_nonneg Real.two_pi_pos.le (neg_nonneg.2 (not_lt.1 h4))
    linarith
  exact_mod_cast h3

lemma triangle {z : ℂ} (h : 0 < z.im) :
    z.arg + (1 / (1 - z)).arg + ((z - 1) / z).arg = Real.pi := by
  have hz : z ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  have hz1 : 1 - z ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp at this; exact h.ne' this
  have a := arg_pos h
  have b := arg_pos (im1 h)
  have c := arg_pos (im2 h)
  have h1 := angle_prod 3 (fun i => if i = 0 then z else if i = 1 then 1 / (1 - z) else (z - 1) / z)
    (by
      intro i
      split_ifs
      · exact hz
      · exact one_div_ne_zero hz1
      · exact div_ne_zero (fun h0 => hz1 (by linear_combination -h0)) hz)
  have h2 : z * (1 / (1 - z)) * ((z - 1) / z) = -1 := by field_simp; ring
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero, zero_add, one_mul, if_true, one_ne_zero, if_false,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at h1
  rw [h2, Complex.arg_neg_one, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi := Real.pi_pos
  have hk1 : (-1 : ℝ) < k := by
    by_contra h4
    have := mul_le_mul_of_nonneg_left (not_lt.1 h4) hpi.le
    nlinarith
  have hk2 : (k : ℝ) < 1 := by
    by_contra h4
    have := mul_le_mul_of_nonneg_left (not_lt.1 h4) hpi.le
    nlinarith
  have hk3 : k = 0 := by
    have h5 : -1 < k := by exact_mod_cast hk1
    have h6 : k < 1 := by exact_mod_cast hk2
    omega
  rw [hk3, Int.cast_zero, mul_zero] at hk
  linarith

section params
variable (w : ℂ)

lemma ep (e : Fin 3) (i : ℕ) (x : Fin 3 × Fin 4 × Fin 4) (h : turn^[i] (edgeFlag e) = x) :
    edgeParam w e i = param (shape w x.1) x.2.1 x.2.2 := by
  unfold edgeParam; rw [h]

/-- The three parameters of a shape. -/
noncomputable def p1 (z : ℂ) : ℂ := 1 / (1 - z)
noncomputable def p2 (z : ℂ) : ℂ := (z - 1) / z

lemma e00 : edgeParam w 0 0 = 1 - w ^ 2 := by rw [ep w 0 0 (0, 2, 3) (by decide)]; simp [param, shape]
lemma e01 : edgeParam w 0 1 = p1 (1 - w) := by rw [ep w 0 1 (1, 3, 1) (by decide)]; simp [param, shape, p1]
lemma e02 : edgeParam w 0 2 = p1 (1 - w) := by rw [ep w 0 2 (2, 2, 0) (by decide)]; simp [param, shape, p1]
lemma e03 : edgeParam w 0 3 = p1 (1 - w) := by rw [ep w 0 3 (2, 1, 3) (by decide)]; simp [param, shape, p1]
lemma e04 : edgeParam w 0 4 = p2 (1 - w ^ 2) := by rw [ep w 0 4 (0, 2, 1) (by decide)]; simp [param, shape, p2]
lemma e05 : edgeParam w 0 5 = p2 (1 - w) := by rw [ep w 0 5 (1, 2, 1) (by decide)]; simp [param, shape, p2]
lemma e06 : edgeParam w 0 6 = p2 (1 - w ^ 2) := by rw [ep w 0 6 (0, 0, 3) (by decide)]; simp [param, shape, p2]
lemma e07 : edgeParam w 0 7 = p1 (1 - w) := by rw [ep w 0 7 (1, 2, 0) (by decide)]; simp [param, shape, p1]
lemma e10 : edgeParam w 1 0 = p1 (1 - w ^ 2) := by rw [ep w 1 0 (0, 1, 3) (by decide)]; simp [param, shape, p1]
lemma e11 : edgeParam w 1 1 = p2 (1 - w) := by rw [ep w 1 1 (2, 2, 1) (by decide)]; simp [param, shape, p2]
lemma e12 : edgeParam w 1 2 = 1 - w := by rw [ep w 1 2 (2, 2, 3) (by decide)]; simp [param, shape]
lemma e13 : edgeParam w 1 3 = p2 (1 - w) := by rw [ep w 1 3 (2, 0, 3) (by decide)]; simp [param, shape, p2]
lemma e14 : edgeParam w 1 4 = 1 - w := by rw [ep w 1 4 (1, 2, 3) (by decide)]; simp [param, shape]
lemma e20 : edgeParam w 2 0 = p1 (1 - w ^ 2) := by rw [ep w 2 0 (0, 0, 2) (by decide)]; simp [param, shape, p1]
lemma e21 : edgeParam w 2 1 = p2 (1 - w) := by rw [ep w 2 1 (1, 3, 0) (by decide)]; simp [param, shape, p2]
lemma e22 : edgeParam w 2 2 = 1 - w := by rw [ep w 2 2 (2, 1, 0) (by decide)]; simp [param, shape]
lemma e23 : edgeParam w 2 3 = 1 - w ^ 2 := by rw [ep w 2 3 (0, 0, 1) (by decide)]; simp [param, shape]
lemma e24 : edgeParam w 2 4 = 1 - w := by rw [ep w 2 4 (1, 1, 0) (by decide)]; simp [param, shape]

end params

lemma shapes : ∃ w : ℂ, w ^ 3 - w ^ 2 + 1 = 0 ∧ w.im < 0 ∧ (∀ t, 0 < (shape w t).im) ∧
      ∀ e, ∏ i ∈ Finset.range (edgeDeg e), edgeParam w e i = 1 ∧
        ∑ i ∈ Finset.range (edgeDeg e), (edgeParam w e i).arg = 2 * Real.pi := by
  obtain ⟨w, hw, him, hre⟩ := root_exists
  have hs : ∀ t, 0 < (shape w t).im := by
    have h1 : 0 < (1 - w).im := by simpa using him
    have h0 : 0 < (1 - w ^ 2).im := by
      simp [pow_two]; nlinarith
    intro t
    fin_cases t
    exacts [h0, h1, h1]
  have hw0 : w ≠ 0 := fun h => by rw [h] at him; simp at him
  have r1 : 1 - w = (w ^ 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; linear_combination -hw
  have r0 : 1 - w ^ 2 = -w ^ 3 := by linear_combination hw
  have q0 : p1 (1 - w ^ 2) = (w ^ 2)⁻¹ := by unfold p1; rw [show 1 - (1 - w ^ 2) = w ^ 2 by ring, one_div]
  have q1 : p1 (1 - w) = w⁻¹ := by unfold p1; rw [show 1 - (1 - w) = w by ring, one_div]
  have s0 : p2 (1 - w ^ 2) = w⁻¹ := by
    unfold p2; rw [show 1 - w ^ 2 - 1 = -w ^ 2 by ring, r0]; field_simp
  have s1 : p2 (1 - w) = -w ^ 3 := by
    unfold p2; rw [show 1 - w - 1 = -w by ring, r1]; field_simp
  have P0 : ∏ i ∈ Finset.range 8, edgeParam w 0 i = 1 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, e00, e01, e02, e03, e04, e05, e06,
      e07]
    rw [q1, s0, s1, r0]; field_simp
  have P1 : ∏ i ∈ Finset.range 5, edgeParam w 1 i = 1 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, e10, e11, e12, e13, e14]
    rw [q0, s1, r1]; field_simp
  have P2 : ∏ i ∈ Finset.range 5, edgeParam w 2 i = 1 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, e20, e21, e22, e23, e24]
    rw [q0, s1, r0, r1]; field_simp
  have hi : ∀ e i, 0 < (edgeParam w e i).im := fun e i => param_im (hs _) _ _
  obtain ⟨k0, k0p, K0⟩ := sum_mult 8 (edgeParam w 0) (hi 0) P0 (by norm_num)
  obtain ⟨k1, k1p, K1⟩ := sum_mult 5 (edgeParam w 1) (hi 1) P1 (by norm_num)
  obtain ⟨k2, k2p, K2⟩ := sum_mult 5 (edgeParam w 2) (hi 2) P2 (by norm_num)
  have T0 : (1 - w ^ 2).arg + (p1 (1 - w ^ 2)).arg + (p2 (1 - w ^ 2)).arg = Real.pi :=
    triangle (hs 0)
  have T1 : (1 - w).arg + (p1 (1 - w)).arg + (p2 (1 - w)).arg = Real.pi := triangle (hs 1)
  have K0' := K0
  have K1' := K1
  have K2' := K2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e00, e01, e02, e03, e04, e05, e06,
      e07] at K0'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e10, e11, e12, e13, e14] at K1'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e20, e21, e22, e23, e24] at K2'
  have hk : (2 * Real.pi) * ((k0 : ℝ) + k1 + k2) = (2 * Real.pi) * 3 := by
    linear_combination -K0' - K1' - K2' + 2 * T0 + 4 * T1
  have hk' := mul_left_cancel₀ Real.two_pi_pos.ne' hk
  have hk3 : k0 + k1 + k2 = 3 := by exact_mod_cast hk'
  obtain rfl : k0 = 1 := by omega
  obtain rfl : k1 = 1 := by omega
  obtain rfl : k2 = 1 := by omega
  refine ⟨w, hw, him, hs, fun e => ?_⟩
  fin_cases e
  · exact ⟨P0, by rw [Int.cast_one, mul_one] at K0; exact K0⟩
  · exact ⟨P1, by rw [Int.cast_one, mul_one] at K1; exact K1⟩
  · exact ⟨P2, by rw [Int.cast_one, mul_one] at K2; exact K2⟩

end OMA.P513943

open OMA.P513943 OMA.S_mo_513943 in
theorem OMA.solution : type_of% @OMA.S_mo_513943.main := by
  refine ⟨pairing, ⟨cl3, edges.1, edges.2⟩, ⟨cl, ends.1, ends.2⟩, verts, turns, ⟨iso, ?_⟩, shapes⟩
  have h02 : iso (face 0 2) = cW := toP02
  have h22 : iso (face 2 2) = fW := toP22
  refine ⟨toP_face 0 0, toP_face 0 1, h02, ?_, ?_, ?_, toT0, toT1, toT2⟩
  · rw [h02]; exact toP_face 1 3
  · rw [h02, h22]; rfl
  · rw [h02, h22]; exact toP_face 0 3
