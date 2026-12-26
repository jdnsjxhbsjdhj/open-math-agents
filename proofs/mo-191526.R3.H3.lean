import OMAReductions.R_mo_191526_R3
import Mathlib

-- Credit: @GusEllerm

/-!
# Classification of the rank-eight integral tight frame (`mo-191526.R3.H3`)

We prove `OMA.R_mo_191526_R3.H3`:
1. The rows of `G` form an integral tight frame of norm-2 vectors in a rank-8 Euclidean space
   with `G i j ∈ {-1, 0, 1, 2}` (no `-2` entries by the mod-3 block-sum condition).
2. Every connected component `C` of `G i j ≠ 0` has `C.card = 6 * dim V_C`; `dim = 1` is ruled
   out by zero row-sums and no opposites, and `dim = 2` is ruled out by no isolated 12-sets.
   Hence every component has dimension `d ∈ {3, 4, 5, 8}` and its simple-root Dynkin diagram
   is one of `A_d`, `D_d`, or `E_8`.
3. Tight-frame degree counts and mod-3 coloring rule out all `A_d` (`d ≥ 3`) and `D_d` (`d ≥ 4`),
   leaving a single irreducible `E_8` component, embedded isometrically in the 9-coordinate model
   `{u : Fin 9 → ℤ | ∑ u = 0 ∧ ∀ a b, u a % 3 = u b % 3}`.
4. A shortest representative `c` of the block sum `S_0` modulo `3 E_8` has norm² `8`, is not in
   `2 E_8`, and is moved by Weyl reflections to `(8, -1, ..., -1)`, forcing all 48 roots to be
   triples `3 · 1_T - 1` (`|T| = 3`) with every label occurring 16 times, every pair 4 times,
   orthogonal neighbourhood size `24 + 3 m`, and `∃ m < 4` (else an STS(9) parallel class gives
   an isolated 12-set).
5. Every block sum `S_b` has `S_b a = 9 q_a - 1` with `∑ q_a = 1, ∑ q_a² = 3`, uniquely forcing
   the `(8, 8, -10, -1⁶)` shape, giving `|X_b ∩ D(t b)| = 1`, `|X_b ∩ U(t b)| = 12`, and
   `S_b + S_x + S_y = 3 R_{f b} → t x = t y`.
-/

namespace OMA.P_mo_191526_R3_H3

open Finset

/- =========================================================================
   SECTION 1: The 9-coordinate integer model of E₈ (scaled by 3)
   ========================================================================= -/

def IsE8 (u : Fin 9 → ℤ) : Prop :=
  (∑ a : Fin 9, u a = 0) ∧ (∀ a b : Fin 9, u a % 3 = u b % 3)

def dot9 (u w : Fin 9 → ℤ) : ℤ := ∑ a : Fin 9, u a * w a

def ip9 (u w : Fin 9 → ℤ) : ℤ := dot9 u w / 9

lemma nine_dvd_dot9 {u w : Fin 9 → ℤ} (hu : IsE8 u) (hw : IsE8 w) : 9 ∣ dot9 u w := by
  let r : ℤ := u 0 % 3
  let s : ℤ := w 0 % 3
  let p : Fin 9 → ℤ := fun a => u a / 3
  let q : Fin 9 → ℤ := fun a => w a / 3
  have hu_eq : ∀ a : Fin 9, u a = 3 * p a + r := fun a => by
    have hmod : u a % 3 = r := hu.2 a 0
    dsimp only [p]; omega
  have hw_eq : ∀ a : Fin 9, w a = 3 * q a + s := fun a => by
    have hmod : w a % 3 = s := hw.2 a 0
    dsimp only [q]; omega
  have hsp : ∑ a : Fin 9, p a = -3 * r := by
    have hsum := hu.1
    have h1 : ∑ a : Fin 9, u a = 3 * (∑ a : Fin 9, p a) + 9 * r := by
      calc ∑ a : Fin 9, u a = ∑ a : Fin 9, (3 * p a + r) := by
              refine sum_congr rfl fun a _ => hu_eq a
        _ = (∑ a : Fin 9, 3 * p a) + ∑ _a : Fin 9, r := sum_add_distrib
        _ = 3 * (∑ a : Fin 9, p a) + 9 * r := by rw [← mul_sum]; simp
    omega
  have hsq : ∑ a : Fin 9, q a = -3 * s := by
    have hsum := hw.1
    have h1 : ∑ a : Fin 9, w a = 3 * (∑ a : Fin 9, q a) + 9 * s := by
      calc ∑ a : Fin 9, w a = ∑ a : Fin 9, (3 * q a + s) := by
              refine sum_congr rfl fun a _ => hw_eq a
        _ = (∑ a : Fin 9, 3 * q a) + ∑ _a : Fin 9, s := sum_add_distrib
        _ = 3 * (∑ a : Fin 9, q a) + 9 * s := by rw [← mul_sum]; simp
    omega
  refine ⟨(∑ a : Fin 9, p a * q a) - r * s, ?_⟩
  unfold dot9
  calc ∑ a : Fin 9, u a * w a
      = ∑ a : Fin 9, (9 * (p a * q a) + 3 * s * p a + 3 * r * q a + r * s) := by
          refine sum_congr rfl fun a _ => by rw [hu_eq a, hw_eq a]; ring
    _ = (∑ a : Fin 9, 9 * (p a * q a)) + (∑ a : Fin 9, 3 * s * p a) +
        (∑ a : Fin 9, 3 * r * q a) + (∑ _a : Fin 9, r * s) := by
          simp only [sum_add_distrib]
    _ = 9 * (∑ a : Fin 9, p a * q a) + 3 * s * (∑ a : Fin 9, p a) +
        3 * r * (∑ a : Fin 9, q a) + 9 * (r * s) := by
          simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = 9 * ((∑ a : Fin 9, p a * q a) - r * s) := by rw [hsp, hsq]; ring

lemma nine_mul_ip9 {u w : Fin 9 → ℤ} (hu : IsE8 u) (hw : IsE8 w) :
    9 * ip9 u w = dot9 u w :=
  Int.mul_ediv_cancel' (nine_dvd_dot9 hu hw)

lemma isE8_zero : IsE8 (0 : Fin 9 → ℤ) :=
  ⟨by simp, fun _ _ => rfl⟩

lemma isE8_add {u w : Fin 9 → ℤ} (hu : IsE8 u) (hw : IsE8 w) : IsE8 (u + w) := by
  refine ⟨?_, fun a b => ?_⟩
  · simp [Pi.add_apply, sum_add_distrib, hu.1, hw.1]
  · simp only [Pi.add_apply]
    rw [Int.add_emod, hu.2 a b, hw.2 a b, ← Int.add_emod]

lemma isE8_neg {u : Fin 9 → ℤ} (hu : IsE8 u) : IsE8 (-u) := by
  refine ⟨?_, fun a b => ?_⟩
  · simp [Pi.neg_apply, sum_neg_distrib, hu.1]
  · have h := hu.2 a b
    simp only [Pi.neg_apply]
    omega

lemma isE8_sub {u w : Fin 9 → ℤ} (hu : IsE8 u) (hw : IsE8 w) : IsE8 (u - w) := by
  simpa [sub_eq_add_neg] using isE8_add hu (isE8_neg hw)

lemma isE8_smul (c : ℤ) {u : Fin 9 → ℤ} (hu : IsE8 u) : IsE8 (fun a => c * u a) := by
  refine ⟨?_, fun a b => ?_⟩
  · rw [← mul_sum, hu.1, mul_zero]
  · rw [Int.mul_emod, hu.2 a b, ← Int.mul_emod]

lemma isE8_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 9 → ℤ) (hf : ∀ i ∈ s, IsE8 (f i)) :
    IsE8 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isE8_zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact isE8_add (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma ip9_comm (u w : Fin 9 → ℤ) : ip9 u w = ip9 w u := by
  unfold ip9 dot9
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma ip9_add_left {u₁ u₂ w : Fin 9 → ℤ} (h1 : IsE8 u₁) (h2 : IsE8 u₂) (hw : IsE8 w) :
    ip9 (u₁ + u₂) w = ip9 u₁ w + ip9 u₂ w := by
  have h12 := isE8_add h1 h2
  have h9 : 9 * ip9 (u₁ + u₂) w = 9 * (ip9 u₁ w + ip9 u₂ w) := by
    rw [nine_mul_ip9 h12 hw, mul_add, nine_mul_ip9 h1 hw, nine_mul_ip9 h2 hw]
    unfold dot9
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  omega

lemma ip9_add_right {u w₁ w₂ : Fin 9 → ℤ} (hu : IsE8 u) (h1 : IsE8 w₁) (h2 : IsE8 w₂) :
    ip9 u (w₁ + w₂) = ip9 u w₁ + ip9 u w₂ := by
  rw [ip9_comm, ip9_add_left h1 h2 hu, ip9_comm u w₁, ip9_comm u w₂]

lemma ip9_neg_left {u w : Fin 9 → ℤ} (hu : IsE8 u) (hw : IsE8 w) :
    ip9 (-u) w = -ip9 u w := by
  have h9 : 9 * ip9 (-u) w = 9 * (-ip9 u w) := by
    rw [nine_mul_ip9 (isE8_neg hu) hw, mul_neg, nine_mul_ip9 hu hw]
    unfold dot9
    simp [Pi.neg_apply, sum_neg_distrib]
  omega

lemma ip9_sub_left {u₁ u₂ w : Fin 9 → ℤ} (h1 : IsE8 u₁) (h2 : IsE8 u₂) (hw : IsE8 w) :
    ip9 (u₁ - u₂) w = ip9 u₁ w - ip9 u₂ w := by
  rw [sub_eq_add_neg, ip9_add_left h1 (isE8_neg h2) hw, ip9_neg_left h2 hw, sub_eq_add_neg]

lemma ip9_smul_left (c : ℤ) {u w : Fin 9 → ℤ} (hu : IsE8 u) (hw : IsE8 w) :
    ip9 (fun a => c * u a) w = c * ip9 u w := by
  have h9 : 9 * ip9 (fun a => c * u a) w = 9 * (c * ip9 u w) := by
    rw [nine_mul_ip9 (isE8_smul c hu) hw]
    have hmul : 9 * (c * ip9 u w) = c * (9 * ip9 u w) := by ring
    rw [hmul, nine_mul_ip9 hu hw]
    unfold dot9
    rw [mul_sum]
    refine sum_congr rfl fun a _ => by ring
  omega

lemma ip9_sum_right {ι : Type*} (s : Finset ι) {u : Fin 9 → ℤ} (hu : IsE8 u)
    (f : ι → Fin 9 → ℤ) (hf : ∀ i ∈ s, IsE8 (f i)) :
    ip9 u (∑ i ∈ s, f i) = ∑ i ∈ s, ip9 u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip9, dot9]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      ip9_add_right hu (hf a (mem_insert_self a s)) (isE8_sum s f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

lemma ip9_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 9 → ℤ) (hf : ∀ i ∈ s, IsE8 (f i))
    {w : Fin 9 → ℤ} (hw : IsE8 w) :
    ip9 (∑ i ∈ s, f i) w = ∑ i ∈ s, ip9 (f i) w := by
  rw [ip9_comm, ip9_sum_right s hw f hf]
  exact sum_congr rfl fun i _ => ip9_comm w (f i)

lemma dot9_self_nonneg (u : Fin 9 → ℤ) : 0 ≤ dot9 u u := by
  unfold dot9
  exact sum_nonneg fun a _ => mul_self_nonneg (u a)

lemma eq_zero_of_dot9_self_eq_zero {u : Fin 9 → ℤ} (h : dot9 u u = 0) : u = 0 := by
  ext a
  have hle : u a * u a ≤ dot9 u u :=
    single_le_sum (fun b _ => mul_self_nonneg (u b)) (mem_univ a)
  have hsq : u a * u a = 0 := le_antisymm (h ▸ hle) (mul_self_nonneg (u a))
  exact mul_self_eq_zero.mp hsq

/-- The 8 simple roots of E₈ in the 9-coordinate model (scaled by 3). -/
def e8Simple (k : Fin 8) : Fin 9 → ℤ :=
  match k with
  | ⟨0, _⟩ => fun a => if a = 0 then 3 else if a = 1 then -3 else 0
  | ⟨1, _⟩ => fun a => if a = 1 then 3 else if a = 2 then -3 else 0
  | ⟨2, _⟩ => fun a => if a = 2 then 3 else if a = 3 then -3 else 0
  | ⟨3, _⟩ => fun a => if a = 3 then 3 else if a = 4 then -3 else 0
  | ⟨4, _⟩ => fun a => if a = 4 then 3 else if a = 5 then -3 else 0
  | ⟨5, _⟩ => fun a => if a = 5 then 3 else if a = 6 then -3 else 0
  | ⟨6, _⟩ => fun a => if a = 6 then 3 else if a = 7 then -3 else 0
  | ⟨7, _⟩ => fun a => if a.val < 3 then -2 else 1

lemma isE8_e8Simple (k : Fin 8) : IsE8 (e8Simple k) := by
  fin_cases k <;> exact ⟨by decide, by decide⟩

lemma ip9_e8Simple_diag (k : Fin 8) : ip9 (e8Simple k) (e8Simple k) = 2 := by
  fin_cases k <;> decide

/-- The E₈ Dynkin graph on `Fin 8`: path 0-1-2-3-4-5-6 plus 7 attached to 2. -/
def e8Adj (i j : Fin 8) : Prop :=
  (i.val + 1 = j.val ∧ j.val < 7) ∨ (j.val + 1 = i.val ∧ i.val < 7) ∨
  (i.val = 2 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 2)

instance : DecidableRel e8Adj := fun i j => by unfold e8Adj; infer_instance

lemma ip9_e8Simple_eq (i j : Fin 8) :
    ip9 (e8Simple i) (e8Simple j) = if i = j then 2 else if e8Adj i j then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every vector in `IsE8` is a ℤ-linear combination of the 8 simple roots `e8Simple`. -/
lemma isE8_span (u : Fin 9 → ℤ) (hu : IsE8 u) :
    ∃ c : Fin 8 → ℤ, u = ∑ k : Fin 8, (fun a => c k * e8Simple k a) := by
  let r : ℤ := u 8 % 3
  -- subtract r copies of e8Simple 7 (which has coord 8 equal to 1) so all coords are 0 mod 3
  let v : Fin 9 → ℤ := fun a => u a - r * e8Simple 7 a
  have hv_e8 : IsE8 v := isE8_sub hu (isE8_smul r (isE8_e8Simple 7))
  have hv_mod : ∀ a : Fin 9, v a % 3 = 0 := fun a => by
    have h1 := hv_e8.2 a 8
    have h8 : v 8 = u 8 - r := by simp [v, e8Simple]
    have h8m : v 8 % 3 = 0 := by rw [h8]; dsimp [r]; omega
    omega
  let q : Fin 9 → ℤ := fun a => v a / 3
  have hv_eq : ∀ a : Fin 9, v a = 3 * q a := fun a => by
    have hmod := hv_mod a; dsimp only [q]; omega
  have hsq : ∑ a : Fin 9, q a = 0 := by
    have hsum := hv_e8.1
    have h3 : 3 * ∑ a : Fin 9, q a = ∑ a : Fin 9, v a := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => (hv_eq a).symm
    omega
  -- Express (3 * q_0, ..., 3 * q_8) using the 7 path roots + e_7 - e_8:
  -- Recall -(3(e_7 - e_8)) = 3*e7 + 2*e0 + 4*e1 + 6*e2 + 5*e3 + 4*e4 + 3*e5 + 2*e6
  -- So 3(e_7 - e_8) = -3*e7 - 2*e0 - 4*e1 - 6*e2 - 5*e3 - 4*e4 - 3*e5 - 2*e6
  let p0 := q 0
  let p1 := q 0 + q 1
  let p2 := q 0 + q 1 + q 2
  let p3 := q 0 + q 1 + q 2 + q 3
  let p4 := q 0 + q 1 + q 2 + q 3 + q 4
  let p5 := q 0 + q 1 + q 2 + q 3 + q 4 + q 5
  let p6 := q 0 + q 1 + q 2 + q 3 + q 4 + q 5 + q 6
  let p7 := q 0 + q 1 + q 2 + q 3 + q 4 + q 5 + q 6 + q 7
  have hp7 : p7 = -q 8 := by
    have : ∑ a : Fin 9, q a = p7 + q 8 := by
      simp [p7, Fin.sum_univ_succ]; ring
    omega
  let c : Fin 8 → ℤ := ![p0 - 2 * p7, p1 - 4 * p7, p2 - 6 * p7, p3 - 5 * p7,
    p4 - 4 * p7, p5 - 3 * p7, p6 - 2 * p7, r - 3 * p7]
  refine ⟨c, ?_⟩
  ext a
  have hsum_eq : (∑ k : Fin 8, (fun x => c k * e8Simple k x)) a =
      ∑ k : Fin 8, c k * e8Simple k a := by
    rw [Finset.sum_apply]
  rw [hsum_eq]
  have hva : u a = 3 * q a + r * e8Simple 7 a := by
    have := hv_eq a; dsimp only [v] at this; omega
  rw [hva]
  fin_cases a <;>
    simp [Fin.sum_univ_eight, c, e8Simple, p0, p1, p2, p3, p4, p5, p6, p7] at hp7 ⊢ <;>
    linarith

/-- Reflection across a triple root `α_{i,j,k} = 3(e_i + e_j + e_k) - j` (in scaled coords). -/
def reflTriple (i j k : Fin 9) (u : Fin 9 → ℤ) : Fin 9 → ℤ :=
  let t := (u i + u j + u k) / 3
  fun a => if a = i ∨ a = j ∨ a = k then u a - 2 * t else u a + t

lemma isE8_reflTriple {i j k : Fin 9} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u : Fin 9 → ℤ} (hu : IsE8 u) : IsE8 (reflTriple i j k u) := by
  have hdvd : 3 ∣ u i + u j + u k := by
    have h1 := hu.2 i j; have h2 := hu.2 j k; omega
  let t := (u i + u j + u k) / 3
  have ht : 3 * t = u i + u j + u k := Int.mul_ediv_cancel' hdvd
  let α : Fin 9 → ℤ := fun a => if a = i ∨ a = j ∨ a = k then 2 else -1
  have hα : IsE8 α := by
    refine ⟨?_, fun a b => ?_⟩
    · have hcard : (univ.filter fun a : Fin 9 => a = i ∨ a = j ∨ a = k).card = 3 := by
        have hset : (univ.filter fun a : Fin 9 => a = i ∨ a = j ∨ a = k) = {i, j, k} := by
          ext a; simp
        rw [hset, card_insert_of_notMem (by simp [hij, hik]),
          card_insert_of_notMem (by simp [hjk]), card_singleton]
      have hsum : ∑ a : Fin 9, α a =
          (∑ a ∈ univ.filter (fun a : Fin 9 => a = i ∨ a = j ∨ a = k), (2 : ℤ)) +
          (∑ a ∈ univ.filter (fun a : Fin 9 => ¬ (a = i ∨ a = j ∨ a = k)), (-1 : ℤ)) := by
        rw [← sum_filter_add_sum_filter_not _ (fun a : Fin 9 => a = i ∨ a = j ∨ a = k)]
        congr 1
        · exact sum_congr rfl fun a ha => by simp [α, (mem_filter.mp ha).2]
        · exact sum_congr rfl fun a ha => by simp [α, (mem_filter.mp ha).2]
      have hcompl : (univ.filter fun a : Fin 9 => ¬ (a = i ∨ a = j ∨ a = k)).card = 6 := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 9)))
          (fun a : Fin 9 => a = i ∨ a = j ∨ a = k)
        rw [card_univ, Fintype.card_fin, hcard] at this; omega
      rw [hsum, sum_const, sum_const, hcard, hcompl]
      norm_num
    · dsimp only [α]; split_ifs <;> decide
  have heq : reflTriple i j k u = u - (fun a => t * α a) := by
    ext a; dsimp only [reflTriple, α, Pi.sub_apply]
    split_ifs <;> ring
  rw [heq]
  exact isE8_sub hu (isE8_smul t hα)

lemma ip9_reflTriple {i j k : Fin 9} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u w : Fin 9 → ℤ} (hu : IsE8 u) (hw : IsE8 w) :
    ip9 (reflTriple i j k u) (reflTriple i j k w) = ip9 u w := by
  have hdvd_u : 3 ∣ u i + u j + u k := by
    have h1 := hu.2 i j; have h2 := hu.2 j k; omega
  have hdvd_w : 3 ∣ w i + w j + w k := by
    have h1 := hw.2 i j; have h2 := hw.2 j k; omega
  let tu := (u i + u j + u k) / 3
  let tw := (w i + w j + w k) / 3
  have htu : 3 * tu = u i + u j + u k := Int.mul_ediv_cancel' hdvd_u
  have htw : 3 * tw = w i + w j + w k := Int.mul_ediv_cancel' hdvd_w
  let α : Fin 9 → ℤ := fun a => if a = i ∨ a = j ∨ a = k then 2 else -1
  have hdot : dot9 (reflTriple i j k u) (reflTriple i j k w) = dot9 u w := by
    have hα_dot : ∀ z : Fin 9 → ℤ, (∑ a : Fin 9, z a = 0) →
        ∑ a : Fin 9, z a * α a = 3 * (z i + z j + z k) := by
      intro z hz
      have hsub : ∑ a : Fin 9, z a * α a =
          (∑ a : Fin 9, z a * (if a = i ∨ a = j ∨ a = k then (3 : ℤ) else 0)) - ∑ a : Fin 9, z a := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        dsimp only [α]; split_ifs <;> ring
      rw [hsub, hz, sub_zero]
      have hset : (univ.filter fun a : Fin 9 => a = i ∨ a = j ∨ a = k) = {i, j, k} := by
        ext a; simp
      calc ∑ a : Fin 9, z a * (if a = i ∨ a = j ∨ a = k then (3 : ℤ) else 0)
          = ∑ a ∈ univ.filter (fun a : Fin 9 => a = i ∨ a = j ∨ a = k), z a * 3 := by
              rw [sum_filter]
              exact sum_congr rfl fun a _ => by split_ifs <;> ring
        _ = ∑ a ∈ ({i, j, k} : Finset (Fin 9)), z a * 3 := by rw [hset]
        _ = 3 * (z i + z j + z k) := by
              rw [sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton]; ring
    have hα2 : ∑ a : Fin 9, α a * α a = 18 := by
      have hset : (univ.filter fun a : Fin 9 => a = i ∨ a = j ∨ a = k) = {i, j, k} := by
        ext a; simp
      have hcard : (univ.filter fun a : Fin 9 => a = i ∨ a = j ∨ a = k).card = 3 := by
        rw [hset, card_insert_of_notMem (by simp [hij, hik]),
          card_insert_of_notMem (by simp [hjk]), card_singleton]
      have hcompl : (univ.filter fun a : Fin 9 => ¬ (a = i ∨ a = j ∨ a = k)).card = 6 := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 9)))
          (fun a : Fin 9 => a = i ∨ a = j ∨ a = k)
        rw [card_univ, Fintype.card_fin, hcard] at this; omega
      rw [← sum_filter_add_sum_filter_not _ (fun a : Fin 9 => a = i ∨ a = j ∨ a = k)]
      have h1 : ∑ a ∈ univ.filter (fun a : Fin 9 => a = i ∨ a = j ∨ a = k), α a * α a = 12 := by
        calc _ = ∑ _a ∈ univ.filter (fun a : Fin 9 => a = i ∨ a = j ∨ a = k), (4 : ℤ) :=
                sum_congr rfl fun a ha => by simp [α, (mem_filter.mp ha).2]
          _ = 12 := by rw [sum_const, hcard]; norm_num
      have h2 : ∑ a ∈ univ.filter (fun a : Fin 9 => ¬ (a = i ∨ a = j ∨ a = k)), α a * α a = 6 := by
        calc _ = ∑ _a ∈ univ.filter (fun a : Fin 9 => ¬ (a = i ∨ a = j ∨ a = k)), (1 : ℤ) :=
                sum_congr rfl fun a ha => by simp [α, (mem_filter.mp ha).2]
          _ = 6 := by rw [sum_const, hcompl]; norm_num
      omega
    unfold dot9
    calc ∑ a : Fin 9, reflTriple i j k u a * reflTriple i j k w a
        = ∑ a : Fin 9, (u a * w a - tw * (u a * α a) - tu * (w a * α a) + (tu * tw) * (α a * α a)) := by
            refine sum_congr rfl fun a _ => ?_
            dsimp only [reflTriple, α, tu, tw]; split_ifs <;> ring
      _ = (∑ a : Fin 9, u a * w a) - tw * (∑ a : Fin 9, u a * α a) -
          tu * (∑ a : Fin 9, w a * α a) + (tu * tw) * (∑ a : Fin 9, α a * α a) := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      _ = ∑ a : Fin 9, u a * w a := by
            rw [hα_dot u hu.1, hα_dot w hw.1, hα2, ← htu, ← htw]; ring
  unfold ip9; rw [hdot]

lemma reflTriple_invol {i j k : Fin 9} {u : Fin 9 → ℤ} (hu : IsE8 u) :
    reflTriple i j k (reflTriple i j k u) = u := by
  have hdvd : 3 ∣ u i + u j + u k := by have h1 := hu.2 i j; have h2 := hu.2 j k; omega
  let t := (u i + u j + u k) / 3
  have ht : 3 * t = u i + u j + u k := Int.mul_ediv_cancel' hdvd
  set w := reflTriple i j k u with hw_def
  have hwi : w i = u i - 2 * t := by simp [hw_def, reflTriple, t]
  have hwj : w j = u j - 2 * t := by simp [hw_def, reflTriple, t]
  have hwk : w k = u k - 2 * t := by simp [hw_def, reflTriple, t]
  have htw : (w i + w j + w k) / 3 = -t := by rw [hwi, hwj, hwk]; omega
  ext a
  have h1 : reflTriple i j k w a = if a = i ∨ a = j ∨ a = k then w a - 2 * (-t) else w a + (-t) := by
    unfold reflTriple; rw [htw]
  rw [h1, hw_def]
  dsimp only [reflTriple]
  split_ifs <;> dsimp only [t] <;> ring

lemma reflTriple_even_iff {i j k : Fin 9} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u : Fin 9 → ℤ} (hu : IsE8 u) :
    (∀ a, 2 ∣ reflTriple i j k u a) ↔ (∀ a, 2 ∣ u a) := by
  have hfwd : ∀ (z : Fin 9 → ℤ), IsE8 z → (∀ a, 2 ∣ z a) → ∀ a, 2 ∣ reflTriple i j k z a := by
    intro z hz hev a
    have h3 : 3 ∣ z i + z j + z k := by have h1 := hz.2 i j; have h2 := hz.2 j k; omega
    obtain ⟨ci, hci⟩ := hev i; obtain ⟨cj, hcj⟩ := hev j; obtain ⟨ck, hck⟩ := hev k
    obtain ⟨ca, hca⟩ := hev a
    let tz := (z i + z j + z k) / 3
    have htz3 : 3 * tz = z i + z j + z k := Int.mul_ediv_cancel' h3
    have htz2 : 2 ∣ tz := ⟨(ci + cj + ck) / 3, by omega⟩
    obtain ⟨ct, hct⟩ := htz2
    change 2 ∣ if a = i ∨ a = j ∨ a = k then z a - 2 * tz else z a + tz
    split_ifs
    · exact ⟨ca - 2 * ct, by omega⟩
    · exact ⟨ca + ct, by omega⟩
  exact ⟨fun h => reflTriple_invol hu ▸ hfwd _ (isE8_reflTriple hij hik hjk hu) h, hfwd u hu⟩

/-- An isometry of the 9-coordinate E₈ model (preserving `IsE8`, `ip9`, and `2 ∣ ·`). -/
structure E8Iso where
  fn : (Fin 9 → ℤ) → (Fin 9 → ℤ)
  map_e8 : ∀ u, IsE8 u → IsE8 (fn u)
  map_add : ∀ u w, IsE8 u → IsE8 w → fn (u + w) = fn u + fn w
  map_zero : fn 0 = 0
  map_ip9 : ∀ u w, IsE8 u → IsE8 w → ip9 (fn u) (fn w) = ip9 u w
  map_even : ∀ u, IsE8 u → ((∀ a, 2 ∣ fn u a) ↔ (∀ a, 2 ∣ u a))
  surj : ∀ w, IsE8 w → ∃ u, IsE8 u ∧ fn u = w

def E8Iso.id : E8Iso where
  fn := fun u => u
  map_e8 _ h := h
  map_add _ _ _ _ := rfl
  map_zero := rfl
  map_ip9 _ _ _ _ := rfl
  map_even _ _ := Iff.rfl
  surj w hw := ⟨w, hw, rfl⟩

def E8Iso.comp (g f : E8Iso) : E8Iso where
  fn := fun u => g.fn (f.fn u)
  map_e8 u hu := g.map_e8 _ (f.map_e8 u hu)
  map_add u w hu hw := by rw [f.map_add u w hu hw, g.map_add _ _ (f.map_e8 u hu) (f.map_e8 w hw)]
  map_zero := by rw [f.map_zero, g.map_zero]
  map_ip9 u w hu hw := by rw [g.map_ip9 _ _ (f.map_e8 u hu) (f.map_e8 w hw), f.map_ip9 u w hu hw]
  map_even u hu := (g.map_even _ (f.map_e8 u hu)).trans (f.map_even u hu)
  surj w hw := by
    obtain ⟨v, hv, rfl⟩ := g.surj w hw
    obtain ⟨u, hu, rfl⟩ := f.surj v hv
    exact ⟨u, hu, rfl⟩

def E8Iso.neg : E8Iso where
  fn := fun u => -u
  map_e8 _ hu := isE8_neg hu
  map_add _ _ _ _ := neg_add _ _
  map_zero := neg_zero
  map_ip9 u w hu hw := by
    have h9 : 9 * ip9 (-u) (-w) = 9 * ip9 u w := by
      rw [nine_mul_ip9 (isE8_neg hu) (isE8_neg hw), nine_mul_ip9 hu hw]
      unfold dot9; simp [Pi.neg_apply]
    omega
  map_even u _ := ⟨fun h a => by have := h a; simp at this; exact this,
    fun h a => by simp [h a]⟩
  surj w hw := ⟨-w, isE8_neg hw, neg_neg w⟩

def E8Iso.perm (σ : Equiv.Perm (Fin 9)) : E8Iso where
  fn := fun u a => u (σ a)
  map_e8 u hu := ⟨by rw [Equiv.sum_comp σ u, hu.1], fun a b => hu.2 (σ a) (σ b)⟩
  map_add _ _ _ _ := rfl
  map_zero := rfl
  map_ip9 u w hu hw := by
    unfold ip9 dot9
    congr 1
    exact Equiv.sum_comp σ (fun a => u a * w a)
  map_even u _ := ⟨fun h a => by simpa using h (σ.symm a), fun h a => h (σ a)⟩
  surj w hw := ⟨fun a => w (σ.symm a),
    ⟨by rw [Equiv.sum_comp σ.symm w, hw.1], fun a b => hw.2 (σ.symm a) (σ.symm b)⟩,
    by ext a; simp⟩

def E8Iso.refl {i j k : Fin 9} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : E8Iso where
  fn := reflTriple i j k
  map_e8 _ hu := isE8_reflTriple hij hik hjk hu
  map_add u w hu hw := by
    have hdu : 3 ∣ u i + u j + u k := by have h1 := hu.2 i j; have h2 := hu.2 j k; omega
    have hdw : 3 ∣ w i + w j + w k := by have h1 := hw.2 i j; have h2 := hw.2 j k; omega
    ext a; dsimp only [reflTriple, Pi.add_apply]
    have hdiv : (u i + w i + (u j + w j) + (u k + w k)) / 3 =
        (u i + u j + u k) / 3 + (w i + w j + w k) / 3 := by omega
    rw [hdiv]; split_ifs <;> ring
  map_zero := by ext a; simp [reflTriple]
  map_ip9 _ _ hu hw := ip9_reflTriple hij hik hjk hu hw
  map_even _ hu := reflTriple_even_iff hij hik hjk hu
  surj w hw := ⟨reflTriple i j k w, isE8_reflTriple hij hik hjk hw, reflTriple_invol hw⟩

lemma E8Iso.map_sum (g : E8Iso) {ι : Type*} (s : Finset ι) (f : ι → Fin 9 → ℤ)
    (hf : ∀ i ∈ s, IsE8 (f i)) : g.fn (∑ i ∈ s, f i) = ∑ i ∈ s, g.fn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [g.map_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      g.map_add _ _ (hf a (mem_insert_self a s)) (isE8_sum s f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- Moving any norm-8 vector `u` in `E₈ \ 2 E₈` to `(8, -1, -1, -1, -1, -1, -1, -1, -1)`. -/
def cStar : Fin 9 → ℤ := fun a => if a = 0 then 8 else -1

lemma isE8_cStar : IsE8 cStar := ⟨by decide, by decide⟩

lemma move_norm8_to_cStar (u : Fin 9 → ℤ) (hu : IsE8 u) (hnorm : dot9 u u = 72)
    (hodd : ¬ ∀ a : Fin 9, 2 ∣ u a) :
    ∃ g : E8Iso, g.fn u = cStar := by
  -- Strong induction on 8 - max |u a|
  suffices hstep : ∀ (d : ℕ) (v : Fin 9 → ℤ), IsE8 v → dot9 v v = 72 →
      (¬ ∀ a, 2 ∣ v a) →
      8 - (Finset.univ.sup fun a : Fin 9 => (v a).natAbs) ≤ d →
      ∃ g : E8Iso, g.fn v = cStar from
    hstep 8 u hu hnorm hodd (by omega)
  intro d
  induction d with
  | zero =>
    intro v hv hvn _ hd
    have hM_ge : 8 ≤ Finset.univ.sup (fun a : Fin 9 => (v a).natAbs) := by omega
    obtain ⟨a0, _, ha0_max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun a : Fin 9 => (v a).natAbs)
    have ha0_ge : 8 ≤ (v a0).natAbs := by omega
    have hsq_le : v a0 * v a0 ≤ 72 := by
      rw [← hvn]; exact single_le_sum (fun b _ => mul_self_nonneg (v b)) (mem_univ a0)
    have ha0_eq : (v a0).natAbs = 8 := by
      have hsq : ((v a0).natAbs : ℤ) * ((v a0).natAbs : ℤ) = v a0 * v a0 := by
        have := Int.natAbs_sq (v a0); nlinarith
      have ha0_geZ : (8 : ℤ) ≤ ((v a0).natAbs : ℤ) := by exact_mod_cast ha0_ge
      have : ((v a0).natAbs : ℤ) = 8 := by nlinarith
      omega
    -- Negate if v a0 = -8 so w a0 = 8
    obtain ⟨g1, hw0⟩ : ∃ g1 : E8Iso, g1.fn v a0 = 8 := by
      rcases Int.natAbs_eq (v a0) with hpos | hneg
      · exact ⟨E8Iso.id, by simp [E8Iso.id]; omega⟩
      · exact ⟨E8Iso.neg, by simp [E8Iso.neg]; omega⟩
    let w := g1.fn v
    have hw0' : w a0 = 8 := hw0
    have hw_e8 : IsE8 w := g1.map_e8 v hv
    have hw_n : dot9 w w = 72 := by
      have h1 : ip9 w w = ip9 v v := g1.map_ip9 v v hv hv
      have h2 := nine_mul_ip9 hw_e8 hw_e8
      have h3 := nine_mul_ip9 hv hv
      omega
    -- All other 8 coordinates have sum -8 and sum of squares 8, so each is -1
    have hother_sq : ∑ a ∈ univ.erase a0, w a * w a = 8 := by
      have h := add_sum_erase (univ : Finset (Fin 9)) (fun a => w a * w a) (mem_univ a0)
      change w a0 * w a0 + ∑ a ∈ univ.erase a0, w a * w a = dot9 w w at h
      rw [hw0', hw_n] at h; omega
    have hother_sum : ∑ a ∈ univ.erase a0, w a = -8 := by
      have h := add_sum_erase (univ : Finset (Fin 9)) w (mem_univ a0)
      rw [hw0', hw_e8.1] at h; omega
    have hother_eq : ∀ a ∈ univ.erase a0, w a = -1 := by
      have hsum_sq : ∑ a ∈ univ.erase a0, (w a + 1) * (w a + 1) = 0 := by
        have hcard : (univ.erase a0 : Finset (Fin 9)).card = 8 := by simp
        calc ∑ a ∈ univ.erase a0, (w a + 1) * (w a + 1)
            = (∑ a ∈ univ.erase a0, w a * w a) + 2 * (∑ a ∈ univ.erase a0, w a) +
              (∑ _a ∈ univ.erase a0, (1 : ℤ)) := by
                simp only [mul_sum, ← sum_add_distrib]
                refine sum_congr rfl fun a _ => by ring
          _ = 8 + 2 * (-8) + 8 := by rw [hother_sq, hother_sum, sum_const, hcard]; norm_num
          _ = 0 := by norm_num
      intro a ha
      have hle : (w a + 1) * (w a + 1) ≤ 0 := by
        rw [← hsum_sq]
        exact single_le_sum (fun b _ => mul_self_nonneg (w b + 1)) ha
      have h0 : (w a + 1) * (w a + 1) = 0 := le_antisymm hle (mul_self_nonneg _)
      have := mul_self_eq_zero.mp h0
      omega
    let σ : Equiv.Perm (Fin 9) := Equiv.swap 0 a0
    refine ⟨(E8Iso.perm σ).comp g1, ?_⟩
    ext a
    simp only [E8Iso.comp, E8Iso.perm, cStar]
    by_cases ha : a = 0
    · subst ha; simp [σ, w, hw0]
    · have hne : σ a ≠ a0 := by
        intro h; exact ha (σ.injective (by simp [σ, h]))
      simp [ha, w, hother_eq (σ a) (mem_erase.mpr ⟨hne, mem_univ _⟩)]
  | succ d ih =>
    intro v hv hvn hvodd hd
    let M := Finset.univ.sup (fun a : Fin 9 => (v a).natAbs)
    by_cases hM8 : 8 - M ≤ d
    · exact ih v hv hvn hvodd hM8
    have hM_lt8 : M < 8 := by omega
    obtain ⟨a0, _, ha0_max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun a : Fin 9 => (v a).natAbs)
    have hM_ge3 : 3 ≤ M := by
      by_contra hlt
      have hle4 : ∀ a : Fin 9, v a * v a ≤ 4 := fun a => by
        have h1 : (v a).natAbs ≤ M := Finset.le_sup (f := fun b : Fin 9 => (v b).natAbs) (mem_univ a)
        have hsq : ((v a).natAbs : ℤ) * ((v a).natAbs : ℤ) = v a * v a := by
          have := Int.natAbs_sq (v a); nlinarith
        have hle2 : ((v a).natAbs : ℤ) ≤ 2 := by omega
        nlinarith
      have hsum : dot9 v v ≤ 36 := by
        calc dot9 v v ≤ ∑ _a : Fin 9, (4 : ℤ) := sum_le_sum fun a _ => hle4 a
          _ = 36 := by simp
      omega
    -- First negate if needed so w a0 = M (positive!)
    let g1 : E8Iso := if 0 ≤ v a0 then E8Iso.id else E8Iso.neg
    let w := g1.fn v
    have hw_abs : ∀ a : Fin 9, (w a).natAbs = (v a).natAbs := fun a => by
      dsimp only [w, g1]; split_ifs <;> simp [E8Iso.id, E8Iso.neg]
    have hw0 : w a0 = (M : ℤ) := by
      dsimp only [w, g1]; split_ifs with h0
      · simp only [E8Iso.id]
        have := Int.natAbs_of_nonneg h0; omega
      · simp only [E8Iso.neg, Pi.neg_apply]
        have : (v a0).natAbs = (-v a0).natAbs := (Int.natAbs_neg (v a0)).symm
        have hpos : 0 ≤ -v a0 := by omega
        have := Int.natAbs_of_nonneg hpos; omega
    have hw_e8 : IsE8 w := g1.map_e8 v hv
    have hw_n : dot9 w w = 72 := by
      have h1 : ip9 w w = ip9 v v := g1.map_ip9 v v hv hv
      have h2 := nine_mul_ip9 hw_e8 hw_e8
      have h3 := nine_mul_ip9 hv hv
      omega
    have hw_odd : ¬ ∀ a, 2 ∣ w a := fun h => hvodd ((g1.map_even v hv).mp h)
    have hw_bound : ∀ a : Fin 9, (w a).natAbs ≤ M := fun a => by
      rw [hw_abs a]
      exact Finset.le_sup (f := fun b : Fin 9 => (v b).natAbs) (mem_univ a)
    -- Helper: produce g2 such that M < sup |g2(w)|
    suffices hinc : ∃ g2 : E8Iso, M < Finset.univ.sup (fun a : Fin 9 => (g2.fn w a).natAbs) by
      obtain ⟨g2, hg2⟩ := hinc
      obtain ⟨g3, hg3⟩ := ih (g2.fn w) (g2.map_e8 w hw_e8) (by
        have h1 := g2.map_ip9 w w hw_e8 hw_e8
        have h2 := nine_mul_ip9 (g2.map_e8 w hw_e8) (g2.map_e8 w hw_e8)
        have h3 := nine_mul_ip9 hw_e8 hw_e8; omega)
        (fun h => hw_odd ((g2.map_even w hw_e8).mp h)) (by omega)
      exact ⟨g3.comp (g2.comp g1), by simpa [E8Iso.comp, w] using hg3⟩
    -- Helper to extract 3 distinct elements from a Finset of card ≥ 3
    have pick3 : ∀ s : Finset (Fin 9), 3 ≤ s.card →
        ∃ i j k : Fin 9, i ∈ s ∧ j ∈ s ∧ k ∈ s ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      intro s hs
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
      obtain ⟨j, hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi]; omega : 0 < (s.erase i).card)
      obtain ⟨k, hk⟩ := card_pos.mp (by
        rw [card_erase_of_mem hj, card_erase_of_mem hi]; omega : 0 < ((s.erase i).erase j).card)
      exact ⟨i, j, k, hi, (mem_erase.mp hj).2, (mem_erase.mp (mem_erase.mp hk).2).2,
        (mem_erase.mp hj).1.symm, (mem_erase.mp (mem_erase.mp hk).2).1.symm,
        (mem_erase.mp hk).1.symm⟩
    have hM_cases : M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 := by omega
    rcases hM_cases with hM3 | hM4 | hM5 | hM6 | hM7
    · -- M = 3: w a ∈ {-3, 0, 3}, 4 threes, 4 minus-threes, 1 zero
      have hvals : ∀ a : Fin 9, w a = 3 ∨ w a = 0 ∨ w a = -3 := fun a => by
        have hmod := hw_e8.2 a a0
        have hb := hw_bound a
        rw [hw0, hM3] at hmod
        omega
      let S3 := univ.filter fun a : Fin 9 => w a = 3
      let Sm3 := univ.filter fun a : Fin 9 => w a = -3
      have hsq : 9 * (S3.card + Sm3.card : ℤ) = 72 := by
        have h : dot9 w w = ∑ a : Fin 9, (if w a = 3 then (9 : ℤ) else if w a = -3 then 9 else 0) :=
          sum_congr rfl fun a _ => by rcases hvals a with h | h | h <;> simp [h]
        rw [hvn.symm] at hw_n
        have h2 : ∑ a : Fin 9, (if w a = 3 then (9 : ℤ) else if w a = -3 then 9 else 0) =
            9 * (S3.card + Sm3.card : ℤ) := by
          have hdisj : Disjoint S3 Sm3 := disjoint_filter.mpr fun a _ h1 h2 => by omega
          calc _ = ∑ a ∈ S3 ∪ Sm3, (9 : ℤ) := by
                rw [sum_union hdisj, sum_filter, sum_filter]
                rw [← sum_add_distrib]
                refine sum_congr rfl fun a _ => ?_
                rcases hvals a with h | h | h <;> simp [h]
            _ = 9 * (S3.card + Sm3.card : ℤ) := by
                rw [sum_const, card_union_of_disjoint hdisj]; push_cast; ring
        omega
      have hsum : 3 * ((S3.card : ℤ) - Sm3.card) = 0 := by
        have h : ∑ a : Fin 9, w a = 3 * ((S3.card : ℤ) - Sm3.card) := by
          have : ∑ a : Fin 9, w a = (∑ a ∈ S3, (3 : ℤ)) + ∑ a ∈ Sm3, (-3 : ℤ) := by
            rw [sum_filter, sum_filter, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h <;> simp [h]
          rw [this, sum_const, sum_const]; push_cast; ring
        linarith [hw_e8.1]
      have hS3 : S3.card = 4 := by omega
      have ha0_S3 : a0 ∈ S3 := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hcard3 : 3 ≤ (S3.erase a0).card := by rw [card_erase_of_mem ha0_S3, hS3]
      obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := pick3 (S3.erase a0) hcard3
      refine ⟨E8Iso.refl hij hik hjk, ?_⟩
      have hnot : ¬ (a0 = i ∨ a0 = j ∨ a0 = k) := by
        rintro (rfl | rfl | rfl)
        · exact (mem_erase.mp hi).1 rfl
        · exact (mem_erase.mp hj).1 rfl
        · exact (mem_erase.mp hk).1 rfl
      have hval : (E8Iso.refl hij hik hjk).fn w a0 = 6 := by
        dsimp only [E8Iso.refl, reflTriple]
        rw [if_neg hnot, (mem_filter.mp (mem_erase.mp hi).2).2,
          (mem_filter.mp (mem_erase.mp hj).2).2, (mem_filter.mp (mem_erase.mp hk).2).2]
        omega
      have hle := Finset.le_sup (f := fun a : Fin 9 => ((E8Iso.refl hij hik hjk).fn w a).natAbs) (mem_univ a0)
      rw [hval] at hle; omega
    · -- M = 4: impossible since all coords would be in {4, -2}, all even!
      exfalso
      have hvals : ∀ a : Fin 9, w a = 4 ∨ w a = 1 ∨ w a = -2 := fun a => by
        have hmod := hw_e8.2 a a0; have hb := hw_bound a; rw [hw0, hM4] at hmod; omega
      let S4 := univ.filter fun a : Fin 9 => w a = 4
      let S1 := univ.filter fun a : Fin 9 => w a = 1
      let Sm2 := univ.filter fun a : Fin 9 => w a = -2
      have hcnt : (S4.card : ℤ) + S1.card + Sm2.card = 9 := by
        have h1 : (∑ a : Fin 9, (1 : ℤ)) = (S4.card : ℤ) + S1.card + Sm2.card := by
          have : (∑ a : Fin 9, (1 : ℤ)) = (∑ a ∈ S4, (1 : ℤ)) + (∑ a ∈ S1, (1 : ℤ)) + ∑ a ∈ Sm2, (1 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h <;> simp [h]
          rw [this]; simp
        simp at h1; omega
      have hsum : 4 * (S4.card : ℤ) + S1.card - 2 * Sm2.card = 0 := by
        have : ∑ a : Fin 9, w a = 4 * (S4.card : ℤ) + S1.card - 2 * Sm2.card := by
          have h1 : ∑ a : Fin 9, w a = (∑ a ∈ S4, (4 : ℤ)) + (∑ a ∈ S1, (1 : ℤ)) + ∑ a ∈ Sm2, (-2 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h <;> simp [h]
          rw [h1, sum_const, sum_const, sum_const]; push_cast; ring
        linarith [hw_e8.1]
      have hsq : 16 * (S4.card : ℤ) + S1.card + 4 * Sm2.card = 72 := by
        have : dot9 w w = 16 * (S4.card : ℤ) + S1.card + 4 * Sm2.card := by
          have h1 : dot9 w w = (∑ a ∈ S4, (16 : ℤ)) + (∑ a ∈ S1, (1 : ℤ)) + ∑ a ∈ Sm2, (4 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h <;> simp [h]
          rw [h1, sum_const, sum_const, sum_const]; push_cast; ring
        linarith [hw_n]
      have hS1 : S1.card = 0 := by omega
      apply hw_odd; intro a
      rcases hvals a with h | h | h
      · exact ⟨2, by omega⟩
      · exfalso
        have : a ∈ S1 := mem_filter.mpr ⟨mem_univ _, h⟩
        rw [Finset.card_eq_zero.mp hS1] at this; exact notMem_empty a this
      · exact ⟨-1, by omega⟩
    · -- M = 5: w a ∈ {5, 2, -1, -4}
      have hvals : ∀ a : Fin 9, w a = 5 ∨ w a = 2 ∨ w a = -1 ∨ w a = -4 := fun a => by
        have hmod := hw_e8.2 a a0; have hb := hw_bound a; rw [hw0, hM5] at hmod; omega
      let S5 := univ.filter fun a : Fin 9 => w a = 5
      let S2 := univ.filter fun a : Fin 9 => w a = 2
      let Sm1 := univ.filter fun a : Fin 9 => w a = -1
      let Sm4 := univ.filter fun a : Fin 9 => w a = -4
      have hcnt : (S5.card : ℤ) + S2.card + Sm1.card + Sm4.card = 9 := by
        have : (∑ a : Fin 9, (1 : ℤ)) = (S5.card : ℤ) + S2.card + Sm1.card + Sm4.card := by
          have h1 : (∑ a : Fin 9, (1 : ℤ)) = (∑ a ∈ S5, (1 : ℤ)) + (∑ a ∈ S2, (1 : ℤ)) +
              (∑ a ∈ Sm1, (1 : ℤ)) + ∑ a ∈ Sm4, (1 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h <;> simp [h]
          rw [h1]; simp
        simp at this; omega
      have hsum : 5 * (S5.card : ℤ) + 2 * S2.card - Sm1.card - 4 * Sm4.card = 0 := by
        have : ∑ a : Fin 9, w a = 5 * (S5.card : ℤ) + 2 * S2.card - Sm1.card - 4 * Sm4.card := by
          have h1 : ∑ a : Fin 9, w a = (∑ a ∈ S5, (5 : ℤ)) + (∑ a ∈ S2, (2 : ℤ)) +
              (∑ a ∈ Sm1, (-1 : ℤ)) + ∑ a ∈ Sm4, (-4 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h <;> simp [h]
          rw [h1, sum_const, sum_const, sum_const, sum_const]; push_cast; ring
        linarith [hw_e8.1]
      have hsq : 25 * (S5.card : ℤ) + 4 * S2.card + Sm1.card + 16 * Sm4.card = 72 := by
        have : dot9 w w = 25 * (S5.card : ℤ) + 4 * S2.card + Sm1.card + 16 * Sm4.card := by
          have h1 : dot9 w w = (∑ a ∈ S5, (25 : ℤ)) + (∑ a ∈ S2, (4 : ℤ)) +
              (∑ a ∈ Sm1, (1 : ℤ)) + ∑ a ∈ Sm4, (16 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h <;> simp [h]
          rw [h1, sum_const, sum_const, sum_const, sum_const]; push_cast; ring
        linarith [hw_n]
      have ha0_S5 : a0 ∈ S5 := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hS5_pos : 1 ≤ S5.card := Finset.card_pos.mpr ⟨a0, ha0_S5⟩
      -- Either (S5=2, Sm4=1) or (S5=1, S2=3)
      by_cases hS5_2 : 2 ≤ S5.card
      · have hSm4_pos : 1 ≤ Sm4.card := by omega
        obtain ⟨a1, ha1⟩ := card_pos.mp (by rw [card_erase_of_mem ha0_S5]; omega : 0 < (S5.erase a0).card)
        obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < Sm4.card)
        have ha0a1 : a0 ≠ a1 := (mem_erase.mp ha1).1.symm
        have ha0b0 : a0 ≠ b0 := fun h => by
          have h1 := (mem_filter.mp hb0).2; rw [← h] at h1; omega
        have ha1b0 : a1 ≠ b0 := fun h => by
          have h1 := (mem_filter.mp hb0).2
          have h2 := (mem_filter.mp (mem_erase.mp ha1).2).2; rw [← h] at h1; omega
        refine ⟨E8Iso.refl ha0a1 ha0b0 ha1b0, ?_⟩
        have hval : (E8Iso.refl ha0a1 ha0b0 ha1b0).fn w b0 = -8 := by
          dsimp only [E8Iso.refl, reflTriple]
          rw [if_pos (Or.inr (Or.inr rfl)), (mem_filter.mp ha0_S5).2,
            (mem_filter.mp (mem_erase.mp ha1).2).2, (mem_filter.mp hb0).2]
          omega
        have hle := Finset.le_sup (f := fun a : Fin 9 => ((E8Iso.refl ha0a1 ha0b0 ha1b0).fn w a).natAbs) (mem_univ b0)
        rw [hval] at hle; omega
      · have hS2_3 : 3 ≤ S2.card := by omega
        obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := pick3 S2 hS2_3
        refine ⟨E8Iso.refl hij hik hjk, ?_⟩
        have hnot : ¬ (a0 = i ∨ a0 = j ∨ a0 = k) := by
          rintro (rfl | rfl | rfl)
          · have := (mem_filter.mp hi).2; omega
          · have := (mem_filter.mp hj).2; omega
          · have := (mem_filter.mp hk).2; omega
        have hval : (E8Iso.refl hij hik hjk).fn w a0 = 7 := by
          dsimp only [E8Iso.refl, reflTriple]
          rw [if_neg hnot, (mem_filter.mp hi).2, (mem_filter.mp hj).2, (mem_filter.mp hk).2]; omega
        have hle := Finset.le_sup (f := fun a : Fin 9 => ((E8Iso.refl hij hik hjk).fn w a).natAbs) (mem_univ a0)
        rw [hval] at hle; omega
    · -- M = 6: w a ∈ {6, 3, 0, -3, -6}, not all even => S6=1, S3=1, S0=4, Sm3=3, Sm6=0
      have hvals : ∀ a : Fin 9, w a = 6 ∨ w a = 3 ∨ w a = 0 ∨ w a = -3 ∨ w a = -6 := fun a => by
        have hmod := hw_e8.2 a a0; have hb := hw_bound a; rw [hw0, hM6] at hmod; omega
      let S6 := univ.filter fun a : Fin 9 => w a = 6
      let S3 := univ.filter fun a : Fin 9 => w a = 3
      let S0 := univ.filter fun a : Fin 9 => w a = 0
      let Sm3 := univ.filter fun a : Fin 9 => w a = -3
      let Sm6 := univ.filter fun a : Fin 9 => w a = -6
      have hcnt : (S6.card : ℤ) + S3.card + S0.card + Sm3.card + Sm6.card = 9 := by
        have : (∑ a : Fin 9, (1 : ℤ)) = (S6.card : ℤ) + S3.card + S0.card + Sm3.card + Sm6.card := by
          have h1 : (∑ a : Fin 9, (1 : ℤ)) = (∑ a ∈ S6, (1 : ℤ)) + (∑ a ∈ S3, (1 : ℤ)) +
              (∑ a ∈ S0, (1 : ℤ)) + (∑ a ∈ Sm3, (1 : ℤ)) + ∑ a ∈ Sm6, (1 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h | h <;> simp [h]
          rw [h1]; simp
        simp at this; omega
      have hsum : 6 * (S6.card : ℤ) + 3 * S3.card - 3 * Sm3.card - 6 * Sm6.card = 0 := by
        have : ∑ a : Fin 9, w a = 6 * (S6.card : ℤ) + 3 * S3.card - 3 * Sm3.card - 6 * Sm6.card := by
          have h1 : ∑ a : Fin 9, w a = (∑ a ∈ S6, (6 : ℤ)) + (∑ a ∈ S3, (3 : ℤ)) +
              (∑ a ∈ S0, (0 : ℤ)) + (∑ a ∈ Sm3, (-3 : ℤ)) + ∑ a ∈ Sm6, (-6 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h | h <;> simp [h]
          rw [h1, sum_const, sum_const, sum_const, sum_const, sum_const]; push_cast; ring
        linarith [hw_e8.1]
      have hsq : 36 * (S6.card : ℤ) + 9 * S3.card + 9 * Sm3.card + 36 * Sm6.card = 72 := by
        have : dot9 w w = 36 * (S6.card : ℤ) + 9 * S3.card + 9 * Sm3.card + 36 * Sm6.card := by
          have h1 : dot9 w w = (∑ a ∈ S6, (36 : ℤ)) + (∑ a ∈ S3, (9 : ℤ)) +
              (∑ a ∈ S0, (0 : ℤ)) + (∑ a ∈ Sm3, (9 : ℤ)) + ∑ a ∈ Sm6, (36 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h | h <;> simp [h]
          rw [h1, sum_const, sum_const, sum_const, sum_const, sum_const]; push_cast; ring
        linarith [hw_n]
      have ha0_S6 : a0 ∈ S6 := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hS6_pos : 1 ≤ S6.card := Finset.card_pos.mpr ⟨a0, ha0_S6⟩
      have hodd_pos : 1 ≤ S3.card + Sm3.card := by
        by_contra h0
        apply hw_odd; intro a
        rcases hvals a with h | h | h | h | h
        · exact ⟨3, by omega⟩
        · exfalso; have haS3 : a ∈ S3 := mem_filter.mpr ⟨mem_univ _, h⟩
          have hcard0 : S3.card = 0 := by omega
          rw [Finset.card_eq_zero.mp hcard0] at haS3; exact notMem_empty a haS3
        · exact ⟨0, by omega⟩
        · exfalso; have haSm3 : a ∈ Sm3 := mem_filter.mpr ⟨mem_univ _, h⟩
          have hcard0 : Sm3.card = 0 := by omega
          rw [Finset.card_eq_zero.mp hcard0] at haSm3; exact notMem_empty a haSm3
        · exact ⟨-3, by omega⟩
      have hS3_pos : 1 ≤ S3.card := by omega
      have hS0_2 : 2 ≤ S0.card := by omega
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < S3.card)
      obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < S0.card)
      obtain ⟨k, hk⟩ := card_pos.mp (by rw [card_erase_of_mem hj]; omega : 0 < (S0.erase j).card)
      have hij : i ≠ j := fun h => by
        have h1 := (mem_filter.mp hi).2; have h2 := (mem_filter.mp hj).2; rw [h] at h1; omega
      have hik : i ≠ k := fun h => by
        have h1 := (mem_filter.mp hi).2; have h2 := (mem_filter.mp (mem_erase.mp hk).2).2; rw [h] at h1; omega
      have hjk : j ≠ k := (mem_erase.mp hk).1.symm
      refine ⟨E8Iso.refl hij hik hjk, ?_⟩
      have hnot : ¬ (a0 = i ∨ a0 = j ∨ a0 = k) := by
        rintro (rfl | rfl | rfl)
        · have := (mem_filter.mp hi).2; omega
        · have := (mem_filter.mp hj).2; omega
        · have := (mem_filter.mp (mem_erase.mp hk).2).2; omega
      have hval : (E8Iso.refl hij hik hjk).fn w a0 = 7 := by
        dsimp only [E8Iso.refl, reflTriple]
        rw [if_neg hnot, (mem_filter.mp hi).2, (mem_filter.mp hj).2,
          (mem_filter.mp (mem_erase.mp hk).2).2]; omega
      have hle := Finset.le_sup (f := fun a : Fin 9 => ((E8Iso.refl hij hik hjk).fn w a).natAbs) (mem_univ a0)
      rw [hval] at hle; omega
    · -- M = 7: w a ∈ {7, 4, 1, -2, -5} => S7=1, S1=3, Sm2=5
      have hvals : ∀ a : Fin 9, w a = 7 ∨ w a = 4 ∨ w a = 1 ∨ w a = -2 ∨ w a = -5 := fun a => by
        have hmod := hw_e8.2 a a0; have hb := hw_bound a; rw [hw0, hM7] at hmod; omega
      let S7 := univ.filter fun a : Fin 9 => w a = 7
      let S4 := univ.filter fun a : Fin 9 => w a = 4
      let S1 := univ.filter fun a : Fin 9 => w a = 1
      let Sm2 := univ.filter fun a : Fin 9 => w a = -2
      let Sm5 := univ.filter fun a : Fin 9 => w a = -5
      have hcnt : (S7.card : ℤ) + S4.card + S1.card + Sm2.card + Sm5.card = 9 := by
        have : (∑ a : Fin 9, (1 : ℤ)) = (S7.card : ℤ) + S4.card + S1.card + Sm2.card + Sm5.card := by
          have h1 : (∑ a : Fin 9, (1 : ℤ)) = (∑ a ∈ S7, (1 : ℤ)) + (∑ a ∈ S4, (1 : ℤ)) +
              (∑ a ∈ S1, (1 : ℤ)) + (∑ a ∈ Sm2, (1 : ℤ)) + ∑ a ∈ Sm5, (1 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h | h <;> simp [h]
          rw [h1]; simp
        simp at this; omega
      have hsum : 7 * (S7.card : ℤ) + 4 * S4.card + S1.card - 2 * Sm2.card - 5 * Sm5.card = 0 := by
        have : ∑ a : Fin 9, w a = 7 * (S7.card : ℤ) + 4 * S4.card + S1.card - 2 * Sm2.card - 5 * Sm5.card := by
          have h1 : ∑ a : Fin 9, w a = (∑ a ∈ S7, (7 : ℤ)) + (∑ a ∈ S4, (4 : ℤ)) +
              (∑ a ∈ S1, (1 : ℤ)) + (∑ a ∈ Sm2, (-2 : ℤ)) + ∑ a ∈ Sm5, (-5 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h | h <;> simp [h]
          rw [h1, sum_const, sum_const, sum_const, sum_const, sum_const]; push_cast; ring
        linarith [hw_e8.1]
      have hsq : 49 * (S7.card : ℤ) + 16 * S4.card + S1.card + 4 * Sm2.card + 25 * Sm5.card = 72 := by
        have : dot9 w w = 49 * (S7.card : ℤ) + 16 * S4.card + S1.card + 4 * Sm2.card + 25 * Sm5.card := by
          have h1 : dot9 w w = (∑ a ∈ S7, (49 : ℤ)) + (∑ a ∈ S4, (16 : ℤ)) +
              (∑ a ∈ S1, (1 : ℤ)) + (∑ a ∈ Sm2, (4 : ℤ)) + ∑ a ∈ Sm5, (25 : ℤ) := by
            rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun a _ => ?_
            rcases hvals a with h | h | h | h | h <;> simp [h]
          rw [h1, sum_const, sum_const, sum_const, sum_const, sum_const]; push_cast; ring
        linarith [hw_n]
      have ha0_S7 : a0 ∈ S7 := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hS7_pos : 1 ≤ S7.card := Finset.card_pos.mpr ⟨a0, ha0_S7⟩
      have hS1_3 : 3 ≤ S1.card := by omega
      obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := pick3 S1 hS1_3
      refine ⟨E8Iso.refl hij hik hjk, ?_⟩
      have hnot : ¬ (a0 = i ∨ a0 = j ∨ a0 = k) := by
        rintro (rfl | rfl | rfl)
        · have := (mem_filter.mp hi).2; omega
        · have := (mem_filter.mp hj).2; omega
        · have := (mem_filter.mp hk).2; omega
      have hval : (E8Iso.refl hij hik hjk).fn w a0 = 8 := by
        dsimp only [E8Iso.refl, reflTriple]
        rw [if_neg hnot, (mem_filter.mp hi).2, (mem_filter.mp hj).2, (mem_filter.mp hk).2]; omega
      have hle := Finset.le_sup (f := fun a : Fin 9 => ((E8Iso.refl hij hik hjk).fn w a).natAbs) (mem_univ a0)
      rw [hval] at hle; omega

/- =========================================================================
   SECTION 2: Positive-definite simply-laced Dynkin graph classification
   ========================================================================= -/

def qform {d : ℕ} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj] (x : Fin d → ℤ) : ℤ :=
  2 * (∑ a : Fin d, x a * x a) - ∑ a : Fin d, ∑ b : Fin d, if H.Adj a b then x a * x b else 0

lemma qform_le_of_nonneg_edges {d : ℕ} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (x : Fin d → ℤ) (hx : ∀ a, 0 ≤ x a) (E : Finset (Fin d × Fin d))
    (hE : ∀ e ∈ E, H.Adj e.1 e.2) :
    qform H x ≤ 2 * (∑ a : Fin d, x a * x a) - ∑ e ∈ E, x e.1 * x e.2 := by
  unfold qform
  have hle : ∑ e ∈ E, x e.1 * x e.2 ≤
      ∑ a : Fin d, ∑ b : Fin d, if H.Adj a b then x a * x b else 0 := by
    rw [← Fintype.sum_prod_type']
    calc ∑ e ∈ E, x e.1 * x e.2
        = ∑ e ∈ E, if H.Adj e.1 e.2 then x e.1 * x e.2 else 0 :=
            sum_congr rfl fun e he => by simp [hE e he]
      _ ≤ ∑ e : Fin d × Fin d, if H.Adj e.1 e.2 then x e.1 * x e.2 else 0 :=
            sum_le_univ_sum_of_nonneg fun e => by split_ifs; exact mul_nonneg (hx _) (hx _); exact le_rfl
  omega

/-- Positive definite `qform` forbids cycles of length `k ≥ 3`. -/
lemma no_cycle_of_posdef {d : ℕ} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hpd : ∀ x : Fin d → ℤ, (∃ a, x a ≠ 0) → 0 < qform H x)
    {k : ℕ} (hk : 3 ≤ k) (v : Fin k → Fin d) (hinj : Function.Injective v)
    (hadj : ∀ r : Fin k, H.Adj (v r) (v ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  classical
  let S : Finset (Fin d) := univ.image v
  let x : Fin d → ℤ := fun a => if a ∈ S then 1 else 0
  have hne : ∃ a, x a ≠ 0 := ⟨v ⟨0, by omega⟩, by simp [x, S]⟩
  have hpos := hpd x hne
  let f1 : Fin k → Fin d × Fin d := fun r => (v r, v ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
  let f2 : Fin k → Fin d × Fin d := fun r => (v ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩, v r)
  let E1 : Finset (Fin d × Fin d) := univ.image f1
  let E2 : Finset (Fin d × Fin d) := univ.image f2
  have hf1_inj : Function.Injective f1 := fun r s h => hinj (congrArg Prod.fst h)
  have hf2_inj : Function.Injective f2 := fun r s h => hinj (congrArg Prod.snd h)
  have hdisj : Disjoint E1 E2 := by
    rw [disjoint_left]
    intro e he1 he2
    obtain ⟨r, _, rfl⟩ := mem_image.mp he1
    obtain ⟨s, _, hs⟩ := mem_image.mp he2
    have h1 := hinj (congrArg Prod.fst hs)
    have h2 := hinj (congrArg Prod.snd hs)
    have h1v := congrArg Fin.val h1
    have h2v := congrArg Fin.val h2
    dsimp only at h1v h2v
    have hr := r.isLt; have hs' := s.isLt
    have hmod : ∀ m : ℕ, m < k → (m + 1) % k = if m + 1 < k then m + 1 else 0 := fun m hm => by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : m + 1 = k := by omega
        rw [this, Nat.mod_self]
    rw [hmod r.val hr] at h2v; rw [hmod s.val hs'] at h1v
    split_ifs at h1v h2v <;> omega
  have hE_adj : ∀ e ∈ E1 ∪ E2, H.Adj e.1 e.2 := by
    intro e he
    rcases mem_union.mp he with h1 | h2
    · obtain ⟨r, _, rfl⟩ := mem_image.mp h1; exact hadj r
    · obtain ⟨r, _, rfl⟩ := mem_image.mp h2; exact (hadj r).symm
  have hle := qform_le_of_nonneg_edges H x (fun a => by dsimp [x]; split_ifs <;> omega) (E1 ∪ E2) hE_adj
  have hsum_x : ∑ a : Fin d, x a * x a = (k : ℤ) := by
    calc ∑ a : Fin d, x a * x a = ∑ a ∈ S, (1 : ℤ) := by
          symm; calc ∑ a ∈ S, (1 : ℤ) = ∑ a ∈ S, x a * x a :=
                sum_congr rfl fun a ha => by simp [x, ha]
            _ = ∑ a : Fin d, x a * x a :=
                sum_subset (subset_univ S) fun a _ ha => by simp [x, ha]
      _ = (S.card : ℤ) := by simp
      _ = (k : ℤ) := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hsum_E : ∑ e ∈ E1 ∪ E2, x e.1 * x e.2 = 2 * (k : ℤ) := by
    calc ∑ e ∈ E1 ∪ E2, x e.1 * x e.2 = ∑ _e ∈ E1 ∪ E2, (1 : ℤ) := by
          refine sum_congr rfl fun e he => ?_
          rcases mem_union.mp he with h1 | h2
          · obtain ⟨r, _, rfl⟩ := mem_image.mp h1
            simp [x, S, f1]
          · obtain ⟨r, _, rfl⟩ := mem_image.mp h2
            simp [x, S, f2]
      _ = ((E1 ∪ E2).card : ℤ) := by simp
      _ = 2 * (k : ℤ) := by
          rw [card_union_of_disjoint hdisj, card_image_of_injective _ hf1_inj,
            card_image_of_injective _ hf2_inj, card_univ, Fintype.card_fin]
          push_cast; ring
  omega

/-- Helper: given `m` distinct vertices `v` and weights `w ≥ 0`, and a list of undirected edges
among `Fin m` that map to edges of `H`, if `2 ∑ w² ≤ 2 ∑_{edges} w_a w_b`, contradiction! -/
lemma forbidden_weighted_subgraph {d m : ℕ} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hpd : ∀ x : Fin d → ℤ, (∃ a, x a ≠ 0) → 0 < qform H x)
    (v : Fin m → Fin d) (hinj : Function.Injective v)
    (w : Fin m → ℤ) (hw_nn : ∀ r, 0 ≤ w r) (hw_ne : ∃ r, w r ≠ 0)
    (edges : Finset (Fin m × Fin m))
    (hedges : ∀ e ∈ edges, H.Adj (v e.1) (v e.2))
    (hzero : 2 * (∑ r : Fin m, w r * w r) ≤ ∑ e ∈ edges, w e.1 * w e.2) : False := by
  classical
  let x : Fin d → ℤ := fun a => ∑ r : Fin m, if v r = a then w r else 0
  have hx_v : ∀ r : Fin m, x (v r) = w r := fun r => by
    dsimp only [x]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; rw [if_neg (fun h => hs (hinj h))]
    · intro h; exact (h (mem_univ r)).elim
  have hx_nn : ∀ a : Fin d, 0 ≤ x a := fun a => sum_nonneg fun r _ => by
    split_ifs; exact hw_nn r; exact le_rfl
  have hx_ne : ∃ a, x a ≠ 0 := by
    obtain ⟨r, hr⟩ := hw_ne; exact ⟨v r, by rw [hx_v r]; exact hr⟩
  let E : Finset (Fin d × Fin d) := edges.image (fun e => (v e.1, v e.2))
  have hE_inj : Set.InjOn (fun e : Fin m × Fin m => (v e.1, v e.2)) (edges : Set _) :=
    fun e1 _ e2 _ h => Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h))
  have hE_adj : ∀ e ∈ E, H.Adj e.1 e.2 := by
    intro e he; obtain ⟨e0, he0, rfl⟩ := mem_image.mp he; exact hedges e0 he0
  have hle := qform_le_of_nonneg_edges H x hx_nn E hE_adj
  have hsum_x : ∑ a : Fin d, x a * x a = ∑ r : Fin m, w r * w r := by
    have hzero_out : ∀ a : Fin d, a ∉ univ.image v → x a = 0 := fun a ha => by
      dsimp only [x]
      exact sum_eq_zero fun r _ => if_neg fun h => ha (mem_image.mpr ⟨r, mem_univ r, h⟩)
    calc ∑ a : Fin d, x a * x a
        = ∑ a ∈ univ.image v, x a * x a := by
            symm; exact sum_subset (subset_univ _) fun a _ ha => by rw [hzero_out a ha]; simp
      _ = ∑ r : Fin m, x (v r) * x (v r) := sum_image fun r _ s _ h => hinj h
      _ = ∑ r : Fin m, w r * w r := sum_congr rfl fun r _ => by rw [hx_v r]
  have hsum_E : ∑ e ∈ E, x e.1 * x e.2 = ∑ e ∈ edges, w e.1 * w e.2 := by
    rw [sum_image hE_inj]
    exact sum_congr rfl fun e _ => by rw [hx_v e.1, hx_v e.2]
  have hpos := hpd x hx_ne
  omega

lemma no_deg_ge_four {d : ℕ} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hpd : ∀ x : Fin d → ℤ, (∃ a, x a ≠ 0) → 0 < qform H x)
    (v : Fin d) : (H.neighborFinset v).card ≤ 3 := by
  by_contra hlt
  have h4 : 4 ≤ (H.neighborFinset v).card := by omega
  obtain ⟨T, hTsub, hT4⟩ := exists_subset_card_eq h4
  let eT := T.equivFinOfCardEq hT4
  let u : Fin 5 → Fin d := fun r =>
    match r with
    | ⟨0, _⟩ => v
    | ⟨1, _⟩ => (eT.symm 0).1
    | ⟨2, _⟩ => (eT.symm 1).1
    | ⟨3, _⟩ => (eT.symm 2).1
    | ⟨4, _⟩ => (eT.symm 3).1
  have hu_adj : ∀ j : Fin 4, H.Adj v (eT.symm j).1 := fun j =>
    (SimpleGraph.mem_neighborFinset H v _).mp (hTsub (eT.symm j).2)
  have hu_ne : ∀ j : Fin 4, v ≠ (eT.symm j).1 := fun j => (hu_adj j).ne
  have heT_ne : ∀ i j : Fin 4, i ≠ j → (eT.symm i).1 ≠ (eT.symm j).1 := fun i j hij h =>
    hij (eT.symm.injective (Subtype.ext h))
  have hinj : Function.Injective u := by
    intro a b hab
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 => exact (hu_ne 0 hab).elim
    | 0, 2 => exact (hu_ne 1 hab).elim
    | 0, 3 => exact (hu_ne 2 hab).elim
    | 0, 4 => exact (hu_ne 3 hab).elim
    | 1, 0 => exact (hu_ne 0 hab.symm).elim
    | 2, 0 => exact (hu_ne 1 hab.symm).elim
    | 3, 0 => exact (hu_ne 2 hab.symm).elim
    | 4, 0 => exact (hu_ne 3 hab.symm).elim
    | 1, 2 => exact (heT_ne 0 1 (by decide) hab).elim
    | 1, 3 => exact (heT_ne 0 2 (by decide) hab).elim
    | 1, 4 => exact (heT_ne 0 3 (by decide) hab).elim
    | 2, 1 => exact (heT_ne 1 0 (by decide) hab).elim
    | 2, 3 => exact (heT_ne 1 2 (by decide) hab).elim
    | 2, 4 => exact (heT_ne 1 3 (by decide) hab).elim
    | 3, 1 => exact (heT_ne 2 0 (by decide) hab).elim
    | 3, 2 => exact (heT_ne 2 1 (by decide) hab).elim
    | 3, 4 => exact (heT_ne 2 3 (by decide) hab).elim
    | 4, 1 => exact (heT_ne 3 0 (by decide) hab).elim
    | 4, 2 => exact (heT_ne 3 1 (by decide) hab).elim
    | 4, 3 => exact (heT_ne 3 2 (by decide) hab).elim
  let w : Fin 5 → ℤ := fun r => if r = 0 then 2 else 1
  let edges : Finset (Fin 5 × Fin 5) :=
    {(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0), (0, 4), (4, 0)}
  exact forbidden_weighted_subgraph H hpd u hinj w (fun r => by dsimp [w]; split_ifs <;> omega)
    ⟨0, by decide⟩ edges (by
      intro e he; simp only [edges, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hu_adj 0
      · exact (hu_adj 0).symm
      · exact hu_adj 1
      · exact (hu_adj 1).symm
      · exact hu_adj 2
      · exact (hu_adj 2).symm
      · exact hu_adj 3
      · exact (hu_adj 3).symm) (by decide)

/-- Helper: simple path extraction from `H.Reachable` with no repeated vertices. -/
lemma exists_simple_path {d : ℕ} (H : SimpleGraph (Fin d)) (u v : Fin d) (h : H.Reachable u v) :
    ∃ (l : List (Fin d)), l ≠ [] ∧ l.head? = some u ∧ l.getLast? = some v ∧
      l.Nodup ∧ l.IsChain H.Adj := by
  obtain ⟨p⟩ := h
  let p' := p.bypass
  refine ⟨p'.support, p'.support_ne_nil, ?_, ?_, p.bypass_isPath.support_nodup, p'.isChain_adj_support⟩
  · rw [List.head?_eq_some_head p'.support_ne_nil, p'.head_support]
  · rw [List.getLast?_eq_some_getLast p'.support_ne_nil, p'.getLast_support]

/-- A connected acyclic graph `H` on `Fin d` (`d ≥ 3`) with positive-definite `qform`
has at most one vertex of degree 3. -/
lemma at_most_one_deg3 {d : ℕ} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (hpd : ∀ x : Fin d → ℤ, (∃ a, x a ≠ 0) → 0 < qform H x)
    {u v : Fin d} (hu : (H.neighborFinset u).card = 3) (hv : (H.neighborFinset v).card = 3) :
    u = v := by
  by_contra huv
  obtain ⟨l, hne, hhead, hlast, hnodup, hchain⟩ := exists_simple_path H u v (hconn.preconnected u v)
  have hlen : 2 ≤ l.length := by
    cases l with
    | nil => exact (hne rfl).elim
    | cons a t =>
      cases t with
      | nil => simp at hhead hlast; exact (huv (hhead.symm.trans hlast)).elim
      | cons b t' => simp
  -- Every vertex in l has no edges to non-adjacent vertices in l (no cycles!)
  have hcyc : ∀ (L : List (Fin d)) (hL : 3 ≤ L.length), L.Nodup → L.IsChain H.Adj →
      ¬ H.Adj (L.getLast (by intro h; simp [h] at hL)) (L.head (by intro h; simp [h] at hL)) := by
    intro L hL hnd hch hadj_end
    let k := L.length
    let f : Fin k → Fin d := fun r => L[r.val]
    have hfinj : Function.Injective f := fun r s h => Fin.ext (by
      exact (List.Nodup.getElem_inj_iff hnd).mp h)
    refine no_cycle_of_posdef H hpd hL f hfinj fun r => ?_
    by_cases hlt : r.val + 1 < k
    · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlt
      have hidx : L[(r.val + 1) % k]'(Nat.mod_lt _ (by omega)) = L[r.val + 1] := by congr 1
      change H.Adj L[r.val] L[(r.val + 1) % k]
      rw [hidx]
      exact (List.isChain_iff_getElem.mp hch) r.val hlt
    · have hlast_r : r.val = k - 1 := by have := r.isLt; omega
      have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
      have h1 : L[r.val] = L.getLast (by intro h; simp [h] at hL) := by
        rw [List.getLast_eq_getElem]; congr 1
      have h2 : L[(r.val + 1) % k]'(Nat.mod_lt _ (by omega)) = L.head (by intro h; simp [h] at hL) := by
        rw [List.head_eq_getElem]; congr 1
      change H.Adj L[r.val] L[(r.val + 1) % k]
      rw [h1, h2]; exact hadj_end
  -- u = l[0] has 2 neighbors a, b outside l[1]; v = l[m-1] has 2 neighbors c, d outside l[m-2]
  let m := l.length
  have hm2 : 2 ≤ m := hlen
  have hl0 : l[0] = u := by
    have := List.head?_eq_getElem? (l := l); rw [hhead, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this.symm
  have hlm : l[m - 1] = v := by
    have := List.getLast?_eq_getElem? (l := l); rw [hlast, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this.symm
  have hne_l1 : l[1] ∈ H.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset, ← hl0]
    exact (List.isChain_iff_getElem.mp hchain) 0 (by omega)
  have hne_lm2 : l[m - 2] ∈ H.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, ← hlm]
    have hidx : l[m - 2 + 1]'(by omega) = l[m - 1] := by congr 1; omega
    rw [← hidx]
    exact ((List.isChain_iff_getElem.mp hchain) (m - 2) (by omega)).symm
  have hcard_u : ((H.neighborFinset u).erase l[1]).card = 2 := by
    rw [card_erase_of_mem hne_l1, hu]
  have hcard_v : ((H.neighborFinset v).erase l[m - 2]).card = 2 := by
    rw [card_erase_of_mem hne_lm2, hv]
  let eu := ((H.neighborFinset u).erase l[1]).equivFinOfCardEq hcard_u
  let ev := ((H.neighborFinset v).erase l[m - 2]).equivFinOfCardEq hcard_v
  let a := (eu.symm 0).1
  let b := (eu.symm 1).1
  let c := (ev.symm 0).1
  let e := (ev.symm 1).1
  have hab : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1) (eu.symm.injective (Subtype.ext h))
  have hce : c ≠ e := fun h => (by decide : (0 : Fin 2) ≠ 1) (ev.symm.injective (Subtype.ext h))
  have hau : H.Adj u a := (SimpleGraph.mem_neighborFinset H u a).mp (mem_erase.mp (eu.symm 0).2).2
  have hbu : H.Adj u b := (SimpleGraph.mem_neighborFinset H u b).mp (mem_erase.mp (eu.symm 1).2).2
  have hcv : H.Adj v c := (SimpleGraph.mem_neighborFinset H v c).mp (mem_erase.mp (ev.symm 0).2).2
  have hev : H.Adj v e := (SimpleGraph.mem_neighborFinset H v e).mp (mem_erase.mp (ev.symm 1).2).2
  have ha_ne1 : a ≠ l[1] := (mem_erase.mp (eu.symm 0).2).1
  have hb_ne1 : b ≠ l[1] := (mem_erase.mp (eu.symm 1).2).1
  have hc_ne2 : c ≠ l[m - 2] := (mem_erase.mp (ev.symm 0).2).1
  have he_ne2 : e ≠ l[m - 2] := (mem_erase.mp (ev.symm 1).2).1
  -- None of a, b lies in l (else forms a cycle with prefix of l!)
  have hnot_in_l_left : ∀ z, H.Adj u z → z ≠ l[1] → z ∉ l := by
    intro z huz hz1 hzl
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hzl
    have hidx_ne0 : idx ≠ 0 := fun h => by subst h; exact huz.ne hl0.symm
    have hidx_ne1 : idx ≠ 1 := fun h => by subst h; exact hz1 rfl
    have hidx2 : 2 ≤ idx := by omega
    let L := l.take (idx + 1)
    have hLlen : L.length = idx + 1 := List.length_take_of_le (by omega)
    have hLnd : L.Nodup := hnodup.sublist (List.take_sublist _ _)
    have hLch : L.IsChain H.Adj := List.IsChain.take hchain _
    have hlastL : L.getLast (by intro h; simp [h] at hLlen) = l[idx] := by
      rw [List.getLast_eq_getElem]; simp [L, hLlen]
    have hheadL : L.head (by intro h; simp [h] at hLlen) = u := by
      rw [List.head_eq_getElem]; simp [L, hl0]
    exact hcyc L (by omega) hLnd hLch (by rw [hlastL, hheadL]; exact huz.symm)
  have hnot_in_l_right : ∀ z, H.Adj v z → z ≠ l[m - 2] → z ∉ l := by
    intro z hvz hz2 hzl
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hzl
    have hidx_nem1 : idx ≠ m - 1 := fun h => by subst h; exact hvz.ne hlm.symm
    have hidx_nem2 : idx ≠ m - 2 := fun h => by subst h; exact hz2 rfl
    let L := l.drop idx
    have hLlen : L.length = m - idx := List.length_drop
    have hLnd : L.Nodup := hnodup.sublist (List.drop_sublist _ _)
    have hLch : L.IsChain H.Adj := List.IsChain.drop hchain _
    have hlastL : L.getLast (by intro h; simp [h] at hLlen; omega) = v := by
      rw [List.getLast_eq_getElem]; simp [L, hLlen, show idx + (m - idx - 1) = m - 1 by omega, hlm]
    have hheadL : L.head (by intro h; simp [h] at hLlen; omega) = l[idx] := by
      rw [List.head_eq_getElem]; simp [L]
    exact hcyc L (by omega) hLnd hLch (by rw [hlastL, hheadL]; exact hvz)
  have ha_not : a ∉ l := hnot_in_l_left a hau ha_ne1
  have hb_not : b ∉ l := hnot_in_l_left b hbu hb_ne1
  have hc_not : c ∉ l := hnot_in_l_right c hcv hc_ne2
  have he_not : e ∉ l := hnot_in_l_right e hev he_ne2
  -- Also {a, b} disjoint from {c, e}: if z is adj to both u and v and z ∉ l, then z :: l is a cycle!
  have hdisj_ends : ∀ z, H.Adj u z → H.Adj v z → z ∉ l → False := by
    intro z huz hvz hzl
    let L := z :: l
    have hLlen : L.length = m + 1 := by simp [L, m]
    have hLnd : L.Nodup := List.nodup_cons.mpr ⟨hzl, hnodup⟩
    have hLch : L.IsChain H.Adj := by
      cases l with
      | nil => exact (hne rfl).elim
      | cons x xs =>
        have hx : x = u := by simpa using hhead
        subst hx
        exact List.isChain_cons_cons.mpr ⟨huz.symm, hchain⟩
    have hlastL : L.getLast (by simp [L]) = v := by
      simp [L, List.getLast_cons hne]
      have := List.getLast?_eq_some_getLast hne; rw [hlast] at this
      exact Option.some.inj this.symm
    exact hcyc L (by omega) hLnd hLch (by rw [hlastL]; simpa [L] using hvz)
  have hac : a ≠ c := fun h => hdisj_ends a hau (h ▸ hcv) ha_not
  have hae : a ≠ e := fun h => hdisj_ends a hau (h ▸ hev) ha_not
  have hbc : b ≠ c := fun h => hdisj_ends b hbu (h ▸ hcv) hb_not
  have hbe : b ≠ e := fun h => hdisj_ends b hbu (h ▸ hev) hb_not
  -- Now construct the weight vector x: 2 on l, 1 on {a, b, c, e}, 0 elsewhere!
  let S_l : Finset (Fin d) := l.toFinset
  let S_end : Finset (Fin d) := {a, b, c, e}
  have hS_l_card : S_l.card = m := List.toFinset_card_of_nodup hnodup
  have hS_end_card : S_end.card = 4 := by
    dsimp only [S_end]
    rw [card_insert_of_notMem (by simp [hab, hac, hae]),
      card_insert_of_notMem (by simp [hbc, hbe]),
      card_insert_of_notMem (by simp [hce]), card_singleton]
  have hdisj_S : Disjoint S_l S_end := by
    rw [disjoint_left]; intro z hz1 hz2
    have hzl : z ∈ l := List.mem_toFinset.mp hz1
    simp only [S_end, mem_insert, mem_singleton] at hz2
    rcases hz2 with rfl | rfl | rfl | rfl
    · exact ha_not hzl
    · exact hb_not hzl
    · exact hc_not hzl
    · exact he_not hzl
  let x : Fin d → ℤ := fun z => if z ∈ S_l then 2 else if z ∈ S_end then 1 else 0
  have hx_l : ∀ z ∈ S_l, x z = 2 := fun z hz => by simp [x, hz]
  have hx_end : ∀ z ∈ S_end, x z = 1 := fun z hz => by
    have hnot : z ∉ S_l := disjoint_right.mp hdisj_S hz
    simp [x, hnot, hz]
  -- Build directed edges E: path edges (2*(m-1) of weight 4) + 8 end edges (weight 2)
  let pe1 : Fin (m - 1) → Fin d × Fin d := fun r => (l[r.val], l[r.val + 1])
  let pe2 : Fin (m - 1) → Fin d × Fin d := fun r => (l[r.val + 1], l[r.val])
  let E_path : Finset (Fin d × Fin d) := univ.image pe1 ∪ univ.image pe2
  let E_end : Finset (Fin d × Fin d) :=
    {(u, a), (a, u), (u, b), (b, u), (v, c), (c, v), (v, e), (e, v)}
  have hpe1_inj : Function.Injective pe1 := fun r s h => Fin.ext (by
    exact (List.Nodup.getElem_inj_iff hnodup).mp (congrArg Prod.fst h))
  have hpe2_inj : Function.Injective pe2 := fun r s h => Fin.ext (by
    exact (List.Nodup.getElem_inj_iff hnodup).mp (congrArg Prod.snd h))
  have hdisj_pe : Disjoint (univ.image pe1) (univ.image pe2) := by
    rw [disjoint_left]; intro p hp1 hp2
    obtain ⟨r, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨s, _, hs⟩ := mem_image.mp hp2
    have h1 := (List.Nodup.getElem_inj_iff hnodup).mp (congrArg Prod.fst hs)
    have h2 := (List.Nodup.getElem_inj_iff hnodup).mp (congrArg Prod.snd hs)
    omega
  have hdisj_E : Disjoint E_path E_end := by
    rw [disjoint_left]; intro p hp1 hp2
    have hmem_both : p.1 ∈ l ∧ p.2 ∈ l := by
      rcases mem_union.mp hp1 with h | h
      · obtain ⟨r, _, rfl⟩ := mem_image.mp h
        exact ⟨List.getElem_mem _, List.getElem_mem _⟩
      · obtain ⟨r, _, rfl⟩ := mem_image.mp h
        exact ⟨List.getElem_mem _, List.getElem_mem _⟩
    simp only [E_end, mem_insert, mem_singleton] at hp2
    rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha_not hmem_both.2
    · exact ha_not hmem_both.1
    · exact hb_not hmem_both.2
    · exact hb_not hmem_both.1
    · exact hc_not hmem_both.2
    · exact hc_not hmem_both.1
    · exact he_not hmem_both.2
    · exact he_not hmem_both.1
  have hE_adj : ∀ p ∈ E_path ∪ E_end, H.Adj p.1 p.2 := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · rcases mem_union.mp hp1 with h | h
      · obtain ⟨r, _, rfl⟩ := mem_image.mp h
        exact (List.isChain_iff_getElem.mp hchain) r.val (by omega)
      · obtain ⟨r, _, rfl⟩ := mem_image.mp h
        exact ((List.isChain_iff_getElem.mp hchain) r.val (by omega)).symm
    · simp only [E_end, mem_insert, mem_singleton] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hau
      · exact hau.symm
      · exact hbu
      · exact hbu.symm
      · exact hcv
      · exact hcv.symm
      · exact hev
      · exact hev.symm
  have hsum_x : ∑ z : Fin d, x z * x z = 4 * (m : ℤ) + 4 := by
    calc ∑ z : Fin d, x z * x z
        = ∑ z ∈ S_l ∪ S_end, x z * x z := by
            symm; exact sum_subset (subset_univ _) fun z _ hz => by
              simp [x, show z ∉ S_l from fun h => hz (mem_union_left _ h),
                show z ∉ S_end from fun h => hz (mem_union_right _ h)]
      _ = (∑ z ∈ S_l, (4 : ℤ)) + ∑ z ∈ S_end, (1 : ℤ) := by
            rw [sum_union hdisj_S]
            congr 1
            · exact sum_congr rfl fun z hz => by rw [hx_l z hz]; norm_num
            · exact sum_congr rfl fun z hz => by rw [hx_end z hz]; norm_num
      _ = 4 * (m : ℤ) + 4 := by
            rw [sum_const, sum_const, hS_l_card, hS_end_card]; push_cast; ring
  have hE_end_card : E_end.card = 8 := by
    have hu_not : u ∉ S_end := fun h => disjoint_left.mp hdisj_S (List.mem_toFinset.mpr (hl0 ▸ List.getElem_mem _)) h
    have hv_not : v ∉ S_end := fun h => disjoint_left.mp hdisj_S (List.mem_toFinset.mpr (hlm ▸ List.getElem_mem _)) h
    have hua : u ≠ a := fun h => hu_not (by simp [S_end, h])
    have hub : u ≠ b := fun h => hu_not (by simp [S_end, h])
    have huc : u ≠ c := fun h => hu_not (by simp [S_end, h])
    have hue : u ≠ e := fun h => hu_not (by simp [S_end, h])
    have hva : v ≠ a := fun h => hv_not (by simp [S_end, h])
    have hvb : v ≠ b := fun h => hv_not (by simp [S_end, h])
    have hvc : v ≠ c := fun h => hv_not (by simp [S_end, h])
    have hve : v ≠ e := fun h => hv_not (by simp [S_end, h])
    dsimp only [E_end]
    have hvu : v ≠ u := Ne.symm huv
    rw [card_insert_of_notMem (by simp [hua, hub, huc, hue, hva, hvb, hvc, hve, huv, hab, hac, hae, hbc, hbe, hce, hua.symm, hub.symm, hva.symm, hvb.symm, hvc.symm, hve.symm, hvu]),
      card_insert_of_notMem (by simp [hua, hub, huc, hue, hva, hvb, hvc, hve, huv, hab, hac, hae, hbc, hbe, hce, hua.symm, hub.symm, hva.symm, hvb.symm, hvc.symm, hve.symm, hvu]),
      card_insert_of_notMem (by simp [hua, hub, huc, hue, hva, hvb, hvc, hve, huv, hab, hac, hae, hbc, hbe, hce, hua.symm, hub.symm, hva.symm, hvb.symm, hvc.symm, hve.symm, hvu]),
      card_insert_of_notMem (by simp [hua, hub, huc, hue, hva, hvb, hvc, hve, huv, hab, hac, hae, hbc, hbe, hce, hua.symm, hub.symm, hva.symm, hvb.symm, hvc.symm, hve.symm, hvu]),
      card_insert_of_notMem (by simp [hua, hub, huc, hue, hva, hvb, hvc, hve, huv, hab, hac, hae, hbc, hbe, hce, hua.symm, hub.symm, hva.symm, hvb.symm, hvc.symm, hve.symm, hvu]),
      card_insert_of_notMem (by simp [hua, hub, huc, hue, hva, hvb, hvc, hve, huv, hab, hac, hae, hbc, hbe, hce, hua.symm, hub.symm, hva.symm, hvb.symm, hvc.symm, hve.symm, hvu]),
      card_insert_of_notMem (by simp [hua, hub, huc, hue, hva, hvb, hvc, hve, huv, hab, hac, hae, hbc, hbe, hce, hua.symm, hub.symm, hva.symm, hvb.symm, hvc.symm, hve.symm, hvu]),
      card_singleton]
  have hsum_E : ∑ p ∈ E_path ∪ E_end, x p.1 * x p.2 = 8 * ((m : ℤ) - 1) + 16 := by
    rw [sum_union hdisj_E]
    have h1 : ∑ p ∈ E_path, x p.1 * x p.2 = 8 * ((m : ℤ) - 1) := by
      calc ∑ p ∈ E_path, x p.1 * x p.2 = ∑ _p ∈ E_path, (4 : ℤ) := by
            refine sum_congr rfl fun p hp => ?_
            rcases mem_union.mp hp with h | h
            · obtain ⟨r, _, rfl⟩ := mem_image.mp h
              rw [hx_l _ (List.mem_toFinset.mpr (List.getElem_mem _)),
                hx_l _ (List.mem_toFinset.mpr (List.getElem_mem _))]; norm_num
            · obtain ⟨r, _, rfl⟩ := mem_image.mp h
              rw [hx_l _ (List.mem_toFinset.mpr (List.getElem_mem _)),
                hx_l _ (List.mem_toFinset.mpr (List.getElem_mem _))]; norm_num
        _ = 4 * (E_path.card : ℤ) := by rw [sum_const]; push_cast; ring
        _ = 8 * ((m : ℤ) - 1) := by
            dsimp only [E_path]
            rw [card_union_of_disjoint hdisj_pe, card_image_of_injective _ hpe1_inj,
              card_image_of_injective _ hpe2_inj, card_univ, Fintype.card_fin]
            have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
            push_cast; rw [hm1]; ring
    have h2 : ∑ p ∈ E_end, x p.1 * x p.2 = 16 := by
      have hu_l : u ∈ S_l := List.mem_toFinset.mpr (hl0 ▸ List.getElem_mem _)
      have hv_l : v ∈ S_l := List.mem_toFinset.mpr (hlm ▸ List.getElem_mem _)
      calc ∑ p ∈ E_end, x p.1 * x p.2 = ∑ _p ∈ E_end, (2 : ℤ) := by
            refine sum_congr rfl fun p hp => ?_
            simp only [E_end, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hx_l u hu_l, hx_end a (by simp [S_end])]; norm_num
            · rw [hx_end a (by simp [S_end]), hx_l u hu_l]; norm_num
            · rw [hx_l u hu_l, hx_end b (by simp [S_end])]; norm_num
            · rw [hx_end b (by simp [S_end]), hx_l u hu_l]; norm_num
            · rw [hx_l v hv_l, hx_end c (by simp [S_end])]; norm_num
            · rw [hx_end c (by simp [S_end]), hx_l v hv_l]; norm_num
            · rw [hx_l v hv_l, hx_end e (by simp [S_end])]; norm_num
            · rw [hx_end e (by simp [S_end]), hx_l v hv_l]; norm_num
        _ = 16 := by rw [sum_const, hE_end_card]; norm_num
    omega
  have hle := qform_le_of_nonneg_edges H x (fun z => by dsimp [x]; split_ifs <;> omega) (E_path ∪ E_end) hE_adj
  have hpos := hpd x ⟨u, by rw [hx_l u (List.mem_toFinset.mpr (hl0 ▸ List.getElem_mem _))]; decide⟩
  omega

/-- Standard A_d, D_d, E_8 adjacency relations on `Fin d`. -/
def pathAdj {d : ℕ} (i j : Fin d) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

instance {d : ℕ} (i j : Fin d) : Decidable (pathAdj i j) := by
  unfold pathAdj; infer_instance

def ddAdj {d : ℕ} (i j : Fin d) : Prop :=
  (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
  (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
  (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val)

instance {d : ℕ} (i j : Fin d) : Decidable (ddAdj i j) := by
  unfold ddAdj; infer_instance

/-- Helper: forbid the (2,2,2) tripod (affine E_6) in a positive-definite graph. -/
lemma no_tripod_222 {d : ℕ} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hpd : ∀ x : Fin d → ℤ, (∃ a, x a ≠ 0) → 0 < qform H x)
    (v : Fin d) (A B C : List (Fin d))
    (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) (hC2 : 2 ≤ C.length)
    (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C)
    (hAnd : A.Nodup) (hBnd : B.Nodup) (hCnd : C.Nodup)
    (hAch : A.IsChain H.Adj) (hBch : B.IsChain H.Adj) (hCch : C.IsChain H.Adj)
    (hdAB : Disjoint A.toFinset B.toFinset) (hdAC : Disjoint A.toFinset C.toFinset)
    (hdBC : Disjoint B.toFinset C.toFinset)
    (hva : H.Adj v A[0]) (hvb : H.Adj v B[0]) (hvc : H.Adj v C[0]) : False := by
  let L7 : List (Fin d) := [v, A[0], A[1], B[0], B[1], C[0], C[1]]
  let u : Fin 7 → Fin d := fun r => L7[r.val]'(by simp [L7])
  have hinj : Function.Injective u := by
    have hnot_v : ∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ C → v ≠ z := fun z hz heq => by
      subst heq; rcases hz with h | h | h; exact hvA h; exact hvB h; exact hvC h
    have hAB_ne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h =>
      disjoint_left.mp hdAB (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
    have hAC_ne : ∀ x ∈ A, ∀ y ∈ C, x ≠ y := fun x hx y hy h =>
      disjoint_left.mp hdAC (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
    have hBC_ne : ∀ x ∈ B, ∀ y ∈ C, x ≠ y := fun x hx y hy h =>
      disjoint_left.mp hdBC (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
    have hA01 : A[0] ≠ A[1] := fun h => by have := (List.Nodup.getElem_inj_iff hAnd).mp h; omega
    have hB01 : B[0] ≠ B[1] := fun h => by have := (List.Nodup.getElem_inj_iff hBnd).mp h; omega
    have hC01 : C[0] ≠ C[1] := fun h => by have := (List.Nodup.getElem_inj_iff hCnd).mp h; omega
    have hL7nd : L7.Nodup := by
      simp only [L7, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hnot_v _ (Or.inl (List.getElem_mem _)), hnot_v _ (Or.inl (List.getElem_mem _)),
        hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))), hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))),
        hnot_v _ (Or.inr (Or.inr (List.getElem_mem _))), hnot_v _ (Or.inr (Or.inr (List.getElem_mem _)))⟩,
        ⟨hA01, hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
        ⟨hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
        ⟨hB01, hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
        ⟨hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
        hC01⟩
    intro r s h; exact Fin.ext ((List.Nodup.getElem_inj_iff hL7nd).mp h)
  let w : Fin 7 → ℤ := ![3, 2, 1, 2, 1, 2, 1]
  let edges : Finset (Fin 7 × Fin 7) :=
    {(0,1),(1,0),(1,2),(2,1),(0,3),(3,0),(3,4),(4,3),(0,5),(5,0),(5,6),(6,5)}
  exact forbidden_weighted_subgraph H hpd u hinj w (by decide) ⟨0, by decide⟩ edges (by
    intro e he; simp only [edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [u, L7] using hva
    · simpa [u, L7] using hva.symm
    · exact (List.isChain_iff_getElem.mp hAch) 0 (by omega)
    · exact ((List.isChain_iff_getElem.mp hAch) 0 (by omega)).symm
    · simpa [u, L7] using hvb
    · simpa [u, L7] using hvb.symm
    · exact (List.isChain_iff_getElem.mp hBch) 0 (by omega)
    · exact ((List.isChain_iff_getElem.mp hBch) 0 (by omega)).symm
    · simpa [u, L7] using hvc
    · simpa [u, L7] using hvc.symm
    · exact (List.isChain_iff_getElem.mp hCch) 0 (by omega)
    · exact ((List.isChain_iff_getElem.mp hCch) 0 (by omega)).symm) (by decide)

/-- Helper: forbid the (1,3,3) tripod (affine E_7) in a positive-definite graph. -/
lemma no_tripod_133 {d : ℕ} (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hpd : ∀ x : Fin d → ℤ, (∃ a, x a ≠ 0) → 0 < qform H x)
    (v : Fin d) (A B C : List (Fin d))
    (hA1 : 1 ≤ A.length) (hB3 : 3 ≤ B.length) (hC3 : 3 ≤ C.length)
    (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C)
    (hBnd : B.Nodup) (hCnd : C.Nodup)
    (hBch : B.IsChain H.Adj) (hCch : C.IsChain H.Adj)
    (hdAB : Disjoint A.toFinset B.toFinset) (hdAC : Disjoint A.toFinset C.toFinset)
    (hdBC : Disjoint B.toFinset C.toFinset)
    (hva : H.Adj v A[0]) (hvb : H.Adj v B[0]) (hvc : H.Adj v C[0]) : False := by
  let L8 : List (Fin d) := [v, A[0], B[0], B[1], B[2], C[0], C[1], C[2]]
  let u : Fin 8 → Fin d := fun r => L8[r.val]'(by simp [L8])
  have hinj : Function.Injective u := by
    have hnot_v : ∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ C → v ≠ z := fun z hz heq => by
      subst heq; rcases hz with h | h | h; exact hvA h; exact hvB h; exact hvC h
    have hAB_ne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h =>
      disjoint_left.mp hdAB (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
    have hAC_ne : ∀ x ∈ A, ∀ y ∈ C, x ≠ y := fun x hx y hy h =>
      disjoint_left.mp hdAC (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
    have hBC_ne : ∀ x ∈ B, ∀ y ∈ C, x ≠ y := fun x hx y hy h =>
      disjoint_left.mp hdBC (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
    have hB_ne : ∀ i j : Fin 3, i ≠ j → B[i.val] ≠ B[j.val] := fun i j hij h =>
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hBnd).mp h))
    have hC_ne : ∀ i j : Fin 3, i ≠ j → C[i.val] ≠ C[j.val] := fun i j hij h =>
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hCnd).mp h))
    have hL8nd : L8.Nodup := by
      simp only [L8, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hnot_v _ (Or.inl (List.getElem_mem _)),
        hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))),
        hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))),
        hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))),
        hnot_v _ (Or.inr (Or.inr (List.getElem_mem _))),
        hnot_v _ (Or.inr (Or.inr (List.getElem_mem _))),
        hnot_v _ (Or.inr (Or.inr (List.getElem_mem _)))⟩,
        ⟨hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
        ⟨hB_ne 0 1 (by decide), hB_ne 0 2 (by decide),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
        ⟨hB_ne 1 2 (by decide),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
        ⟨hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _),
        hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _)⟩,
        ⟨hC_ne 0 1 (by decide), hC_ne 0 2 (by decide)⟩,
        hC_ne 1 2 (by decide)⟩
    intro r s h; exact Fin.ext ((List.Nodup.getElem_inj_iff hL8nd).mp h)
  let w : Fin 8 → ℤ := ![4, 2, 3, 2, 1, 3, 2, 1]
  let edges : Finset (Fin 8 × Fin 8) :=
    {(0,1),(1,0),(0,2),(2,0),(2,3),(3,2),(3,4),(4,3),(0,5),(5,0),(5,6),(6,5),(6,7),(7,6)}
  exact forbidden_weighted_subgraph H hpd u hinj w (by decide) ⟨0, by decide⟩ edges (by
    intro e he; simp only [edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [u, L8] using hva
    · simpa [u, L8] using hva.symm
    · simpa [u, L8] using hvb
    · simpa [u, L8] using hvb.symm
    · exact (List.isChain_iff_getElem.mp hBch) 0 (by omega)
    · exact ((List.isChain_iff_getElem.mp hBch) 0 (by omega)).symm
    · exact (List.isChain_iff_getElem.mp hBch) 1 (by omega)
    · exact ((List.isChain_iff_getElem.mp hBch) 1 (by omega)).symm
    · simpa [u, L8] using hvc
    · simpa [u, L8] using hvc.symm
    · exact (List.isChain_iff_getElem.mp hCch) 0 (by omega)
    · exact ((List.isChain_iff_getElem.mp hCch) 0 (by omega)).symm
    · exact (List.isChain_iff_getElem.mp hCch) 1 (by omega)
    · exact ((List.isChain_iff_getElem.mp hCch) 1 (by omega)).symm) (by decide)

/-- Helper: given a degree-3 vertex `v` with three sorted arms `A, B, C` (`|A|=1`, `|B|∈{1,2}`),
construct the `D_d` or `E_8` graph isomorphism. -/
lemma classify_dynkin_arms {d : ℕ} (hd : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 8)
    (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hno_chord : ∀ (L : List (Fin d)), L.Nodup → L.IsChain H.Adj →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      H.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i)
    (v : Fin d) (A B C : List (Fin d)) (wa wb wc : Fin d)
    (hA1 : A.length = 1) (hB_le2 : B.length ≤ 2) (hAB : A.length ≤ B.length) (hBC : B.length ≤ C.length)
    (hsumABC : 1 + A.length + B.length + C.length = d)
    (hva : H.Adj v wa) (hvb : H.Adj v wb) (hvc : H.Adj v wc)
    (hAne : A ≠ []) (hBne : B ≠ []) (hCne : C ≠ [])
    (hAh : A.head? = some wa) (hBh : B.head? = some wb) (hCh : C.head? = some wc)
    (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C)
    (hAnd : A.Nodup) (hBnd : B.Nodup) (hCnd : C.Nodup)
    (hAch : A.IsChain H.Adj) (hBch : B.IsChain H.Adj) (hCch : C.IsChain H.Adj)
    (hdAB : Disjoint A.toFinset B.toFinset) (hdAC : Disjoint A.toFinset C.toFinset)
    (hdBC : Disjoint B.toFinset C.toFinset)
    (hAcl : ∀ z ∈ A, ∀ y, H.Adj z y → y = v ∨ y ∈ A)
    (hBcl : ∀ z ∈ B, ∀ y, H.Adj z y → y = v ∨ y ∈ B)
    (hCcl : ∀ z ∈ C, ∀ y, H.Adj z y → y = v ∨ y ∈ C)
    (hA0 : A[0]'(by omega) = wa) (hB0 : B[0]'(by omega) = wb) (hC0 : C[0]'(by omega) = wc) :
    (4 ≤ d ∧ ∃ σ : Fin d ≃ Fin d, ∀ i j, H.Adj (σ i) (σ j) ↔ ddAdj i j) ∨
    (∃ h8 : d = 8, ∃ σ : Fin 8 ≃ Fin d, ∀ i j, H.Adj (σ i) (σ j) ↔ e8Adj i j) := by
  have hadj_v_arm : ∀ (L : List (Fin d)) (w : Fin d), L.head? = some w → H.Adj v w →
      v ∉ L → L.Nodup → L.IsChain H.Adj →
      ∀ (i : ℕ) (hi : i < L.length), H.Adj v L[i] ↔ i = 0 := by
    intro L w hLh hvw hvL hLnd hLch i hi
    let L' := v :: L
    have hL'nd : L'.Nodup := List.nodup_cons.mpr ⟨hvL, hLnd⟩
    have hL'ch : L'.IsChain H.Adj := by
      cases L with
      | nil => simp at hLh
      | cons x xs =>
        have hx : x = w := by simpa using hLh
        subst hx; exact List.isChain_cons_cons.mpr ⟨hvw, hLch⟩
    have h := hno_chord L' hL'nd hL'ch 0 (i + 1) (by simp [L']) (by simp [L']; omega)
    simpa [L'] using h
  have hno_cross : ∀ (X Y : List (Fin d)), Disjoint X.toFinset Y.toFinset →
      (∀ x ∈ X, ∀ y, H.Adj x y → y = v ∨ y ∈ X) → v ∉ Y →
      ∀ x ∈ X, ∀ y ∈ Y, ¬ H.Adj x y := by
    intro X Y hdXY hXcl hvY x hx y hy hadj
    rcases hXcl x hx y hadj with rfl | hyX
    · exact hvY hy
    · exact disjoint_left.mp hdXY (List.mem_toFinset.mpr hyX) (List.mem_toFinset.mpr hy)
  have hnot_v : ∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ C → v ≠ z := fun z hz heq => by
    subst heq; rcases hz with h | h | h; exact hvA h; exact hvB h; exact hvC h
  have hAB_ne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h =>
    disjoint_left.mp hdAB (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
  have hAC_ne : ∀ x ∈ A, ∀ y ∈ C, x ≠ y := fun x hx y hy h =>
    disjoint_left.mp hdAC (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
  have hBC_ne : ∀ x ∈ B, ∀ y ∈ C, x ≠ y := fun x hx y hy h =>
    disjoint_left.mp hdBC (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (h ▸ hy))
  by_cases hB1 : B.length = 1
  · left
    have hd4 : 4 ≤ d := by have := List.length_pos_of_ne_nil hCne; omega
    refine ⟨hd4, ?_⟩
    let f : Fin d → Fin d := fun i =>
      if h0 : i.val = 0 then A[0]'(by omega)
      else if h1 : i.val = 1 then B[0]'(by omega)
      else if h2 : i.val = 2 then v
      else C[i.val - 3]'(by omega)
    have hfinj : Function.Injective f := by
      intro i j hij; dsimp only [f] at hij
      split_ifs at hij with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1'' hj2''
      all_goals try (exact Fin.ext (by omega))
      all_goals try (exact (hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij).elim)
      all_goals try (exact (hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij.symm).elim)
      all_goals try (exact (hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij).elim)
      all_goals try (exact (hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij.symm).elim)
      all_goals try (exact (hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij).elim)
      all_goals try (exact (hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij.symm).elim)
      all_goals try (exact (hnot_v _ (Or.inl (List.getElem_mem _)) hij).elim)
      all_goals try (exact (hnot_v _ (Or.inl (List.getElem_mem _)) hij.symm).elim)
      all_goals try (exact (hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))) hij).elim)
      all_goals try (exact (hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))) hij.symm).elim)
      all_goals try (exact (hnot_v _ (Or.inr (Or.inr (List.getElem_mem _))) hij).elim)
      all_goals try (exact (hnot_v _ (Or.inr (Or.inr (List.getElem_mem _))) hij.symm).elim)
      have hidx := (List.Nodup.getElem_inj_iff hCnd).mp hij; exact Fin.ext (by omega)
    let σ : Fin d ≃ Fin d := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
    refine ⟨σ, fun i j => ?_⟩
    change H.Adj (f i) (f j) ↔ ddAdj i j
    dsimp only [f, ddAdj]
    split_ifs with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1'' hj2''
    · simp [H.loopless, hi0, hj0]
    · exact ⟨fun h => (hno_cross A B hdAB hAcl hvB _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · exact ⟨fun _ => Or.inl ⟨hi0, hj2⟩, fun _ => by rw [hA0]; exact hva.symm⟩
    · exact ⟨fun h => (hno_cross A C hdAC hAcl hvC _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · exact ⟨fun h => (hno_cross B A hdAB.symm hBcl hvA _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · simp [H.loopless, hi1, hj1']
    · exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨hi1, hj2'⟩)), fun _ => by rw [hB0]; exact hvb.symm⟩
    · exact ⟨fun h => (hno_cross B C hdBC hBcl hvC _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · exact ⟨fun _ => Or.inr (Or.inl ⟨hi2, hj0''⟩), fun _ => by rw [hA0]; exact hva⟩
    · exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨hi2, hj1''⟩))), fun _ => by rw [hB0]; exact hvb⟩
    · simp [H.loopless, hi2, hj2'']
    · rw [hadj_v_arm C wc hCh hvc hvC hCnd hCch (j.val - 3) (by omega)]; omega
    · exact ⟨fun h => (hno_cross C A hdAC.symm hCcl hvA _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · exact ⟨fun h => (hno_cross C B hdBC.symm hCcl hvB _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · rw [SimpleGraph.adj_comm, hadj_v_arm C wc hCh hvc hvC hCnd hCch (i.val - 3) (by omega)]; omega
    · rw [hno_chord C hCnd hCch (i.val - 3) (j.val - 3) (by omega) (by omega)]; omega
  · right
    have hB2 : B.length = 2 := by omega
    have h8 : d = 8 := by rcases hd with h | h | h | h <;> omega
    have hC4 : C.length = 4 := by omega
    refine ⟨h8, ?_⟩
    let f : Fin 8 → Fin d := fun i =>
      if hB : i.val < 2 then B[1 - i.val]'(by omega)
      else if hv_i : i.val = 2 then v
      else if hC : i.val < 7 then C[i.val - 3]'(by omega)
      else A[0]'(by omega)
    have hfinj : Function.Injective f := by
      intro i j hij; dsimp only [f] at hij
      split_ifs at hij with hiB hjB hjv hjC hiv hjB' hjv' hjC' hiC hjB'' hjv'' hjC''
      all_goals try (exact Fin.ext (by omega))
      all_goals try (have hidx := (List.Nodup.getElem_inj_iff hBnd).mp hij; exact Fin.ext (by omega))
      all_goals try (have hidx := (List.Nodup.getElem_inj_iff hCnd).mp hij; exact Fin.ext (by omega))
      all_goals try (exact (hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij).elim)
      all_goals try (exact (hAB_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij.symm).elim)
      all_goals try (exact (hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij).elim)
      all_goals try (exact (hAC_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij.symm).elim)
      all_goals try (exact (hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij).elim)
      all_goals try (exact (hBC_ne _ (List.getElem_mem _) _ (List.getElem_mem _) hij.symm).elim)
      all_goals try (exact (hnot_v _ (Or.inl (List.getElem_mem _)) hij).elim)
      all_goals try (exact (hnot_v _ (Or.inl (List.getElem_mem _)) hij.symm).elim)
      all_goals try (exact (hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))) hij).elim)
      all_goals try (exact (hnot_v _ (Or.inr (Or.inl (List.getElem_mem _))) hij.symm).elim)
      all_goals try (exact (hnot_v _ (Or.inr (Or.inr (List.getElem_mem _))) hij).elim)
      all_goals try (exact (hnot_v _ (Or.inr (Or.inr (List.getElem_mem _))) hij.symm).elim)
    have hf_bij : Function.Bijective f := by
      refine ⟨hfinj, ?_⟩
      have hcard : (univ.image f).card = Fintype.card (Fin d) := by
        rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin, Fintype.card_fin, h8]
      have huniv : univ.image f = univ := Finset.eq_univ_of_card _ hcard
      intro y; have hy : y ∈ univ.image f := huniv ▸ mem_univ y
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact ⟨x, rfl⟩
    let σ : Fin 8 ≃ Fin d := Equiv.ofBijective f hf_bij
    refine ⟨σ, fun i j => ?_⟩
    change H.Adj (f i) (f j) ↔ e8Adj i j
    dsimp only [f, e8Adj]
    split_ifs with hiB hjB hjv hjC hiv hjB' hjv' hjC' hiC hjB'' hjv'' hjC''
    · rw [hno_chord B hBnd hBch (1 - i.val) (1 - j.val) (by omega) (by omega)]; omega
    · rw [SimpleGraph.adj_comm, hadj_v_arm B wb hBh hvb hvB hBnd hBch (1 - i.val) (by omega)]; omega
    · exact ⟨fun h => (hno_cross B C hdBC hBcl hvC _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · exact ⟨fun h => (hno_cross B A hdAB.symm hBcl hvA _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · rw [hadj_v_arm B wb hBh hvb hvB hBnd hBch (1 - j.val) (by omega)]; omega
    · simp [H.loopless, hiv, hjv']
    · rw [hadj_v_arm C wc hCh hvc hvC hCnd hCch (j.val - 3) (by omega)]; omega
    · exact ⟨fun _ => by omega, fun _ => by rw [hA0]; exact hva⟩
    · exact ⟨fun h => (hno_cross C B hdBC.symm hCcl hvB _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · rw [SimpleGraph.adj_comm, hadj_v_arm C wc hCh hvc hvC hCnd hCch (i.val - 3) (by omega)]; omega
    · rw [hno_chord C hCnd hCch (i.val - 3) (j.val - 3) (by omega) (by omega)]; omega
    · exact ⟨fun h => (hno_cross C A hdAC.symm hCcl hvA _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · exact ⟨fun h => (hno_cross A B hdAB hAcl hvB _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · exact ⟨fun _ => by omega, fun _ => by rw [hA0]; exact hva.symm⟩
    · exact ⟨fun h => (hno_cross A C hdAC hAcl hvC _ (List.getElem_mem _) _ (List.getElem_mem _) h).elim, by omega⟩
    · simp [H.loopless]; omega

/-- Classification of connected positive-definite simply-laced graphs on `d ∈ {3, 4, 5, 8}`. -/
lemma classify_dynkin {d : ℕ} (hd : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 8)
    (H : SimpleGraph (Fin d)) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (hpd : ∀ x : Fin d → ℤ, (∃ a, x a ≠ 0) → 0 < qform H x) :
    (∃ σ : Fin d ≃ Fin d, ∀ i j, H.Adj (σ i) (σ j) ↔ pathAdj i j) ∨
    (4 ≤ d ∧ ∃ σ : Fin d ≃ Fin d, ∀ i j, H.Adj (σ i) (σ j) ↔ ddAdj i j) ∨
    (∃ h8 : d = 8, ∃ σ : Fin 8 ≃ Fin d, ∀ i j, H.Adj (σ i) (σ j) ↔ e8Adj i j) := by
  have hdeg_le3 : ∀ v : Fin d, (H.neighborFinset v).card ≤ 3 := no_deg_ge_four H hpd
  have hno_cyc : ∀ (L : List (Fin d)) (hL : 3 ≤ L.length), L.Nodup → L.IsChain H.Adj →
      ¬ H.Adj (L.getLast (by intro h; simp [h] at hL)) (L.head (by intro h; simp [h] at hL)) := by
    intro L hL hnd hch hadj_end
    let k := L.length
    let f : Fin k → Fin d := fun r => L[r.val]
    have hfinj : Function.Injective f := fun r s h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
    refine no_cycle_of_posdef H hpd hL f hfinj fun r => ?_
    by_cases hlt : r.val + 1 < k
    · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlt
      have hidx : L[(r.val + 1) % k]'(Nat.mod_lt _ (by omega)) = L[r.val + 1] := by congr 1
      change H.Adj L[r.val] L[(r.val + 1) % k]
      rw [hidx]; exact (List.isChain_iff_getElem.mp hch) r.val hlt
    · have hmod : (r.val + 1) % k = 0 := by
        have := r.isLt; rw [show r.val + 1 = k by omega, Nat.mod_self]
      have h1 : L[r.val] = L.getLast (by intro h; simp [h] at hL) := by
        have := r.isLt; rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(r.val + 1) % k]'(Nat.mod_lt _ (by omega)) = L.head (by intro h; simp [h] at hL) := by
        rw [List.head_eq_getElem]; congr 1
      change H.Adj L[r.val] L[(r.val + 1) % k]
      rw [h1, h2]; exact hadj_end
  -- Every chain in H has no chords (non-consecutive vertices are non-adjacent)
  have hno_chord : ∀ (L : List (Fin d)), L.Nodup → L.IsChain H.Adj →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      H.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i := by
    intro L hnd hch i j hi hj
    constructor
    · intro hadj
      by_contra hnot
      have hne : i ≠ j := fun h => hadj.ne (by subst h; rfl)
      have hsub : ∀ a b (hab : a + 2 ≤ b) (hb : b < L.length), H.Adj (L[a]'(by omega)) (L[b]'hb) → False := by
        intro a b hab hb had
        let M := (L.drop a).take (b - a + 1)
        have hMlen : M.length = b - a + 1 := by
          simp [M, List.length_take, List.length_drop]; omega
        have hMnd : M.Nodup := (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
        have hMch : M.IsChain H.Adj := List.IsChain.take (List.IsChain.drop hch a) _
        have hlastM : M.getLast (by intro h; simp [h] at hMlen) = L[b] := by
          rw [List.getLast_eq_getElem]; simp [M, hMlen, show a + (b - a) = b by omega]
        have hheadM : M.head (by intro h; simp [h] at hMlen) = L[a] := by
          rw [List.head_eq_getElem]; simp [M]
        exact hno_cyc M (by omega) hMnd hMch (by rw [hlastM, hheadM]; exact had.symm)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsub i j (by omega) hj hadj
      · exact hsub j i (by omega) hi hadj.symm
    · rintro (rfl | rfl)
      · exact (List.isChain_iff_getElem.mp hch) i hj
      · exact ((List.isChain_iff_getElem.mp hch) j hi).symm
  -- Helper: given a vertex u and a neighbor w, follow the unique degree-≤2 arm starting at w away from u
  have trace_arm : ∀ (u w : Fin d), H.Adj u w →
      (∀ z : Fin d, z ≠ u → (H.neighborFinset z).card ≤ 2) →
      ∃ L : List (Fin d), L ≠ [] ∧ L.head? = some w ∧ u ∉ L ∧ L.Nodup ∧ L.IsChain H.Adj ∧
        ∀ z ∈ L, ∀ y, H.Adj z y → y = u ∨ y ∈ L := by
    intro u w huw hdeg2
    -- Take a longest nodup chain starting with u, w
    let P : Set ℕ := {k : ℕ | ∃ L : List (Fin d), L.length = k ∧ L ≠ [] ∧
      L.head? = some w ∧ u ∉ L ∧ L.Nodup ∧ L.IsChain H.Adj}
    have hPne : P.Nonempty := ⟨1, [w], rfl, by simp, rfl, by simp [huw.ne], by simp, by simp⟩
    have hPbdd : BddAbove P := ⟨d, by
      rintro k ⟨L, rfl, _, _, _, hnd, _⟩
      have := List.toFinset_card_of_nodup hnd
      have hle := Finset.card_le_univ L.toFinset
      simp at hle; omega⟩
    let kmax := sSup P
    have hkmax_mem : kmax ∈ P := Nat.sSup_mem hPne hPbdd
    obtain ⟨L, hLlen, hLne, hLhead, huL, hLnd, hLch⟩ := hkmax_mem
    refine ⟨L, hLne, hLhead, huL, hLnd, hLch, ?_⟩
    intro z hz y hzy
    by_cases hyu : y = u
    · exact Or.inl hyu
    right
    by_contra hyL
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
    -- If idx < L.length - 1, then L[idx] already has 2 neighbors: (u or L[idx-1]) and L[idx+1]!
    by_cases hlast_idx : idx = L.length - 1
    · -- Extend L by appending y: contradicts maximality of kmax!
      let L' := L ++ [y]
      have hL'len : L'.length = kmax + 1 := by simp [L', hLlen]
      have hL'head : L'.head? = some w := by
        cases L with
        | nil => exact (hLne rfl).elim
        | cons a t => simpa [L'] using hLhead
      have huL' : u ∉ L' := by simp [L', huL, Ne.symm hyu]
      have hL'nd : L'.Nodup := List.nodup_append.mpr ⟨hLnd, List.nodup_singleton y,
        fun a ha b hb => by simp at hb; subst hb; intro h; exact hyL (h ▸ ha)⟩
      have hL'ch : L'.IsChain H.Adj := by
        rw [List.isChain_append]
        refine ⟨hLch, List.isChain_singleton y, fun a ha b hb => ?_⟩
        simp at hb; subst hb
        have : a = L[idx] := by
          have := List.getLast?_eq_getElem? (l := L); rw [ha, List.getElem?_eq_getElem (by omega)] at this
          have h1 := Option.some.inj this
          have hidx_eq : L[L.length - 1]'(by omega) = L[idx] := by congr 1; omega
          exact h1.trans hidx_eq
        exact this ▸ hzy
      have hmem : kmax + 1 ∈ P := ⟨L', hL'len, by simp [L'], hL'head, huL', hL'nd, hL'ch⟩
      have hle := le_csSup hPbdd hmem
      omega
    · -- L[idx] has neighbor L[idx+1], neighbor (u if idx=0 else L[idx-1]), AND y (all 3 distinct!)
      have hzu : L[idx] ≠ u := fun h => huL (h ▸ List.getElem_mem _)
      have hdeg := hdeg2 L[idx] hzu
      let prev : Fin d := if h0 : idx = 0 then u else L[idx - 1]
      have hprev_adj : H.Adj L[idx] prev := by
        dsimp only [prev]; split_ifs with h0
        · have : L[idx] = w := by
            subst h0
            have := List.head?_eq_getElem? (l := L); rw [hLhead, List.getElem?_eq_getElem (by omega)] at this
            exact Option.some.inj this.symm
          rw [this]; exact huw.symm
        · have hidx' : L[idx - 1 + 1]'(by omega) = L[idx] := by congr 1; omega
          rw [← hidx']; exact ((List.isChain_iff_getElem.mp hLch) (idx - 1) (by omega)).symm
      have hnext_adj : H.Adj L[idx] L[idx + 1] :=
        (List.isChain_iff_getElem.mp hLch) idx (by omega)
      have hprev_ne_next : prev ≠ L[idx + 1] := by
        dsimp only [prev]; split_ifs with h0
        · exact fun h => huL (h ▸ List.getElem_mem _)
        · intro h; have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      have hprev_ne_y : prev ≠ y := by
        dsimp only [prev]; split_ifs with h0
        · exact Ne.symm hyu
        · exact fun h => hyL (h ▸ List.getElem_mem _)
      have hnext_ne_y : L[idx + 1] ≠ y := fun h => hyL (h ▸ List.getElem_mem _)
      have hsub : ({prev, L[idx + 1], y} : Finset (Fin d)) ⊆ H.neighborFinset L[idx] := by
        intro q hq; simp only [mem_insert, mem_singleton] at hq
        rw [SimpleGraph.mem_neighborFinset]
        rcases hq with rfl | rfl | rfl
        · exact hprev_adj
        · exact hnext_adj
        · exact hzy
      have hcard3 : ({prev, L[idx + 1], y} : Finset (Fin d)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hprev_ne_next, hprev_ne_y]),
          card_insert_of_notMem (by simp [hnext_ne_y]), card_singleton]
      have := (Finset.card_le_card hsub).trans hdeg
      omega
  -- Split on whether there exists a vertex of degree 3!
  by_cases hdeg3 : ∃ v : Fin d, (H.neighborFinset v).card = 3
  · obtain ⟨v, hv3⟩ := hdeg3
    have hdeg2_other : ∀ z : Fin d, z ≠ v → (H.neighborFinset z).card ≤ 2 := fun z hz => by
      have hle := hdeg_le3 z
      have hne3 : (H.neighborFinset z).card ≠ 3 := fun h3 => hz (at_most_one_deg3 H hconn hpd h3 hv3)
      omega
    let ev := (H.neighborFinset v).equivFinOfCardEq hv3
    let w0 := (ev.symm 0).1
    let w1 := (ev.symm 1).1
    let w2 := (ev.symm 2).1
    have hw0 : H.Adj v w0 := (SimpleGraph.mem_neighborFinset H v w0).mp (ev.symm 0).2
    have hw1 : H.Adj v w1 := (SimpleGraph.mem_neighborFinset H v w1).mp (ev.symm 1).2
    have hw2 : H.Adj v w2 := (SimpleGraph.mem_neighborFinset H v w2).mp (ev.symm 2).2
    have hw01 : w0 ≠ w1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (ev.symm.injective (Subtype.ext h))
    have hw02 : w0 ≠ w2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (ev.symm.injective (Subtype.ext h))
    have hw12 : w1 ≠ w2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (ev.symm.injective (Subtype.ext h))
    obtain ⟨L0, hL0ne, hL0h, hv0, hL0nd, hL0ch, hL0cl⟩ := trace_arm v w0 hw0 hdeg2_other
    obtain ⟨L1, hL1ne, hL1h, hv1, hL1nd, hL1ch, hL1cl⟩ := trace_arm v w1 hw1 hdeg2_other
    obtain ⟨L2, hL2ne, hL2h, hv2, hL2nd, hL2ch, hL2cl⟩ := trace_arm v w2 hw2 hdeg2_other
    -- Any two distinct arms are disjoint (otherwise concatenating through v gives a cycle!)
    have arms_disj : ∀ (A B : List (Fin d)) (wa wb : Fin d),
        wa ≠ wb → H.Adj v wa → H.Adj v wb →
        A.head? = some wa → B.head? = some wb →
        v ∉ A → v ∉ B → A.Nodup → B.Nodup → A.IsChain H.Adj → B.IsChain H.Adj →
        ∀ z, z ∈ A → z ∉ B := by
      intro A B wa wb hwab hva hvb hAh hBh hvA hvB hAnd hBnd hAch hBch z hzA hzB
      -- Take minimal index i in A such that A[i] ∈ B
      have hex : ∃ i, ∃ hi : i < A.length, A[i] ∈ B := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hzA; exact ⟨i, hi, hzB⟩
      classical
      let i := Nat.find hex
      have hi_spec := Nat.find_spec hex
      obtain ⟨hi, hAiB⟩ := hi_spec
      have hi_min : ∀ i' < i, ∀ (hi' : i' < A.length), A[i'] ∉ B := fun i' hlt hi' hmem =>
        Nat.find_min hex hlt ⟨hi', hmem⟩
      obtain ⟨j, hj, hBj⟩ := List.mem_iff_getElem.mp hAiB
      -- Cycle: v :: A.take (i + 1) ++ (B.take j).reverse
      -- Check length ≥ 3: v + (i+1) + j; if i=0 and j=0 then wa = A[0] = B[0] = wb, contradiction!
      have hij_pos : 1 ≤ i + j := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        have hA0 : A[0] = wa := by
          have := List.head?_eq_getElem? (l := A); rw [hAh, List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this.symm
        have hB0 : B[0] = wb := by
          have := List.head?_eq_getElem? (l := B); rw [hBh, List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this.symm
        have hAi0 : A[i] = A[0] := by congr 1
        have hBj0 : B[j] = B[0] := by congr 1
        exact hwab (hA0.symm.trans (hAi0.symm.trans (hBj.symm.trans (hBj0.trans hB0))))
      let P1 := A.take (i + 1)
      let P2 := (B.take j).reverse
      let C := v :: (P1 ++ P2)
      have hP1len : P1.length = i + 1 := List.length_take_of_le (by omega)
      have hP2len : P2.length = j := by simp [P2, List.length_take_of_le (show j ≤ B.length by omega)]
      have hClen : C.length = 1 + (i + 1) + j := by simp [C, hP1len, hP2len]; omega
      have hP1nd : P1.Nodup := hAnd.sublist (List.take_sublist _ _)
      have hP2nd : P2.Nodup := List.nodup_reverse.mpr (hBnd.sublist (List.take_sublist _ _))
      have hP1P2_disj : ∀ x ∈ P1, x ∉ P2 := by
        intro x hx1 hx2
        obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hx1
        have ha_lt : a < i + 1 := by omega
        have hxB : P1[a] ∈ B.take j := List.mem_reverse.mp hx2
        have hxA : P1[a] = A[a] := List.getElem_take
        rw [hxA] at hxB
        by_cases hai : a = i
        · subst hai
          obtain ⟨b, hb, hBb⟩ := List.mem_iff_getElem.mp hxB
          have hb_lt : b < j := by rw [List.length_take_of_le (by omega)] at hb; exact hb
          have hBeq : B[b] = B[j] := by rw [hBj, ← hBb]; exact (List.getElem_take).symm
          have := (List.Nodup.getElem_inj_iff hBnd).mp hBeq; omega
        · exact hi_min a (by omega) (by omega) (List.mem_of_mem_take hxB)
      have hCnd : C.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hP1nd, hP2nd, fun x hx y hy hxy => hP1P2_disj x hx (hxy ▸ hy)⟩⟩
        intro hmem; rcases List.mem_append.mp hmem with h1 | h2
        · exact hvA (List.mem_of_mem_take h1)
        · exact hvB (List.mem_of_mem_take (List.mem_reverse.mp h2))
      have hP1ch : P1.IsChain H.Adj := List.IsChain.take hAch _
      have hP2ch : P2.IsChain H.Adj :=
        List.isChain_reverse.mpr ((List.IsChain.take hBch _).imp fun _ _ h => h.symm)
      have hCch : C.IsChain H.Adj := by
        have hP1P2 : (P1 ++ P2).IsChain H.Adj := by
          rw [List.isChain_append]
          refine ⟨hP1ch, hP2ch, fun x hx y hy => ?_⟩
          have hx_eq : x = A[i] := by
            have := List.getLast?_eq_getElem? (l := P1); rw [hx, List.getElem?_eq_getElem (by omega)] at this
            have h1 := Option.some.inj this
            rw [h1]; simp [P1, hP1len]
          have hj_pos : 0 < j := by
            cases hB : B.take j with
            | nil => simp [P2, hB] at hy
            | cons _ _ =>
              have := congrArg List.length hB; rw [List.length_take_of_le (by omega)] at this; simp at this; omega
          have hy_eq : y = B[j - 1] := by
            have := List.head?_eq_getElem? (l := P2); rw [hy, List.getElem?_eq_getElem (by omega)] at this
            have h1 := Option.some.inj this
            rw [h1]; simp [P2, List.getElem_reverse, List.length_take_of_le (show j ≤ B.length by omega)]
          rw [hx_eq, ← hBj, hy_eq]
          have hj1 : B[j - 1 + 1]'(by omega) = B[j] := by congr 1; omega
          rw [← hj1]; exact ((List.isChain_iff_getElem.mp hBch) (j - 1) (by omega)).symm
        have hheadP : (P1 ++ P2).head? = some wa := by
          have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len
          rw [List.head?_append_of_ne_nil _ hP1ne]
          have := List.head?_eq_getElem? (l := P1)
          rw [List.getElem?_eq_getElem (by omega)] at this
          rw [this]; congr 1; simp [P1]
          have hA0 := List.head?_eq_getElem? (l := A); rw [hAh, List.getElem?_eq_getElem (by omega)] at hA0
          exact Option.some.inj hA0.symm
        dsimp only [C]
        cases hPP : P1 ++ P2 with
        | nil => simp [hPP] at hheadP
        | cons x xs =>
          have hx : x = wa := by simpa [hPP] using hheadP
          subst hx; exact List.isChain_cons_cons.mpr ⟨hva, hPP ▸ hP1P2⟩
      have hlast_adj : H.Adj (C.getLast (by simp [C])) (C.head (by simp [C])) := by
        have hheadC : C.head (by simp [C]) = v := rfl
        rw [hheadC]
        by_cases hj0 : j = 0
        · have hP2nil : P2 = [] := by simp [P2, hj0]
          have hlastC : C.getLast (by simp [C]) = A[i] := by
            simp only [C, hP2nil, List.append_nil]
            have hP1ne : P1 ≠ [] := by intro h; simp [h] at hP1len
            rw [List.getLast_cons hP1ne, List.getLast_eq_getElem]; simp [P1, hP1len]
          have hBj0 : B[j] = B[0]'(by omega) := by congr 1
          rw [hlastC, ← hBj, hBj0]
          have hB0 := List.head?_eq_getElem? (l := B); rw [hBh, List.getElem?_eq_getElem (by omega)] at hB0
          rw [Option.some.inj hB0.symm]; exact hvb.symm
        · have hP2ne : P2 ≠ [] := by intro h; simp [h] at hP2len; omega
          have hlastC : C.getLast (by simp [C]) = wb := by
            simp only [C, List.getLast_cons (List.append_ne_nil_of_right_ne_nil P1 hP2ne),
              List.getLast_append_of_ne_nil _ hP2ne]
            rw [List.getLast_eq_getElem]; simp [P2, List.getElem_reverse, hP2len]
            have h0 : min j B.length - 1 - (j - 1) = 0 := by omega
            have hidx0 : B[min j B.length - 1 - (j - 1)]'(by omega) = B[0]'(by omega) := by congr 1
            rw [hidx0]
            have hB0 := List.head?_eq_getElem? (l := B); rw [hBh, List.getElem?_eq_getElem (by omega)] at hB0
            exact Option.some.inj hB0.symm
          rw [hlastC]; exact hvb.symm
      exact hno_cyc C (by omega) hCnd hCch hlast_adj
    -- The union {v} ∪ L0 ∪ L1 ∪ L2 is closed under H.Adj, hence equals univ (by connectedness)!
    let U : Finset (Fin d) := insert v (L0.toFinset ∪ L1.toFinset ∪ L2.toFinset)
    have hU_closed : ∀ x ∈ U, ∀ y, H.Adj x y → y ∈ U := by
      intro x hx y hxy
      simp only [U, mem_insert, mem_union, List.mem_toFinset] at hx ⊢
      rcases hx with hxv | ((h0 | h1) | h2)
      · rw [hxv] at hxy
        have hy_mem : y ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v y).mpr hxy
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, ev ⟨y, hy_mem⟩ = k := ⟨_, rfl⟩
        have hy_eq : y = (ev.symm k).1 := by rw [← hk]; simp
        fin_cases k
        · right; left; left; rw [hy_eq]; exact List.mem_of_head? hL0h
        · right; left; right; rw [hy_eq]; exact List.mem_of_head? hL1h
        · right; right; rw [hy_eq]; exact List.mem_of_head? hL2h
      · rcases hL0cl x h0 y hxy with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl (Or.inl h))
      · rcases hL1cl x h1 y hxy with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl (Or.inr h))
      · rcases hL2cl x h2 y hxy with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr h)
    have hU_univ : U = univ := by
      ext z; simp only [mem_univ, iff_true]
      obtain ⟨p⟩ := hconn.preconnected v z
      have hwalk : ∀ {a b : Fin d}, H.Walk a b → a ∈ U → b ∈ U := by
        intro a b p; induction p with
        | nil => exact id
        | @cons a b c hab _ ih => intro ha; exact ih (hU_closed a ha b hab)
      exact hwalk p (mem_insert_self v _)
    have hdisj01 : Disjoint L0.toFinset L1.toFinset := disjoint_left.mpr fun z h0 h1 =>
      arms_disj L0 L1 w0 w1 hw01 hw0 hw1 hL0h hL1h hv0 hv1 hL0nd hL1nd hL0ch hL1ch z
        (List.mem_toFinset.mp h0) (List.mem_toFinset.mp h1)
    have hdisj02 : Disjoint L0.toFinset L2.toFinset := disjoint_left.mpr fun z h0 h2 =>
      arms_disj L0 L2 w0 w2 hw02 hw0 hw2 hL0h hL2h hv0 hv2 hL0nd hL2nd hL0ch hL2ch z
        (List.mem_toFinset.mp h0) (List.mem_toFinset.mp h2)
    have hdisj12 : Disjoint L1.toFinset L2.toFinset := disjoint_left.mpr fun z h1 h2 =>
      arms_disj L1 L2 w1 w2 hw12 hw1 hw2 hL1h hL2h hv1 hv2 hL1nd hL2nd hL1ch hL2ch z
        (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    have hsum_len : 1 + L0.length + L1.length + L2.length = d := by
      have hc : U.card = d := by rw [hU_univ, card_univ, Fintype.card_fin]
      dsimp only [U] at hc
      rw [card_insert_of_notMem (by simp [hv0, hv1, hv2]),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
        card_union_of_disjoint hdisj01,
        List.toFinset_card_of_nodup hL0nd, List.toFinset_card_of_nodup hL1nd,
        List.toFinset_card_of_nodup hL2nd] at hc
      omega
    -- No edges between distinct arms (would contradict hL0cl/hL1cl/hL2cl!)
    -- Sort the 3 arms (A, B, C) by length: A.length ≤ B.length ≤ C.length!
    have hsort : ∃ (A B C : List (Fin d)) (wa wb wc : Fin d),
        A.length ≤ B.length ∧ B.length ≤ C.length ∧
        1 + A.length + B.length + C.length = d ∧
        H.Adj v wa ∧ H.Adj v wb ∧ H.Adj v wc ∧
        A ≠ [] ∧ B ≠ [] ∧ C ≠ [] ∧
        A.head? = some wa ∧ B.head? = some wb ∧ C.head? = some wc ∧
        v ∉ A ∧ v ∉ B ∧ v ∉ C ∧
        A.Nodup ∧ B.Nodup ∧ C.Nodup ∧
        A.IsChain H.Adj ∧ B.IsChain H.Adj ∧ C.IsChain H.Adj ∧
        Disjoint A.toFinset B.toFinset ∧ Disjoint A.toFinset C.toFinset ∧ Disjoint B.toFinset C.toFinset ∧
        (∀ x ∈ A, ∀ y, H.Adj x y → y = v ∨ y ∈ A) ∧
        (∀ x ∈ B, ∀ y, H.Adj x y → y = v ∨ y ∈ B) ∧
        (∀ x ∈ C, ∀ y, H.Adj x y → y = v ∨ y ∈ C) := by
      -- Sort the 3 tuples by length (6 cases!)
      by_cases h01 : L0.length ≤ L1.length
      · by_cases h12 : L1.length ≤ L2.length
        · exact ⟨L0, L1, L2, w0, w1, w2, h01, h12, hsum_len, hw0, hw1, hw2, hL0ne, hL1ne, hL2ne,
            hL0h, hL1h, hL2h, hv0, hv1, hv2, hL0nd, hL1nd, hL2nd, hL0ch, hL1ch, hL2ch,
            hdisj01, hdisj02, hdisj12, hL0cl, hL1cl, hL2cl⟩
        · by_cases h02 : L0.length ≤ L2.length
          · exact ⟨L0, L2, L1, w0, w2, w1, h02, by omega, by omega, hw0, hw2, hw1, hL0ne, hL2ne, hL1ne,
              hL0h, hL2h, hL1h, hv0, hv2, hv1, hL0nd, hL2nd, hL1nd, hL0ch, hL2ch, hL1ch,
              hdisj02, hdisj01, hdisj12.symm, hL0cl, hL2cl, hL1cl⟩
          · exact ⟨L2, L0, L1, w2, w0, w1, by omega, h01, by omega, hw2, hw0, hw1, hL2ne, hL0ne, hL1ne,
              hL2h, hL0h, hL1h, hv2, hv0, hv1, hL2nd, hL0nd, hL1nd, hL2ch, hL0ch, hL1ch,
              hdisj02.symm, hdisj12.symm, hdisj01, hL2cl, hL0cl, hL1cl⟩
      · by_cases h02 : L0.length ≤ L2.length
        · exact ⟨L1, L0, L2, w1, w0, w2, by omega, h02, by omega, hw1, hw0, hw2, hL1ne, hL0ne, hL2ne,
            hL1h, hL0h, hL2h, hv1, hv0, hv2, hL1nd, hL0nd, hL2nd, hL1ch, hL0ch, hL2ch,
            hdisj01.symm, hdisj12, hdisj02, hL1cl, hL0cl, hL2cl⟩
        · by_cases h12 : L1.length ≤ L2.length
          · exact ⟨L1, L2, L0, w1, w2, w0, h12, by omega, by omega, hw1, hw2, hw0, hL1ne, hL2ne, hL0ne,
              hL1h, hL2h, hL0h, hv1, hv2, hv0, hL1nd, hL2nd, hL0nd, hL1ch, hL2ch, hL0ch,
              hdisj12, hdisj01.symm, hdisj02.symm, hL1cl, hL2cl, hL0cl⟩
          · exact ⟨L2, L1, L0, w2, w1, w0, by omega, by omega, by omega, hw2, hw1, hw0, hL2ne, hL1ne, hL0ne,
              hL2h, hL1h, hL0h, hv2, hv1, hv0, hL2nd, hL1nd, hL0nd, hL2ch, hL1ch, hL0ch,
              hdisj12.symm, hdisj02.symm, hdisj01.symm, hL2cl, hL1cl, hL0cl⟩
    obtain ⟨A, B, C, wa, wb, wc, hAB, hBC, hsumABC, hva, hvb, hvc, hAne, hBne, hCne,
      hAh, hBh, hCh, hvA, hvB, hvC, hAnd, hBnd, hCnd, hAch, hBch, hCch,
      hdAB, hdAC, hdBC, hAcl, hBcl, hCcl⟩ := hsort
    have hApos : 1 ≤ A.length := List.length_pos_of_ne_nil hAne
    have hA0 : A[0] = wa := by
      have := List.head?_eq_getElem? (l := A); rw [hAh, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hB0 : B[0] = wb := by
      have := List.head?_eq_getElem? (l := B); rw [hBh, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hC0 : C[0] = wc := by
      have := List.head?_eq_getElem? (l := C); rw [hCh, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    -- Rule out A.length ≥ 2 ((2,2,2) tripod!)
    have hA1 : A.length = 1 := by
      by_contra hne1
      exact no_tripod_222 H hpd v A B C (by omega) (by omega) (by omega)
        hvA hvB hvC hAnd hBnd hCnd hAch hBch hCch hdAB hdAC hdBC
        (hA0 ▸ hva) (hB0 ▸ hvb) (hC0 ▸ hvc)
    -- Rule out B.length ≥ 3 ((1,3,3) tripod!)
    have hB_le2 : B.length ≤ 2 := by
      by_contra hgt
      exact no_tripod_133 H hpd v A B C (by omega) (by omega) (by omega)
        hvA hvB hvC hBnd hCnd hBch hCch hdAB hdAC hdBC
        (hA0 ▸ hva) (hB0 ▸ hvb) (hC0 ▸ hvc)
    exact Or.inr (classify_dynkin_arms hd H hno_chord v A B C wa wb wc
      hA1 hB_le2 hAB hBC hsumABC hva hvb hvc hAne hBne hCne
      hAh hBh hCh hvA hvB hvC hAnd hBnd hCnd hAch hBch hCch
      hdAB hdAC hdBC hAcl hBcl hCcl hA0 hB0 hC0)
  · -- No vertex of degree 3 => every vertex has degree ≤ 2 => A_d (path)!
    left
    push Not at hdeg3
    have hdeg2 : ∀ v : Fin d, (H.neighborFinset v).card ≤ 2 := fun v => by
      have := hdeg_le3 v; have := hdeg3 v; omega
    -- Take a longest nodup chain L in H; since every vertex has deg ≤ 2 and H is connected, L.length = d!
    let P : Set ℕ := {k : ℕ | ∃ L : List (Fin d), L.length = k ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain H.Adj}
    have hPne : P.Nonempty := ⟨1, [⟨0, by rcases hd with h|h|h|h <;> omega⟩], rfl, by simp, by simp, by simp⟩
    have hPbdd : BddAbove P := ⟨d, by
      rintro k ⟨L, rfl, _, hnd, _⟩
      have := List.toFinset_card_of_nodup hnd
      have hle := Finset.card_le_univ L.toFinset; simp at hle; omega⟩
    obtain ⟨L, hLlen, hLne, hLnd, hLch⟩ := Nat.sSup_mem hPne hPbdd
    -- Show L.toFinset is closed under H.Adj
    have hLcl : ∀ x ∈ L.toFinset, ∀ y, H.Adj x y → y ∈ L.toFinset := by
      intro x hx y hxy
      by_contra hy
      have hxl : x ∈ L := List.mem_toFinset.mp hx
      have hyl : y ∉ L := fun h => hy (List.mem_toFinset.mpr h)
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hxl
      by_cases h0 : idx = 0
      · -- Prepend y: contradicts maximality!
        let L' := y :: L
        have hL'ch : L'.IsChain H.Adj := by
          cases L with
          | nil => exact (hLne rfl).elim
          | cons a t =>
            have ha : a = (a :: t)[idx] := by subst h0; rfl
            exact List.isChain_cons_cons.mpr ⟨ha ▸ hxy.symm, hLch⟩
        have hmem : L.length + 1 ∈ P := ⟨L', by simp [L'], by simp [L'],
          List.nodup_cons.mpr ⟨hyl, hLnd⟩, hL'ch⟩
        have hle := le_csSup hPbdd hmem; omega
      · by_cases hlast : idx = L.length - 1
        · -- Append y: contradicts maximality!
          let L' := L ++ [y]
          have hL'nd : L'.Nodup := List.nodup_append.mpr ⟨hLnd, List.nodup_singleton y,
            fun a ha b hb => by simp at hb; subst hb; intro h; exact hyl (h ▸ ha)⟩
          have hL'ch : L'.IsChain H.Adj := by
            rw [List.isChain_append]
            refine ⟨hLch, List.isChain_singleton y, fun a ha b hb => ?_⟩
            simp at hb; subst hb
            have : a = L[idx] := by
              have := List.getLast?_eq_getElem? (l := L); rw [ha, List.getElem?_eq_getElem (by omega)] at this
              have hidx_eq : L[L.length - 1]'(by omega) = L[idx] := by congr 1; omega
              exact (Option.some.inj this).trans hidx_eq
            exact this ▸ hxy
          have hmem : L.length + 1 ∈ P := ⟨L', by simp [L'], by simp [L'], hL'nd, hL'ch⟩
          have hle := le_csSup hPbdd hmem; omega
        · -- Interior vertex L[idx] has 3 distinct neighbors: L[idx-1], L[idx+1], y!
          have h1 : H.Adj L[idx] L[idx - 1] := by
            have hidx' : L[idx - 1 + 1]'(by omega) = L[idx] := by congr 1; omega
            rw [← hidx']; exact ((List.isChain_iff_getElem.mp hLch) (idx - 1) (by omega)).symm
          have h2 : H.Adj L[idx] L[idx + 1] := (List.isChain_iff_getElem.mp hLch) idx (by omega)
          have hne12 : L[idx - 1] ≠ L[idx + 1] := fun h => by
            have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
          have hne1y : L[idx - 1] ≠ y := fun h => hyl (h ▸ List.getElem_mem _)
          have hne2y : L[idx + 1] ≠ y := fun h => hyl (h ▸ List.getElem_mem _)
          have hsub : ({L[idx - 1], L[idx + 1], y} : Finset (Fin d)) ⊆ H.neighborFinset L[idx] := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rw [SimpleGraph.mem_neighborFinset]
            rcases hq with rfl | rfl | rfl; exact h1; exact h2; exact hxy
          have hcard3 : ({L[idx - 1], L[idx + 1], y} : Finset (Fin d)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hne12, hne1y]),
              card_insert_of_notMem (by simp [hne2y]), card_singleton]
          have := (Finset.card_le_card hsub).trans (hdeg2 L[idx])
          omega
    have hLuniv : L.toFinset = univ := by
      ext z; simp only [mem_univ, iff_true]
      obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ L.toFinset :=
        ⟨L.head hLne, List.mem_toFinset.mpr (List.head_mem hLne)⟩
      obtain ⟨p⟩ := hconn.preconnected x0 z
      have hwalk : ∀ {a b : Fin d}, H.Walk a b → a ∈ L.toFinset → b ∈ L.toFinset := by
        intro a b p; induction p with
        | nil => exact id
        | @cons a b c hab _ ih => intro ha; exact ih (hLcl a ha b hab)
      exact hwalk p hx0
    have hLd : L.length = d := by
      have := List.toFinset_card_of_nodup hLnd; rw [hLuniv, card_univ, Fintype.card_fin] at this; exact this.symm
    let f : Fin d → Fin d := fun i => L[i.val]'(by omega)
    have hfinj : Function.Injective f := fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp h)
    let σ : Fin d ≃ Fin d := Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
    exact ⟨σ, fun i j => hno_chord L hLnd hLch i.val j.val (by omega) (by omega)⟩

/- =========================================================================
   SECTION 3: Frame geometry, root-lattice components, and E₈ identification
   ========================================================================= -/

def ip48 (u v : Fin 48 → ℚ) : ℚ := (∑ k : Fin 48, u k * v k) / 12

lemma ip48_comm (u v : Fin 48 → ℚ) : ip48 u v = ip48 v u := by
  unfold ip48; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _

lemma ip48_add_left (u₁ u₂ v : Fin 48 → ℚ) : ip48 (u₁ + u₂) v = ip48 u₁ v + ip48 u₂ v := by
  unfold ip48; simp only [Pi.add_apply, add_mul, sum_add_distrib, add_div]

lemma ip48_add_right (u v₁ v₂ : Fin 48 → ℚ) : ip48 u (v₁ + v₂) = ip48 u v₁ + ip48 u v₂ := by
  rw [ip48_comm, ip48_add_left, ip48_comm u v₁, ip48_comm u v₂]

lemma ip48_sub_left (u₁ u₂ v : Fin 48 → ℚ) : ip48 (u₁ - u₂) v = ip48 u₁ v - ip48 u₂ v := by
  unfold ip48; simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, sub_div]

lemma ip48_smul_left (c : ℚ) (u v : Fin 48 → ℚ) : ip48 (c • u) v = c * ip48 u v := by
  unfold ip48; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_div_assoc]

lemma ip48_smul_right (c : ℚ) (u v : Fin 48 → ℚ) : ip48 u (c • v) = c * ip48 u v := by
  rw [ip48_comm, ip48_smul_left, ip48_comm]

lemma ip48_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 48 → ℚ) (v : Fin 48 → ℚ) :
    ip48 (∑ i ∈ s, f i) v = ∑ i ∈ s, ip48 (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip48]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, ip48_add_left, ih]

lemma ip48_sum_right {ι : Type*} (s : Finset ι) (u : Fin 48 → ℚ) (f : ι → Fin 48 → ℚ) :
    ip48 u (∑ i ∈ s, f i) = ∑ i ∈ s, ip48 u (f i) := by
  rw [ip48_comm, ip48_sum_left]
  exact sum_congr rfl fun _ _ => ip48_comm _ _

lemma ip48_self_nonneg (u : Fin 48 → ℚ) : 0 ≤ ip48 u u := by
  unfold ip48
  exact div_nonneg (sum_nonneg fun k _ => mul_self_nonneg (u k)) (by norm_num)

lemma ip48_self_eq_zero {u : Fin 48 → ℚ} : ip48 u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hsum : ∑ k : Fin 48, u k * u k = 0 := by unfold ip48 at h; linarith
    ext k
    have hle : u k * u k ≤ 0 := hsum ▸ single_le_sum (fun j _ => mul_self_nonneg (u j)) (mem_univ k)
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  · rintro rfl; simp [ip48]

/-- Gram–Schmidt orthogonalization of a linearly independent tuple over `ℚ` w.r.t. `ip48`. -/
lemma exists_orth_basis {d : ℕ} (b : Fin d → (Fin 48 → ℚ)) (hli : LinearIndependent ℚ b) :
    ∃ e : Fin d → (Fin 48 → ℚ),
      (∀ r, e r ∈ Submodule.span ℚ (Set.range b)) ∧
      (∀ r, e r ≠ 0) ∧
      (∀ r s, r ≠ s → ip48 (e r) (e s) = 0) ∧
      Submodule.span ℚ (Set.range e) = Submodule.span ℚ (Set.range b) := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, ?_⟩
    simp [Set.range_eq_empty]
  | succ d ih =>
    let b' : Fin d → (Fin 48 → ℚ) := fun r => b r.castSucc
    have hli' : LinearIndependent ℚ b' := hli.comp Fin.castSucc (Fin.castSucc_injective d)
    obtain ⟨e', he'mem, he'ne, he'orth, he'span⟩ := ih b' hli'
    let blast := b (Fin.last d)
    let elast : Fin 48 → ℚ :=
      blast - ∑ r : Fin d, (ip48 blast (e' r) / ip48 (e' r) (e' r)) • e' r
    have helast_ne : elast ≠ 0 := by
      intro h0
      have hmem : blast ∈ Submodule.span ℚ (Set.range b') := by
        rw [← he'span]
        have heq : blast = ∑ r : Fin d, (ip48 blast (e' r) / ip48 (e' r) (e' r)) • e' r :=
          sub_eq_zero.mp h0
        rw [heq]
        exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      have hnot := hli.notMem_span_image (s := Set.range Fin.castSucc) (x := Fin.last d)
        (by rintro ⟨r, hr⟩; exact (Fin.castSucc_lt_last r).ne hr)
      have hrange : b '' Set.range Fin.castSucc = Set.range b' := by
        ext y; simp only [Set.mem_image, Set.mem_range, b']
        constructor
        · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, rfl⟩
        · rintro ⟨r, rfl⟩; exact ⟨_, ⟨r, rfl⟩, rfl⟩
      rw [hrange] at hnot
      exact hnot hmem
    have helast_orth : ∀ r : Fin d, ip48 elast (e' r) = 0 := by
      intro r
      dsimp only [elast]
      rw [ip48_sub_left, ip48_sum_left]
      rw [Finset.sum_eq_single r]
      · rw [ip48_smul_left]
        have hne0 : ip48 (e' r) (e' r) ≠ 0 := fun h => he'ne r (ip48_self_eq_zero.mp h)
        field_simp [hne0]; ring
      · intro s _ hsr; rw [ip48_smul_left, he'orth s r hsr, mul_zero]
      · intro h; exact (h (mem_univ r)).elim
    let e : Fin (d + 1) → (Fin 48 → ℚ) := Fin.snoc e' elast
    have hsub_b : Set.range b' ⊆ Set.range b := by rintro _ ⟨r, rfl⟩; exact ⟨r.castSucc, rfl⟩
    have he_mem : ∀ r : Fin (d + 1), e r ∈ Submodule.span ℚ (Set.range b) := by
      refine Fin.lastCases ?_ fun r => ?_
      · simp only [e, Fin.snoc_last]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last d, rfl⟩) ?_
        exact Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (Submodule.span_mono hsub_b (he'mem s))
      · simp only [e, Fin.snoc_castSucc]
        exact Submodule.span_mono hsub_b (he'mem r)
    refine ⟨e, he_mem, ?_, ?_, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
    · refine Fin.lastCases (by simpa [e] using helast_ne) fun r => by simpa [e] using he'ne r
    · intro r s hrs
      refine Fin.lastCases (motive := fun r => r ≠ s → ip48 (e r) (e s) = 0) ?_ (fun r => ?_) r hrs
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun s _ => ?_) s
        simpa [e] using helast_orth s
      · refine Fin.lastCases (fun _ => ?_) (fun s hrs' => ?_) s
        · rw [ip48_comm]; simpa [e] using helast_orth r
        · have hne : r ≠ s := fun h => hrs' (congrArg Fin.castSucc h)
          simpa [e] using he'orth r s hne
    · rintro _ ⟨r, rfl⟩; exact he_mem r
    · rintro _ ⟨r, rfl⟩
      refine Fin.lastCases ?_ (fun r => ?_) r
      · have h1 : blast = elast + ∑ s : Fin d, (ip48 blast (e' s) / ip48 (e' s) (e' s)) • e' s := by
          dsimp only [elast]; abel
        change blast ∈ Submodule.span ℚ (Set.range e)
        rw [h1]
        refine Submodule.add_mem _ (Submodule.subset_span ⟨Fin.last d, by simp [e]⟩) ?_
        exact Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.castSucc, by simp [e]⟩)
      · have hmem : b r.castSucc ∈ Submodule.span ℚ (Set.range e') := by
          rw [he'span]; exact Submodule.subset_span ⟨r, rfl⟩
        exact Submodule.span_mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.castSucc, by simp [e]⟩) hmem

/-- Avoiding finitely many proper hyperplanes in `Fin 48 → ℚ`. -/
lemma exists_hyperplane_avoid (S : Finset (Fin 48 → ℚ)) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ w : Fin 48 → ℚ, ∀ v ∈ S, ip48 w v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v0 S hv0 ih =>
    obtain ⟨w, hw⟩ := ih (fun v hv => hS v (mem_insert_of_mem hv))
    by_cases hv0w : ip48 w v0 ≠ 0
    · refine ⟨w, fun v hv => ?_⟩
      rcases mem_insert.mp hv with rfl | hv'
      · exact hv0w
      · exact hw v hv'
    · push Not at hv0w
      -- Pick t : ℚ > 0 avoiding the finitely many bad values -ip48 w v / ip48 v0 v for v ∈ S
      let bad : Finset ℚ := insert 0 (S.image fun v => -(ip48 w v) / ip48 v0 v)
      let t : ℚ := bad.max' (insert_nonempty _ _) + 1
      have ht : t ∉ bad := fun h => by
        have hle := Finset.le_max' bad t h
        dsimp only [t] at hle; linarith
      have ht0 : t ≠ 0 := fun h => ht (h ▸ mem_insert_self 0 _)
      refine ⟨w + t • v0, fun v hv => ?_⟩
      rw [ip48_add_left, ip48_smul_left]
      rcases mem_insert.mp hv with rfl | hv'
      · rw [hv0w, zero_add]
        exact mul_ne_zero ht0 (fun h => hS v (mem_insert_self v S) (ip48_self_eq_zero.mp h))
      · intro hzero
        by_cases hv0v : ip48 v0 v = 0
        · rw [hv0v, mul_zero, add_zero] at hzero
          exact hw v hv' hzero
        · have ht_eq : t = -(ip48 w v) / ip48 v0 v := by
            field_simp [hv0v]; linarith
          exact ht (mem_insert_of_mem (mem_image.mpr ⟨v, hv', ht_eq.symm⟩))

/- =========================================================================
   SECTION 4: Main proof of `mo-191526.R3.H3`
   ========================================================================= -/

/-- Step 4.1: For an isolated nonempty component `C ⊆ Fin 48` of the frame `G`,
extract a simple-root basis `Δ` of size `d_C` with `C.card = 6 * d_C`. -/
lemma component_simple_roots
    (G : Fin 48 → Fin 48 → ℤ)
    (hsymm : ∀ i j, G i j = G j i) (hdiag : ∀ i, G i i = 2)
    (hrows : ∀ i, ∑ j, G i j = 0) (hframe : ∀ i j, ∑ k, G i k * G k j = 12 * G i j)
    (C : Finset (Fin 48)) (hCne : C.Nonempty)
    (hCiso : ∀ i ∈ C, ∀ j ∉ C, G i j = 0)
    (hCconn : ∀ i ∈ C, ∀ j ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ G a b ≠ 0) i j) :
    let rowQ : Fin 48 → Fin 48 → ℚ := fun i k => (G i k : ℚ)
    let L : AddSubgroup (Fin 48 → ℚ) := AddSubgroup.closure (rowQ '' (C : Set (Fin 48)))
    ∃ (d : ℕ) (α : Fin d → Fin 48 → ℚ),
      C.card = 6 * d ∧
      (∀ r, α r ∈ L) ∧
      (∀ r, ip48 (α r) (α r) = 2) ∧
      (∀ r s, r ≠ s → ip48 (α r) (α s) = -1 ∨ ip48 (α r) (α s) = 0) ∧
      LinearIndependent ℚ α ∧
      (∀ v ∈ L, ∃ c : Fin d → ℤ, v = ∑ r : Fin d, (c r : ℚ) • α r) ∧
      (∀ i ∈ C, ∃ c : Fin d → ℤ, rowQ i = ∑ r : Fin d, (c r : ℚ) • α r) ∧
      (SimpleGraph.fromRel (fun r s : Fin d => r ≠ s ∧ ip48 (α r) (α s) = -1)).Connected := by
  classical
  intro rowQ L
  have hip_row : ∀ i j : Fin 48, ip48 (rowQ i) (rowQ j) = (G i j : ℚ) := fun i j => by
    unfold ip48 rowQ
    have h := hframe i j
    have hq : ∑ k : Fin 48, (G i k : ℚ) * (G j k : ℚ) = 12 * (G i j : ℚ) := by
      have : ∀ k, (G i k : ℚ) * (G j k : ℚ) = ((G i k * G k j : ℤ) : ℚ) := fun k => by
        rw [hsymm j k]; push_cast; rfl
      simp_rw [this, ← Int.cast_sum, h]; push_cast; rfl
    rw [hq]; ring
  let VC : Submodule ℚ (Fin 48 → ℚ) := Submodule.span ℚ (rowQ '' (C : Set (Fin 48)))
  have hframe_VC : ∀ v ∈ VC, ∑ j ∈ C, ip48 v (rowQ j) • rowQ j = (12 : ℚ) • v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, rfl⟩
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hip_row, rowQ]
      have hsplit : ∑ j : Fin 48, (G i j : ℚ) * (G j k : ℚ) =
          ∑ j ∈ C, (G i j : ℚ) * (G j k : ℚ) := by
        symm; exact sum_subset (subset_univ _) fun j _ hj => by rw [hCiso i hi j hj]; simp
      rw [← hsplit]
      have : ∑ j : Fin 48, (G i j : ℚ) * (G j k : ℚ) = ((∑ j : Fin 48, G i j * G j k : ℤ) : ℚ) := by
        push_cast; rfl
      rw [this, hframe i k]; push_cast; rfl
    · simp [ip48]
    · intro x y _ _ ihx ihy
      simp only [ip48_add_left, add_smul, sum_add_distrib, ihx, ihy, smul_add]
    · intro a x _ ihx
      simp only [ip48_smul_left, mul_smul, ← smul_sum, ihx, smul_comm a (12 : ℚ)]
  have hparseval_VC : ∀ v ∈ VC, ∑ j ∈ C, (ip48 v (rowQ j)) ^ 2 = 12 * ip48 v v := by
    intro v hv
    have h := congrArg (fun w => ip48 w v) (hframe_VC v hv)
    rw [ip48_sum_left, ip48_smul_left] at h
    calc ∑ j ∈ C, (ip48 v (rowQ j)) ^ 2
        = ∑ j ∈ C, ip48 (ip48 v (rowQ j) • rowQ j) v :=
            sum_congr rfl fun j _ => by rw [ip48_smul_left, ip48_comm (rowQ j) v, sq]
      _ = 12 * ip48 v v := h
  -- Compute C.card = 6 * d where d = finrank ℚ VC
  let d := Module.finrank ℚ VC
  let bV := Module.finBasis ℚ VC
  let b : Fin d → (Fin 48 → ℚ) := fun r => (bV r).1
  have hli_b : LinearIndependent ℚ b :=
    bV.linearIndependent.map' VC.subtype (Submodule.ker_subtype VC)
  have hspan_b : Submodule.span ℚ (Set.range b) = VC := by
    have h1 := congrArg (Submodule.map VC.subtype) bV.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h1
    exact h1
  obtain ⟨e, he_mem, he_ne, he_orth, he_span⟩ := exists_orth_basis b hli_b
  have he_VC : ∀ r, e r ∈ VC := fun r => hspan_b ▸ he_mem r
  have hcard_6d : C.card = 6 * d := by
    have hdecomp : ∀ v ∈ VC, ip48 v v = ∑ r : Fin d, (ip48 v (e r)) ^ 2 / ip48 (e r) (e r) := by
      intro v hv
      have hv_span : v ∈ Submodule.span ℚ (Set.range e) := by rw [he_span, hspan_b]; exact hv
      -- Write v as linear combination of e
      have hcoeff : v = ∑ r : Fin d, (ip48 v (e r) / ip48 (e r) (e r)) • e r := by
        let w := v - ∑ r : Fin d, (ip48 v (e r) / ip48 (e r) (e r)) • e r
        have hw_span : w ∈ Submodule.span ℚ (Set.range e) :=
          Submodule.sub_mem _ hv_span (Submodule.sum_mem _ fun r _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
        have hw_orth : ∀ r : Fin d, ip48 w (e r) = 0 := fun r => by
          dsimp only [w]
          rw [ip48_sub_left, ip48_sum_left, Finset.sum_eq_single r]
          · rw [ip48_smul_left]
            have hne0 : ip48 (e r) (e r) ≠ 0 := fun h => he_ne r (ip48_self_eq_zero.mp h)
            field_simp [hne0]; ring
          · intro s _ hsr; rw [ip48_smul_left, he_orth s r hsr, mul_zero]
          · intro h; exact (h (mem_univ r)).elim
        have hw_zero : ip48 w w = 0 := by
          refine Submodule.span_induction (p := fun u _ => ip48 w u = 0) ?_ ?_ ?_ ?_ hw_span
          · rintro _ ⟨r, rfl⟩; exact hw_orth r
          · simp [ip48]
          · intro x y _ _ hx hy; rw [ip48_add_right, hx, hy, add_zero]
          · intro c x _ hx; rw [ip48_smul_right, hx, mul_zero]
        exact sub_eq_zero.mp (ip48_self_eq_zero.mp hw_zero)
      conv_lhs => arg 1; rw [hcoeff]
      rw [ip48_sum_left]
      refine sum_congr rfl fun r _ => ?_
      rw [ip48_smul_left, ip48_comm (e r) v]; ring
    have hsum_q : (2 : ℚ) * (C.card : ℚ) = 12 * (d : ℚ) := by
      calc (2 : ℚ) * (C.card : ℚ)
          = ∑ _j ∈ C, (2 : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ j ∈ C, ip48 (rowQ j) (rowQ j) :=
              sum_congr rfl fun j _ => by rw [hip_row j j, hdiag j]; norm_num
        _ = ∑ j ∈ C, ∑ r : Fin d, (ip48 (rowQ j) (e r)) ^ 2 / ip48 (e r) (e r) :=
              sum_congr rfl fun j hj => hdecomp (rowQ j) (Submodule.subset_span ⟨j, hj, rfl⟩)
        _ = ∑ r : Fin d, (∑ j ∈ C, (ip48 (e r) (rowQ j)) ^ 2) / ip48 (e r) (e r) := by
              rw [sum_comm]
              refine sum_congr rfl fun r _ => by
                rw [sum_div]; exact sum_congr rfl fun j _ => by rw [ip48_comm]
        _ = ∑ r : Fin d, (12 : ℚ) := by
              refine sum_congr rfl fun r _ => ?_
              rw [hparseval_VC (e r) (he_VC r)]
              have hne0 : ip48 (e r) (e r) ≠ 0 := fun h => he_ne r (ip48_self_eq_zero.mp h)
              field_simp [hne0]
        _ = 12 * (d : ℚ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact_mod_cast (by linarith : (C.card : ℚ) = 6 * (d : ℚ))
  -- Every v ∈ L lies in VC and has integer inner products with all w ∈ L!
  have hL_sub_VC : ∀ v ∈ L, v ∈ VC := fun v hv => by
    refine AddSubgroup.closure_induction (k := rowQ '' (C : Set (Fin 48))) ?_ ?_ ?_ ?_ hv
    · intro x hx; exact Submodule.subset_span hx
    · exact VC.zero_mem
    · intro x y _ _ hx hy; exact VC.add_mem hx hy
    · intro x _ hx; exact VC.neg_mem hx
  have hL_ip_int : ∀ u ∈ L, ∀ v ∈ L, ∃ z : ℤ, ip48 u v = (z : ℚ) := by
    intro u hu
    refine AddSubgroup.closure_induction (k := rowQ '' (C : Set (Fin 48))) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, hi, rfl⟩ v hv
      refine AddSubgroup.closure_induction (k := rowQ '' (C : Set (Fin 48))) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, hj, rfl⟩; exact ⟨G i j, hip_row i j⟩
      · exact ⟨0, by simp [ip48]⟩
      · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, by rw [ip48_add_right, ha, hb]; push_cast; rfl⟩
      · rintro x _ ⟨a, ha⟩; exact ⟨-a, by rw [ip48_comm, ← neg_one_smul ℚ x, ip48_smul_left, ip48_comm, ha]; push_cast; ring⟩
    · intro v _; exact ⟨0, by simp [ip48]⟩
    · intro x y _ _ ihx ihy v hv
      obtain ⟨a, ha⟩ := ihx v hv; obtain ⟨b, hb⟩ := ihy v hv
      exact ⟨a + b, by rw [ip48_add_left, ha, hb]; push_cast; rfl⟩
    · intro x _ ihx v hv
      obtain ⟨a, ha⟩ := ihx v hv
      exact ⟨-a, by rw [← neg_one_smul ℚ x, ip48_smul_left, ha]; push_cast; ring⟩
  have hL_even : ∀ u ∈ L, ∃ z : ℤ, ip48 u u = (2 * z : ℚ) := by
    intro u hu
    refine AddSubgroup.closure_induction (k := rowQ '' (C : Set (Fin 48))) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, _, rfl⟩; exact ⟨1, by rw [hip_row i i, hdiag i]; norm_num⟩
    · exact ⟨0, by simp [ip48]⟩
    · rintro x y hx hy ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨c, hc⟩ := hL_ip_int x hx y hy
      refine ⟨a + b + c, ?_⟩
      rw [ip48_add_left, ip48_add_right, ip48_add_right, ip48_comm y x, ha, hb, hc]
      push_cast; ring
    · rintro x _ ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← neg_one_smul ℚ x, ip48_smul_left, ip48_smul_right, ha]; ring
  -- The root set Φ = {v ∈ L | ip48 v v = 2} is FINITE!
  let Φset : Set (Fin 48 → ℚ) := {v | v ∈ L ∧ ip48 v v = 2}
  have hΦ_finite : Φset.Finite := by
    -- Inject Φset into (Fin 48 → Icc (-5 : ℤ) 5) via v ↦ (fun j => if j ∈ C then ip(v, rowQ j) else 0)
    let box : Set (Fin 48 → ℤ) := {f | ∀ j, f j ∈ Finset.Icc (-5 : ℤ) 5}
    have hbox_fin : box.Finite := by
      have : box = Set.pi Set.univ fun _ : Fin 48 => ((Finset.Icc (-5 : ℤ) 5 : Finset ℤ) : Set ℤ) := by
        ext f; simp [box, Finset.mem_coe, Pi.le_def, forall_and]
      rw [this]
      exact Set.Finite.pi fun _ => Finset.finite_toSet _
    let enc : Φset → (Fin 48 → ℤ) := fun ⟨v, hvL, hv2⟩ j =>
      if hj : j ∈ C then (hL_ip_int v hvL (rowQ j) (AddSubgroup.subset_closure ⟨j, hj, rfl⟩)).choose
      else 0
    have henc_mem : ∀ x : Φset, enc x ∈ box := by
      rintro ⟨v, hvL, hv2⟩ j
      dsimp only [enc, box]
      split_ifs with hj
      · set z := (hL_ip_int v hvL (rowQ j) (AddSubgroup.subset_closure ⟨j, hj, rfl⟩)).choose
        have hz : ip48 v (rowQ j) = (z : ℚ) :=
          (hL_ip_int v hvL (rowQ j) (AddSubgroup.subset_closure ⟨j, hj, rfl⟩)).choose_spec
        have hle : (z : ℚ) ^ 2 ≤ 24 := by
          have h1 := hparseval_VC v (hL_sub_VC v hvL)
          rw [hv2] at h1
          have h2 : (ip48 v (rowQ j)) ^ 2 ≤ ∑ k ∈ C, (ip48 v (rowQ k)) ^ 2 :=
            single_le_sum (f := fun k => (ip48 v (rowQ k)) ^ 2) (fun k _ => sq_nonneg _) hj
          rw [hz] at h2; linarith
        have hleZ : z * z ≤ 24 := by exact_mod_cast (by nlinarith : (z : ℚ) * z ≤ 24)
        rw [Finset.mem_Icc]; constructor <;> nlinarith
      · simp
    have henc_inj : Function.Injective enc := by
      rintro ⟨u, huL, hu2⟩ ⟨v, hvL, hv2⟩ heq
      apply Subtype.ext
      have h12u := hframe_VC u (hL_sub_VC u huL)
      have h12v := hframe_VC v (hL_sub_VC v hvL)
      have hsame : ∑ j ∈ C, ip48 u (rowQ j) • rowQ j = ∑ j ∈ C, ip48 v (rowQ j) • rowQ j := by
        refine sum_congr rfl fun j hj => ?_
        have hje := congrFun heq j
        simp only [enc, dif_pos hj] at hje
        have hzu := (hL_ip_int u huL (rowQ j) (AddSubgroup.subset_closure ⟨j, hj, rfl⟩)).choose_spec
        have hzv := (hL_ip_int v hvL (rowQ j) (AddSubgroup.subset_closure ⟨j, hj, rfl⟩)).choose_spec
        rw [hzu, hzv, hje]
      rw [h12u, h12v] at hsame
      exact smul_right_injective (Fin 48 → ℚ) (by norm_num : (12 : ℚ) ≠ 0) hsame
    exact Set.Finite.of_finite_image (f := fun v => if hv : v ∈ Φset then enc ⟨v, hv⟩ else 0)
      (hbox_fin.subset fun y hy => by
        obtain ⟨v, hv, rfl⟩ := hy; simp only [dif_pos hv]; exact henc_mem ⟨v, hv⟩)
      (fun u hu v hv heq => by
        simp only [dif_pos hu, dif_pos hv] at heq; exact congrArg Subtype.val (henc_inj heq))
  let Φ : Finset (Fin 48 → ℚ) := hΦ_finite.toFinset
  have hΦ_mem : ∀ v, v ∈ Φ ↔ v ∈ L ∧ ip48 v v = 2 := fun v => by
    simp [Φ, Φset]
  have hΦ_ne : ∀ v ∈ Φ, v ≠ 0 := fun v hv h0 => by
    have := ((hΦ_mem v).mp hv).2; rw [h0] at this; simp [ip48] at this
  obtain ⟨w, hw⟩ := exists_hyperplane_avoid Φ hΦ_ne
  let Φpos : Finset (Fin 48 → ℚ) := Φ.filter fun v => 0 < ip48 w v
  let Δ : Finset (Fin 48 → ℚ) :=
    Φpos.filter fun α => ¬ ∃ β ∈ Φpos, ∃ γ ∈ Φpos, α = β + γ
  -- Every α ∈ Φpos is a ℕ-linear combination of Δ
  have hΔ_gen_pos : ∀ α ∈ Φpos, ∃ c : Δ → ℕ, α = ∑ r : Δ, (c r : ℚ) • r.1 := by
    suffices h : ∀ (n : ℕ) (α : Fin 48 → ℚ), α ∈ Φpos →
        (Φpos.filter fun v => ip48 w v < ip48 w α).card ≤ n →
        ∃ c : Δ → ℕ, α = ∑ r : Δ, (c r : ℚ) • r.1 from
      fun α hα => h Φpos.card α hα (card_filter_le _ _)
    intro n
    induction n with
    | zero =>
      intro α hα hcard
      have hαΔ : α ∈ Δ := by
        rw [mem_filter]; refine ⟨hα, ?_⟩
        rintro ⟨β, hβ, γ, hγ, rfl⟩
        have hβpos : 0 < ip48 w β := (mem_filter.mp hβ).2
        have hγpos : 0 < ip48 w γ := (mem_filter.mp hγ).2
        have hmem : β ∈ Φpos.filter fun v => ip48 w v < ip48 w (β + γ) := by
          rw [mem_filter]; exact ⟨hβ, by rw [ip48_add_right]; linarith⟩
        have := card_pos.mpr ⟨β, hmem⟩; omega
      refine ⟨fun r => if r.1 = α then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨α, hαΔ⟩]
      · simp
      · intro r _ hr; simp [show r.1 ≠ α from fun h => hr (Subtype.ext h)]
      · intro h; exact (h (mem_univ _)).elim
    | succ n ih =>
      intro α hα hcard
      by_cases hαΔ : α ∈ Δ
      · refine ⟨fun r => if r.1 = α then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨α, hαΔ⟩]
        · simp
        · intro r _ hr; simp [show r.1 ≠ α from fun h => hr (Subtype.ext h)]
        · intro h; exact (h (mem_univ _)).elim
      · have hdecomp : ∃ β ∈ Φpos, ∃ γ ∈ Φpos, α = β + γ := by
          by_contra h; exact hαΔ (mem_filter.mpr ⟨hα, h⟩)
        obtain ⟨β, hβ, γ, hγ, rfl⟩ := hdecomp
        have hβpos : 0 < ip48 w β := (mem_filter.mp hβ).2
        have hγpos : 0 < ip48 w γ := (mem_filter.mp hγ).2
        have hlt_β : (Φpos.filter fun v => ip48 w v < ip48 w β).card ≤ n := by
          have hsub : (Φpos.filter fun v => ip48 w v < ip48 w β) ⊂
              (Φpos.filter fun v => ip48 w v < ip48 w (β + γ)) := by
            rw [ssubset_iff_of_subset]
            · exact ⟨β, mem_filter.mpr ⟨hβ, by rw [ip48_add_right]; linarith⟩, by simp⟩
            · intro v hv; rw [mem_filter] at hv ⊢
              exact ⟨hv.1, by rw [ip48_add_right]; linarith⟩
          have := card_lt_card hsub; omega
        have hlt_γ : (Φpos.filter fun v => ip48 w v < ip48 w γ).card ≤ n := by
          have hsub : (Φpos.filter fun v => ip48 w v < ip48 w γ) ⊂
              (Φpos.filter fun v => ip48 w v < ip48 w (β + γ)) := by
            rw [ssubset_iff_of_subset]
            · exact ⟨γ, mem_filter.mpr ⟨hγ, by rw [ip48_add_right]; linarith⟩, by simp⟩
            · intro v hv; rw [mem_filter] at hv ⊢
              exact ⟨hv.1, by rw [ip48_add_right]; linarith⟩
          have := card_lt_card hsub; omega
        obtain ⟨c1, hc1⟩ := ih β hβ hlt_β
        obtain ⟨c2, hc2⟩ := ih γ hγ hlt_γ
        refine ⟨fun r => c1 r + c2 r, ?_⟩
        rw [hc1, hc2, ← sum_add_distrib]
        exact sum_congr rfl fun r _ => by push_cast; rw [add_smul]
  -- Pairwise inner products of distinct elements of Δ are -1 or 0
  have hΔ_ip : ∀ α ∈ Δ, ∀ β ∈ Δ, α ≠ β → ip48 α β = -1 ∨ ip48 α β = 0 := by
    intro α hα β hβ hne
    have hαp := (mem_filter.mp hα).1; have hβp := (mem_filter.mp hβ).1
    have hαL := ((hΦ_mem α).mp (mem_filter.mp hαp).1).1
    have hα2 := ((hΦ_mem α).mp (mem_filter.mp hαp).1).2
    have hβL := ((hΦ_mem β).mp (mem_filter.mp hβp).1).1
    have hβ2 := ((hΦ_mem β).mp (mem_filter.mp hβp).1).2
    obtain ⟨z, hz⟩ := hL_ip_int α hαL β hβL
    have hcs1 : 0 ≤ ip48 (α - β) (α - β) := ip48_self_nonneg _
    have hcs2 : 0 ≤ ip48 (α + β) (α + β) := ip48_self_nonneg _
    rw [ip48_sub_left, ip48_comm α (α - β), ip48_sub_left, ip48_comm β (α - β),
      ip48_sub_left, ip48_comm β α, hα2, hβ2, hz] at hcs1
    have h1 : (z : ℚ) ≤ 2 := by linarith
    have h2 : -2 ≤ (z : ℚ) := by
      have : ip48 (α + β) (α + β) = 4 + 2 * (z : ℚ) := by
        rw [ip48_add_left, ip48_add_right, ip48_add_right, ip48_comm β α, hα2, hβ2, hz]; ring
      linarith
    have hz_range : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
      have h1Z : z ≤ 2 := by exact_mod_cast h1
      have h2Z : -2 ≤ z := by exact_mod_cast h2
      omega
    rcases hz_range with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h0 : ip48 (α + β) (α + β) = 0 := by
        rw [ip48_add_left, ip48_add_right, ip48_add_right, ip48_comm β α, hα2, hβ2, hz]; norm_num
      have hab : α + β = 0 := ip48_self_eq_zero.mp h0
      have hwa : 0 < ip48 w α := (mem_filter.mp hαp).2
      have hwb : 0 < ip48 w β := (mem_filter.mp hβp).2
      have : ip48 w (α + β) = 0 := by rw [hab]; simp [ip48]
      rw [ip48_add_right] at this; linarith
    · left; simpa using hz
    · right; simpa using hz
    · exfalso
      -- α - β ∈ Φ and β - α ∈ Φ; one is in Φpos, contradicting indecomposability!
      have hab2 : ip48 (α - β) (α - β) = 2 := by
        rw [ip48_sub_left, ip48_comm α (α - β), ip48_sub_left, ip48_comm β (α - β),
          ip48_sub_left, ip48_comm β α, hα2, hβ2, hz]; norm_num
      have hba2 : ip48 (β - α) (β - α) = 2 := by
        have : β - α = (-1 : ℚ) • (α - β) := by ext k; simp
        rw [this, ip48_smul_left, ip48_smul_right, hab2]; norm_num
      have hab_Φ : α - β ∈ Φ := (hΦ_mem _).mpr ⟨L.sub_mem hαL hβL, hab2⟩
      have hba_Φ : β - α ∈ Φ := (hΦ_mem _).mpr ⟨L.sub_mem hβL hαL, hba2⟩
      have hne0 := hw (α - β) hab_Φ
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hba_pos : β - α ∈ Φpos := mem_filter.mpr ⟨hba_Φ, by
          have : ip48 w (β - α) = -ip48 w (α - β) := by
            have : β - α = (-1 : ℚ) • (α - β) := by ext k; simp
            rw [this, ip48_smul_right]; ring
          linarith⟩
        exact (mem_filter.mp hβ).2 ⟨β - α, hba_pos, α, hαp, by abel⟩
      · have hab_pos : α - β ∈ Φpos := mem_filter.mpr ⟨hab_Φ, hgt⟩
        exact (mem_filter.mp hα).2 ⟨α - β, hab_pos, β, hβp, by abel⟩
    · exfalso
      have h0 : ip48 (α - β) (α - β) = 0 := by
        rw [ip48_sub_left, ip48_comm α (α - β), ip48_sub_left, ip48_comm β (α - β),
          ip48_sub_left, ip48_comm β α, hα2, hβ2, hz]; norm_num
      exact hne (sub_eq_zero.mp (ip48_self_eq_zero.mp h0))
  -- Δ is ℚ-linearly independent!
  have hΔ_li : LinearIndependent ℚ (fun r : Δ => r.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let P := (univ : Finset Δ).filter fun r => 0 < g r
    let N := (univ : Finset Δ).filter fun r => g r < 0
    let vP := ∑ r ∈ P, g r • r.1
    let vN := ∑ r ∈ N, (-g r) • r.1
    have hv_eq : vP = vN := by
      have hsub : vP - vN = 0 := by
        calc vP - vN
            = (∑ r ∈ P, g r • r.1) + ∑ r ∈ N, g r • r.1 := by
                simp only [vP, vN, neg_smul, sum_neg_distrib, sub_neg_eq_add]
          _ = ∑ r ∈ P ∪ N, g r • r.1 := by
                symm; exact sum_union (disjoint_filter.mpr fun r _ h1 h2 => by linarith)
          _ = ∑ r : Δ, g r • r.1 := by
                refine sum_subset (subset_univ _) fun r _ hr => ?_
                have h0 : g r = 0 := by
                  have h1 : ¬ 0 < g r := fun h => hr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
                  have h2 : ¬ g r < 0 := fun h => hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
                  linarith
                simp [h0]
          _ = 0 := hg
      exact sub_eq_zero.mp hsub
    have hnonpos : ip48 vP vN ≤ 0 := by
      dsimp only [vP, vN]
      rw [ip48_sum_left]
      refine sum_nonpos fun r hr => ?_
      rw [ip48_sum_right]
      refine sum_nonpos fun s hs => ?_
      rw [ip48_smul_left, ip48_smul_right]
      have hne : r.1 ≠ s.1 := fun h => by
        have hrs : r = s := Subtype.ext h
        subst hrs
        have h1 := (mem_filter.mp hr).2; have h2 := (mem_filter.mp hs).2; linarith
      have hip_le : ip48 r.1 s.1 ≤ 0 := by
        rcases hΔ_ip r.1 r.2 s.1 s.2 hne with h | h <;> linarith
      have hgr : 0 < g r := (mem_filter.mp hr).2
      have hgs : 0 < -g s := by linarith [(mem_filter.mp hs).2]
      have hprod : 0 < g r * -g s := mul_pos hgr hgs
      nlinarith
    have hvP0 : vP = 0 := by
      have h0 : ip48 vP vP = 0 := le_antisymm (hv_eq ▸ hnonpos) (ip48_self_nonneg vP)
      exact ip48_self_eq_zero.mp h0
    have hvN0 : vN = 0 := hv_eq.symm.trans hvP0
    have hP_empty : ∀ r ∈ P, False := fun r hr => by
      have hsum0 : ip48 w vP = 0 := by rw [hvP0]; simp [ip48]
      rw [ip48_sum_right] at hsum0
      have hpos : 0 < ip48 w (g r • r.1) := by
        rw [ip48_smul_right]
        exact mul_pos (mem_filter.mp hr).2 (mem_filter.mp (mem_filter.mp r.2).1).2
      have hle : ip48 w (g r • r.1) ≤ ∑ s ∈ P, ip48 w (g s • s.1) :=
        single_le_sum (f := fun s : Δ => ip48 w (g s • s.1)) (fun s hs => by
          rw [ip48_smul_right]
          exact le_of_lt (mul_pos (mem_filter.mp hs).2 (mem_filter.mp (mem_filter.mp s.2).1).2)) hr
      linarith
    have hN_empty : ∀ r ∈ N, False := fun r hr => by
      have hsum0 : ip48 w vN = 0 := by rw [hvN0]; simp [ip48]
      rw [ip48_sum_right] at hsum0
      have hpos : 0 < ip48 w ((-g r) • r.1) := by
        rw [ip48_smul_right]
        exact mul_pos (by linarith [(mem_filter.mp hr).2]) (mem_filter.mp (mem_filter.mp r.2).1).2
      have hle : ip48 w ((-g r) • r.1) ≤ ∑ s ∈ N, ip48 w ((-g s) • s.1) :=
        single_le_sum (f := fun s : Δ => ip48 w ((-g s) • s.1)) (fun s hs => by
          rw [ip48_smul_right]
          exact le_of_lt (mul_pos (by linarith [(mem_filter.mp hs).2]) (mem_filter.mp (mem_filter.mp s.2).1).2)) hr
      linarith
    intro r
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact hN_empty r (mem_filter.mpr ⟨mem_univ _, hlt⟩)
    · exact hP_empty r (mem_filter.mpr ⟨mem_univ _, hgt⟩)
  -- Every rowQ i (i ∈ C) is in Φ, hence in ℤ-span of Δ, hence L ⊆ ℤ-span of Δ!
  have hrow_Δ : ∀ i ∈ C, ∃ c : Δ → ℤ, rowQ i = ∑ r : Δ, (c r : ℚ) • r.1 := by
    intro i hi
    have hΦi : rowQ i ∈ Φ := (hΦ_mem _).mpr ⟨AddSubgroup.subset_closure ⟨i, hi, rfl⟩,
      by rw [hip_row i i, hdiag i]; norm_num⟩
    have hne0 := hw (rowQ i) hΦi
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hneg : -rowQ i ∈ Φpos := mem_filter.mpr ⟨(hΦ_mem _).mpr ⟨L.neg_mem ((hΦ_mem _).mp hΦi).1,
        by rw [← neg_one_smul ℚ (rowQ i), ip48_smul_left, ip48_smul_right, hip_row i i, hdiag i]; norm_num⟩,
        by rw [← neg_one_smul ℚ (rowQ i), ip48_smul_right]; linarith⟩
      obtain ⟨c, hc⟩ := hΔ_gen_pos (-rowQ i) hneg
      refine ⟨fun r => -(c r : ℤ), ?_⟩
      have : rowQ i = -(-rowQ i) := (neg_neg _).symm
      rw [this, hc, ← sum_neg_distrib]
      exact sum_congr rfl fun r _ => by push_cast; rw [neg_smul]
    · obtain ⟨c, hc⟩ := hΔ_gen_pos (rowQ i) (mem_filter.mpr ⟨hΦi, hgt⟩)
      exact ⟨fun r => (c r : ℤ), by simpa using hc⟩
  have hL_Δ : ∀ v ∈ L, ∃ c : Δ → ℤ, v = ∑ r : Δ, (c r : ℚ) • r.1 := by
    intro v hv
    refine AddSubgroup.closure_induction (k := rowQ '' (C : Set (Fin 48))) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, rfl⟩; exact hrow_Δ i hi
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩
      exact ⟨fun r => c1 r + c2 r, by rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by push_cast; rw [add_smul]⟩
    · rintro x _ ⟨c, rfl⟩
      exact ⟨fun r => -c r, by rw [← sum_neg_distrib]; exact sum_congr rfl fun r _ => by push_cast; rw [neg_smul]⟩
  -- Therefore Submodule.span ℚ (Set.range (fun r : Δ => r.1)) = VC, so Δ.card = d!
  have hΔ_span : Submodule.span ℚ (Set.range fun r : Δ => r.1) = VC := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r, rfl⟩
      exact hL_sub_VC r.1 ((hΦ_mem r.1).mp (mem_filter.mp (mem_filter.mp r.2).1).1).1
    · rintro _ ⟨i, hi, rfl⟩
      obtain ⟨c, hc⟩ := hrow_Δ i hi
      rw [hc]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hΔ_card : Δ.card = d := by
    have hfin := finrank_span_eq_card hΔ_li
    rw [hΔ_span, Fintype.card_coe] at hfin
    exact hfin.symm
  let eΔ : Fin d ≃ Δ := (Δ.equivFinOfCardEq hΔ_card).symm
  let α : Fin d → Fin 48 → ℚ := fun r => (eΔ r).1
  refine ⟨d, α, hcard_6d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; exact ((hΦ_mem (α r)).mp (mem_filter.mp (mem_filter.mp (eΔ r).2).1).1).1
  · intro r; exact ((hΦ_mem (α r)).mp (mem_filter.mp (mem_filter.mp (eΔ r).2).1).1).2
  · intro r s hrs
    exact hΔ_ip (α r) (eΔ r).2 (α s) (eΔ s).2 (fun h => hrs (eΔ.injective (Subtype.ext h)))
  · exact hΔ_li.comp eΔ eΔ.injective
  · intro v hv; obtain ⟨c, rfl⟩ := hL_Δ v hv
    exact ⟨fun r => c (eΔ r), (Equiv.sum_comp eΔ (fun r : Δ => (c r : ℚ) • r.1)).symm⟩
  · intro i hi; obtain ⟨c, hc⟩ := hrow_Δ i hi
    exact ⟨fun r => c (eΔ r), hc.trans (Equiv.sum_comp eΔ (fun r : Δ => (c r : ℚ) • r.1)).symm⟩
  · -- Connectedness of Dynkin graph H on Fin d
    let H : SimpleGraph (Fin d) := SimpleGraph.fromRel (fun r s : Fin d => r ≠ s ∧ ip48 (α r) (α s) = -1)
    haveI hne_d : Nonempty (Fin d) := by
      have : 0 < d := by have := card_pos.mpr hCne; omega
      exact ⟨⟨0, this⟩⟩
    refine ⟨fun r0 s0 => ?_⟩
    change H.Reachable r0 s0
    -- Let S1 = vertices reachable from r0 in H, S2 = complement
    let S1 : Finset (Fin d) := univ.filter fun s => H.Reachable r0 s
    by_contra hnot
    have hs0_not : s0 ∉ S1 := by simp [S1, hnot]
    have horth : ∀ r ∈ S1, ∀ s ∉ S1, ip48 (α r) (α s) = 0 := by
      intro r hr s hs
      have hrs : r ≠ s := fun h => hs (h ▸ hr)
      rcases hΔ_ip (α r) (eΔ r).2 (α s) (eΔ s).2 (fun h => hrs (eΔ.injective (Subtype.ext h))) with hneg | h0
      · exfalso
        have hadj : H.Adj r s := ⟨hrs, Or.inl ⟨hrs, hneg⟩⟩
        exact hs (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.trans hadj.reachable⟩)
      · exact h0
    -- Every rowQ i (i ∈ C) lies either in span S1 or in span S1ᶜ!
    have hsplit_row : ∀ i ∈ C, (∃ c : Fin d → ℤ, rowQ i = ∑ r ∈ S1, (c r : ℚ) • α r) ∨
        (∃ c : Fin d → ℤ, rowQ i = ∑ r ∈ S1ᶜ, (c r : ℚ) • α r) := by
      intro i hi
      obtain ⟨c, hc⟩ := hrow_Δ i hi
      let c' : Fin d → ℤ := fun r => c (eΔ r)
      have hc' : rowQ i = ∑ r : Fin d, (c' r : ℚ) • α r := by
        rw [hc]; exact (Equiv.sum_comp eΔ (fun r : Δ => (c r : ℚ) • r.1)).symm
      let x := ∑ r ∈ S1, (c' r : ℚ) • α r
      let y := ∑ r ∈ S1ᶜ, (c' r : ℚ) • α r
      have hxy : rowQ i = x + y := by
        have hunion : S1 ∪ S1ᶜ = univ := by ext r; simp
        rw [hc', ← hunion, sum_union disjoint_compl_right]
      have hxy_orth : ip48 x y = 0 := by
        dsimp only [x, y]
        rw [ip48_sum_left]
        refine sum_eq_zero fun r hr => ?_
        rw [ip48_sum_right]
        refine sum_eq_zero fun s hs => ?_
        rw [ip48_smul_left, ip48_smul_right, horth r hr s (mem_compl.mp hs), mul_zero, mul_zero]
      have hxL : x ∈ L := by
        dsimp only [x]
        refine L.sum_mem fun r _ => ?_
        have hαL : α r ∈ L := ((hΦ_mem (α r)).mp (mem_filter.mp (mem_filter.mp (eΔ r).2).1).1).1
        have : (c' r : ℚ) • α r = c' r • α r := by ext k; simp [zsmul_eq_mul]
        rw [this]; exact L.zsmul_mem hαL (c' r)
      have hyL : y ∈ L := by
        dsimp only [y]
        refine L.sum_mem fun r _ => ?_
        have hαL : α r ∈ L := ((hΦ_mem (α r)).mp (mem_filter.mp (mem_filter.mp (eΔ r).2).1).1).1
        have : (c' r : ℚ) • α r = c' r • α r := by ext k; simp [zsmul_eq_mul]
        rw [this]; exact L.zsmul_mem hαL (c' r)
      obtain ⟨ax, hax⟩ := hL_even x hxL
      obtain ⟨ay, hay⟩ := hL_even y hyL
      have hsum2 : ip48 x x + ip48 y y = 2 := by
        have := hip_row i i; rw [hdiag i] at this
        have h2 : ip48 (x + y) (x + y) = 2 := by rw [← hxy, this]; norm_num
        rw [ip48_add_left, ip48_add_right, ip48_add_right, ip48_comm y x, hxy_orth] at h2
        linarith
      have hax_nn : 0 ≤ ax := by have := ip48_self_nonneg x; rw [hax] at this; exact_mod_cast (by linarith : (0 : ℚ) ≤ ax)
      have hay_nn : 0 ≤ ay := by have := ip48_self_nonneg y; rw [hay] at this; exact_mod_cast (by linarith : (0 : ℚ) ≤ ay)
      have hsumZ : ax + ay = 1 := by exact_mod_cast (by linarith : (ax : ℚ) + ay = 1)
      rcases (show ax = 0 ∨ ay = 0 by omega) with hax0 | hay0
      · right; refine ⟨c', ?_⟩
        have hx0 : x = 0 := ip48_self_eq_zero.mp (by rw [hax, hax0]; norm_num)
        rw [hxy, hx0, zero_add]
      · left; refine ⟨c', ?_⟩
        have hy0 : y = 0 := ip48_self_eq_zero.mp (by rw [hay, hay0]; norm_num)
        rw [hxy, hy0, add_zero]
    -- Since C is connected under G i j ≠ 0, all rowQ i (i ∈ C) must lie on the SAME side!
    obtain ⟨i0, hi0⟩ := hCne
    let inS1 : Fin 48 → Prop := fun i => ∃ c : Fin d → ℤ, rowQ i = ∑ r ∈ S1, (c r : ℚ) • α r
    have hside_inv : ∀ i ∈ C, ∀ j ∈ C, G i j ≠ 0 → (inS1 i ↔ inS1 j) := by
      have himp : ∀ i ∈ C, ∀ j ∈ C, G i j ≠ 0 → inS1 i → inS1 j := by
        intro i hi j hj hne ⟨ci, hci⟩
        rcases hsplit_row j hj with h1 | ⟨cj, hcj⟩
        · exact h1
        · exfalso
          have h0 : ip48 (rowQ i) (rowQ j) = 0 := by
            rw [hci, hcj, ip48_sum_left]
            refine sum_eq_zero fun r hr => ?_
            rw [ip48_sum_right]
            refine sum_eq_zero fun s hs => ?_
            rw [ip48_smul_left, ip48_smul_right, horth r hr s (mem_compl.mp hs), mul_zero, mul_zero]
          rw [hip_row i j] at h0
          exact hne (by exact_mod_cast h0)
      intro i hi j hj hne
      exact ⟨himp i hi j hj hne, himp j hj i hi (hsymm i j ▸ hne)⟩
    have hall_same : ∀ j ∈ C, inS1 i0 ↔ inS1 j := by
      intro j hj
      have hpath := hCconn i0 hi0 j hj
      induction hpath with
      | refl => exact Iff.rfl
      | @tail b c _ hstep ih => exact (ih hstep.1).trans (hside_inv b hstep.1 c hstep.2.1 hstep.2.2)
    have hα_orth_all : ∀ (S : Finset (Fin d)), (∀ i ∈ C, ∃ c : Fin d → ℤ, rowQ i = ∑ r ∈ S, (c r : ℚ) • α r) →
        ∀ s ∉ S, (∀ r ∈ S, ip48 (α r) (α s) = 0) → False := by
      intro S hS s hs hso
      have hzero : ∀ i ∈ C, ip48 (α s) (rowQ i) = 0 := fun i hi => by
        obtain ⟨c, hc⟩ := hS i hi
        rw [hc, ip48_sum_right]
        exact sum_eq_zero fun r hr => by rw [ip48_smul_right, ip48_comm, hso r hr, mul_zero]
      have hparse := hparseval_VC (α s) (hL_sub_VC _ ((hΦ_mem (α s)).mp (mem_filter.mp (mem_filter.mp (eΔ s).2).1).1).1)
      have h2 : ip48 (α s) (α s) = 2 := ((hΦ_mem (α s)).mp (mem_filter.mp (mem_filter.mp (eΔ s).2).1).1).2
      rw [h2, sum_eq_zero fun i hi => by rw [hzero i hi]; ring] at hparse
      norm_num at hparse
    rcases hsplit_row i0 hi0 with h1 | h2
    · exact hα_orth_all S1 (fun j hj => (hall_same j hj).mp h1) s0 hs0_not (fun r hr => horth r hr s0 hs0_not)
    · exact hα_orth_all S1ᶜ (fun j hj => by
        rcases hsplit_row j hj with hj1 | hj2
        · exfalso
          obtain ⟨c1, hc1⟩ := hj1
          obtain ⟨c2, hc2⟩ := h2
          -- Actually h2 says rowQ i0 ∈ span S1ᶜ, so inS1 i0 is false!
          have hni0 : ¬ inS1 i0 := fun ⟨ci, hci⟩ => by
            have h0 : ip48 (rowQ i0) (rowQ i0) = 0 := by
              conv_lhs => arg 1; rw [hci]
              conv_lhs => arg 2; rw [hc2]
              rw [ip48_sum_left]
              refine sum_eq_zero fun r hr => ?_
              rw [ip48_sum_right]
              exact sum_eq_zero fun s hs => by rw [ip48_smul_left, ip48_smul_right, horth r hr s (mem_compl.mp hs), mul_zero, mul_zero]
            rw [hip_row i0 i0, hdiag i0] at h0; norm_num at h0
          exact hni0 ((hall_same j hj).mpr ⟨c1, hc1⟩)
        · exact hj2) r0 (by simp [S1]) (fun r hr => by rw [ip48_comm]; exact horth r0 (by simp [S1]) r (mem_compl.mp hr))

/-- Rule out A_d (`d ∈ {3, 4, 5, 8}`) for an isolated component `C` of our frame. -/
lemma kill_Ad
    (G : Fin 48 → Fin 48 → ℤ) (X0 : Finset (Fin 48))
    (hsymm : ∀ i j, G i j = G j i) (hdiag : ∀ i, G i i = 2)
    (hrows : ∀ i, ∑ j, G i j = 0) (hframe : ∀ i j, ∑ k, G i k * G k j = 12 * G i j)
    (hres0 : ∀ i, (∑ j ∈ X0, G i j) % 3 = 2)
    (C : Finset (Fin 48)) (hCiso : ∀ i ∈ C, ∀ j ∉ C, G i j = 0)
    {d : ℕ} (hd : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 8)
    (α : Fin d → Fin 48 → ℚ)
    (hα_VC : ∀ r, α r ∈ Submodule.span ℚ ((fun i k => (G i k : ℚ)) '' (C : Set (Fin 48))))
    (hα_diag : ∀ r, ip48 (α r) (α r) = 2)
    (hα_adj : ∀ r s, r ≠ s → ip48 (α r) (α s) = if pathAdj r s then -1 else 0)
    (hrow_span : ∀ i ∈ C, ∃ c : Fin d → ℤ, (fun k => (G i k : ℚ)) = ∑ r : Fin d, (c r : ℚ) • α r) :
    False := by
  classical
  let rowQ : Fin 48 → Fin 48 → ℚ := fun i k => (G i k : ℚ)
  have hip_row : ∀ i j : Fin 48, ip48 (rowQ i) (rowQ j) = (G i j : ℚ) := fun i j => by
    unfold ip48 rowQ
    have : ∑ k : Fin 48, (G i k : ℚ) * (G j k : ℚ) = ((∑ k : Fin 48, G i k * G k j : ℤ) : ℚ) := by
      push_cast; exact sum_congr rfl fun k _ => by rw [hsymm j k]
    rw [this, hframe i j]; push_cast; ring
  -- Standard A_d model in ℤ^(d+1): β r = e_r - e_{r+1}
  let β : Fin d → (Fin (d + 1) → ℤ) := fun r a =>
    if a.val = r.val then 1 else if a.val = r.val + 1 then -1 else 0
  have hβ_ip : ∀ r s : Fin d, (∑ a : Fin (d + 1), (β r a : ℚ) * (β s a : ℚ)) = ip48 (α r) (α s) := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; rw [hα_diag r]
      have h1 : ∑ a : Fin (d + 1), (β r a : ℚ) * (β r a : ℚ) =
          (∑ a ∈ ({⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩} : Finset (Fin (d + 1))), (1 : ℚ)) := by
        calc ∑ a : Fin (d + 1), (β r a : ℚ) * (β r a : ℚ)
            = ∑ a ∈ ({⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩} : Finset (Fin (d + 1))), (β r a : ℚ) * (β r a : ℚ) := by
              symm; exact sum_subset (subset_univ _) fun a _ ha => by
                simp only [mem_insert, mem_singleton] at ha
                have h1 : a.val ≠ r.val := fun h => ha (Or.inl (Fin.ext h))
                have h2 : a.val ≠ r.val + 1 := fun h => ha (Or.inr (Fin.ext h))
                simp [β, h1, h2]
          _ = ∑ a ∈ ({⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩} : Finset (Fin (d + 1))), (1 : ℚ) := by
              refine sum_congr rfl fun a ha => ?_
              simp only [mem_insert, mem_singleton] at ha
              rcases ha with rfl | rfl
              · dsimp only [β]; simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]; split_ifs <;> first | omega | norm_num
              · dsimp only [β]; simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]; split_ifs <;> first | omega | norm_num
      rw [h1, sum_const, card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]; norm_num
    · rw [hα_adj r s hrs]
      have hr : r.val ≠ s.val := fun h => hrs (Fin.ext h)
      by_cases hadj : pathAdj r s
      · rw [if_pos hadj]
        rcases hadj with h1 | h2
        · rw [Finset.sum_eq_single (⟨s.val, by omega⟩ : Fin (d + 1))]
          · simp [β, h1, show s.val ≠ r.val by omega, show s.val ≠ s.val + 1 by omega]
          · intro a _ ha
            have hav : a.val ≠ s.val := fun h => ha (Fin.ext h)
            dsimp only [β]; simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]; split_ifs <;> first | omega | norm_num | ring
          · intro h; exact (h (mem_univ _)).elim
        · rw [Finset.sum_eq_single (⟨r.val, by omega⟩ : Fin (d + 1))]
          · simp [β, h2, show r.val ≠ s.val by omega, show r.val ≠ r.val + 1 by omega]
          · intro a _ ha
            have hav : a.val ≠ r.val := fun h => ha (Fin.ext h)
            dsimp only [β]; simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]; split_ifs <;> first | omega | norm_num | ring
          · intro h; exact (h (mem_univ _)).elim
      · rw [if_neg hadj]
        refine sum_eq_zero fun a _ => ?_
        dsimp only [β, pathAdj] at hadj ⊢
        simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]
        split_ifs <;> first | omega | norm_num | ring
  -- Map each rowQ i (i ∈ C) to rvec i : Fin (d+1) → ℤ with ∑ a, rvec i a = 0 and ∑ a, (rvec i a)^2 = 2
  let c_of : Fin 48 → Fin d → ℤ := fun i =>
    if hi : i ∈ C then (hrow_span i hi).choose else 0
  have hc_of : ∀ i ∈ C, rowQ i = ∑ r : Fin d, (c_of i r : ℚ) • α r := fun i hi => by
    simp only [c_of, dif_pos hi]; exact (hrow_span i hi).choose_spec
  let rvec : Fin 48 → Fin (d + 1) → ℤ := fun i a => ∑ r : Fin d, c_of i r * β r a
  have hrvec_ip : ∀ i ∈ C, ∀ j ∈ C, (∑ a : Fin (d + 1), (rvec i a : ℚ) * (rvec j a : ℚ)) = (G i j : ℚ) := by
    intro i hi j hj
    rw [← hip_row i j, hc_of i hi, hc_of j hj, ip48_sum_left]
    simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, ← hβ_ip]
    calc ∑ a : Fin (d + 1), (rvec i a : ℚ) * (rvec j a : ℚ)
        = ∑ a : Fin (d + 1), (∑ r : Fin d, (c_of i r : ℚ) * (β r a : ℚ)) *
            (∑ s : Fin d, (c_of j s : ℚ) * (β s a : ℚ)) := by
            refine sum_congr rfl fun a _ => by dsimp [rvec]; push_cast; rfl
      _ = ∑ r : Fin d, ∑ s : Fin d, (c_of i r : ℚ) * ((c_of j s : ℚ) *
            ∑ a : Fin (d + 1), (β r a : ℚ) * (β s a : ℚ)) := by
            simp_rw [sum_mul, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun r _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun s _ => ?_
            refine sum_congr rfl fun a _ => by ring
  -- Frame identity in ℚ^(d+1) for any w : Fin (d+1) → ℚ with ∑ a, w a = 0!
  have hframe_A : ∀ w : Fin (d + 1) → ℚ, (∑ a, w a = 0) →
      ∑ i ∈ C, (∑ a, w a * (rvec i a : ℚ)) ^ 2 = 12 * ∑ a, (w a) ^ 2 := by
    intro w hw
    -- Express w = ∑ r, μ r • β r (since ∑ w = 0!)
    let μ : Fin d → ℚ := fun r => ∑ a ∈ univ.filter (fun a : Fin (d + 1) => a.val ≤ r.val), w a
    have hw_eq : ∀ a : Fin (d + 1), w a = ∑ r : Fin d, μ r * (β r a : ℚ) := by
      intro a
      -- Telescoping: ∑ r, μ r * β r a = (if a < d then μ a else 0) - (if 0 < a then μ (a-1) else 0) = w a!
      have hsplit : ∑ r : Fin d, μ r * (β r a : ℚ) =
          (if ha : a.val < d then μ ⟨a.val, ha⟩ else 0) -
          (if ha : 0 < a.val then μ ⟨a.val - 1, by omega⟩ else 0) := by
        calc ∑ r : Fin d, μ r * (β r a : ℚ)
            = (∑ r : Fin d, if a.val = r.val then μ r else 0) -
              (∑ r : Fin d, if a.val = r.val + 1 then μ r else 0) := by
                rw [← sum_sub_distrib]
                refine sum_congr rfl fun r _ => ?_
                dsimp only [β]
                simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]
                split_ifs <;> first | omega | norm_num | ring
          _ = (if ha : a.val < d then μ ⟨a.val, ha⟩ else 0) -
              (if ha : 0 < a.val then μ ⟨a.val - 1, by omega⟩ else 0) := by
                congr 1
                · split_ifs with ha
                  · rw [Finset.sum_eq_single ⟨a.val, ha⟩]
                    · simp
                    · intro r _ hr; rw [if_neg (fun h => hr (Fin.ext h.symm))]
                    · intro h; exact (h (mem_univ _)).elim
                  · exact sum_eq_zero fun r _ => if_neg (by omega)
                · split_ifs with ha
                  · rw [Finset.sum_eq_single ⟨a.val - 1, by omega⟩]
                    · rw [if_pos (by dsimp; omega)]
                    · intro r _ hr; rw [if_neg (fun h => hr (Fin.ext (by dsimp; omega)))]
                    · intro h; exact (h (mem_univ _)).elim
                  · exact sum_eq_zero fun r _ => if_neg (by omega)
      rw [hsplit]
      have ha_lt := a.isLt
      split_ifs with h1 h2
      · -- 0 < a < d: μ a - μ (a-1) = w a
        dsimp only [μ]
        have hsub : (univ.filter fun x : Fin (d + 1) => x.val ≤ a.val) =
            insert a (univ.filter fun x : Fin (d + 1) => x.val ≤ a.val - 1) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hsub, sum_insert (by simp only [mem_filter, mem_univ, true_and]; omega)]; ring
      · -- a = 0: μ 0 - 0 = w 0
        have ha0 : a.val = 0 := by omega
        dsimp only [μ]
        have hset : (univ.filter fun x : Fin (d + 1) => x.val ≤ a.val) = {a} := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hset, sum_singleton]; ring
      · -- a = d (since ¬ a < d and 0 < a, as d ≥ 3): 0 - μ (d-1) = w d (since ∑ w = 0!)
        have had : a.val = d := by omega
        dsimp only [μ]
        have hcompl : insert a (univ.filter fun x : Fin (d + 1) => x.val ≤ a.val - 1) = univ := by
          ext x; simp only [mem_insert, mem_filter, mem_univ, true_and, iff_true, Fin.ext_iff]; omega
        have hsum0 := hw
        rw [← hcompl, sum_insert (by simp only [mem_filter, mem_univ, true_and]; omega)] at hsum0
        linarith
      · omega
    -- Pull w back to v = ∑ r, μ r • α r ∈ VC!
    let v : Fin 48 → ℚ := ∑ r : Fin d, μ r • α r
    have hv_ip_row : ∀ i ∈ C, ip48 v (rowQ i) = ∑ a : Fin (d + 1), w a * (rvec i a : ℚ) := by
      intro i hi
      dsimp only [v]
      rw [hc_of i hi, ip48_sum_left]
      simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, ← hβ_ip]
      calc ∑ r : Fin d, ∑ s : Fin d, μ r * ((c_of i s : ℚ) * ∑ a : Fin (d + 1), (β r a : ℚ) * (β s a : ℚ))
          = ∑ a : Fin (d + 1), (∑ r : Fin d, μ r * (β r a : ℚ)) * (∑ s : Fin d, (c_of i s : ℚ) * (β s a : ℚ)) := by
              simp_rw [sum_mul, mul_sum]
              conv_lhs => arg 2; ext r; rw [sum_comm]
              rw [sum_comm]
              exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
        _ = ∑ a : Fin (d + 1), w a * (rvec i a : ℚ) :=
              sum_congr rfl fun a _ => by rw [← hw_eq a]; dsimp [rvec]; push_cast; rfl
    have hv_norm : ip48 v v = ∑ a : Fin (d + 1), (w a) ^ 2 := by
      dsimp only [v]
      rw [ip48_sum_left]
      simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, ← hβ_ip]
      calc ∑ r : Fin d, ∑ s : Fin d, μ r * (μ s * ∑ a : Fin (d + 1), (β r a : ℚ) * (β s a : ℚ))
          = ∑ a : Fin (d + 1), (∑ r : Fin d, μ r * (β r a : ℚ)) * (∑ s : Fin d, μ s * (β s a : ℚ)) := by
              simp_rw [sum_mul, mul_sum]
              conv_lhs => arg 2; ext r; rw [sum_comm]
              rw [sum_comm]
              exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
        _ = ∑ a : Fin (d + 1), (w a) ^ 2 :=
              sum_congr rfl fun a _ => by rw [← hw_eq a, sq]
    have hv_VC : v ∈ Submodule.span ℚ (rowQ '' (C : Set (Fin 48))) :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hα_VC r)
    have hframe_v : ∑ j ∈ C, ip48 v (rowQ j) • rowQ j = (12 : ℚ) • v := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_VC
      · rintro _ ⟨i, hi, rfl⟩
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hip_row, rowQ]
        have hsplit : ∑ j : Fin 48, (G i j : ℚ) * (G j k : ℚ) =
            ∑ j ∈ C, (G i j : ℚ) * (G j k : ℚ) := by
          symm; exact sum_subset (subset_univ _) fun j _ hj => by rw [hCiso i hi j hj]; simp
        rw [← hsplit]
        have : ∑ j : Fin 48, (G i j : ℚ) * (G j k : ℚ) = ((∑ j : Fin 48, G i j * G j k : ℤ) : ℚ) := by
          push_cast; rfl
        rw [this, hframe i k]; push_cast; rfl
      · simp [ip48]
      · intro x y _ _ ihx ihy; simp only [ip48_add_left, add_smul, sum_add_distrib, ihx, ihy, smul_add]
      · intro a x _ ihx; simp only [ip48_smul_left, mul_smul, ← smul_sum, ihx, smul_comm a (12 : ℚ)]
    have hparse := congrArg (fun u => ip48 u v) hframe_v
    rw [ip48_sum_left, ip48_smul_left] at hparse
    have hparse' : ∑ i ∈ C, (ip48 v (rowQ i)) ^ 2 = 12 * ip48 v v := by
      calc ∑ i ∈ C, (ip48 v (rowQ i)) ^ 2
          = ∑ i ∈ C, ip48 (ip48 v (rowQ i) • rowQ i) v :=
              sum_congr rfl fun i _ => by rw [ip48_smul_left, ip48_comm (rowQ i) v, sq]
        _ = 12 * ip48 v v := hparse
    rw [← hv_norm, ← hparse']
    exact sum_congr rfl fun i hi => by rw [hv_ip_row i hi]
  -- Every rvec i (i ∈ C) has sum 0 and norm² 2
  have hrvec_sum : ∀ i ∈ C, ∑ a : Fin (d + 1), rvec i a = 0 := fun i _ => by
    dsimp only [rvec]
    rw [sum_comm]
    refine sum_eq_zero fun r _ => ?_
    rw [← mul_sum]
    have hβ0 : ∑ a : Fin (d + 1), β r a = 0 := by
      have hsub : ∑ a : Fin (d + 1), β r a =
          ∑ a ∈ ({⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩} : Finset (Fin (d + 1))), β r a := by
        symm; exact sum_subset (subset_univ _) fun a _ ha => by
          simp only [mem_insert, mem_singleton] at ha
          have h1 : a.val ≠ r.val := fun h => ha (Or.inl (Fin.ext h))
          have h2 : a.val ≠ r.val + 1 := fun h => ha (Or.inr (Fin.ext h))
          simp [β, h1, h2]
      rw [hsub, sum_insert (by simp [Fin.ext_iff]), sum_singleton]; simp [β]
    rw [hβ0, mul_zero]
  have hrvec_sq : ∀ i ∈ C, ∑ a : Fin (d + 1), rvec i a * rvec i a = 2 := fun i hi => by
    have h := hrvec_ip i hi i hi
    rw [hdiag i] at h
    exact_mod_cast h
  have hrvec_coord : ∀ i ∈ C, ∀ a : Fin (d + 1), rvec i a = -1 ∨ rvec i a = 0 ∨ rvec i a = 1 := by
    intro i hi a
    have hle : rvec i a * rvec i a ≤ 2 := by
      rw [← hrvec_sq i hi]
      exact single_le_sum (fun b _ => mul_self_nonneg (rvec i b)) (mem_univ a)
    have h1 : rvec i a ≤ 1 := by nlinarith
    have h2 : -1 ≤ rvec i a := by nlinarith
    omega
  -- Compute deg(a) = ∑ i ∈ C, (rvec i a)^2 = 12 * d / (d + 1)!
  have hdeg : ∀ a : Fin (d + 1), (d + 1 : ℚ) * (∑ i ∈ C, (rvec i a : ℚ) ^ 2) = 12 * (d : ℚ) := by
    intro a
    let w : Fin (d + 1) → ℚ := fun b => (if b = a then 1 else 0) - 1 / (d + 1 : ℚ)
    have hw0 : ∑ b : Fin (d + 1), w b = 0 := by
      dsimp only [w]
      rw [sum_sub_distrib, Finset.sum_eq_single a (fun b _ hba => if_neg hba) (fun h => (h (mem_univ a)).elim)]
      simp only [↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdpos : (d + 1 : ℚ) ≠ 0 := by positivity
      field_simp [hdpos]; push_cast; ring
    have hfr := hframe_A w hw0
    have hlhs : ∑ i ∈ C, (∑ b, w b * (rvec i b : ℚ)) ^ 2 = ∑ i ∈ C, (rvec i a : ℚ) ^ 2 := by
      refine sum_congr rfl fun i hi => ?_
      have hsum : ∑ b : Fin (d + 1), w b * (rvec i b : ℚ) = (rvec i a : ℚ) := by
        calc ∑ b : Fin (d + 1), w b * (rvec i b : ℚ)
            = (∑ b : Fin (d + 1), (if b = a then (rvec i b : ℚ) else 0)) -
              (1 / (d + 1 : ℚ)) * (∑ b : Fin (d + 1), (rvec i b : ℚ)) := by
                rw [mul_sum, ← sum_sub_distrib]
                refine sum_congr rfl fun b _ => by dsimp [w]; split_ifs <;> ring
          _ = (rvec i a : ℚ) - (1 / (d + 1 : ℚ)) * 0 := by
                rw [sum_ite_eq' univ a (fun b => (rvec i b : ℚ))]
                simp only [mem_univ, ↓reduceIte, ← Int.cast_sum, hrvec_sum i hi, Int.cast_zero]
          _ = (rvec i a : ℚ) := by ring
      rw [hsum]
    have hrhs : ∑ b : Fin (d + 1), (w b) ^ 2 = (d : ℚ) / (d + 1 : ℚ) := by
      have hdpos : (d + 1 : ℚ) ≠ 0 := by positivity
      calc ∑ b : Fin (d + 1), (w b) ^ 2
          = (∑ b : Fin (d + 1), if b = a then (1 : ℚ) else 0) -
            (2 / (d + 1 : ℚ)) * (∑ b : Fin (d + 1), if b = a then (1 : ℚ) else 0) +
            ∑ _b : Fin (d + 1), (1 / (d + 1 : ℚ)) ^ 2 := by
              simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
              refine sum_congr rfl fun b _ => by dsimp [w]; split_ifs <;> ring
        _ = 1 - (2 / (d + 1 : ℚ)) * 1 + (d + 1 : ℚ) * (1 / (d + 1 : ℚ)) ^ 2 := by
              rw [sum_ite_eq' univ a (fun _ => (1 : ℚ))]
              simp only [mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rfl
        _ = (d : ℚ) / (d + 1 : ℚ) := by field_simp [hdpos]; ring
    rw [hlhs, hrhs] at hfr
    have hdpos : (d + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hdpos] at hfr ⊢; linarith
  have hdegZ : ∀ a : Fin (d + 1), ((d + 1 : ℕ) : ℤ) * (∑ i ∈ C, rvec i a * rvec i a) = 12 * (d : ℤ) := by
    intro a
    have h := hdeg a
    have h1 : ∑ i ∈ C, (rvec i a : ℚ) ^ 2 = ((∑ i ∈ C, rvec i a * rvec i a : ℤ) : ℚ) := by
      push_cast; exact sum_congr rfl fun i _ => sq _
    rw [h1] at h
    exact_mod_cast h
  -- Also ∑ i ∈ C, rvec i a = 0 for all a (since ∑ i ∈ C, rowQ i = 0!)
  have hsum_C_zero : ∀ a : Fin (d + 1), ∑ i ∈ C, rvec i a = 0 := by
    have hrow_sum_C : ∀ j ∈ C, ∑ i ∈ C, G i j = 0 := fun j hj => by
      have h := hrows j
      have hsplit : ∑ i : Fin 48, G i j = ∑ i ∈ C, G i j := by
        symm; exact sum_subset (subset_univ _) fun i _ hi => by rw [hsymm i j, hCiso j hj i hi]
      rw [← hsplit]; exact (by simpa [hsymm] using h)
    have hsum_rvec0 : ∑ i ∈ C, rvec i = 0 := by
      let S : Fin (d + 1) → ℤ := fun a => ∑ i ∈ C, rvec i a
      have hS2 : ∑ a : Fin (d + 1), (S a : ℚ) * (S a : ℚ) = 0 := by
        calc ∑ a : Fin (d + 1), (S a : ℚ) * (S a : ℚ)
            = ∑ i ∈ C, ∑ j ∈ C, ∑ a : Fin (d + 1), (rvec i a : ℚ) * (rvec j a : ℚ) := by
                simp only [S, Int.cast_sum, sum_mul, mul_sum]
                rw [sum_comm]
                refine sum_congr rfl fun i _ => ?_
                rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => mul_comm _ _
          _ = ∑ i ∈ C, ∑ j ∈ C, (G i j : ℚ) :=
                sum_congr rfl fun i hi => sum_congr rfl fun j hj => hrvec_ip i hi j hj
          _ = ∑ j ∈ C, ((∑ i ∈ C, G i j : ℤ) : ℚ) := by rw [sum_comm]; simp
          _ = 0 := sum_eq_zero fun j hj => by rw [hrow_sum_C j hj]; simp
      ext a
      have hle : (S a : ℚ) * (S a : ℚ) ≤ 0 :=
        hS2 ▸ single_le_sum (fun b _ => mul_self_nonneg (S b : ℚ)) (mem_univ a)
      have h0 : (S a : ℚ) = 0 := mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
      simpa [S] using (by exact_mod_cast h0 : S a = 0)
    intro a; simpa [Finset.sum_apply] using congrFun hsum_rvec0 a
  -- Now split on d = 3, 4, 5, 8!
  rcases hd with rfl | rfl | rfl | rfl
  · -- d = 3: 4 * deg(0) = 36 => deg(0) = 9 (odd!), contradicting ∑ rvec i 0 = 0!
    have h9 : ∑ i ∈ C, rvec i 0 * rvec i 0 = 9 := by have := hdegZ 0; omega
    have hpar : (∑ i ∈ C, rvec i 0 * rvec i 0) % 2 = (∑ i ∈ C, rvec i 0) % 2 := by
      have hdiff : 2 ∣ ∑ i ∈ C, (rvec i 0 * rvec i 0 - rvec i 0) := by
        refine Finset.dvd_sum fun i hi => ?_
        rcases hrvec_coord i hi 0 with h | h | h <;> simp [h]
      rw [sum_sub_distrib] at hdiff; omega
    rw [h9, hsum_C_zero 0] at hpar; omega
  · -- d = 4: 5 * deg(0) = 48, impossible!
    have := hdegZ 0; omega
  · -- d = 5: deg(a) = 10 for all a ∈ Fin 6, and for every a ≠ b, ∑ rvec i a * rvec i b = -2 ≠ 0!
    have h10 : ∀ a : Fin 6, ∑ i ∈ C, rvec i a * rvec i a = 10 := fun a => by
      have := hdegZ a; omega
    have hpair_ne : ∀ a b : Fin 6, a ≠ b → ∃ i ∈ C, rvec i a * rvec i b ≠ 0 := by
      intro a b hab
      let w : Fin 6 → ℚ := fun x => if x = a then 1 else if x = b then -1 else 0
      have hw0 : ∑ x : Fin 6, w x = 0 := by
        have : ∑ x : Fin 6, w x = ∑ x ∈ ({a, b} : Finset (Fin 6)), w x := by
          symm; exact sum_subset (subset_univ _) fun x _ hx => by
            simp only [mem_insert, mem_singleton] at hx
            simp [w, show x ≠ a from fun h => hx (Or.inl h), show x ≠ b from fun h => hx (Or.inr h)]
        rw [this, sum_insert (by simp [hab]), sum_singleton]; simp [w, hab, hab.symm]
      have hfr := hframe_A w hw0
      have hsum_w : ∀ i ∈ C, ∑ x : Fin 6, w x * (rvec i x : ℚ) = (rvec i a : ℚ) - (rvec i b : ℚ) := by
        intro i _
        have : ∑ x : Fin 6, w x * (rvec i x : ℚ) = ∑ x ∈ ({a, b} : Finset (Fin 6)), w x * (rvec i x : ℚ) := by
          symm; exact sum_subset (subset_univ _) fun x _ hx => by
            simp only [mem_insert, mem_singleton] at hx
            simp [w, show x ≠ a from fun h => hx (Or.inl h), show x ≠ b from fun h => hx (Or.inr h)]
        rw [this, sum_insert (by simp [hab]), sum_singleton]; simp [w, hab, hab.symm]; ring
      have hw2 : ∑ x : Fin 6, (w x) ^ 2 = 2 := by
        have : ∑ x : Fin 6, (w x) ^ 2 = ∑ x ∈ ({a, b} : Finset (Fin 6)), (w x) ^ 2 := by
          symm; exact sum_subset (subset_univ _) fun x _ hx => by
            simp only [mem_insert, mem_singleton] at hx
            simp [w, show x ≠ a from fun h => hx (Or.inl h), show x ≠ b from fun h => hx (Or.inr h)]
        rw [this, sum_insert (by simp [hab]), sum_singleton]; simp [w, hab, hab.symm]; norm_num
      rw [hw2] at hfr
      have hlhs : ∑ i ∈ C, (∑ x : Fin 6, w x * (rvec i x : ℚ)) ^ 2 =
          ((∑ i ∈ C, rvec i a * rvec i a : ℤ) : ℚ) + ((∑ i ∈ C, rvec i b * rvec i b : ℤ) : ℚ) -
          2 * ((∑ i ∈ C, rvec i a * rvec i b : ℤ) : ℚ) := by
        calc ∑ i ∈ C, (∑ x : Fin 6, w x * (rvec i x : ℚ)) ^ 2
            = ∑ i ∈ C, ((rvec i a : ℚ) * (rvec i a : ℚ) + (rvec i b : ℚ) * (rvec i b : ℚ) -
                2 * ((rvec i a : ℚ) * (rvec i b : ℚ))) :=
                sum_congr rfl fun i hi => by rw [hsum_w i hi]; ring
          _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]; push_cast; rfl
      rw [hlhs, h10 a, h10 b] at hfr
      have hcast : ((∑ i ∈ C, rvec i a * rvec i b : ℤ) : ℚ) = ∑ i ∈ C, (rvec i a : ℚ) * (rvec i b : ℚ) := by
        push_cast; rfl
      have hdot : ∑ i ∈ C, rvec i a * rvec i b = -2 := by
        exact_mod_cast (by norm_num at hfr; rw [← hcast] at hfr; linarith :
          ((∑ i ∈ C, rvec i a * rvec i b : ℤ) : ℚ) = -2)
      by_contra hnone; push Not at hnone
      rw [sum_eq_zero hnone] at hdot; omega
    -- Now use hres0 on s0_C = ∑ j ∈ X0 ∩ C, rvec j : Fin 6 → ℤ!
    let z : Fin 6 → ℤ := fun a => ∑ j ∈ X0 ∩ C, rvec j a
    have hz_ip : ∀ i ∈ C, (∑ a : Fin 6, z a * rvec i a) % 3 = 2 := by
      intro i hi
      have h1 : ∑ a : Fin 6, (z a : ℚ) * (rvec i a : ℚ) = ∑ j ∈ X0 ∩ C, (G i j : ℚ) := by
        calc ∑ a : Fin 6, (z a : ℚ) * (rvec i a : ℚ)
            = ∑ j ∈ X0 ∩ C, ∑ a : Fin 6, (rvec j a : ℚ) * (rvec i a : ℚ) := by
                simp only [z, Int.cast_sum, sum_mul]; rw [sum_comm]
          _ = ∑ j ∈ X0 ∩ C, (G j i : ℚ) :=
                sum_congr rfl fun j hj => hrvec_ip j (mem_inter.mp hj).2 i hi
          _ = ∑ j ∈ X0 ∩ C, (G i j : ℚ) := sum_congr rfl fun j _ => by rw [hsymm j i]
      have h1Z : ∑ a : Fin 6, z a * rvec i a = ∑ j ∈ X0 ∩ C, G i j := by exact_mod_cast h1
      have hsplit : ∑ j ∈ X0, G i j = ∑ j ∈ X0 ∩ C, G i j := by
        symm; exact sum_subset inter_subset_left fun j hjX hjnot =>
          hCiso i hi j (fun hjC => hjnot (mem_inter.mpr ⟨hjX, hjC⟩))
      rw [h1Z, ← hsplit]; exact hres0 i
    -- By pigeonhole on Fin 6 → Fin 3 (a ↦ (z a % 3).toNat), two distinct a, b have z a % 3 = z b % 3!
    let col : Fin 6 → Fin 3 := fun a => ⟨(z a % 3).toNat, by omega⟩
    have hnot_inj : ¬ Function.Injective col := fun hinj => by
      have := Fintype.card_le_of_injective col hinj; simp at this
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hcol, hab⟩ := hnot_inj
    have hmod_eq : z a % 3 = z b % 3 := by
      have hv := congrArg Fin.val hcol; dsimp only [col] at hv; omega
    obtain ⟨i, hiC, hne0⟩ := hpair_ne a b hab
    -- Since rvec i has norm² 2 and sum 0, and rvec i a ≠ 0, rvec i b ≠ 0, rvec i is ±(e_a - e_b)!
    have hra : rvec i a = -1 ∨ rvec i a = 1 := by
      rcases hrvec_coord i hiC a with h | h | h
      · exact Or.inl h
      · simp [h] at hne0
      · exact Or.inr h
    have hrb : rvec i b = -1 ∨ rvec i b = 1 := by
      rcases hrvec_coord i hiC b with h | h | h
      · exact Or.inl h
      · simp [h] at hne0
      · exact Or.inr h
    have hother0 : ∀ x : Fin 6, x ≠ a → x ≠ b → rvec i x = 0 := by
      intro x hxa hxb
      have hsum2 := hrvec_sq i hiC
      have hsub : ({a, b, x} : Finset (Fin 6)) ⊆ univ := subset_univ _
      have hle : ∑ y ∈ ({a, b, x} : Finset (Fin 6)), rvec i y * rvec i y ≤ 2 := by
        rw [← hsum2]; exact sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => mul_self_nonneg _
      rw [sum_insert (by simp [hab, hxa.symm]), sum_insert (by simp [hxb.symm]), sum_singleton] at hle
      have ha1 : rvec i a * rvec i a = 1 := by rcases hra with h | h <;> simp [h]
      have hb1 : rvec i b * rvec i b = 1 := by rcases hrb with h | h <;> simp [h]
      nlinarith
    have hsum_ab : rvec i a + rvec i b = 0 := by
      have h0 := hrvec_sum i hiC
      have hsub : ∑ x : Fin 6, rvec i x = ∑ x ∈ ({a, b} : Finset (Fin 6)), rvec i x := by
        symm; exact sum_subset (subset_univ _) fun x _ hx => by
          simp only [mem_insert, mem_singleton] at hx
          exact hother0 x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
      rw [hsub, sum_insert (by simp [hab]), sum_singleton] at h0; exact h0
    have hdot_eq : ∑ x : Fin 6, z x * rvec i x = z a * rvec i a + z b * rvec i b := by
      have hsub : ∑ x : Fin 6, z x * rvec i x = ∑ x ∈ ({a, b} : Finset (Fin 6)), z x * rvec i x := by
        symm; exact sum_subset (subset_univ _) fun x _ hx => by
          simp only [mem_insert, mem_singleton] at hx
          rw [hother0 x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)), mul_zero]
      rw [hsub, sum_insert (by simp [hab]), sum_singleton]
    have h2 := hz_ip i hiC
    rw [hdot_eq] at h2
    have hmod0 : (z a * rvec i a + z b * rvec i b) % 3 = 0 := by
      rcases hra with ha | ha <;> rcases hrb with hb | hb <;> rw [ha, hb] at hsum_ab ⊢ <;> omega
    omega
  · -- d = 8: 9 * deg(0) = 96, impossible!
    have := hdegZ 0; omega

/-- Rule out D_d (`d ∈ {4, 5, 8}`) for an isolated component `C` of our frame. -/
lemma kill_Dd
    (G : Fin 48 → Fin 48 → ℤ) (X0 : Finset (Fin 48))
    (hsymm : ∀ i j, G i j = G j i) (hdiag : ∀ i, G i i = 2)
    (hrows : ∀ i, ∑ j, G i j = 0) (hframe : ∀ i j, ∑ k, G i k * G k j = 12 * G i j)
    (hres0 : ∀ i, (∑ j ∈ X0, G i j) % 3 = 2)
    (C : Finset (Fin 48)) (hCne : C.Nonempty) (hCiso : ∀ i ∈ C, ∀ j ∉ C, G i j = 0)
    {d : ℕ} (hd4 : 4 ≤ d)
    (α : Fin d → Fin 48 → ℚ)
    (hα_VC : ∀ r, α r ∈ Submodule.span ℚ ((fun i k => (G i k : ℚ)) '' (C : Set (Fin 48))))
    (hα_diag : ∀ r, ip48 (α r) (α r) = 2)
    (hα_adj : ∀ r s, r ≠ s → ip48 (α r) (α s) = if ddAdj r s then -1 else 0)
    (hrow_span : ∀ i ∈ C, ∃ c : Fin d → ℤ, (fun k => (G i k : ℚ)) = ∑ r : Fin d, (c r : ℚ) • α r) :
    False := by
  classical
  let rowQ : Fin 48 → Fin 48 → ℚ := fun i k => (G i k : ℚ)
  have hip_row : ∀ i j : Fin 48, ip48 (rowQ i) (rowQ j) = (G i j : ℚ) := fun i j => by
    unfold ip48 rowQ
    have : ∑ k : Fin 48, (G i k : ℚ) * (G j k : ℚ) = ((∑ k : Fin 48, G i k * G k j : ℤ) : ℚ) := by
      push_cast; exact sum_congr rfl fun k _ => by rw [hsymm j k]
    rw [this, hframe i j]; push_cast; ring
  -- Standard D_d simple roots in ℤ^d matching `ddAdj`:
  -- 0 ↦ e_0 + e_1, 1 ↦ e_0 - e_1, 2 ↦ e_1 - e_2? Wait: check inner products!
  -- (e_0 + e_1, e_0 - e_1) = 0; (e_0 + e_1, -e_0 - e_2?) Better:
  -- 0 ↦ e_0 + e_1, 1 ↦ e_1 - e_0 (so (0,1)=0), 2 ↦ -e_1 + e_2 (so (0,2)=-1, (1,2)=-1!),
  -- k ≥ 3: k ↦ -e_{k-1} + e_k (Wait: for k=3, (-e_2+e_3, -e_1+e_2) = -1, (-e_2+e_3, e_0±e_1) = 0!)
  -- CHECK ALL PAIRS!
  -- β 0 = e_0 + e_1, β 1 = -e_0 + e_1, β 2 = -e_1 + e_2, ..., β k = -e_{k-1} + e_k (k ≥ 2)!
  -- Inner products:
  -- (β 0, β 1) = -1 + 1 = 0 ✓
  -- (β 0, β 2) = 0 - 1 = -1 ✓
  -- (β 1, β 2) = 0 - 1 = -1 ✓
  -- (β 0, β k) = 0 (k ≥ 3) ✓
  -- (β 1, β k) = 0 (k ≥ 3) ✓
  -- (β k, β l) for k, l ≥ 2, k ≠ l: -1 iff |k - l| = 1 ✓
  let β : Fin d → (Fin d → ℤ) := fun r a =>
    if r.val = 0 then (if a.val = 0 then 1 else if a.val = 1 then 1 else 0)
    else if r.val = 1 then (if a.val = 0 then -1 else if a.val = 1 then 1 else 0)
    else (if a.val = r.val - 1 then -1 else if a.val = r.val then 1 else 0)
  have hβ_ip : ∀ r s : Fin d, (∑ a : Fin d, (β r a : ℚ) * (β s a : ℚ)) = ip48 (α r) (α s) := by
    intro r s
    -- Each β r has support of size 2; verify directly!
    have hβ_dot : ∀ r s : Fin d, (∑ a : Fin d, β r a * β s a) =
        if r = s then 2 else if ddAdj r s then -1 else 0 := by
      intro r s
      -- Support of β r is contained in {0, 1, r-1, r}
      let supR : Finset (Fin d) :=
        if hr0 : r.val = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩}
        else if hr1 : r.val = 1 then {⟨0, by omega⟩, ⟨1, by omega⟩}
        else {⟨r.val - 1, by omega⟩, ⟨r.val, r.isLt⟩}
      have hsup : ∑ a : Fin d, β r a * β s a = ∑ a ∈ supR, β r a * β s a := by
        symm; exact sum_subset (subset_univ _) fun a _ ha => by
          dsimp only [supR] at ha
          dsimp only [β]
          by_cases hr0 : r.val = 0
          · rw [dif_pos hr0] at ha; rw [if_pos hr0]
            simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha; push Not at ha
            rw [if_neg ha.1, if_neg ha.2, zero_mul]
          · rw [dif_neg hr0] at ha; rw [if_neg hr0]
            by_cases hr1 : r.val = 1
            · rw [dif_pos hr1] at ha; rw [if_pos hr1]
              simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha; push Not at ha
              rw [if_neg ha.1, if_neg ha.2, zero_mul]
            · rw [dif_neg hr1] at ha; rw [if_neg hr1]
              simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha; push Not at ha
              rw [if_neg ha.1, if_neg ha.2, zero_mul]
      rw [hsup]
      dsimp only [supR]
      by_cases hr0 : r.val = 0
      · rw [dif_pos hr0, sum_insert (by simp [Fin.ext_iff]), sum_singleton]
        by_cases hs0 : s.val = 0
        · have hrs : r = s := Fin.ext (by omega)
          rw [if_pos hrs]; dsimp only [β]; simp [hr0, hs0]
        · by_cases hs1 : s.val = 1
          · have hrs : r ≠ s := fun h => by have := congrArg Fin.val h; omega
            have hna : ¬ ddAdj r s := by dsimp only [ddAdj]; omega
            rw [if_neg hrs, if_neg hna]; dsimp only [β]; simp [hr0, hs0, hs1]
          · have hrs : r ≠ s := fun h => by have := congrArg Fin.val h; omega
            rw [if_neg hrs]
            by_cases hs2 : s.val = 2
            · rw [if_pos (show ddAdj r s by dsimp only [ddAdj]; omega)]
              dsimp only [β]; simp [hr0, hs0, hs1, hs2]
            · rw [if_neg (show ¬ ddAdj r s by dsimp only [ddAdj]; omega)]
              dsimp only [β]; simp [hr0, hs0, hs1, show (0 : ℕ) ≠ s.val - 1 by omega,
                show (0 : ℕ) ≠ s.val by omega, show (1 : ℕ) ≠ s.val - 1 by omega, show (1 : ℕ) ≠ s.val by omega]
      · rw [dif_neg hr0]
        by_cases hr1 : r.val = 1
        · rw [dif_pos hr1, sum_insert (by simp [Fin.ext_iff]), sum_singleton]
          by_cases hs0 : s.val = 0
          · have hrs : r ≠ s := fun h => by have := congrArg Fin.val h; omega
            have hna : ¬ ddAdj r s := by dsimp only [ddAdj]; omega
            rw [if_neg hrs, if_neg hna]; dsimp only [β]; simp [hr0, hr1, hs0]
          · by_cases hs1 : s.val = 1
            · have hrs : r = s := Fin.ext (by omega)
              rw [if_pos hrs]; dsimp only [β]; simp [hr0, hr1, hs0, hs1]
            · have hrs : r ≠ s := fun h => by have := congrArg Fin.val h; omega
              rw [if_neg hrs]
              by_cases hs2 : s.val = 2
              · rw [if_pos (show ddAdj r s by dsimp only [ddAdj]; omega)]
                dsimp only [β]; simp [hr0, hr1, hs0, hs1, hs2]
              · rw [if_neg (show ¬ ddAdj r s by dsimp only [ddAdj]; omega)]
                dsimp only [β]; simp [hr0, hr1, hs0, hs1, show (0 : ℕ) ≠ s.val - 1 by omega,
                  show (0 : ℕ) ≠ s.val by omega, show (1 : ℕ) ≠ s.val - 1 by omega, show (1 : ℕ) ≠ s.val by omega]
        · rw [dif_neg hr1, sum_insert (by simp only [mem_singleton, Fin.ext_iff]; omega), sum_singleton]
          by_cases hs0 : s.val = 0
          · have hrs : r ≠ s := fun h => by have := congrArg Fin.val h; omega
            rw [if_neg hrs]
            by_cases hr2 : r.val = 2
            · rw [if_pos (show ddAdj r s by dsimp only [ddAdj]; omega)]
              dsimp only [β]; simp [hr0, hr1, hs0, hr2]
            · rw [if_neg (show ¬ ddAdj r s by dsimp only [ddAdj]; omega)]
              dsimp only [β]; simp [hr0, hr1, hs0, show r.val - 1 ≠ 0 by omega, show r.val - 1 ≠ 1 by omega,
                show r.val ≠ 0 by omega, show r.val ≠ 1 by omega]
          · by_cases hs1 : s.val = 1
            · have hrs : r ≠ s := fun h => by have := congrArg Fin.val h; omega
              rw [if_neg hrs]
              by_cases hr2 : r.val = 2
              · rw [if_pos (show ddAdj r s by dsimp only [ddAdj]; omega)]
                dsimp only [β]; simp [hr0, hr1, hs0, hs1, hr2]
              · rw [if_neg (show ¬ ddAdj r s by dsimp only [ddAdj]; omega)]
                dsimp only [β]; simp [hr0, hr1, hs0, hs1, show r.val - 1 ≠ 0 by omega, show r.val - 1 ≠ 1 by omega,
                  show r.val ≠ 0 by omega, show r.val ≠ 1 by omega]
            · by_cases hrs : r = s
              · subst hrs; rw [if_pos rfl]
                dsimp only [β]; simp [hr0, hr1, show r.val - 1 ≠ r.val by omega, show r.val ≠ r.val - 1 by omega]
              · have hrv : r.val ≠ s.val := fun h => hrs (Fin.ext h)
                rw [if_neg hrs]
                by_cases h1 : r.val + 1 = s.val
                · rw [if_pos (show ddAdj r s by dsimp only [ddAdj]; omega)]
                  dsimp only [β]; simp only [hr0, hr1, hs0, hs1, ↓reduceIte]
                  rw [if_neg (show r.val - 1 ≠ s.val - 1 by omega), if_neg (show r.val - 1 ≠ s.val by omega),
                    if_neg (show r.val ≠ r.val - 1 by omega), if_pos (show r.val = s.val - 1 by omega)]
                  norm_num
                · by_cases h2 : s.val + 1 = r.val
                  · rw [if_pos (show ddAdj r s by dsimp only [ddAdj]; omega)]
                    dsimp only [β]; simp only [hr0, hr1, hs0, hs1, ↓reduceIte]
                    rw [if_neg (show r.val - 1 ≠ s.val - 1 by omega), if_pos (show r.val - 1 = s.val by omega),
                      if_neg (show r.val ≠ r.val - 1 by omega),
                      if_neg (show r.val ≠ s.val - 1 by omega), if_neg (show r.val ≠ s.val by omega)]
                    norm_num
                  · rw [if_neg (show ¬ ddAdj r s by dsimp only [ddAdj]; omega)]
                    dsimp only [β]; simp [hr0, hr1, hs0, hs1, show r.val - 1 ≠ s.val - 1 by omega,
                      show r.val - 1 ≠ s.val by omega, show r.val ≠ s.val - 1 by omega, show r.val ≠ s.val by omega]
    have hq : (∑ a : Fin d, (β r a : ℚ) * (β s a : ℚ)) = ((∑ a : Fin d, β r a * β s a : ℤ) : ℚ) := by
      push_cast; rfl
    rw [hq, hβ_dot r s]
    by_cases hrs : r = s
    · subst hrs; simp [hα_diag r]
    · simp only [hrs, ↓reduceIte, hα_adj r s hrs]; split_ifs <;> norm_num
  -- Every standard basis vector e_a ∈ ℚ^d is in span_ℚ β!
  have hβ_basis : ∀ a : Fin d, ∃ μ : Fin d → ℚ, ∀ b : Fin d, (∑ r : Fin d, μ r * (β r b : ℚ)) = if b = a then 1 else 0 := by
    intro a
    -- Notice: e_0 = (1/2) (β 0 - β 1), e_1 = (1/2) (β 0 + β 1), and for k ≥ 2: e_k = e_1 + β 2 + ... + β k!
    let μ : Fin d → ℚ := fun r =>
      if a.val = 0 then (if r.val = 0 then (1 / 2 : ℚ) else if r.val = 1 then -(1 / 2 : ℚ) else 0)
      else (if r.val = 0 then (1 / 2 : ℚ) else if r.val = 1 then (1 / 2 : ℚ)
        else if r.val ≤ a.val then 1 else 0)
    refine ⟨μ, fun b => ?_⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
      have hsub : ∑ r : Fin d, μ r * (β r b : ℚ) =
          ∑ r ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)), μ r * (β r b : ℚ) := by
        symm; exact sum_subset (subset_univ _) fun r _ hr => by
          simp only [mem_insert, mem_singleton, Fin.ext_iff] at hr
          dsimp only [μ]; rw [if_pos ha0]
          have h0 : r.val ≠ 0 := fun h => hr (Or.inl h)
          have h1 : r.val ≠ 1 := fun h => hr (Or.inr h)
          simp [h0, h1]
      rw [hsub, sum_insert (by simp [Fin.ext_iff]), sum_singleton]
      dsimp only [μ, β]; rw [if_pos ha0]
      by_cases hb0 : b.val = 0
      · have hba : b = a := Fin.ext (by omega)
        rw [if_pos hba]; simp [ha0, hb0]; norm_num
      · have hba : b ≠ a := fun h => by have := congrArg Fin.val h; omega
        rw [if_neg hba]
        by_cases hb1 : b.val = 1
        · simp [ha0, hb0, hb1]
        · simp [ha0, hb0, hb1]
    · -- a.val ≥ 1: sum splits into r=0, r=1, and 2 ≤ r ≤ a
      have ha1 : 1 ≤ a.val := by omega
      have hsplit : ∑ r : Fin d, μ r * (β r b : ℚ) =
          (1 / 2 : ℚ) * (β ⟨0, by omega⟩ b : ℚ) + (1 / 2 : ℚ) * (β ⟨1, by omega⟩ b : ℚ) +
          ∑ r ∈ univ.filter (fun r : Fin d => 2 ≤ r.val ∧ r.val ≤ a.val), (β r b : ℚ) := by
        let S01 : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        let S2 : Finset (Fin d) := univ.filter fun r : Fin d => 2 ≤ r.val ∧ r.val ≤ a.val
        have hdisj : Disjoint S01 S2 := by
          rw [disjoint_left]; intro r hr1 hr2
          simp only [S01, S2, mem_insert, mem_singleton, mem_filter, mem_univ, true_and, Fin.ext_iff] at hr1 hr2
          omega
        have hsub : ∑ r : Fin d, μ r * (β r b : ℚ) = ∑ r ∈ S01 ∪ S2, μ r * (β r b : ℚ) := by
          symm; exact sum_subset (subset_univ _) fun r _ hr => by
            simp only [S01, S2, mem_union, mem_insert, mem_singleton, mem_filter, mem_univ, true_and, Fin.ext_iff] at hr
            dsimp only [μ]; rw [if_neg ha0]
            split_ifs <;> first | omega | ring
        rw [hsub, sum_union hdisj]
        congr 1
        · dsimp only [S01]; rw [sum_insert (by simp [Fin.ext_iff]), sum_singleton]
          dsimp only [μ]; simp only [ha0, ↓reduceIte]; split_ifs <;> first | omega | ring
        · refine sum_congr rfl fun r hr => ?_
          have h2 := (mem_filter.mp hr).2
          dsimp only [μ]; rw [if_neg ha0, if_neg (by omega), if_neg (by omega), if_pos h2.2]; ring
      rw [hsplit]
      have h01 : (1 / 2 : ℚ) * (β ⟨0, by omega⟩ b : ℚ) + (1 / 2 : ℚ) * (β ⟨1, by omega⟩ b : ℚ) =
          if b.val = 1 then 1 else 0 := by
        dsimp only [β]
        by_cases hb0 : b.val = 0
        · simp [hb0]
        · by_cases hb1 : b.val = 1
          · simp [hb0, hb1]; norm_num
          · simp [hb0, hb1]
      rw [h01]
      -- Compute ∑_{2 ≤ r ≤ a} β r b = (if 2 ≤ b ≤ a then 1 else 0) - (if 1 ≤ b ≤ a - 1 then 1 else 0)
      have htel : ∑ r ∈ univ.filter (fun r : Fin d => 2 ≤ r.val ∧ r.val ≤ a.val), (β r b : ℚ) =
          (if 2 ≤ b.val ∧ b.val ≤ a.val then (1 : ℚ) else 0) -
          (if 1 ≤ b.val ∧ b.val + 1 ≤ a.val then (1 : ℚ) else 0) := by
        calc ∑ r ∈ univ.filter (fun r : Fin d => 2 ≤ r.val ∧ r.val ≤ a.val), (β r b : ℚ)
            = (∑ r ∈ univ.filter (fun r : Fin d => 2 ≤ r.val ∧ r.val ≤ a.val), if b.val = r.val then (1 : ℚ) else 0) -
              (∑ r ∈ univ.filter (fun r : Fin d => 2 ≤ r.val ∧ r.val ≤ a.val), if b.val = r.val - 1 then (1 : ℚ) else 0) := by
                rw [← sum_sub_distrib]
                refine sum_congr rfl fun r hr => ?_
                have h2 := (mem_filter.mp hr).2
                have h21 : 2 ≤ r.val := h2.1
                dsimp only [β]; rw [if_neg (by omega), if_neg (by omega)]
                simp only [Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_zero]
                split_ifs <;> first | omega | norm_num | ring
          _ = _ := by
                congr 1
                · split_ifs with hb
                  · rw [Finset.sum_eq_single b]
                    · simp
                    · intro r _ hrb; rw [if_neg (fun h => hrb (Fin.ext h.symm))]
                    · intro h; exact (h (mem_filter.mpr ⟨mem_univ _, hb⟩)).elim
                  · exact sum_eq_zero fun r hr => by
                      have h2 := (mem_filter.mp hr).2
                      exact if_neg (fun h => hb ⟨by omega, by omega⟩)
                · split_ifs with hb
                  · rw [Finset.sum_eq_single (⟨b.val + 1, by omega⟩ : Fin d)]
                    · simp
                    · intro r hr hrb; have h2 := (mem_filter.mp hr).2
                      rw [if_neg (fun h => hrb (Fin.ext (by dsimp; omega)))]
                    · intro h; exact (h (mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩)).elim
                  · exact sum_eq_zero fun r hr => by
                      have h2 := (mem_filter.mp hr).2
                      exact if_neg (fun h => hb ⟨by omega, by omega⟩)
      rw [htel]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
  let c_of : Fin 48 → Fin d → ℤ := fun i =>
    if hi : i ∈ C then (hrow_span i hi).choose else 0
  have hc_of : ∀ i ∈ C, rowQ i = ∑ r : Fin d, (c_of i r : ℚ) • α r := fun i hi => by
    simp only [c_of, dif_pos hi]; exact (hrow_span i hi).choose_spec
  let rvec : Fin 48 → Fin d → ℤ := fun i a => ∑ r : Fin d, c_of i r * β r a
  have hrvec_ip : ∀ i ∈ C, ∀ j ∈ C, (∑ a : Fin d, (rvec i a : ℚ) * (rvec j a : ℚ)) = (G i j : ℚ) := by
    intro i hi j hj
    rw [← hip_row i j, hc_of i hi, hc_of j hj, ip48_sum_left]
    simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, ← hβ_ip]
    calc ∑ a : Fin d, (rvec i a : ℚ) * (rvec j a : ℚ)
        = ∑ a : Fin d, (∑ r : Fin d, (c_of i r : ℚ) * (β r a : ℚ)) *
            (∑ s : Fin d, (c_of j s : ℚ) * (β s a : ℚ)) := by
            refine sum_congr rfl fun a _ => by dsimp [rvec]; push_cast; rfl
      _ = ∑ r : Fin d, ∑ s : Fin d, (c_of i r : ℚ) * ((c_of j s : ℚ) *
            ∑ a : Fin d, (β r a : ℚ) * (β s a : ℚ)) := by
            simp_rw [sum_mul, mul_sum]
            rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
            rw [sum_comm]; refine sum_congr rfl fun s _ => ?_
            exact sum_congr rfl fun a _ => by ring
  -- Frame identity for ANY w : Fin d → ℚ!
  have hframe_D : ∀ w : Fin d → ℚ, ∑ i ∈ C, (∑ a, w a * (rvec i a : ℚ)) ^ 2 = 12 * ∑ a, (w a) ^ 2 := by
    intro w
    let μ : Fin d → ℚ := fun r => ∑ a : Fin d, w a * (hβ_basis a).choose r
    have hw_eq : ∀ b : Fin d, ∑ r : Fin d, μ r * (β r b : ℚ) = w b := fun b => by
      calc ∑ r : Fin d, μ r * (β r b : ℚ)
          = ∑ a : Fin d, w a * (∑ r : Fin d, (hβ_basis a).choose r * (β r b : ℚ)) := by
              simp only [μ, sum_mul, mul_sum]; rw [sum_comm]
              exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => by ring
        _ = ∑ a : Fin d, w a * (if b = a then (1 : ℚ) else 0) :=
              sum_congr rfl fun a _ => by rw [(hβ_basis a).choose_spec b]
        _ = w b := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro a _ hab; rw [if_neg (Ne.symm hab), mul_zero]
              · intro h; exact (h (mem_univ b)).elim
    let v : Fin 48 → ℚ := ∑ r : Fin d, μ r • α r
    have hv_VC : v ∈ Submodule.span ℚ (rowQ '' (C : Set (Fin 48))) :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hα_VC r)
    have hframe_v : ∑ j ∈ C, ip48 v (rowQ j) • rowQ j = (12 : ℚ) • v := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_VC
      · rintro _ ⟨i, hi, rfl⟩
        ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hip_row, rowQ]
        have hsplit : ∑ j : Fin 48, (G i j : ℚ) * (G j k : ℚ) =
            ∑ j ∈ C, (G i j : ℚ) * (G j k : ℚ) := by
          symm; exact sum_subset (subset_univ _) fun j _ hj => by rw [hCiso i hi j hj]; simp
        rw [← hsplit]
        have : ∑ j : Fin 48, (G i j : ℚ) * (G j k : ℚ) = ((∑ j : Fin 48, G i j * G j k : ℤ) : ℚ) := by
          push_cast; rfl
        rw [this, hframe i k]; push_cast; rfl
      · simp [ip48]
      · intro x y _ _ ihx ihy; simp only [ip48_add_left, add_smul, sum_add_distrib, ihx, ihy, smul_add]
      · intro a x _ ihx; simp only [ip48_smul_left, mul_smul, ← smul_sum, ihx, smul_comm a (12 : ℚ)]
    have hv_ip_row : ∀ i ∈ C, ip48 v (rowQ i) = ∑ a : Fin d, w a * (rvec i a : ℚ) := fun i hi => by
      dsimp only [v]; rw [hc_of i hi, ip48_sum_left]
      simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, ← hβ_ip]
      calc ∑ r : Fin d, ∑ s : Fin d, μ r * ((c_of i s : ℚ) * ∑ a : Fin d, (β r a : ℚ) * (β s a : ℚ))
          = ∑ a : Fin d, (∑ r : Fin d, μ r * (β r a : ℚ)) * (∑ s : Fin d, (c_of i s : ℚ) * (β s a : ℚ)) := by
              simp_rw [sum_mul, mul_sum]
              conv_lhs => arg 2; ext r; rw [sum_comm]
              rw [sum_comm]
              exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
        _ = ∑ a : Fin d, w a * (rvec i a : ℚ) :=
              sum_congr rfl fun a _ => by rw [hw_eq a]; dsimp [rvec]; push_cast; rfl
    have hv_norm : ip48 v v = ∑ a : Fin d, (w a) ^ 2 := by
      dsimp only [v]; rw [ip48_sum_left]
      simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, ← hβ_ip]
      calc ∑ r : Fin d, ∑ s : Fin d, μ r * (μ s * ∑ a : Fin d, (β r a : ℚ) * (β s a : ℚ))
          = ∑ a : Fin d, (∑ r : Fin d, μ r * (β r a : ℚ)) * (∑ s : Fin d, μ s * (β s a : ℚ)) := by
              simp_rw [sum_mul, mul_sum]
              conv_lhs => arg 2; ext r; rw [sum_comm]
              rw [sum_comm]
              exact sum_congr rfl fun a _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
        _ = ∑ a : Fin d, (w a) ^ 2 := sum_congr rfl fun a _ => by rw [hw_eq a, sq]
    have hparse := congrArg (fun u => ip48 u v) hframe_v
    rw [ip48_sum_left, ip48_smul_left] at hparse
    have hparse' : ∑ i ∈ C, (ip48 v (rowQ i)) ^ 2 = 12 * ip48 v v := by
      calc ∑ i ∈ C, (ip48 v (rowQ i)) ^ 2
          = ∑ i ∈ C, ip48 (ip48 v (rowQ i) • rowQ i) v :=
              sum_congr rfl fun i _ => by rw [ip48_smul_left, ip48_comm (rowQ i) v, sq]
        _ = 12 * ip48 v v := hparse
    rw [← hv_norm, ← hparse']
    exact sum_congr rfl fun i hi => by rw [hv_ip_row i hi]
  -- Deduce: ∑ i ∈ C, (rvec i a)^2 = 12, and for a ≠ b: ∑ i ∈ C, rvec i a * rvec i b = 0!
  have hdeg12 : ∀ a : Fin d, ∑ i ∈ C, rvec i a * rvec i a = 12 := fun a => by
    have h := hframe_D (fun x => if x = a then 1 else 0)
    have hl : ∑ i ∈ C, (∑ x : Fin d, (if x = a then (1 : ℚ) else 0) * (rvec i x : ℚ)) ^ 2 =
        ((∑ i ∈ C, rvec i a * rvec i a : ℤ) : ℚ) := by
      push_cast; refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single a (fun x _ hxa => by simp [hxa]) (fun h => (h (mem_univ a)).elim)]; simp [sq]
    have hr : ∑ x : Fin d, (if x = a then (1 : ℚ) else 0) ^ 2 = 1 := by
      rw [Finset.sum_eq_single a (fun x _ hxa => by simp [hxa]) (fun h => (h (mem_univ a)).elim)]; simp
    rw [hl, hr] at h; exact_mod_cast (by linarith : ((∑ i ∈ C, rvec i a * rvec i a : ℤ) : ℚ) = 12)
  have hcross0 : ∀ a b : Fin d, a ≠ b → ∑ i ∈ C, rvec i a * rvec i b = 0 := fun a b hab => by
    let w : Fin d → ℚ := fun x => if x = a then 1 else if x = b then 1 else 0
    have h := hframe_D w
    have hsum_w : ∀ i ∈ C, ∑ x : Fin d, w x * (rvec i x : ℚ) = (rvec i a : ℚ) + (rvec i b : ℚ) := fun i _ => by
      have : ∑ x : Fin d, w x * (rvec i x : ℚ) = ∑ x ∈ ({a, b} : Finset (Fin d)), w x * (rvec i x : ℚ) := by
        symm; exact sum_subset (subset_univ _) fun x _ hx => by
          simp only [mem_insert, mem_singleton] at hx
          simp [w, show x ≠ a from fun h => hx (Or.inl h), show x ≠ b from fun h => hx (Or.inr h)]
      rw [this, sum_insert (by simp [hab]), sum_singleton]; simp [w, hab, hab.symm]
    have hw2 : ∑ x : Fin d, (w x) ^ 2 = 2 := by
      have : ∑ x : Fin d, (w x) ^ 2 = ∑ x ∈ ({a, b} : Finset (Fin d)), (w x) ^ 2 := by
        symm; exact sum_subset (subset_univ _) fun x _ hx => by
          simp only [mem_insert, mem_singleton] at hx
          simp [w, show x ≠ a from fun h => hx (Or.inl h), show x ≠ b from fun h => hx (Or.inr h)]
      rw [this, sum_insert (by simp [hab]), sum_singleton]; simp [w, hab, hab.symm]; norm_num
    rw [hw2] at h
    have hl : ∑ i ∈ C, (∑ x : Fin d, w x * (rvec i x : ℚ)) ^ 2 =
        ((∑ i ∈ C, rvec i a * rvec i a : ℤ) : ℚ) + ((∑ i ∈ C, rvec i b * rvec i b : ℤ) : ℚ) +
        2 * ((∑ i ∈ C, rvec i a * rvec i b : ℤ) : ℚ) := by
      calc ∑ i ∈ C, (∑ x : Fin d, w x * (rvec i x : ℚ)) ^ 2
          = ∑ i ∈ C, ((rvec i a : ℚ) * (rvec i a : ℚ) + (rvec i b : ℚ) * (rvec i b : ℚ) +
              2 * ((rvec i a : ℚ) * (rvec i b : ℚ))) :=
              sum_congr rfl fun i hi => by rw [hsum_w i hi]; ring
        _ = _ := by simp only [sum_add_distrib, ← mul_sum]; push_cast; rfl
    rw [hl, hdeg12 a, hdeg12 b] at h
    have hcast : ((∑ i ∈ C, rvec i a * rvec i b : ℤ) : ℚ) = ∑ i ∈ C, (rvec i a : ℚ) * (rvec i b : ℚ) := by
      push_cast; rfl
    exact_mod_cast (by norm_num at h; rw [← hcast] at h; linarith : ((∑ i ∈ C, rvec i a * rvec i b : ℤ) : ℚ) = 0)
  -- Also ∑ i ∈ C, rvec i a = 0 for all a, and each rvec i has norm² 2 (so supported on 2 coords with ±1)!
  have hsum_C_zero : ∀ a : Fin d, ∑ i ∈ C, rvec i a = 0 := by
    have hrow_sum_C : ∀ j ∈ C, ∑ i ∈ C, G i j = 0 := fun j hj => by
      have h := hrows j
      have hsplit : ∑ i : Fin 48, G i j = ∑ i ∈ C, G i j := by
        symm; exact sum_subset (subset_univ _) fun i _ hi => by rw [hsymm i j, hCiso j hj i hi]
      rw [← hsplit]; exact (by simpa [hsymm] using h)
    let S : Fin d → ℤ := fun a => ∑ i ∈ C, rvec i a
    have hS2 : ∑ a : Fin d, (S a : ℚ) * (S a : ℚ) = 0 := by
      calc ∑ a : Fin d, (S a : ℚ) * (S a : ℚ)
          = ∑ i ∈ C, ∑ j ∈ C, ∑ a : Fin d, (rvec i a : ℚ) * (rvec j a : ℚ) := by
              simp only [S, Int.cast_sum, sum_mul, mul_sum]
              rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
              rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => mul_comm _ _
        _ = ∑ i ∈ C, ∑ j ∈ C, (G i j : ℚ) :=
              sum_congr rfl fun i hi => sum_congr rfl fun j hj => hrvec_ip i hi j hj
        _ = ∑ j ∈ C, ((∑ i ∈ C, G i j : ℤ) : ℚ) := by rw [sum_comm]; simp
        _ = 0 := sum_eq_zero fun j hj => by rw [hrow_sum_C j hj]; simp
    intro a
    have hle : (S a : ℚ) * (S a : ℚ) ≤ 0 :=
      hS2 ▸ single_le_sum (fun b _ => mul_self_nonneg (S b : ℚ)) (mem_univ a)
    have h0 : (S a : ℚ) = 0 := mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
    exact_mod_cast h0
  have hrvec_sq : ∀ i ∈ C, ∑ a : Fin d, rvec i a * rvec i a = 2 := fun i hi => by
    have h := hrvec_ip i hi i hi; rw [hdiag i] at h; exact_mod_cast h
  have hrvec_coord : ∀ i ∈ C, ∀ a : Fin d, rvec i a = -1 ∨ rvec i a = 0 ∨ rvec i a = 1 := fun i hi a => by
    have hle : rvec i a * rvec i a ≤ 2 := by
      rw [← hrvec_sq i hi]; exact single_le_sum (fun b _ => mul_self_nonneg _) (mem_univ a)
    have h1 : rvec i a ≤ 1 := by nlinarith
    have h2 : -1 ≤ rvec i a := by nlinarith
    omega
  have hrvec_two : ∀ i ∈ C, ∃ a b : Fin d, a ≠ b ∧ (rvec i a = 1 ∨ rvec i a = -1) ∧
      (rvec i b = 1 ∨ rvec i b = -1) ∧ ∀ x : Fin d, x ≠ a → x ≠ b → rvec i x = 0 := by
    intro i hi
    let sup := univ.filter fun a : Fin d => rvec i a ≠ 0
    have hcard : sup.card = 2 := by
      have hsum : ∑ a : Fin d, rvec i a * rvec i a = (sup.card : ℤ) := by
        calc ∑ a : Fin d, rvec i a * rvec i a = ∑ a ∈ sup, (1 : ℤ) := by
              rw [sum_filter]; refine sum_congr rfl fun a _ => ?_
              rcases hrvec_coord i hi a with h | h | h <;> simp [h]
          _ = (sup.card : ℤ) := by simp
      rw [hrvec_sq i hi] at hsum; omega
    let es := sup.equivFinOfCardEq hcard
    refine ⟨(es.symm 0).1, (es.symm 1).1,
      fun h => (by decide : (0 : Fin 2) ≠ 1) (es.symm.injective (Subtype.ext h)), ?_, ?_, ?_⟩
    · rcases hrvec_coord i hi (es.symm 0).1 with h | h | h
      · exact Or.inr h
      · exact ((mem_filter.mp (es.symm 0).2).2 h).elim
      · exact Or.inl h
    · rcases hrvec_coord i hi (es.symm 1).1 with h | h | h
      · exact Or.inr h
      · exact ((mem_filter.mp (es.symm 1).2).2 h).elim
      · exact Or.inl h
    · intro x hxa hxb
      by_contra hne0
      have hx : x ∈ sup := mem_filter.mpr ⟨mem_univ _, hne0⟩
      obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2, es ⟨x, hx⟩ = idx := ⟨_, rfl⟩
      have hxeq : x = (es.symm idx).1 := by rw [← hidx]; simp
      fin_cases idx
      · exact hxa hxeq
      · exact hxb hxeq
  -- Mod-3 coloring via z a = ∑ j ∈ X0 ∩ C, rvec j a!
  let z : Fin d → ℤ := fun a => ∑ j ∈ X0 ∩ C, rvec j a
  have hz_ip : ∀ i ∈ C, (∑ a : Fin d, z a * rvec i a) % 3 = 2 := by
    intro i hi
    have h1 : ∑ a : Fin d, (z a : ℚ) * (rvec i a : ℚ) = ∑ j ∈ X0 ∩ C, (G i j : ℚ) := by
      calc ∑ a : Fin d, (z a : ℚ) * (rvec i a : ℚ)
          = ∑ j ∈ X0 ∩ C, ∑ a : Fin d, (rvec j a : ℚ) * (rvec i a : ℚ) := by
              simp only [z, Int.cast_sum, sum_mul]; rw [sum_comm]
        _ = ∑ j ∈ X0 ∩ C, (G j i : ℚ) :=
              sum_congr rfl fun j hj => hrvec_ip j (mem_inter.mp hj).2 i hi
        _ = ∑ j ∈ X0 ∩ C, (G i j : ℚ) := sum_congr rfl fun j _ => by rw [hsymm j i]
    have h1Z : ∑ a : Fin d, z a * rvec i a = ∑ j ∈ X0 ∩ C, G i j := by exact_mod_cast h1
    have hsplit : ∑ j ∈ X0, G i j = ∑ j ∈ X0 ∩ C, G i j := by
      symm; exact sum_subset inter_subset_left fun j hjX hjnot =>
        hCiso i hi j (fun hjC => hjnot (mem_inter.mpr ⟨hjX, hjC⟩))
    rw [h1Z, ← hsplit]; exact hres0 i
  -- For every a ≠ b with z a % 3 ≠ 0 and z b % 3 ≠ 0, NO root in C is supported on {a, b}!
  have hno_both_nz : ∀ a b : Fin d, a ≠ b → z a % 3 ≠ 0 → z b % 3 ≠ 0 →
      ∀ i ∈ C, rvec i a * rvec i b = 0 := by
    intro a b hab hza hzb
    -- Either (z a + z b) % 3 = 0 (so no i has rvec i a * rvec i b = 1), or (z a - z b) % 3 = 0 (so no i has -1)!
    have hpos_or_neg : (∀ i ∈ C, rvec i a * rvec i b ≠ 1) ∨ (∀ i ∈ C, rvec i a * rvec i b ≠ -1) := by
      by_cases hsum3 : (z a + z b) % 3 = 0
      · left; intro i hi h1
        obtain ⟨u, v, huv, hu, hv, hoth⟩ := hrvec_two i hi
        have hdot : ∑ x : Fin d, z x * rvec i x = z a * rvec i a + z b * rvec i b := by
          have ha_ne0 : rvec i a ≠ 0 := fun h => by simp [h] at h1
          have hb_ne0 : rvec i b ≠ 0 := fun h => by simp [h] at h1
          have hsub : ∑ x : Fin d, z x * rvec i x = ∑ x ∈ ({a, b} : Finset (Fin d)), z x * rvec i x := by
            symm; exact sum_subset (subset_univ _) fun x _ hx => by
              simp only [mem_insert, mem_singleton] at hx
              have hxa : x ≠ a := fun h => hx (Or.inl h)
              have hxb : x ≠ b := fun h => hx (Or.inr h)
              have hpair : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
                have ha_uv : a = u ∨ a = v := by by_contra h; push Not at h; exact ha_ne0 (hoth a h.1 h.2)
                have hb_uv : b = u ∨ b = v := by by_contra h; push Not at h; exact hb_ne0 (hoth b h.1 h.2)
                rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
                · exact (hab rfl).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact (hab rfl).elim
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hoth x hxa hxb, mul_zero]
              · rw [hoth x hxb hxa, mul_zero]
          rw [hsub, sum_insert (by simp [hab]), sum_singleton]
        have h2 := hz_ip i hi; rw [hdot] at h2
        rcases hrvec_coord i hi a with ha | ha | ha <;> rcases hrvec_coord i hi b with hb | hb | hb <;>
          simp [ha, hb] at h1 h2 <;> omega
      · right; intro i hi hm1
        have hsub3 : (z a - z b) % 3 = 0 := by
          have h1 : z a % 3 = 1 ∨ z a % 3 = 2 := by omega
          have h2 : z b % 3 = 1 ∨ z b % 3 = 2 := by omega
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
        obtain ⟨u, v, huv, hu, hv, hoth⟩ := hrvec_two i hi
        have hdot : ∑ x : Fin d, z x * rvec i x = z a * rvec i a + z b * rvec i b := by
          have ha_ne0 : rvec i a ≠ 0 := fun h => by simp [h] at hm1
          have hb_ne0 : rvec i b ≠ 0 := fun h => by simp [h] at hm1
          have hsub : ∑ x : Fin d, z x * rvec i x = ∑ x ∈ ({a, b} : Finset (Fin d)), z x * rvec i x := by
            symm; exact sum_subset (subset_univ _) fun x _ hx => by
              simp only [mem_insert, mem_singleton] at hx
              have hxa : x ≠ a := fun h => hx (Or.inl h)
              have hxb : x ≠ b := fun h => hx (Or.inr h)
              have hpair : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
                have ha_uv : a = u ∨ a = v := by by_contra h; push Not at h; exact ha_ne0 (hoth a h.1 h.2)
                have hb_uv : b = u ∨ b = v := by by_contra h; push Not at h; exact hb_ne0 (hoth b h.1 h.2)
                rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
                · exact (hab rfl).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact (hab rfl).elim
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hoth x hxa hxb, mul_zero]
              · rw [hoth x hxb hxa, mul_zero]
          rw [hsub, sum_insert (by simp [hab]), sum_singleton]
        have h2 := hz_ip i hi; rw [hdot] at h2
        rcases hrvec_coord i hi a with ha | ha | ha <;> rcases hrvec_coord i hi b with hb | hb | hb <;>
          simp [ha, hb] at hm1 h2 <;> omega
    -- Since ∑ i ∈ C, rvec i a * rvec i b = 0 and all terms are in {-1, 0, 1}, all terms are 0!
    have hvals : ∀ i ∈ C, rvec i a * rvec i b = -1 ∨ rvec i a * rvec i b = 0 ∨ rvec i a * rvec i b = 1 :=
      fun i hi => by
        rcases hrvec_coord i hi a with ha | ha | ha <;> rcases hrvec_coord i hi b with hb | hb | hb <;>
          simp [ha, hb]
    have hsum0 := hcross0 a b hab
    rcases hpos_or_neg with hno1 | hnom1
    · have hnonpos : ∀ i ∈ C, rvec i a * rvec i b ≤ 0 := fun i hi => by
        rcases hvals i hi with h | h | h; omega; omega; exact (hno1 i hi h).elim
      intro i hi
      have hge : 0 ≤ rvec i a * rvec i b := by
        have hle : -(rvec i a * rvec i b) ≤ ∑ j ∈ C, -(rvec j a * rvec j b) :=
          single_le_sum (f := fun j => -(rvec j a * rvec j b)) (fun j hj => by linarith [hnonpos j hj]) hi
        rw [sum_neg_distrib, hsum0] at hle; linarith
      exact le_antisymm (hnonpos i hi) hge
    · have hnonneg : ∀ i ∈ C, 0 ≤ rvec i a * rvec i b := fun i hi => by
        rcases hvals i hi with h | h | h; exact (hnom1 i hi h).elim; omega; omega
      intro i hi
      have hle : rvec i a * rvec i b ≤ 0 :=
        hsum0 ▸ single_le_sum hnonneg hi
      exact le_antisymm hle (hnonneg i hi)
  -- Pick any i0 ∈ C; its support {a0, b0} must have some b with z b % 3 ≠ 0!
  obtain ⟨i0, hi0⟩ := hCne
  obtain ⟨a0, b0, hab0, ha0, hb0, hoth0⟩ := hrvec_two i0 hi0
  have hdot0 : ∑ x : Fin d, z x * rvec i0 x = z a0 * rvec i0 a0 + z b0 * rvec i0 b0 := by
    have hsub : ∑ x : Fin d, z x * rvec i0 x = ∑ x ∈ ({a0, b0} : Finset (Fin d)), z x * rvec i0 x := by
      symm; exact sum_subset (subset_univ _) fun x _ hx => by
        simp only [mem_insert, mem_singleton] at hx
        rw [hoth0 x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)), mul_zero]
    rw [hsub, sum_insert (by simp [hab0]), sum_singleton]
  have hz_ex : ∃ b : Fin d, z b % 3 ≠ 0 := by
    have h2 := hz_ip i0 hi0; rw [hdot0] at h2
    by_contra h; push Not at h
    have ha := h a0; have hb := h b0
    rcases ha0 with ha0' | ha0' <;> rcases hb0 with hb0' | hb0' <;> rw [ha0', hb0'] at h2 <;> omega
  obtain ⟨b, hzb⟩ := hz_ex
  -- For EVERY i ∈ C with rvec i b ≠ 0, its other coordinate a has z a % 3 = 0, so (z b * rvec i b) % 3 = 2!
  have hsame_sign : ∀ i ∈ C, rvec i b ≠ 0 → (z b * rvec i b) % 3 = 2 := by
    intro i hi hne
    obtain ⟨u, v, huv, hu, hv, hoth⟩ := hrvec_two i hi
    have hb_uv : b = u ∨ b = v := by by_contra h; push Not at h; exact hne (hoth b h.1 h.2)
    have hex_a : ∃ a : Fin d, a ≠ b ∧ rvec i a ≠ 0 ∧ ∀ x, x ≠ a → x ≠ b → rvec i x = 0 := by
      rcases hb_uv with rfl | rfl
      · exact ⟨v, huv.symm, by rcases hv with h | h <;> omega, fun x hxv hxb => hoth x hxb hxv⟩
      · exact ⟨u, huv, by rcases hu with h | h <;> omega, fun x hxu hxb => hoth x hxu hxb⟩
    obtain ⟨a, hab, hra, hoth_ab⟩ := hex_a
    have hza0 : z a % 3 = 0 := by
      by_contra hza
      exact mul_ne_zero hra hne (hno_both_nz a b hab hza hzb i hi)
    have hdot : ∑ x : Fin d, z x * rvec i x = z a * rvec i a + z b * rvec i b := by
      have hsub : ∑ x : Fin d, z x * rvec i x = ∑ x ∈ ({a, b} : Finset (Fin d)), z x * rvec i x := by
        symm; exact sum_subset (subset_univ _) fun x _ hx => by
          simp only [mem_insert, mem_singleton] at hx
          rw [hoth_ab x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)), mul_zero]
      rw [hsub, sum_insert (by simp [hab]), sum_singleton]
    have h2 := hz_ip i hi; rw [hdot] at h2
    rcases hrvec_coord i hi a with ha | ha | ha <;> rw [ha] at h2 <;> omega
  -- Thus all 12 nonzero entries rvec i b have the SAME sign (all +1 if z b % 3 = 2, all -1 if z b % 3 = 1)!
  by_cases hzb2 : z b % 3 = 2
  · have hnn : ∀ i ∈ C, rvec i b = rvec i b * rvec i b := fun i hi => by
      rcases hrvec_coord i hi b with h | h | h
      · have := hsame_sign i hi (by omega); rw [h] at this; omega
      · simp [h]
      · simp [h]
    have hsum12 : ∑ i ∈ C, rvec i b = 12 := by
      rw [← hdeg12 b]; exact sum_congr rfl hnn
    linarith [hsum_C_zero b]
  · have hzb1 : z b % 3 = 1 := by omega
    have hnp : ∀ i ∈ C, -rvec i b = rvec i b * rvec i b := fun i hi => by
      rcases hrvec_coord i hi b with h | h | h
      · simp [h]
      · simp [h]
      · have := hsame_sign i hi (by omega); rw [h] at this; omega
    have hsum12 : -(∑ i ∈ C, rvec i b) = 12 := by
      rw [← sum_neg_distrib, ← hdeg12 b]; exact sum_congr rfl hnp
    linarith [hsum_C_zero b]

/-- Bilinearity helper for `ip9` of integer linear combinations of `e8Simple`. -/
lemma ip9_e8_lincomb (c1 c2 : Fin 8 → ℤ) :
    ip9 (∑ k : Fin 8, fun a => c1 k * e8Simple k a) (∑ l : Fin 8, fun a => c2 l * e8Simple l a) =
    ∑ k : Fin 8, ∑ l : Fin 8, c1 k * (c2 l * ip9 (e8Simple k) (e8Simple l)) := by
  rw [ip9_sum_left univ _ (fun k _ => isE8_smul (c1 k) (isE8_e8Simple k))
    (isE8_sum univ _ fun l _ => isE8_smul (c2 l) (isE8_e8Simple l))]
  refine sum_congr rfl fun k _ => ?_
  rw [ip9_sum_right univ (isE8_smul (c1 k) (isE8_e8Simple k)) _
    (fun l _ => isE8_smul (c2 l) (isE8_e8Simple l))]
  refine sum_congr rfl fun l _ => ?_
  rw [ip9_smul_left (c1 k) (isE8_e8Simple k) (isE8_smul (c2 l) (isE8_e8Simple l)),
    ip9_comm (e8Simple k) (fun a => c2 l * e8Simple l a),
    ip9_smul_left (c2 l) (isE8_e8Simple l) (isE8_e8Simple k),
    ip9_comm (e8Simple l) (e8Simple k)]

/-- Steps 1–5 of `h3_proof`: embed the 48 rows into `E₈` as 3-subset triples `3·1_{T i} - 1`. -/
lemma h3_e8_triples
    (G : Fin 48 → Fin 48 → ℤ) (X : Fin 144 → Finset (Fin 48))
    (hsymm : ∀ i j, G i j = G j i) (hdiag : ∀ i, G i i = 2)
    (hrows : ∀ i, ∑ j, G i j = 0) (hframe : ∀ i j, ∑ k, G i k * G k j = 12 * G i j)
    (hirr : ∀ S : Finset (Fin 48), S.card = 12 → ∃ i ∈ S, ∃ j ∉ S, G i j ≠ 0)
    (hres : ∀ b i, (∑ j ∈ X b, G i j) % 3 = 2) :
    ∃ (R : Fin 48 → Fin 9 → ℤ) (T : Fin 48 → Finset (Fin 9)),
      (∀ i, IsE8 (R i)) ∧
      (∀ i j, ip9 (R i) (R j) = G i j) ∧
      (∀ u : Fin 9 → ℤ, IsE8 u →
        (∑ i : Fin 48, ip9 u (R i) ^ 2 = 12 * ip9 u u) ∧ (∑ i : Fin 48, ip9 u (R i) = 0)) ∧
      (∀ i, ip9 cStar (R i) = -1 ∨ ip9 cStar (R i) = 2) ∧
      (∀ u : Fin 9 → ℤ, IsE8 u → ∃ f : Fin 48 → ℤ, u = ∑ i : Fin 48, fun x => f i * R i x) ∧
      (∀ i a, R i a = if a ∈ T i then 2 else -1) ∧
      (∀ i, (T i).card = 3) ∧
      (∀ i j, G i j = ((T i ∩ T j).card : ℤ) - 1) ∧
      (∀ a : Fin 9, (univ.filter fun i : Fin 48 => a ∈ T i).card = 16) ∧
      (∀ a b : Fin 9, a ≠ b → (univ.filter fun i : Fin 48 => a ∈ T i ∧ b ∈ T i).card = 4) := by
  classical
  let rowQ : Fin 48 → Fin 48 → ℚ := fun i k => (G i k : ℚ)
  have hip_row : ∀ i j : Fin 48, ip48 (rowQ i) (rowQ j) = (G i j : ℚ) := fun i j => by
    unfold ip48 rowQ
    have : ∑ k : Fin 48, (G i k : ℚ) * (G j k : ℚ) = ((∑ k : Fin 48, G i k * G k j : ℤ) : ℚ) := by
      push_cast; exact sum_congr rfl fun k _ => by rw [hsymm j k]
    rw [this, hframe i j]; push_cast; ring
  -- Step 1: No G i j = -2 (by hres 0)!
  have hne_m2 : ∀ i j : Fin 48, G i j ≠ -2 := by
    intro i j hm2
    have h0 : ip48 (rowQ i + rowQ j) (rowQ i + rowQ j) = 0 := by
      rw [ip48_add_left, ip48_add_right, ip48_add_right, hip_row, hip_row, hip_row, hip_row,
        hdiag i, hdiag j, hsymm j i, hm2]; norm_num
    have hneg : rowQ j = -rowQ i := eq_neg_of_add_eq_zero_right (ip48_self_eq_zero.mp h0)
    have hGneg : ∀ k : Fin 48, G j k = -G i k := fun k => by
      have := congrFun hneg k; dsimp only [rowQ, Pi.neg_apply] at this; exact_mod_cast this
    have hs1 := hres 0 i; have hs2 := hres 0 j
    have hsum_neg : ∑ k ∈ X 0, G j k = -(∑ k ∈ X 0, G i k) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => hGneg k
    rw [hsum_neg] at hs2; omega
  -- Step 2: Connected components of the non-orthogonality graph on Fin 48
  let adjG : Fin 48 → Fin 48 → Prop := fun i j => G i j ≠ 0
  let comp (i0 : Fin 48) : Finset (Fin 48) :=
    univ.filter fun j => Relation.ReflTransGen adjG i0 j
  have hcomp_mem : ∀ i0, i0 ∈ comp i0 := fun i0 => mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  have hcomp_iso : ∀ i0, ∀ i ∈ comp i0, ∀ j ∉ comp i0, G i j = 0 := by
    intro i0 i hi j hj
    by_contra hne
    exact hj (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.tail hne⟩)
  have hcomp_conn : ∀ i0, ∀ i ∈ comp i0, ∀ j ∈ comp i0,
      Relation.ReflTransGen (fun a b => a ∈ comp i0 ∧ b ∈ comp i0 ∧ G a b ≠ 0) i j := by
    intro i0 i hi j hj
    -- First lift any ReflTransGen adjG from i0 to x into comp i0
    have lift : ∀ x, Relation.ReflTransGen adjG i0 x →
        Relation.ReflTransGen (fun a b => a ∈ comp i0 ∧ b ∈ comp i0 ∧ G a b ≠ 0) i0 x := by
      intro x hx
      induction hx with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c h1 hbc ih =>
        exact ih.tail ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h1.tail hbc⟩, hbc⟩
    have hsym_rel : ∀ a b, (a ∈ comp i0 ∧ b ∈ comp i0 ∧ G a b ≠ 0) →
        (b ∈ comp i0 ∧ a ∈ comp i0 ∧ G b a ≠ 0) := fun a b ⟨ha, hb, h⟩ => ⟨hb, ha, hsymm a b ▸ h⟩
    have hrev : ∀ x, Relation.ReflTransGen (fun a b => a ∈ comp i0 ∧ b ∈ comp i0 ∧ G a b ≠ 0) i0 x →
        Relation.ReflTransGen (fun a b => a ∈ comp i0 ∧ b ∈ comp i0 ∧ G a b ≠ 0) x i0 := by
      intro x hx; induction hx with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact (Relation.ReflTransGen.single (r := fun a b => a ∈ comp i0 ∧ b ∈ comp i0 ∧ G a b ≠ 0) (hsym_rel b c hbc)).trans ih
    exact (hrev i (lift i (mem_filter.mp hi).2)).trans (lift j (mem_filter.mp hj).2)
  -- Every component C = comp i0 has C.card = 6 * d with d ≥ 3 (ruling out d=1 and d=2)!
  have hcomp_ge18 : ∀ i0 : Fin 48, 18 ≤ (comp i0).card ∧ 6 ∣ (comp i0).card := by
    intro i0
    obtain ⟨d, α, hcard, hαL, hα2, hαip, hαli, hLspan, hrowspan, hHconn⟩ :=
      component_simple_roots G hsymm hdiag hrows hframe (comp i0) ⟨i0, hcomp_mem i0⟩
        (hcomp_iso i0) (hcomp_conn i0)
    have hd_pos : 1 ≤ d := by
      have := card_pos.mpr ⟨i0, hcomp_mem i0⟩; omega
    have hd_ne1 : d ≠ 1 := by
      intro hd1
      -- Every i ∈ comp i0 has rowQ i = c 0 • α 0, norm² 2 ⇒ c 0 = ±1 ⇒ rowQ i = ±rowQ i0
      -- Since G i0 i ≠ -2, rowQ i = rowQ i0 for all i ∈ comp i0 ⇒ ∑ i ∈ comp i0, rowQ i = 6 rowQ i0 ≠ 0!
      have hall_eq : ∀ i ∈ comp i0, G i0 i = 2 := by
        intro i hi
        obtain ⟨ci, hci⟩ := hrowspan i hi
        obtain ⟨c0, hc0⟩ := hrowspan i0 (hcomp_mem i0)
        have h0 : Fin 1 := ⟨0, by decide⟩
        have hci' : rowQ i = (ci ⟨0, by omega⟩ : ℚ) • α ⟨0, by omega⟩ := by
          dsimp only [rowQ]; change (fun i k => (G i k : ℚ)) i = _
          rw [hci]; subst hd1; simp
        have hc0' : rowQ i0 = (c0 ⟨0, by omega⟩ : ℚ) • α ⟨0, by omega⟩ := by
          dsimp only [rowQ]; change (fun i k => (G i k : ℚ)) i0 = _
          rw [hc0]; subst hd1; simp
        have hci2 : (ci ⟨0, by omega⟩ : ℚ) ^ 2 = 1 := by
          have := hip_row i i; rw [hdiag i, hci', ip48_smul_left, ip48_smul_right, hα2] at this
          ring_nf at this; linarith
        have hc02 : (c0 ⟨0, by omega⟩ : ℚ) ^ 2 = 1 := by
          have := hip_row i0 i0; rw [hdiag i0, hc0', ip48_smul_left, ip48_smul_right, hα2] at this
          ring_nf at this; linarith
        have hip := hip_row i0 i
        rw [hc0', hci', ip48_smul_left, ip48_smul_right, hα2] at hip
        have hsq : (G i0 i : ℚ) ^ 2 = 4 := by
          rw [← hip]; nlinarith
        have hsqZ : G i0 i * G i0 i = 4 := by exact_mod_cast (by nlinarith : (G i0 i : ℚ) * G i0 i = 4)
        have hne := hne_m2 i0 i
        have hcases : G i0 i = 2 ∨ G i0 i = -2 := by
          have h1 : G i0 i ≤ 2 := by nlinarith
          have h2 : -2 ≤ G i0 i := by nlinarith
          have h3 : G i0 i ≠ 0 := by intro h0; rw [h0] at hsqZ; omega
          have h4 : G i0 i ≠ 1 := by intro h0; rw [h0] at hsqZ; omega
          have h5 : G i0 i ≠ -1 := by intro h0; rw [h0] at hsqZ; omega
          omega
        omega
      have hsum0 : ∑ i ∈ comp i0, G i0 i = 0 := by
        have h := hrows i0
        have hsplit : ∑ i : Fin 48, G i0 i = ∑ i ∈ comp i0, G i0 i := by
          symm; exact sum_subset (subset_univ _) fun j _ hj => hcomp_iso i0 i0 (hcomp_mem i0) j hj
        rw [← hsplit]; exact h
      have hsum12 : ∑ i ∈ comp i0, G i0 i = 12 := by
        calc ∑ i ∈ comp i0, G i0 i = ∑ _i ∈ comp i0, (2 : ℤ) := sum_congr rfl hall_eq
          _ = 12 := by rw [sum_const, hcard, hd1]; norm_num
      omega
    have hd_ne2 : d ≠ 2 := by
      intro hd2
      obtain ⟨i, hi, j, hj, hne⟩ := hirr (comp i0) (by omega)
      exact hne (hcomp_iso i0 i hi j hj)
    exact ⟨by omega, ⟨d, hcard⟩⟩
  -- For comp 0: its card is 6 * d0 with d0 ∈ {3, 4, 5, 8}!
  -- (If d0 = 6 or 7, then 48 - 6*d0 ∈ {6, 12}, pick any j ∉ comp 0, comp j ⊆ (comp 0)ᶜ has card ≥ 18, impossible!)
  have hcomp_disj : ∀ a b : Fin 48, b ∉ comp a → Disjoint (comp a) (comp b) := by
    intro a b hb
    rw [disjoint_left]; intro x hxa hxb
    have hrev : ∀ u v, Relation.ReflTransGen adjG u v → Relation.ReflTransGen adjG v u := by
      intro u v h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        have hzy : adjG z y := by dsimp only [adjG] at hyz ⊢; rw [hsymm z y]; exact hyz
        exact (Relation.ReflTransGen.single hzy).trans ih
    exact hb (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxa).2.trans (hrev b x (mem_filter.mp hxb).2)⟩)
  let C0 := comp 0
  obtain ⟨d0, α0, hcard0, hα0L, hα02, hα0ip, hα0li, hL0span, hrow0span, hH0conn⟩ :=
    component_simple_roots G hsymm hdiag hrows hframe C0 ⟨0, hcomp_mem 0⟩ (hcomp_iso 0) (hcomp_conn 0)
  have hd0_cases : d0 = 3 ∨ d0 = 4 ∨ d0 = 5 ∨ d0 = 8 := by
    have hge : 18 ≤ C0.card := (hcomp_ge18 0).1
    have hle : C0.card ≤ 48 := by simpa using Finset.card_le_univ C0
    by_cases hall : C0 = univ
    · rw [hall, card_univ, Fintype.card_fin] at hcard0; right; right; right; omega
    · have hex : ∃ j : Fin 48, j ∉ C0 := by
        by_contra h; push Not at h; exact hall (eq_univ_iff_forall.mpr h)
      obtain ⟨j, hj⟩ := hex
      have hdisj := hcomp_disj 0 j hj
      have hsum_le : C0.card + (comp j).card ≤ 48 := by
        have := Finset.card_le_univ (C0 ∪ comp j)
        rw [card_union_of_disjoint hdisj] at this; simpa using this
      have hj18 := (hcomp_ge18 j).1
      omega
  -- Classify the Dynkin graph of C0!
  let H0 : SimpleGraph (Fin d0) := SimpleGraph.fromRel (fun r s : Fin d0 => r ≠ s ∧ ip48 (α0 r) (α0 s) = -1)
  have hH0_adj : ∀ r s : Fin d0, H0.Adj r s ↔ r ≠ s ∧ ip48 (α0 r) (α0 s) = -1 := fun r s => by
    simp only [H0, SimpleGraph.fromRel_adj, ne_eq]
    constructor
    · rintro ⟨hne, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, by rw [ip48_comm]; exact h⟩
    · rintro ⟨hne, h⟩; exact ⟨hne, Or.inl ⟨hne, h⟩⟩
  have hH0_pd : ∀ x : Fin d0 → ℤ, (∃ r, x r ≠ 0) → 0 < qform H0 x := by
    intro x ⟨r0, hr0⟩
    let v : Fin 48 → ℚ := ∑ r : Fin d0, (x r : ℚ) • α0 r
    have hv_ne : v ≠ 0 := by
      intro h0
      have hzero := Fintype.linearIndependent_iff.mp hα0li (fun r => (x r : ℚ)) h0 r0
      exact hr0 (by exact_mod_cast hzero)
    have hv_pos : 0 < ip48 v v :=
      lt_of_le_of_ne (ip48_self_nonneg v) (fun h => hv_ne (ip48_self_eq_zero.mp h.symm))
    have hq_eq : (qform H0 x : ℚ) = ip48 v v := by
      dsimp only [v, qform]
      rw [ip48_sum_left]
      simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right]
      have hterm : ∀ r s : Fin d0, (x r : ℚ) * ((x s : ℚ) * ip48 (α0 r) (α0 s)) =
          (if r = s then 2 * ((x r : ℚ) * (x r : ℚ)) else 0) -
          (if H0.Adj r s then (x r : ℚ) * (x s : ℚ) else 0) := fun r s => by
        by_cases hrs : r = s
        · subst hrs; simp [hα02 r, H0.loopless]; ring
        · rw [if_neg hrs]
          rcases hα0ip r s hrs with hneg | h0
          · have hadj : H0.Adj r s := (hH0_adj r s).mpr ⟨hrs, hneg⟩
            rw [if_pos hadj, hneg]; ring
          · have hnadj : ¬ H0.Adj r s := fun h => by have := ((hH0_adj r s).mp h).2; linarith
            rw [if_neg hnadj, h0]; ring
      simp_rw [hterm, sum_sub_distrib]
      push_cast
      congr 1
      rw [mul_sum]; refine sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h (mem_univ r)).elim)]
      simp
    exact_mod_cast (hq_eq.symm ▸ hv_pos : (0 : ℚ) < (qform H0 x : ℚ))
  have hα0_VC : ∀ r : Fin d0, α0 r ∈ Submodule.span ℚ (rowQ '' (C0 : Set (Fin 48))) := fun r => by
    refine AddSubgroup.closure_induction (k := rowQ '' (C0 : Set (Fin 48))) ?_ ?_ ?_ ?_ (hα0L r)
    · intro y hy; exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro x _ hx; exact Submodule.neg_mem _ hx
  -- Classify H0: A_d and D_d are killed, forcing d0 = 8 (C0 = univ) and E_8!
  obtain ⟨hd8, σ, hσ⟩ : ∃ (h8 : d0 = 8) (σ : Fin 8 ≃ Fin d0), ∀ i j, H0.Adj (σ i) (σ j) ↔ e8Adj i j := by
    rcases classify_dynkin hd0_cases H0 hH0conn hH0_pd with ⟨σ, hσ⟩ | ⟨hd4, σ, hσ⟩ | hE8
    · exfalso
      refine kill_Ad G (X 0) hsymm hdiag hrows hframe (hres 0) C0 (hcomp_iso 0) hd0_cases
        (fun r => α0 (σ r)) (fun r => hα0_VC (σ r)) (fun r => hα02 (σ r)) ?_ ?_
      · intro r s hrs
        have hne : σ r ≠ σ s := fun h => hrs (σ.injective h)
        by_cases hp : pathAdj r s
        · rw [if_pos hp]; exact ((hH0_adj _ _).mp ((hσ r s).mpr hp)).2
        · rw [if_neg hp]
          rcases hα0ip (σ r) (σ s) hne with hneg | h0
          · exact (hp ((hσ r s).mp ((hH0_adj _ _).mpr ⟨hne, hneg⟩))).elim
          · exact h0
      · intro i hi; obtain ⟨c, hc⟩ := hrow0span i hi
        exact ⟨fun r => c (σ r), by
          change (fun i k => (G i k : ℚ)) i = _
          rw [hc]; exact (Equiv.sum_comp σ fun r => (c r : ℚ) • α0 r).symm⟩
    · exfalso
      refine kill_Dd G (X 0) hsymm hdiag hrows hframe (hres 0) C0 ⟨0, hcomp_mem 0⟩ (hcomp_iso 0) hd4
        (fun r => α0 (σ r)) (fun r => hα0_VC (σ r)) (fun r => hα02 (σ r)) ?_ ?_
      · intro r s hrs
        have hne : σ r ≠ σ s := fun h => hrs (σ.injective h)
        by_cases hp : ddAdj r s
        · rw [if_pos hp]; exact ((hH0_adj _ _).mp ((hσ r s).mpr hp)).2
        · rw [if_neg hp]
          rcases hα0ip (σ r) (σ s) hne with hneg | h0
          · exact (hp ((hσ r s).mp ((hH0_adj _ _).mpr ⟨hne, hneg⟩))).elim
          · exact h0
      · intro i hi; obtain ⟨c, hc⟩ := hrow0span i hi
        exact ⟨fun r => c (σ r), by
          change (fun i k => (G i k : ℚ)) i = _
          rw [hc]; exact (Equiv.sum_comp σ fun r => (c r : ℚ) • α0 r).symm⟩
    · exact hE8
  have hC0_univ : C0 = univ := Finset.eq_univ_of_card C0 (by rw [hcard0, hd8]; decide)
  -- Step 3: Embed ALL 48 rows into the 9-coordinate integer E₈ model!
  let β : Fin 8 → Fin 48 → ℚ := fun k => α0 (σ k)
  have hβ_ip : ∀ i j : Fin 8, ip48 (β i) (β j) = (ip9 (e8Simple i) (e8Simple j) : ℚ) := fun i j => by
    rw [ip9_e8Simple_eq i j]
    by_cases hij : i = j
    · subst hij; simp [β, hα02]
    · rw [if_neg hij]
      have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      by_cases he : e8Adj i j
      · rw [if_pos he]; simp [β, ((hH0_adj _ _).mp ((hσ i j).mpr he)).2]
      · rw [if_neg he]
        rcases hα0ip (σ i) (σ j) hne with hneg | h0
        · exact (he ((hσ i j).mp ((hH0_adj _ _).mpr ⟨hne, hneg⟩))).elim
        · simp [β, h0]
  have hrow_β : ∀ i : Fin 48, ∃ c : Fin 8 → ℤ, rowQ i = ∑ k : Fin 8, (c k : ℚ) • β k := fun i => by
    obtain ⟨c, hc⟩ := hrow0span i (hC0_univ ▸ mem_univ i)
    exact ⟨fun k => c (σ k), by
      dsimp only [rowQ]; change (fun i k => (G i k : ℚ)) i = _
      rw [hc]; exact (Equiv.sum_comp σ fun r => (c r : ℚ) • α0 r).symm⟩
  let c0_of : Fin 48 → Fin 8 → ℤ := fun i => (hrow_β i).choose
  let R0 : Fin 48 → Fin 9 → ℤ := fun i => ∑ k : Fin 8, (fun a => c0_of i k * e8Simple k a)
  have hR0_e8 : ∀ i : Fin 48, IsE8 (R0 i) := fun i =>
    isE8_sum univ _ fun k _ => isE8_smul (c0_of i k) (isE8_e8Simple k)
  have hR0_ip : ∀ i j : Fin 48, ip9 (R0 i) (R0 j) = G i j := fun i j => by
    have hq : (ip9 (R0 i) (R0 j) : ℚ) = (G i j : ℚ) := by
      rw [← hip_row i j, (hrow_β i).choose_spec, (hrow_β j).choose_spec]
      dsimp only [R0]; rw [ip9_e8_lincomb, ip48_sum_left]
      simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, hβ_ip]
      push_cast; rfl
    exact_mod_cast hq
  -- Frame identity and zero sum for R0 (for all u with IsE8 u):
  have hframe_R0 : ∀ u : Fin 9 → ℤ, IsE8 u →
      (∑ i : Fin 48, ip9 u (R0 i) ^ 2 = 12 * ip9 u u) ∧ (∑ i : Fin 48, ip9 u (R0 i) = 0) := by
    intro u hu
    obtain ⟨cu, hcu⟩ := isE8_span u hu
    let v : Fin 48 → ℚ := ∑ k : Fin 8, (cu k : ℚ) • β k
    have hv_VC : v ∈ Submodule.span ℚ (rowQ '' (C0 : Set (Fin 48))) :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hα0_VC (σ k))
    have hframe_v : ∑ j : Fin 48, ip48 v (rowQ j) • rowQ j = (12 : ℚ) • v := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_VC
      · rintro _ ⟨i, _, rfl⟩
        ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hip_row, rowQ]
        have : ∑ j : Fin 48, (G i j : ℚ) * (G j k : ℚ) = ((∑ j : Fin 48, G i j * G j k : ℤ) : ℚ) := by
          push_cast; rfl
        rw [this, hframe i k]; push_cast; rfl
      · simp [ip48]
      · intro x y _ _ ihx ihy; simp only [ip48_add_left, add_smul, sum_add_distrib, ihx, ihy, smul_add]
      · intro a x _ ihx; simp only [ip48_smul_left, mul_smul, ← smul_sum, ihx, smul_comm a (12 : ℚ)]
    have hv_ip_row : ∀ i : Fin 48, ip48 v (rowQ i) = (ip9 u (R0 i) : ℚ) := fun i => by
      dsimp only [v, R0]
      rw [(hrow_β i).choose_spec, hcu, ip9_e8_lincomb, ip48_sum_left]
      simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, hβ_ip]
      push_cast; rfl
    have hv_norm : ip48 v v = (ip9 u u : ℚ) := by
      dsimp only [v]
      conv_rhs => rw [hcu]
      rw [ip9_e8_lincomb, ip48_sum_left]
      simp_rw [ip48_sum_right, ip48_smul_left, ip48_smul_right, hβ_ip]
      push_cast; rfl
    have hparse := congrArg (fun w => ip48 w v) hframe_v
    rw [ip48_sum_left, ip48_smul_left] at hparse
    have h1 : (∑ i : Fin 48, (ip9 u (R0 i) : ℚ) ^ 2) = 12 * (ip9 u u : ℚ) := by
      calc ∑ i : Fin 48, (ip9 u (R0 i) : ℚ) ^ 2
          = ∑ i : Fin 48, ip48 (ip48 v (rowQ i) • rowQ i) v :=
              sum_congr rfl fun i _ => by rw [ip48_smul_left, ip48_comm (rowQ i) v, hv_ip_row i, sq]
        _ = 12 * ip48 v v := hparse
        _ = 12 * (ip9 u u : ℚ) := by rw [hv_norm]
    have hsum_row0 : ∑ i : Fin 48, rowQ i = 0 := by
      ext k; simp only [Finset.sum_apply, Pi.zero_apply, rowQ]
      have : ∑ i : Fin 48, (G i k : ℚ) = ((∑ i : Fin 48, G k i : ℤ) : ℚ) := by
        push_cast; exact sum_congr rfl fun i _ => by rw [hsymm i k]
      rw [this, hrows k]; simp
    have h2 : (∑ i : Fin 48, (ip9 u (R0 i) : ℚ)) = 0 := by
      calc ∑ i : Fin 48, (ip9 u (R0 i) : ℚ)
          = ∑ i : Fin 48, ip48 v (rowQ i) := sum_congr rfl fun i _ => (hv_ip_row i).symm
        _ = ip48 v (∑ i : Fin 48, rowQ i) := (ip48_sum_right univ v rowQ).symm
        _ = 0 := by rw [hsum_row0]; simp [ip48]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- Step 4: Shortest representative `c` of `S0 = ∑ j ∈ X 0, R0 j` modulo `3 * E_8`!
  let S0 : Fin 9 → ℤ := ∑ j ∈ X 0, R0 j
  have hS0_e8 : IsE8 S0 := isE8_sum (X 0) R0 fun j _ => hR0_e8 j
  have hS0_res : ∀ i : Fin 48, ip9 S0 (R0 i) % 3 = 2 := fun i => by
    rw [ip9_sum_left (X 0) R0 (fun j _ => hR0_e8 j) (hR0_e8 i)]
    have : ∑ j ∈ X 0, ip9 (R0 j) (R0 i) = ∑ j ∈ X 0, G i j :=
      sum_congr rfl fun j _ => by rw [hR0_ip j i, hsymm j i]
    rw [this]; exact hres 0 i
  let cosetNorms : Set ℕ := {n : ℕ | ∃ w : Fin 9 → ℤ, IsE8 w ∧
    dot9 (S0 + fun a => 3 * w a) (S0 + fun a => 3 * w a) = (n : ℤ)}
  have hcoset_ne : cosetNorms.Nonempty := by
    refine ⟨(dot9 S0 S0).toNat, 0, isE8_zero, ?_⟩
    have hnn := dot9_self_nonneg S0
    have heq : (S0 + fun a => (3 : ℤ) * (0 : Fin 9 → ℤ) a) = S0 := by ext a; simp
    rw [heq, Int.toNat_of_nonneg hnn]
  let nmin := Nat.find hcoset_ne
  obtain ⟨wmin, hwmin_e8, hmin_eq⟩ := Nat.find_spec hcoset_ne
  let c : Fin 9 → ℤ := S0 + fun a => 3 * wmin a
  have hc_e8 : IsE8 c := isE8_add hS0_e8 (isE8_smul 3 hwmin_e8)
  have hc_min : ∀ w : Fin 9 → ℤ, IsE8 w → dot9 c c ≤ dot9 (c + fun a => 3 * w a) (c + fun a => 3 * w a) := by
    intro w hw
    have heq : c + (fun a => 3 * w a) = S0 + (fun a => 3 * (wmin + w) a) := by
      ext a; simp [c, Pi.add_apply]; ring
    rw [heq]
    set n' := (dot9 (S0 + fun a => 3 * (wmin + w) a) (S0 + fun a => 3 * (wmin + w) a)).toNat
    have hnn := dot9_self_nonneg (S0 + fun a => 3 * (wmin + w) a)
    have hmem : n' ∈ cosetNorms := ⟨wmin + w, isE8_add hwmin_e8 hw, (Int.toNat_of_nonneg hnn).symm⟩
    have hle : nmin ≤ n' := Nat.find_min' hcoset_ne hmem
    have h1 : dot9 c c = (nmin : ℤ) := hmin_eq
    have h2 : dot9 (S0 + fun a => 3 * (wmin + w) a) (S0 + fun a => 3 * (wmin + w) a) = (n' : ℤ) :=
      (Int.toNat_of_nonneg hnn).symm
    omega
  -- For every i : Fin 48, ip9 c (R0 i) ∈ {-1, 2}!
  have hc_ip_vals : ∀ i : Fin 48, ip9 c (R0 i) = -1 ∨ ip9 c (R0 i) = 2 := by
    intro i
    have hmod : ip9 c (R0 i) % 3 = 2 := by
      dsimp only [c]
      rw [ip9_add_left hS0_e8 (isE8_smul 3 hwmin_e8) (hR0_e8 i),
        ip9_smul_left 3 hwmin_e8 (hR0_e8 i)]
      have := hS0_res i; omega
    have hup : ip9 c (R0 i) ≤ 3 := by
      have hle := hc_min (-R0 i) (isE8_neg (hR0_e8 i))
      have h9c := nine_mul_ip9 hc_e8 hc_e8
      have h9p := nine_mul_ip9 (isE8_add hc_e8 (isE8_smul 3 (isE8_neg (hR0_e8 i))))
        (isE8_add hc_e8 (isE8_smul 3 (isE8_neg (hR0_e8 i))))
      have hri2 : ip9 (R0 i) (R0 i) = 2 := by rw [hR0_ip i i, hdiag i]
      have hexp : ip9 (c + fun a => 3 * (-R0 i) a) (c + fun a => 3 * (-R0 i) a) =
          ip9 c c - 6 * ip9 c (R0 i) + 18 := by
        rw [ip9_add_left hc_e8 (isE8_smul 3 (isE8_neg (hR0_e8 i))) (isE8_add hc_e8 (isE8_smul 3 (isE8_neg (hR0_e8 i)))),
          ip9_add_right hc_e8 hc_e8 (isE8_smul 3 (isE8_neg (hR0_e8 i))),
          ip9_add_right (isE8_smul 3 (isE8_neg (hR0_e8 i))) hc_e8 (isE8_smul 3 (isE8_neg (hR0_e8 i))),
          ip9_comm c (fun a => 3 * (-R0 i) a),
          ip9_smul_left 3 (isE8_neg (hR0_e8 i)) hc_e8,
          ip9_neg_left (hR0_e8 i) hc_e8, ip9_comm (R0 i) c,
          ip9_smul_left 3 (isE8_neg (hR0_e8 i)) (isE8_smul 3 (isE8_neg (hR0_e8 i))),
          ip9_comm (-(R0 i)) (fun a => 3 * (-R0 i) a),
          ip9_smul_left 3 (isE8_neg (hR0_e8 i)) (isE8_neg (hR0_e8 i)),
          ip9_neg_left (hR0_e8 i) (isE8_neg (hR0_e8 i)),
          ip9_comm (R0 i) (-R0 i), ip9_neg_left (hR0_e8 i) (hR0_e8 i), hri2]
        ring
      omega
    have hlo : -3 ≤ ip9 c (R0 i) := by
      have hle := hc_min (R0 i) (hR0_e8 i)
      have h9c := nine_mul_ip9 hc_e8 hc_e8
      have h9p := nine_mul_ip9 (isE8_add hc_e8 (isE8_smul 3 (hR0_e8 i)))
        (isE8_add hc_e8 (isE8_smul 3 (hR0_e8 i)))
      have hri2 : ip9 (R0 i) (R0 i) = 2 := by rw [hR0_ip i i, hdiag i]
      have hexp : ip9 (c + fun a => 3 * R0 i a) (c + fun a => 3 * R0 i a) =
          ip9 c c + 6 * ip9 c (R0 i) + 18 := by
        rw [ip9_add_left hc_e8 (isE8_smul 3 (hR0_e8 i)) (isE8_add hc_e8 (isE8_smul 3 (hR0_e8 i))),
          ip9_add_right hc_e8 hc_e8 (isE8_smul 3 (hR0_e8 i)),
          ip9_add_right (isE8_smul 3 (hR0_e8 i)) hc_e8 (isE8_smul 3 (hR0_e8 i)),
          ip9_comm c (fun a => 3 * R0 i a),
          ip9_smul_left 3 (hR0_e8 i) hc_e8, ip9_comm (R0 i) c,
          ip9_smul_left 3 (hR0_e8 i) (isE8_smul 3 (hR0_e8 i)),
          ip9_comm (R0 i) (fun a => 3 * R0 i a),
          ip9_smul_left 3 (hR0_e8 i) (hR0_e8 i), hri2]
        ring
      omega
    omega
  -- Compute dot9 c c = 72 and ¬ ∀ a, 2 ∣ c a!
  have hc_norm : dot9 c c = 72 := by
    have ⟨hsq, hsum⟩ := hframe_R0 c hc_e8
    let P2 := (univ : Finset (Fin 48)).filter fun i => ip9 c (R0 i) = 2
    have hsum_eq : ∑ i : Fin 48, ip9 c (R0 i) = 3 * (P2.card : ℤ) - 48 := by
      have h : ∑ i : Fin 48, ip9 c (R0 i) =
          (∑ i ∈ P2, (2 : ℤ)) + ∑ i ∈ univ.filter (fun i => ip9 c (R0 i) ≠ 2), (-1 : ℤ) := by
        rw [← sum_filter_add_sum_filter_not _ (fun i : Fin 48 => ip9 c (R0 i) = 2)]
        congr 1
        · exact sum_congr rfl fun i hi => (mem_filter.mp hi).2
        · exact sum_congr rfl fun i hi => by
            rcases hc_ip_vals i with h | h; exact h; exact ((mem_filter.mp hi).2 h).elim
      have hcard_c : (univ.filter fun i : Fin 48 => ip9 c (R0 i) ≠ 2).card = 48 - P2.card := by
        have hpart : P2.card + (univ.filter fun i : Fin 48 => ip9 c (R0 i) ≠ 2).card = 48 := by
          simpa only [P2, ne_eq, card_univ, Fintype.card_fin] using
            card_filter_add_card_filter_not (s := (univ : Finset (Fin 48))) (fun i => ip9 c (R0 i) = 2)
        omega
      have hle : P2.card ≤ 48 := by simpa using card_filter_le (univ : Finset (Fin 48)) (fun i => ip9 c (R0 i) = 2)
      rw [h, sum_const, sum_const, hcard_c]; simp only [nsmul_eq_mul, smul_eq_mul]; omega
    have hP2 : P2.card = 16 := by omega
    have hsq_eq : ∑ i : Fin 48, ip9 c (R0 i) ^ 2 = 3 * (P2.card : ℤ) + 48 := by
      have h : ∑ i : Fin 48, ip9 c (R0 i) ^ 2 =
          (∑ i ∈ P2, (4 : ℤ)) + ∑ i ∈ univ.filter (fun i => ip9 c (R0 i) ≠ 2), (1 : ℤ) := by
        rw [← sum_filter_add_sum_filter_not _ (fun i : Fin 48 => ip9 c (R0 i) = 2)]
        congr 1
        · exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; norm_num
        · exact sum_congr rfl fun i hi => by
            rcases hc_ip_vals i with h | h; rw [h]; norm_num; exact ((mem_filter.mp hi).2 h).elim
      have hcard_c : (univ.filter fun i : Fin 48 => ip9 c (R0 i) ≠ 2).card = 48 - P2.card := by
        have hpart : P2.card + (univ.filter fun i : Fin 48 => ip9 c (R0 i) ≠ 2).card = 48 := by
          simpa only [P2, ne_eq, card_univ, Fintype.card_fin] using
            card_filter_add_card_filter_not (s := (univ : Finset (Fin 48))) (fun i => ip9 c (R0 i) = 2)
        omega
      have hle : P2.card ≤ 48 := by simpa using card_filter_le (univ : Finset (Fin 48)) (fun i => ip9 c (R0 i) = 2)
      rw [h, sum_const, sum_const, hcard_c]; simp only [nsmul_eq_mul, smul_eq_mul]; omega
    have hip8 : ip9 c c = 8 := by omega
    have h9 := nine_mul_ip9 hc_e8 hc_e8; omega
  have hc_odd : ¬ ∀ a : Fin 9, 2 ∣ c a := by
    intro hev
    let chalf : Fin 9 → ℤ := fun a => c a / 2
    have hchalf_eq : c = fun a => 2 * chalf a := by
      ext a; exact (Int.mul_ediv_cancel' (hev a)).symm
    have hchalf_e8 : IsE8 chalf := by
      refine ⟨?_, fun a b => ?_⟩
      · have hsum := hc_e8.1
        have h2 : ∑ a : Fin 9, c a = 2 * ∑ a : Fin 9, chalf a := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => congrFun hchalf_eq a
        omega
      · have hmod := hc_e8.2 a b
        have ha := congrFun hchalf_eq a; have hb := congrFun hchalf_eq b
        omega
    -- Then ip9 c (R0 i) = 2 * ip9 chalf (R0 i) is even for all i, so ip9 c (R0 i) = 2 for all i, contradicting sum = 0!
    have hall2 : ∀ i : Fin 48, ip9 c (R0 i) = 2 := fun i => by
      have hev_ip : 2 ∣ ip9 c (R0 i) := by
        rw [hchalf_eq, ip9_smul_left 2 hchalf_e8 (hR0_e8 i)]; exact dvd_mul_right 2 _
      rcases hc_ip_vals i with h | h; rw [h] at hev_ip; omega; exact h
    have hsum0 := (hframe_R0 c hc_e8).2
    have hsum96 : ∑ i : Fin 48, ip9 c (R0 i) = 96 := by
      calc ∑ i : Fin 48, ip9 c (R0 i) = ∑ _i : Fin 48, (2 : ℤ) := sum_congr rfl fun i _ => hall2 i
        _ = 96 := by simp
    omega
  -- Move c to cStar via g : E8Iso!
  obtain ⟨g, hgc⟩ := move_norm8_to_cStar c hc_e8 hc_norm hc_odd
  let R : Fin 48 → Fin 9 → ℤ := fun i => g.fn (R0 i)
  have hR_e8 : ∀ i, IsE8 (R i) := fun i => g.map_e8 (R0 i) (hR0_e8 i)
  have hR_ip : ∀ i j, ip9 (R i) (R j) = G i j := fun i j => by
    rw [g.map_ip9 (R0 i) (R0 j) (hR0_e8 i) (hR0_e8 j), hR0_ip i j]
  have hframe_R : ∀ u : Fin 9 → ℤ, IsE8 u →
      (∑ i : Fin 48, ip9 u (R i) ^ 2 = 12 * ip9 u u) ∧ (∑ i : Fin 48, ip9 u (R i) = 0) := by
    intro u hu
    obtain ⟨u0, hu0, rfl⟩ := g.surj u hu
    have h1 := hframe_R0 u0 hu0
    have h2 : ∀ i, ip9 (g.fn u0) (R i) = ip9 u0 (R0 i) := fun i => g.map_ip9 u0 (R0 i) hu0 (hR0_e8 i)
    simp_rw [h2, g.map_ip9 u0 u0 hu0 hu0]
    exact h1
  have hR_cStar : ∀ i : Fin 48, ip9 cStar (R i) = -1 ∨ ip9 cStar (R i) = 2 := fun i => by
    rw [← hgc, g.map_ip9 c (R0 i) hc_e8 (hR0_e8 i)]; exact hc_ip_vals i
  have hR_span : ∀ u : Fin 9 → ℤ, IsE8 u → ∃ f : Fin 48 → ℤ, u = ∑ i : Fin 48, fun x => f i * R i x := by
    intro u hu
    obtain ⟨u0, hu0, rfl⟩ := g.surj u hu
    obtain ⟨cu, hcu⟩ := isE8_span u0 hu0
    have he8_in_R0 : ∀ k : Fin 8, ∃ f : Fin 48 → ℤ, e8Simple k = ∑ i : Fin 48, fun x => f i * R0 i x := by
      intro k
      have hmem : β k ∈ AddSubgroup.closure (rowQ '' (C0 : Set (Fin 48))) := hα0L (σ k)
      have hgen : ∀ v ∈ AddSubgroup.closure (rowQ '' (C0 : Set (Fin 48))),
          ∃ f : Fin 48 → ℤ, v = ∑ i : Fin 48, (f i : ℚ) • rowQ i := by
        intro v hv
        refine AddSubgroup.closure_induction (k := rowQ '' (C0 : Set (Fin 48))) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, _, rfl⟩
          refine ⟨fun j => if j = i then 1 else 0, ?_⟩
          rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (fun h => (h (mem_univ i)).elim)]; simp
        · exact ⟨0, by simp⟩
        · rintro x y _ _ ⟨fx, rfl⟩ ⟨fy, rfl⟩
          exact ⟨fun i => fx i + fy i, by rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by push_cast; rw [add_smul]⟩
        · rintro x _ ⟨fx, rfl⟩
          exact ⟨fun i => -fx i, by rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by push_cast; rw [neg_smul]⟩
      obtain ⟨f, hf⟩ := hgen (β k) hmem
      refine ⟨f, ?_⟩
      let diff : Fin 9 → ℤ := e8Simple k - ∑ i : Fin 48, fun x => f i * R0 i x
      have hdiff_e8 : IsE8 diff := isE8_sub (isE8_e8Simple k) (isE8_sum univ _ fun i _ => isE8_smul (f i) (hR0_e8 i))
      have hdiff_ip : ∀ l : Fin 8, ip9 diff (e8Simple l) = 0 := fun l => by
        have hq : (ip9 diff (e8Simple l) : ℚ) = 0 := by
          dsimp only [diff]
          rw [ip9_sub_left (isE8_e8Simple k) (isE8_sum univ _ fun i _ => isE8_smul (f i) (hR0_e8 i)) (isE8_e8Simple l),
            ip9_sum_left univ _ (fun i _ => isE8_smul (f i) (hR0_e8 i)) (isE8_e8Simple l)]
          have hR0_l : ∀ i : Fin 48, (ip9 (fun x => f i * R0 i x) (e8Simple l) : ℚ) =
              (f i : ℚ) * ip48 (rowQ i) (β l) := fun i => by
            rw [ip9_smul_left (f i) (hR0_e8 i) (isE8_e8Simple l)]; push_cast; congr 1
            dsimp only [R0]; rw [(hrow_β i).choose_spec]
            rw [ip9_sum_left univ _ (fun m _ => isE8_smul _ (isE8_e8Simple m)) (isE8_e8Simple l)]
            simp_rw [ip9_smul_left _ (isE8_e8Simple _) (isE8_e8Simple l)]
            rw [ip48_sum_left]; simp_rw [ip48_smul_left, hβ_ip]; push_cast; rfl
          push_cast; simp_rw [hR0_l, ← hβ_ip k l]
          have h1 : ∑ i : Fin 48, (f i : ℚ) * ip48 (rowQ i) (β l) = ip48 (β k) (β l) := by
            rw [hf, ip48_sum_left]; exact sum_congr rfl fun i _ => by rw [ip48_smul_left]
          linarith
        exact_mod_cast hq
      have hdiff0 : diff = 0 := by
        obtain ⟨cd, hcd⟩ := isE8_span diff hdiff_e8
        have h0 : ip9 diff diff = 0 := by
          conv_lhs => arg 2; rw [hcd]
          rw [ip9_sum_right univ hdiff_e8 _ (fun l _ => isE8_smul (cd l) (isE8_e8Simple l))]
          refine sum_eq_zero fun l _ => ?_
          rw [ip9_comm, ip9_smul_left (cd l) (isE8_e8Simple l) hdiff_e8, ip9_comm, hdiff_ip l, mul_zero]
        have h9 := nine_mul_ip9 hdiff_e8 hdiff_e8
        rw [h0] at h9; exact eq_zero_of_dot9_self_eq_zero (by omega)
      exact sub_eq_zero.mp hdiff0
    let f_u : Fin 48 → ℤ := fun i => ∑ k : Fin 8, cu k * (he8_in_R0 k).choose i
    have hu0_eq : u0 = ∑ i : Fin 48, fun x => f_u i * R0 i x := by
      ext x; rw [hcu, Finset.sum_apply, Finset.sum_apply]
      calc ∑ k : Fin 8, cu k * e8Simple k x
          = ∑ k : Fin 8, cu k * (∑ i : Fin 48, (he8_in_R0 k).choose i * R0 i x) :=
              sum_congr rfl fun k _ => by
                congr 1
                exact (congrFun (he8_in_R0 k).choose_spec x).trans
                  (Finset.sum_apply x univ fun i a => (he8_in_R0 k).choose i * R0 i a)
        _ = ∑ i : Fin 48, (∑ k : Fin 8, cu k * (he8_in_R0 k).choose i) * R0 i x := by
              simp_rw [mul_sum]; rw [sum_comm]
              exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
    refine ⟨f_u, ?_⟩
    rw [hu0_eq, g.map_sum univ _ (fun i _ => isE8_smul (f_u i) (hR0_e8 i))]
    refine sum_congr rfl fun i _ => ?_
    have hg_smul : ∀ (n : ℤ) (v : Fin 9 → ℤ), IsE8 v → g.fn (fun x => n * v x) = fun x => n * g.fn v x := by
      intro n v hv
      have hg_neg : ∀ z, IsE8 z → g.fn (-z) = -g.fn z := fun z hz => by
        have h := g.map_add z (-z) hz (isE8_neg hz)
        rw [add_neg_cancel, g.map_zero] at h
        exact eq_neg_of_add_eq_zero_right h.symm
      have hg_nat : ∀ k : ℕ, g.fn (fun x => (k : ℤ) * v x) = fun x => (k : ℤ) * g.fn v x := by
        intro k; induction k with
        | zero =>
          have h0 : (fun x : Fin 9 => ((0 : ℕ) : ℤ) * v x) = 0 := by ext x; simp
          have h0' : (fun x : Fin 9 => ((0 : ℕ) : ℤ) * g.fn v x) = 0 := by ext x; simp
          rw [h0, h0']; exact g.map_zero
        | succ k ih =>
          have hadd : (fun x => ((k + 1 : ℕ) : ℤ) * v x) = (fun x => (k : ℤ) * v x) + v := by
            ext x; simp [Pi.add_apply]; ring
          rw [hadd, g.map_add _ _ (isE8_smul k hv) hv, ih]
          ext x; simp [Pi.add_apply]; ring
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · exact hg_nat k
      · have hneg : (fun x => -(k : ℤ) * v x) = -(fun x => (k : ℤ) * v x) := by ext x; simp
        rw [hneg, hg_neg _ (isE8_smul k hv), hg_nat k]; ext x; simp
    exact hg_smul (f_u i) (R0 i) (hR0_e8 i)
  -- Step 5: Every R i is a triple 3 * 1_{T i} - 1!
  have hip_cStar_eq : ∀ u : Fin 9 → ℤ, IsE8 u → ip9 cStar u = u 0 := fun u hu => by
    have h9 := nine_mul_ip9 isE8_cStar hu
    have hdot : dot9 cStar u = 9 * u 0 := by
      have h1 : dot9 cStar u = (∑ a : Fin 9, if a = 0 then 9 * u a else 0) - ∑ a : Fin 9, u a := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun a _ => by dsimp [cStar]; split_ifs <;> ring
      rw [h1, hu.1, sub_zero, Finset.sum_eq_single 0]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact (h (mem_univ 0)).elim
    omega
  have hR_coord : ∀ (i : Fin 48) (a : Fin 9), R i a = -1 ∨ R i a = 2 := by
    intro i a
    have h0 : R i 0 = -1 ∨ R i 0 = 2 := by rw [← hip_cStar_eq (R i) (hR_e8 i)]; exact hR_cStar i
    have hmod : R i a % 3 = 2 := by have := (hR_e8 i).2 a 0; rcases h0 with h | h <;> omega
    have hsq18 : dot9 (R i) (R i) = 18 := by
      have h9 := nine_mul_ip9 (hR_e8 i) (hR_e8 i); rw [hR_ip i i, hdiag i] at h9; omega
    have hle18 : R i a * R i a ≤ 18 := by
      rw [← hsq18]; exact single_le_sum (fun b _ => mul_self_nonneg _) (mem_univ a)
    -- If R i a = -4, remaining 8 coords are all ≠ 0 (since ≡ 2 mod 3) so sq ≥ 1 each => 16 + 8 = 24 > 18!
    have hne_m4 : R i a ≠ -4 := by
      intro hm4
      have hge1 : ∀ b ∈ univ.erase a, 1 ≤ R i b * R i b := fun b _ => by
        have hm := (hR_e8 i).2 b a; rw [hm4] at hm
        have hnz : R i b ≠ 0 := by omega
        rcases lt_or_gt_of_ne hnz with h | h <;> nlinarith
      have hsum8 : 8 ≤ ∑ b ∈ univ.erase a, R i b * R i b := by
        calc (8 : ℤ) = ∑ _b ∈ univ.erase a, (1 : ℤ) := by simp
          _ ≤ ∑ b ∈ univ.erase a, R i b * R i b := sum_le_sum hge1
      have hsplit := add_sum_erase (univ : Finset (Fin 9)) (fun b => R i b * R i b) (mem_univ a)
      change R i a * R i a + ∑ b ∈ univ.erase a, R i b * R i b = dot9 (R i) (R i) at hsplit
      rw [hm4, hsq18] at hsplit; omega
    have h1 : R i a ≤ 4 := by nlinarith
    have h2 : -4 ≤ R i a := by nlinarith
    omega
  let T : Fin 48 → Finset (Fin 9) := fun i => univ.filter fun a => R i a = 2
  have hR_eq_T : ∀ (i : Fin 48) (a : Fin 9), R i a = if a ∈ T i then 2 else -1 := fun i a => by
    dsimp only [T]; split_ifs with h
    · exact (mem_filter.mp h).2
    · rcases hR_coord i a with h1 | h2; exact h1; exact (h (mem_filter.mpr ⟨mem_univ _, h2⟩)).elim
  have hT_card : ∀ i : Fin 48, (T i).card = 3 := fun i => by
    have hsum0 := (hR_e8 i).1
    have hcalc : ∑ a : Fin 9, R i a = 3 * ((T i).card : ℤ) - 9 := by
      have h : ∑ a : Fin 9, R i a = (∑ a ∈ T i, (2 : ℤ)) + ∑ a ∈ univ.filter (fun a => R i a ≠ 2), (-1 : ℤ) := by
        rw [← sum_filter_add_sum_filter_not _ (fun a : Fin 9 => R i a = 2)]
        congr 1
        · exact sum_congr rfl fun a ha => (mem_filter.mp ha).2
        · exact sum_congr rfl fun a ha => by
            rcases hR_coord i a with h1 | h2; exact h1; exact ((mem_filter.mp ha).2 h2).elim
      have hc : (univ.filter fun a : Fin 9 => R i a ≠ 2).card = 9 - (T i).card := by
        have hpart : (T i).card + (univ.filter fun a : Fin 9 => R i a ≠ 2).card = 9 := by
          simpa only [T, ne_eq, card_univ, Fintype.card_fin] using
            card_filter_add_card_filter_not (s := (univ : Finset (Fin 9))) (fun a => R i a = 2)
        omega
      have hle : (T i).card ≤ 9 := by simpa using card_filter_le (univ : Finset (Fin 9)) (fun a => R i a = 2)
      rw [h, sum_const, sum_const, hc]; simp only [nsmul_eq_mul, smul_eq_mul]; omega
    omega
  have hG_eq_inter : ∀ i j : Fin 48, G i j = ((T i ∩ T j).card : ℤ) - 1 := fun i j => by
    have h9 := nine_mul_ip9 (hR_e8 i) (hR_e8 j)
    rw [hR_ip i j] at h9
    have hdot : dot9 (R i) (R j) = 9 * ((T i ∩ T j).card : ℤ) - 9 := by
      have hterm : ∀ a : Fin 9, R i a * R j a =
          9 * (if a ∈ T i ∩ T j then (1 : ℤ) else 0) - 3 * (if a ∈ T i then (1 : ℤ) else 0) -
          3 * (if a ∈ T j then (1 : ℤ) else 0) + 1 := fun a => by
        rw [hR_eq_T i a, hR_eq_T j a]
        by_cases hi : a ∈ T i <;> by_cases hj : a ∈ T j <;> simp [hi, hj]
      unfold dot9
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]
      rw [hT_card i, hT_card j]; norm_num
    omega
  -- Every label a occurs in 16 triples, every pair {a, b} occurs in 4 triples!
  have hlabel16 : ∀ a : Fin 9, (univ.filter fun i : Fin 48 => a ∈ T i).card = 16 := by
    intro a
    let ca : Fin 9 → ℤ := fun x => if x = a then 8 else -1
    have hca_e8 : IsE8 ca := by
      refine ⟨?_, fun x y => by dsimp [ca]; split_ifs <;> decide⟩
      have h1 : ∑ x : Fin 9, ca x = (∑ x : Fin 9, if x = a then (9 : ℤ) else 0) - ∑ _x : Fin 9, (1 : ℤ) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by dsimp [ca]; split_ifs <;> ring
      rw [h1, Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => (h (mem_univ a)).elim)]; simp
    have hca_ip : ∀ i : Fin 48, ip9 ca (R i) = R i a := fun i => by
      have h9 := nine_mul_ip9 hca_e8 (hR_e8 i)
      have hdot : dot9 ca (R i) = 9 * R i a := by
        have h1 : dot9 ca (R i) = (∑ x : Fin 9, if x = a then 9 * R i x else 0) - ∑ x : Fin 9, R i x := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by dsimp [ca]; split_ifs <;> ring
        rw [h1, (hR_e8 i).1, sub_zero,
          Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => (h (mem_univ a)).elim)]; simp
      omega
    have hsum0 := (hframe_R ca hca_e8).2
    simp_rw [hca_ip] at hsum0
    let Pa := univ.filter fun i : Fin 48 => a ∈ T i
    have hsum_eq : ∑ i : Fin 48, R i a = 3 * (Pa.card : ℤ) - 48 := by
      have h : ∑ i : Fin 48, R i a = ∑ i : Fin 48, (3 * (if i ∈ Pa then (1 : ℤ) else 0) - 1) :=
        sum_congr rfl fun i _ => by rw [hR_eq_T i a]; simp only [Pa, mem_filter, mem_univ, true_and]; split_ifs <;> norm_num
      rw [h, sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]; simp
    dsimp only [Pa] at hsum_eq; omega
  have hpair4 : ∀ a b : Fin 9, a ≠ b → (univ.filter fun i : Fin 48 => a ∈ T i ∧ b ∈ T i).card = 4 := by
    intro a b hab
    let dab : Fin 9 → ℤ := fun x => if x = a then 3 else if x = b then -3 else 0
    have hdab_e8 : IsE8 dab := by
      refine ⟨?_, fun x y => by dsimp [dab]; split_ifs <;> decide⟩
      have hsub : ∑ x : Fin 9, dab x = ∑ x ∈ ({a, b} : Finset (Fin 9)), dab x := by
        symm; exact sum_subset (subset_univ _) fun x _ hx => by
          simp only [mem_insert, mem_singleton] at hx
          simp [dab, show x ≠ a from fun h => hx (Or.inl h), show x ≠ b from fun h => hx (Or.inr h)]
      rw [hsub, sum_insert (by simp [hab]), sum_singleton]; simp [dab, hab, hab.symm]
    have hdab_2 : ip9 dab dab = 2 := by
      have h9 := nine_mul_ip9 hdab_e8 hdab_e8
      have hdot : dot9 dab dab = 18 := by
        have hsub : dot9 dab dab = ∑ x ∈ ({a, b} : Finset (Fin 9)), dab x * dab x := by
          symm; exact sum_subset (subset_univ _) fun x _ hx => by
            simp only [mem_insert, mem_singleton] at hx
            simp [dab, show x ≠ a from fun h => hx (Or.inl h), show x ≠ b from fun h => hx (Or.inr h)]
        rw [hsub, sum_insert (by simp [hab]), sum_singleton]; simp [dab, hab, hab.symm]
      omega
    have hdab_ip : ∀ i : Fin 48, ip9 dab (R i) = (if a ∈ T i then 1 else 0) - (if b ∈ T i then 1 else 0) := fun i => by
      have h9 := nine_mul_ip9 hdab_e8 (hR_e8 i)
      have hdot : dot9 dab (R i) = 3 * R i a - 3 * R i b := by
        have hsub : dot9 dab (R i) = ∑ x ∈ ({a, b} : Finset (Fin 9)), dab x * R i x := by
          symm; exact sum_subset (subset_univ _) fun x _ hx => by
            simp only [mem_insert, mem_singleton] at hx
            simp [dab, show x ≠ a from fun h => hx (Or.inl h), show x ≠ b from fun h => hx (Or.inr h)]
        rw [hsub, sum_insert (by simp [hab]), sum_singleton]; simp [dab, hab, hab.symm]; ring
      rw [hR_eq_T i a, hR_eq_T i b] at hdot
      by_cases ha : a ∈ T i <;> by_cases hb : b ∈ T i <;> simp [ha, hb] at hdot ⊢ <;> omega
    have hfr := (hframe_R dab hdab_e8).1
    rw [hdab_2] at hfr
    have hsq_eq : ∑ i : Fin 48, ip9 dab (R i) ^ 2 =
        ((univ.filter fun i : Fin 48 => a ∈ T i).card : ℤ) +
        ((univ.filter fun i : Fin 48 => b ∈ T i).card : ℤ) -
        2 * ((univ.filter fun i : Fin 48 => a ∈ T i ∧ b ∈ T i).card : ℤ) := by
      have hterm : ∀ i : Fin 48, ip9 dab (R i) ^ 2 =
          (if a ∈ T i then (1 : ℤ) else 0) + (if b ∈ T i then (1 : ℤ) else 0) -
          2 * (if a ∈ T i ∧ b ∈ T i then (1 : ℤ) else 0) := fun i => by
        rw [hdab_ip i]
        by_cases ha : a ∈ T i <;> by_cases hb : b ∈ T i <;> simp [ha, hb]
      simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole]
    rw [hsq_eq, hlabel16 a, hlabel16 b] at hfr
    omega
  exact ⟨R, T, hR_e8, hR_ip, hframe_R, hR_cStar, hR_span, hR_eq_T, hT_card, hG_eq_inter, hlabel16, hpair4⟩

/-- Step 7 helper: STS(9) isolation rules out all fibre multiplicities being 4. -/
lemma h3_sts9_defect
    (G : Fin 48 → Fin 48 → ℤ)
    (hirr : ∀ S : Finset (Fin 48), S.card = 12 → ∃ i ∈ S, ∃ j ∉ S, G i j ≠ 0)
    (T : Fin 48 → Finset (Fin 9)) (hT_card : ∀ i, (T i).card = 3)
    (hG_eq_inter : ∀ i j, G i j = ((T i ∩ T j).card : ℤ) - 1)
    (hlabel16 : ∀ a : Fin 9, (univ.filter fun i : Fin 48 => a ∈ T i).card = 16)
    (hpair4 : ∀ a b : Fin 9, a ≠ b → (univ.filter fun i : Fin 48 => a ∈ T i ∧ b ∈ T i).card = 4)
    (e84 : {τ : Finset (Fin 9) // τ.card = 3} ≃ Fin 84)
    (hsum_m : ∑ idx ∈ (univ.image fun i : Fin 48 => e84 ⟨T i, hT_card i⟩),
      (univ.filter fun i : Fin 48 => T i = (e84.symm idx).1).card = 48)
    (hm_le4 : ∀ idx ∈ (univ.image fun i : Fin 48 => e84 ⟨T i, hT_card i⟩),
      (univ.filter fun i : Fin 48 => T i = (e84.symm idx).1).card ≤ 4) :
    ∃ idx ∈ (univ.image fun i : Fin 48 => e84 ⟨T i, hT_card i⟩),
      (univ.filter fun i : Fin 48 => T i = (e84.symm idx).1).card < 4 := by
  classical
  let τOf (idx : Fin 84) : Finset (Fin 9) := (e84.symm idx).1
  have hτOf_card : ∀ idx : Fin 84, (τOf idx).card = 3 := fun idx => (e84.symm idx).2
  let idxOf (i : Fin 48) : Fin 84 := e84 ⟨T i, hT_card i⟩
  let S : Finset (Fin 84) := univ.image idxOf
  let D : Fin 84 → Finset (Fin 48) := fun idx => univ.filter fun i => T i = τOf idx
  let m : Fin 84 → ℕ := fun idx => (D idx).card
  by_contra hno
  push Not at hno
  have hall4 : ∀ idx ∈ S, m idx = 4 := fun idx hidx => le_antisymm (hm_le4 idx hidx) (hno idx hidx)
  have hScard : S.card = 12 := by
    have h : ∑ idx ∈ S, m idx = 48 := hsum_m
    have h2 : ∑ idx ∈ S, m idx = 4 * S.card := by
      calc ∑ idx ∈ S, m idx = ∑ _idx ∈ S, 4 := sum_congr rfl hall4
        _ = 4 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hpair_uniq : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (τOf p ∩ τOf q).card ≤ 1 := by
    intro p hp q hq hpq
    by_contra hge2
    have h2 : 2 ≤ (τOf p ∩ τOf q).card := by omega
    obtain ⟨P2, hP2sub, hP2card⟩ := exists_subset_card_eq h2
    let eP := P2.equivFinOfCardEq hP2card
    let a := (eP.symm 0).1; let b := (eP.symm 1).1
    have hab : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1) (eP.symm.injective (Subtype.ext h))
    have ha_pq : a ∈ τOf p ∧ a ∈ τOf q := mem_inter.mp (hP2sub (eP.symm 0).2)
    have hb_pq : b ∈ τOf p ∧ b ∈ τOf q := mem_inter.mp (hP2sub (eP.symm 1).2)
    have hdisjD : Disjoint (D p) (D q) := disjoint_filter.mpr fun i _ h1 h2 =>
      hpq (e84.symm.injective (Subtype.ext (h1.symm.trans h2)))
    have hsub : D p ∪ D q ⊆ univ.filter fun i : Fin 48 => a ∈ T i ∧ b ∈ T i := by
      intro i hi; rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hi with hip | hiq
      · rw [(mem_filter.mp hip).2]; exact ⟨ha_pq.1, hb_pq.1⟩
      · rw [(mem_filter.mp hiq).2]; exact ⟨ha_pq.2, hb_pq.2⟩
    have hle := (card_le_card hsub).trans_eq (hpair4 a b hab)
    rw [card_union_of_disjoint hdisjD] at hle
    have h4p := hall4 p hp; have h4q := hall4 q hq; dsimp only [m] at h4p h4q; omega
  have hdegS : ∀ x : Fin 9, (S.filter fun p => x ∈ τOf p).card = 4 := by
    intro x
    have hsum_x : ∑ p ∈ S.filter (fun p => x ∈ τOf p), m p = 16 := by
      have h1 := hlabel16 x
      rw [← h1]
      have hfib : (univ.filter fun i : Fin 48 => x ∈ T i).card =
          ∑ p ∈ S.filter (fun p => x ∈ τOf p),
            ((univ.filter fun i : Fin 48 => x ∈ T i).filter fun i => idxOf i = p).card :=
        card_eq_sum_card_fiberwise (f := idxOf) fun i hi => mem_filter.mpr
          ⟨mem_image_of_mem idxOf (mem_univ i), by simpa [τOf, idxOf] using (mem_filter.mp hi).2⟩
      rw [hfib]
      refine sum_congr rfl fun p hp => ?_
      have heq : (univ.filter fun i : Fin 48 => x ∈ T i).filter (fun i => idxOf i = p) = D p := by
        ext i; simp only [D, mem_filter, mem_univ, true_and, idxOf, τOf]
        constructor
        · rintro ⟨_, h⟩; exact (congrArg Subtype.val (e84.symm_apply_eq.mpr h.symm)).symm
        · intro h; exact ⟨h ▸ (mem_filter.mp hp).2, e84.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext h)⟩
      exact congrArg Finset.card heq.symm
    have h2 : ∑ p ∈ S.filter (fun p => x ∈ τOf p), m p = 4 * (S.filter fun p => x ∈ τOf p).card := by
      calc _ = ∑ _p ∈ S.filter (fun p => x ∈ τOf p), 4 :=
              sum_congr rfl fun p hp => hall4 p (mem_filter.mp hp).1
        _ = 4 * (S.filter fun p => x ∈ τOf p).card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < S.card)
  let DisjP1 := S.filter fun p => Disjoint (τOf p) (τOf p1)
  have hDisjP1_card : DisjP1.card = 2 := by
    let MeetP1 := S.filter fun p => ¬ Disjoint (τOf p) (τOf p1)
    have hpart := card_filter_add_card_filter_not (s := S) (fun p => Disjoint (τOf p) (τOf p1))
    have hMeet_card : (MeetP1.erase p1).card = 9 := by
      have hbi : MeetP1.erase p1 = (τOf p1).biUnion fun x => (S.filter fun p => x ∈ τOf p).erase p1 := by
        ext p; simp only [MeetP1, mem_erase, mem_filter, mem_biUnion, Finset.not_disjoint_iff]
        constructor
        · rintro ⟨hpne, hpS, ⟨x, hxp, hxp1⟩⟩; exact ⟨x, hxp1, hpne, hpS, hxp⟩
        · rintro ⟨x, hxp1, hpne, hpS, hxp⟩; exact ⟨hpne, hpS, ⟨x, hxp, hxp1⟩⟩
      rw [hbi, card_biUnion]
      · calc ∑ x ∈ τOf p1, ((S.filter fun p => x ∈ τOf p).erase p1).card
            = ∑ _x ∈ τOf p1, 3 := sum_congr rfl fun x hx => by
                rw [card_erase_of_mem (mem_filter.mpr ⟨hp1, hx⟩), hdegS x]
          _ = 9 := by rw [sum_const, hτOf_card p1]; norm_num
      · intro x hx y hy hxy
        change Disjoint _ _; rw [disjoint_left]; intro p hpx hpy
        have hpne := (mem_erase.mp hpx).1
        have hpS := (mem_filter.mp (mem_erase.mp hpx).2).1
        have hxp := (mem_filter.mp (mem_erase.mp hpx).2).2
        have hyp := (mem_filter.mp (mem_erase.mp hpy).2).2
        have hsub : ({x, y} : Finset (Fin 9)) ⊆ τOf p ∩ τOf p1 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact mem_inter.mpr ⟨hxp, hx⟩; exact mem_inter.mpr ⟨hyp, hy⟩
        have h2 := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hxy]), card_singleton] at h2
        have := hpair_uniq p hpS p1 hp1 hpne; omega
    have hp1_meet : p1 ∈ MeetP1 := mem_filter.mpr ⟨hp1, Finset.not_disjoint_iff.mpr (by
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hτOf_card p1]; decide : 0 < (τOf p1).card)
      exact ⟨x, hx, hx⟩)⟩
    rw [card_erase_of_mem hp1_meet] at hMeet_card
    change DisjP1.card + MeetP1.card = S.card at hpart
    omega
  let eD := DisjP1.equivFinOfCardEq hDisjP1_card
  let p2 := (eD.symm 0).1; let p3 := (eD.symm 1).1
  have hp23 : p2 ≠ p3 := fun h => (by decide : (0 : Fin 2) ≠ 1) (eD.symm.injective (Subtype.ext h))
  have hp2S : p2 ∈ S := (mem_filter.mp (eD.symm 0).2).1
  have hp3S : p3 ∈ S := (mem_filter.mp (eD.symm 1).2).1
  have hd21 : Disjoint (τOf p2) (τOf p1) := (mem_filter.mp (eD.symm 0).2).2
  have hd31 : Disjoint (τOf p3) (τOf p1) := (mem_filter.mp (eD.symm 1).2).2
  have hd23 : Disjoint (τOf p2) (τOf p3) := by
    rw [disjoint_left]; intro x hx2 hx3
    have hx1 : x ∉ τOf p1 := disjoint_left.mp hd21 hx2
    have hex_q : ∀ y ∈ τOf p1, ∃ q ∈ S, x ∈ τOf q ∧ y ∈ τOf q := fun y hy => by
      have hxy : x ≠ y := fun h => hx1 (h ▸ hy)
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [hpair4 x y hxy]; decide)
      exact ⟨idxOf i, mem_image_of_mem idxOf (mem_univ i),
        by simpa [τOf, idxOf] using (mem_filter.mp hi).2.1,
        by simpa [τOf, idxOf] using (mem_filter.mp hi).2.2⟩
    let f_q : Fin 9 → Fin 84 := fun y => if hy : y ∈ τOf p1 then (hex_q y hy).choose else p1
    have hfq_inj : Set.InjOn f_q (τOf p1 : Set (Fin 9)) := fun y1 hy1 y2 hy2 heq => by
      by_contra hne
      have hy1' : y1 ∈ τOf p1 := hy1
      have hy2' : y2 ∈ τOf p1 := hy2
      have hq1 := (hex_q y1 hy1').choose_spec
      have hq2 := (hex_q y2 hy2').choose_spec
      simp only [f_q, dif_pos hy1', dif_pos hy2'] at heq
      set q := (hex_q y1 hy1').choose
      have hy2q : y2 ∈ τOf q := heq ▸ hq2.2.2
      have hsub : ({y1, y2} : Finset (Fin 9)) ⊆ τOf q ∩ τOf p1 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact mem_inter.mpr ⟨hq1.2.2, hy1'⟩; exact mem_inter.mpr ⟨hy2q, hy2'⟩
      have h2 := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne]), card_singleton] at h2
      have hqp1 : q ≠ p1 := fun h => hx1 (h ▸ hq1.2.1)
      have := hpair_uniq q hq1.1 p1 hp1 hqp1; omega
    let Q3 := (τOf p1).image f_q
    have hQ3_card : Q3.card = 3 := by rw [card_image_of_injOn hfq_inj, hτOf_card p1]
    have hsub5 : insert p2 (insert p3 Q3) ⊆ S.filter fun p => x ∈ τOf p := by
      intro q hq; simp only [mem_insert] at hq
      rcases hq with rfl | rfl | hq3
      · exact mem_filter.mpr ⟨hp2S, hx2⟩
      · exact mem_filter.mpr ⟨hp3S, hx3⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hq3
        simp only [f_q, dif_pos hy]
        exact mem_filter.mpr ⟨(hex_q y hy).choose_spec.1, (hex_q y hy).choose_spec.2.1⟩
    have hp2_not : p2 ∉ Q3 := fun h => by
      obtain ⟨y, hy, heq⟩ := mem_image.mp h
      simp only [f_q, dif_pos hy] at heq
      have hy2 : y ∈ τOf p2 := heq ▸ (hex_q y hy).choose_spec.2.2
      exact disjoint_left.mp hd21 hy2 hy
    have hp3_not : p3 ∉ Q3 := fun h => by
      obtain ⟨y, hy, heq⟩ := mem_image.mp h
      simp only [f_q, dif_pos hy] at heq
      have hy3 : y ∈ τOf p3 := heq ▸ (hex_q y hy).choose_spec.2.2
      exact disjoint_left.mp hd31 hy3 hy
    have h5 := card_le_card hsub5
    rw [card_insert_of_notMem (by simp [hp23, hp2_not]), card_insert_of_notMem hp3_not, hQ3_card, hdegS x] at h5
    omega
  have hp12 : p1 ≠ p2 := fun h => by
    have hdis := h.symm ▸ hd21; rw [disjoint_self, Finset.bot_eq_empty] at hdis
    have hc := hτOf_card p1; rw [hdis] at hc; simp at hc
  have hp13 : p1 ≠ p3 := fun h => by
    have hdis := h.symm ▸ hd31; rw [disjoint_self, Finset.bot_eq_empty] at hdis
    have hc := hτOf_card p1; rw [hdis] at hc; simp at hc
  have hdD12 : Disjoint (D p1) (D p2) := disjoint_filter.mpr fun i _ h1 h2 =>
    hp12 (e84.symm.injective (Subtype.ext (h1.symm.trans h2)))
  have hdD13 : Disjoint (D p1) (D p3) := disjoint_filter.mpr fun i _ h1 h2 =>
    hp13 (e84.symm.injective (Subtype.ext (h1.symm.trans h2)))
  have hdD23 : Disjoint (D p2) (D p3) := disjoint_filter.mpr fun i _ h1 h2 =>
    hp23 (e84.symm.injective (Subtype.ext (h1.symm.trans h2)))
  let U12 : Finset (Fin 48) := D p1 ∪ D p2 ∪ D p3
  have hU12_card : U12.card = 12 := by
    dsimp only [U12]
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdD13, hdD23⟩),
      card_union_of_disjoint hdD12]
    have h1 := hall4 p1 hp1; have h2 := hall4 p2 hp2S; have h3 := hall4 p3 hp3S
    dsimp only [m] at h1 h2 h3; omega
  obtain ⟨i, hi, j, hj, hij⟩ := hirr U12 hU12_card
  have hunion9 : τOf p1 ∪ τOf p2 ∪ τOf p3 = univ := by
    apply Finset.eq_univ_of_card
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd31.symm, hd23⟩),
      card_union_of_disjoint hd21.symm, hτOf_card p1, hτOf_card p2, hτOf_card p3]
    decide
  have hj_ne : idxOf j ≠ p1 ∧ idxOf j ≠ p2 ∧ idxOf j ≠ p3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hj (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by
        rw [← h]; simp [τOf, idxOf]⟩)))
    · intro h; exact hj (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
        rw [← h]; simp [τOf, idxOf]⟩)))
    · intro h; exact hj (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by
        rw [← h]; simp [τOf, idxOf]⟩))
  have hjS : idxOf j ∈ S := mem_image_of_mem idxOf (mem_univ j)
  have hj_le1 : (T j ∩ τOf p1).card ≤ 1 ∧ (T j ∩ τOf p2).card ≤ 1 ∧ (T j ∩ τOf p3).card ≤ 1 := by
    have hTj : T j = τOf (idxOf j) := by simp [τOf, idxOf]
    rw [hTj]
    exact ⟨hpair_uniq _ hjS p1 hp1 hj_ne.1, hpair_uniq _ hjS p2 hp2S hj_ne.2.1,
      hpair_uniq _ hjS p3 hp3S hj_ne.2.2⟩
  have hj_sum3 : (T j ∩ τOf p1).card + (T j ∩ τOf p2).card + (T j ∩ τOf p3).card = 3 := by
    have hsplit : T j = (T j ∩ τOf p1) ∪ (T j ∩ τOf p2) ∪ (T j ∩ τOf p3) := by
      rw [← inter_union_distrib_left, ← inter_union_distrib_left, hunion9, inter_univ]
    have h3 := hT_card j
    rw [hsplit, card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left inter_subset_right (Finset.disjoint_of_subset_right inter_subset_right hd31.symm),
         Finset.disjoint_of_subset_left inter_subset_right (Finset.disjoint_of_subset_right inter_subset_right hd23)⟩),
      card_union_of_disjoint (Finset.disjoint_of_subset_left inter_subset_right
        (Finset.disjoint_of_subset_right inter_subset_right hd21.symm))] at h3
    exact h3
  have hGij0 : G i j = 0 := by
    rw [hG_eq_inter i j, Finset.inter_comm]
    simp only [U12, D, mem_union, mem_filter, mem_univ, true_and] at hi
    rcases hi with (h | h) | h <;> rw [h] <;> omega
  exact hij hGij0

/-- Main theorem `h3_proof`: combines `h3_e8_triples` with STS(9) isolation and block-sum classification! -/
theorem h3_proof : OMA.R_mo_191526_R3.H3 := by
  classical
  intro G X hsymm hdiag hrows hframe hirr hx hres hinc
  obtain ⟨R, T, hR_e8, hR_ip, hframe_R, hR_cStar, hR_span, hR_eq_T, hT_card, hG_eq_inter, hlabel16, hpair4⟩ :=
    h3_e8_triples G X hsymm hdiag hrows hframe hirr hres
  -- Step 6: Index all 84 3-subsets of Fin 9 via e84 : {τ : Finset (Fin 9) // τ.card = 3} ≃ Fin 84!
  have hcard84 : Fintype.card {τ : Finset (Fin 9) // τ.card = 3} = 84 := by
    have h1 : Fintype.card {τ : Finset (Fin 9) // τ.card = 3} =
        ((univ : Finset (Fin 9)).powersetCard 3).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun ⟨τ, hτ⟩ => ⟨τ, mem_powersetCard.mpr ⟨subset_univ _, hτ⟩⟩,
        fun ⟨τ, hτ⟩ => ⟨τ, (mem_powersetCard.mp hτ).2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [h1, card_powersetCard, card_univ, Fintype.card_fin]; decide
  let e84 : {τ : Finset (Fin 9) // τ.card = 3} ≃ Fin 84 := Fintype.equivFinOfCardEq hcard84
  let τOf (idx : Fin 84) : Finset (Fin 9) := (e84.symm idx).1
  have hτOf_card : ∀ idx : Fin 84, (τOf idx).card = 3 := fun idx => (e84.symm idx).2
  let idxOf (i : Fin 48) : Fin 84 := e84 ⟨T i, hT_card i⟩
  let S : Finset (Fin 84) := univ.image idxOf
  let D : Fin 84 → Finset (Fin 48) := fun idx => univ.filter fun i => T i = τOf idx
  let U : Fin 84 → Finset (Fin 48) := fun idx => univ.filter fun i => (T i ∩ τOf idx).card = 1
  let m : Fin 84 → ℕ := fun idx => (D idx).card
  -- Verify fibre properties: ∑_{idx ∈ S} m idx = 48, 1 ≤ m idx ≤ 4, (U idx).card = 24 + 3*m idx, Disjoint D U
  have hsum_m : ∑ idx ∈ S, m idx = 48 := by
    have h1 : ∑ idx ∈ S, (D idx).card = (univ : Finset (Fin 48)).card := by
      rw [card_eq_sum_card_fiberwise (f := idxOf) (s := (univ : Finset (Fin 48))) (t := S) (fun i _ => mem_image_of_mem idxOf (mem_univ i))]
      refine sum_congr rfl fun idx _ => ?_
      have heq : D idx = univ.filter fun i : Fin 48 => idxOf i = idx := by
        ext i; simp only [D, mem_filter, mem_univ, true_and, idxOf, τOf]
        constructor
        · intro h; exact e84.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext h)
        · intro h; exact (congrArg Subtype.val (e84.symm_apply_eq.mpr h.symm)).symm
      exact congrArg Finset.card heq
    simpa [m] using h1
  have hfibre_props : ∀ idx ∈ S, 1 ≤ m idx ∧ m idx ≤ 4 ∧ (D idx).card = m idx ∧
      (U idx).card = 24 + 3 * m idx ∧ Disjoint (D idx) (U idx) := by
    intro idx hidx
    obtain ⟨i0, _, hi0⟩ := mem_image.mp hidx
    have hi0_mem : i0 ∈ D idx := by
      simp only [D, mem_filter, mem_univ, true_and, τOf, ← hi0, idxOf, Equiv.symm_apply_apply]
    have hm_ge1 : 1 ≤ m idx := card_pos.mpr ⟨i0, hi0_mem⟩
    let τ := τOf idx
    have hτ3 : τ.card = 3 := hτOf_card idx
    let eτ := τ.equivFinOfCardEq hτ3
    let a := (eτ.symm 0).1; let b := (eτ.symm 1).1; let c' := (eτ.symm 2).1
    have hab : a ≠ b := fun h => (by decide : (0 : Fin 3) ≠ 1) (eτ.symm.injective (Subtype.ext h))
    have hac : a ≠ c' := fun h => (by decide : (0 : Fin 3) ≠ 2) (eτ.symm.injective (Subtype.ext h))
    have hbc : b ≠ c' := fun h => (by decide : (1 : Fin 3) ≠ 2) (eτ.symm.injective (Subtype.ext h))
    have hτ_eq : τ = {a, b, c'} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨r, hr⟩ : ∃ r : Fin 3, eτ ⟨x, hx⟩ = r := ⟨_, rfl⟩
        have hxeq : x = (eτ.symm r).1 := by rw [← hr]; simp
        fin_cases r <;> simp [hxeq, a, b, c']
      · rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
          card_singleton, hτ3]
    have hm_le4 : m idx ≤ 4 := by
      have hsub : D idx ⊆ univ.filter fun i : Fin 48 => a ∈ T i ∧ b ∈ T i := by
        intro i hi; rw [mem_filter] at hi ⊢
        refine ⟨mem_univ _, ?_, ?_⟩
        · rw [hi.2]; change a ∈ τ; rw [hτ_eq]; simp
        · rw [hi.2]; change b ∈ τ; rw [hτ_eq]; simp
      exact (card_le_card hsub).trans_eq (hpair4 a b hab)
    -- Inclusion-exclusion for (U idx).card = 24 + 3 * m idx!
    have hU_card : (U idx).card = 24 + 3 * m idx := by
      have hpt : ∀ i : Fin 48, (if (T i ∩ τ).card = 1 then (1 : ℤ) else 0) =
          (if a ∈ T i then 1 else 0) + (if b ∈ T i then 1 else 0) + (if c' ∈ T i then 1 else 0) -
          2 * ((if a ∈ T i ∧ b ∈ T i then 1 else 0) + (if a ∈ T i ∧ c' ∈ T i then 1 else 0) +
            (if b ∈ T i ∧ c' ∈ T i then 1 else 0)) +
          3 * (if T i = τ then 1 else 0) := by
        intro i
        have heq_iff : T i = τ ↔ a ∈ T i ∧ b ∈ T i ∧ c' ∈ T i := by
          constructor
          · intro h; rw [h, hτ_eq]; simp
          · rintro ⟨ha, hb, hc⟩
            refine (eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hT_card i, hτ3])).symm
            rw [hτ_eq] at hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl; exact ha; exact hb; exact hc
        have hinter_card : (T i ∩ τ).card =
            (if a ∈ T i then 1 else 0) + (if b ∈ T i then 1 else 0) + (if c' ∈ T i then 1 else 0) := by
          rw [hτ_eq]
          have h1 : T i ∩ {a, b, c'} = ({a, b, c'} : Finset (Fin 9)).filter (fun x => x ∈ T i) := by
            ext x; simp [and_comm]
          rw [h1, filter_insert, filter_insert, filter_singleton]
          by_cases ha : a ∈ T i <;> by_cases hb : b ∈ T i <;> by_cases hc : c' ∈ T i <;>
            simp [ha, hb, hc, hab, hac, hbc]
        by_cases ha : a ∈ T i <;> by_cases hb : b ∈ T i <;> by_cases hc : c' ∈ T i <;>
          simp [hinter_card, heq_iff, ha, hb, hc]
      have hsum : ((U idx).card : ℤ) =
          ((univ.filter fun i : Fin 48 => a ∈ T i).card : ℤ) +
          ((univ.filter fun i : Fin 48 => b ∈ T i).card : ℤ) +
          ((univ.filter fun i : Fin 48 => c' ∈ T i).card : ℤ) -
          2 * (((univ.filter fun i : Fin 48 => a ∈ T i ∧ b ∈ T i).card : ℤ) +
            ((univ.filter fun i : Fin 48 => a ∈ T i ∧ c' ∈ T i).card : ℤ) +
            ((univ.filter fun i : Fin 48 => b ∈ T i ∧ c' ∈ T i).card : ℤ)) +
          3 * ((D idx).card : ℤ) := by
        have h1 : ((U idx).card : ℤ) = ∑ i : Fin 48, if (T i ∩ τ).card = 1 then (1 : ℤ) else 0 := by
          simp [U, τ]
        rw [h1]
        simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_boole]
        dsimp only [D, τ]
      rw [hlabel16 a, hlabel16 b, hlabel16 c', hpair4 a b hab, hpair4 a c' hac, hpair4 b c' hbc] at hsum
      dsimp only [m]; omega
    have hdisj : Disjoint (D idx) (U idx) := disjoint_filter.mpr fun i _ h1 h2 => by
      rw [h1, inter_self, hτOf_card idx] at h2; omega
    exact ⟨hm_ge1, hm_le4, rfl, hU_card, hdisj⟩
  -- Step 7: ∃ idx ∈ S, m idx < 4 (else STS(9) parallel class gives an isolated 12-set, contradicting hirr!)
  have hdefect : ∃ idx ∈ S, m idx < 4 :=
    h3_sts9_defect G hirr T hT_card hG_eq_inter hlabel16 hpair4 e84 hsum_m
      (fun idx hidx => (hfibre_props idx hidx).2.1)
  -- Step 8: Classify EVERY block sum S_b = ∑ j ∈ X b, R j!
  let Sb : Fin 144 → Fin 9 → ℤ := fun b => ∑ j ∈ X b, R j
  have hSb_e8 : ∀ b, IsE8 (Sb b) := fun b => isE8_sum (X b) R fun j _ => hR_e8 j
  have hSb_shape : ∀ b : Fin 144, ∃ q : Fin 9 → ℤ,
      (∀ a, Sb b a = 9 * q a - 1) ∧ (∑ a : Fin 9, q a = 1) ∧ (∑ a : Fin 9, q a * q a = 3) := by
    intro b
    have hSb_norm : dot9 (Sb b) (Sb b) = 234 := by
      have h9 := nine_mul_ip9 (hSb_e8 b) (hSb_e8 b)
      have hip26 : ip9 (Sb b) (Sb b) = 26 := by
        dsimp only [Sb]
        rw [ip9_sum_left (X b) R (fun j _ => hR_e8 j) (hSb_e8 b)]
        have hterm : ∀ j ∈ X b, ip9 (R j) (∑ k ∈ X b, R k) = 2 := fun j hj => by
          rw [ip9_sum_right (X b) (hR_e8 j) R (fun k _ => hR_e8 k)]
          have : ∑ k ∈ X b, ip9 (R j) (R k) = ∑ k ∈ X b, G j k :=
            sum_congr rfl fun k _ => hR_ip j k
          rw [this]; exact hinc b j hj
        rw [sum_congr rfl hterm, sum_const, hx b]; norm_num
      omega
    -- Every coordinate Sb b a ≡ 2 (mod 3), and Sb b a ≡ Sb b a' (mod 9)!
    have hSb_mod3 : ∀ a : Fin 9, Sb b a % 3 = 2 := fun a => by
      have h1 : Sb b a = ∑ j ∈ X b, R j a := Finset.sum_apply a (X b) R
      have h2 : ∑ j ∈ X b, R j a = 3 * ((X b).filter fun j => a ∈ T j).card - 13 := by
        have h : ∑ j ∈ X b, R j a = ∑ j ∈ X b, (3 * (if a ∈ T j then (1 : ℤ) else 0) - 1) :=
          sum_congr rfl fun j _ => by rw [hR_eq_T j a]; split_ifs <;> norm_num
        rw [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, hx b]; norm_num
      omega
    have hSb_mod9 : ∀ a a' : Fin 9, Sb b a % 9 = Sb b a' % 9 := by
      intro a a'
      by_cases haa' : a = a'
      · subst haa'; rfl
      -- Let w = Sb b - cStar; for every i, 3 ∣ ip9 w (R i), hence 3 ∣ ip9 w u for ALL u with IsE8 u!
      let w : Fin 9 → ℤ := Sb b - cStar
      have hw_e8 : IsE8 w := isE8_sub (hSb_e8 b) isE8_cStar
      have hw_div3_R : ∀ i : Fin 48, 3 ∣ ip9 w (R i) := fun i => by
        dsimp only [w]
        rw [ip9_sub_left (hSb_e8 b) isE8_cStar (hR_e8 i)]
        have h1 : ip9 (Sb b) (R i) % 3 = 2 := by
          dsimp only [Sb]; rw [ip9_sum_left (X b) R (fun j _ => hR_e8 j) (hR_e8 i)]
          have : ∑ j ∈ X b, ip9 (R j) (R i) = ∑ j ∈ X b, G i j :=
            sum_congr rfl fun j _ => by rw [hR_ip j i, hsymm j i]
          rw [this]; exact hres b i
        have h2 : ip9 cStar (R i) % 3 = 2 := by rcases hR_cStar i with h | h <;> omega
        omega
      -- Since R i = g (R0 i) and R0 spans E_8 (wait: e8Simple k ∈ L_0 = span_ℤ {R0 i}, so g(e8Simple k) ∈ span_ℤ {R i}!),
      -- EVERY u with IsE8 u is a ℤ-linear combination of {R i}!
      have hw_div3_all : ∀ u : Fin 9 → ℤ, IsE8 u → 3 ∣ ip9 w u := by
        intro u hu
        obtain ⟨f_u, hfu⟩ := hR_span u hu
        rw [hfu, ip9_sum_right univ hw_e8 _ (fun i _ => isE8_smul (f_u i) (hR_e8 i))]
        refine Finset.dvd_sum fun i _ => ?_
        rw [ip9_comm, ip9_smul_left (f_u i) (hR_e8 i) hw_e8, ip9_comm]
        exact dvd_mul_of_dvd_right (hw_div3_R i) _
      -- Apply hw_div3_all to u = 3(e_a - e_{a'})!
      let u : Fin 9 → ℤ := fun x => if x = a then 3 else if x = a' then -3 else 0
      have hu_e8 : IsE8 u := by
        refine ⟨?_, fun x y => by dsimp [u]; split_ifs <;> decide⟩
        have hsub : ∑ x : Fin 9, u x = ∑ x ∈ ({a, a'} : Finset (Fin 9)), u x := by
          symm; exact sum_subset (subset_univ _) fun x _ hx => by
            simp only [mem_insert, mem_singleton] at hx
            simp [u, show x ≠ a from fun h => hx (Or.inl h), show x ≠ a' from fun h => hx (Or.inr h)]
        rw [hsub, sum_insert (by simp [haa']), sum_singleton]; simp [u, haa', Ne.symm haa']
      have h3 := hw_div3_all u hu_e8
      have h9 := nine_mul_ip9 hw_e8 hu_e8
      have hdot : dot9 w u = 3 * w a - 3 * w a' := by
        have hsub : dot9 w u = ∑ x ∈ ({a, a'} : Finset (Fin 9)), w x * u x := by
          symm; exact sum_subset (subset_univ _) fun x _ hx => by
            simp only [mem_insert, mem_singleton] at hx
            simp [u, show x ≠ a from fun h => hx (Or.inl h), show x ≠ a' from fun h => hx (Or.inr h)]
        rw [hsub, sum_insert (by simp [haa']), sum_singleton]; simp [u, haa', Ne.symm haa']; ring
      have h9w : 9 ∣ w a - w a' := by obtain ⟨k, hk⟩ := h3; refine ⟨k, ?_⟩; omega
      have hc_mod9 : cStar a % 9 = cStar a' % 9 := by dsimp [cStar]; split_ifs <;> decide
      have hwa : w a = Sb b a - cStar a := rfl
      have hwa' : w a' = Sb b a' - cStar a' := rfl
      omega
    -- Now Sb b a % 9 = r ∈ {2, 5, 8}; r = 2 and r = 5 fail mod 81, forcing r = 8!
    let r := Sb b 0 % 9
    have hr_cases : r = 2 ∨ r = 5 ∨ r = 8 := by have := hSb_mod3 0; dsimp [r]; omega
    have hr8 : r = 8 := by
      rcases hr_cases with hr2 | hr5 | hr8
      · exfalso
        let q : Fin 9 → ℤ := fun a => (Sb b a - 2) / 9
        have hq_eq : ∀ a, Sb b a = 9 * q a + 2 := fun a => by
          have hm : Sb b a % 9 = 2 := (hSb_mod9 a 0).trans hr2
          have hd : 9 ∣ Sb b a - 2 := by omega
          have := Int.mul_ediv_cancel' hd; dsimp [q]; omega
        have hsq_sum : ∑ a : Fin 9, q a = -2 := by
          have h0 := (hSb_e8 b).1
          have h1 : ∑ a : Fin 9, Sb b a = 9 * (∑ a : Fin 9, q a) + 18 := by
            calc ∑ a : Fin 9, Sb b a = ∑ a : Fin 9, (9 * q a + 2) := sum_congr rfl fun a _ => hq_eq a
              _ = 9 * (∑ a : Fin 9, q a) + 18 := by rw [sum_add_distrib, ← mul_sum]; simp
          omega
        have hsq2 : 81 * (∑ a : Fin 9, q a * q a) = 270 := by
          have h1 : dot9 (Sb b) (Sb b) = 81 * (∑ a : Fin 9, q a * q a) + 36 * (∑ a : Fin 9, q a) + 36 := by
            unfold dot9
            calc ∑ a : Fin 9, Sb b a * Sb b a = ∑ a : Fin 9, (81 * (q a * q a) + 36 * q a + 4) :=
                    sum_congr rfl fun a _ => by rw [hq_eq a]; ring
              _ = 81 * (∑ a : Fin 9, q a * q a) + 36 * (∑ a : Fin 9, q a) + 36 := by
                    simp only [sum_add_distrib, ← mul_sum]; simp
          omega
        omega
      · exfalso
        let q : Fin 9 → ℤ := fun a => (Sb b a - 5) / 9
        have hq_eq : ∀ a, Sb b a = 9 * q a + 5 := fun a => by
          have hm : Sb b a % 9 = 5 := (hSb_mod9 a 0).trans hr5
          have hd : 9 ∣ Sb b a - 5 := by omega
          have := Int.mul_ediv_cancel' hd; dsimp [q]; omega
        have hsq_sum : ∑ a : Fin 9, q a = -5 := by
          have h0 := (hSb_e8 b).1
          have h1 : ∑ a : Fin 9, Sb b a = 9 * (∑ a : Fin 9, q a) + 45 := by
            calc ∑ a : Fin 9, Sb b a = ∑ a : Fin 9, (9 * q a + 5) := sum_congr rfl fun a _ => hq_eq a
              _ = 9 * (∑ a : Fin 9, q a) + 45 := by rw [sum_add_distrib, ← mul_sum]; simp
          omega
        have hsq2 : 81 * (∑ a : Fin 9, q a * q a) = 459 := by
          have h1 : dot9 (Sb b) (Sb b) = 81 * (∑ a : Fin 9, q a * q a) + 90 * (∑ a : Fin 9, q a) + 225 := by
            unfold dot9
            calc ∑ a : Fin 9, Sb b a * Sb b a = ∑ a : Fin 9, (81 * (q a * q a) + 90 * q a + 25) :=
                    sum_congr rfl fun a _ => by rw [hq_eq a]; ring
              _ = 81 * (∑ a : Fin 9, q a * q a) + 90 * (∑ a : Fin 9, q a) + 225 := by
                    simp only [sum_add_distrib, ← mul_sum]; simp
          omega
        omega
      · exact hr8
    let q : Fin 9 → ℤ := fun a => (Sb b a + 1) / 9
    have hq_eq : ∀ a, Sb b a = 9 * q a - 1 := fun a => by
      have hm : Sb b a % 9 = 8 := (hSb_mod9 a 0).trans hr8
      have hd : 9 ∣ Sb b a + 1 := by omega
      have := Int.mul_ediv_cancel' hd; dsimp [q]; omega
    have hq_sum : ∑ a : Fin 9, q a = 1 := by
      have h0 := (hSb_e8 b).1
      have h1 : ∑ a : Fin 9, Sb b a = 9 * (∑ a : Fin 9, q a) - 9 := by
        calc ∑ a : Fin 9, Sb b a = ∑ a : Fin 9, (9 * q a - 1) := sum_congr rfl fun a _ => hq_eq a
          _ = 9 * (∑ a : Fin 9, q a) - 9 := by rw [sum_sub_distrib, ← mul_sum]; simp
      omega
    have hq_sq : ∑ a : Fin 9, q a * q a = 3 := by
      have h1 : dot9 (Sb b) (Sb b) = 81 * (∑ a : Fin 9, q a * q a) - 18 * (∑ a : Fin 9, q a) + 9 := by
        unfold dot9
        calc ∑ a : Fin 9, Sb b a * Sb b a = ∑ a : Fin 9, (81 * (q a * q a) - 18 * q a + 1) :=
                sum_congr rfl fun a _ => by rw [hq_eq a]; ring
          _ = 81 * (∑ a : Fin 9, q a * q a) - 18 * (∑ a : Fin 9, q a) + 9 := by
                simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]; simp
      omega
    exact ⟨q, hq_eq, hq_sum, hq_sq⟩
  -- Extract q_b, support τ_b (card 3), unique k_b with q_b k_b = -1, type t b, and distinguished point f b!
  let qb : Fin 144 → Fin 9 → ℤ := fun b => (hSb_shape b).choose
  have hqb_eq : ∀ b a, Sb b a = 9 * qb b a - 1 := fun b a => (hSb_shape b).choose_spec.1 a
  have hqb_sum : ∀ b, ∑ a : Fin 9, qb b a = 1 := fun b => (hSb_shape b).choose_spec.2.1
  have hqb_sq : ∀ b, ∑ a : Fin 9, qb b a * qb b a = 3 := fun b => (hSb_shape b).choose_spec.2.2
  have hqb_vals : ∀ b a, qb b a = -1 ∨ qb b a = 0 ∨ qb b a = 1 := fun b a => by
    have hle : qb b a * qb b a ≤ 3 :=
      (hqb_sq b) ▸ single_le_sum (fun x _ => mul_self_nonneg _) (mem_univ a)
    have h1 : qb b a ≤ 1 := by nlinarith
    have h2 : -1 ≤ qb b a := by nlinarith
    omega
  let τb : Fin 144 → Finset (Fin 9) := fun b => univ.filter fun a => qb b a ≠ 0
  have hτb_card : ∀ b, (τb b).card = 3 := fun b => by
    have h : ∑ a : Fin 9, qb b a * qb b a = ((τb b).card : ℤ) := by
      calc ∑ a : Fin 9, qb b a * qb b a = ∑ a ∈ τb b, (1 : ℤ) := by
            rw [sum_filter]; refine sum_congr rfl fun a _ => ?_
            rcases hqb_vals b a with h | h | h <;> simp [h]
        _ = ((τb b).card : ℤ) := by simp
    rw [hqb_sq b] at h; omega
  have hqb_neg_one : ∀ b, (univ.filter fun a : Fin 9 => qb b a = -1).card = 1 := fun b => by
    let P1 := univ.filter fun a : Fin 9 => qb b a = 1
    let Pm1 := univ.filter fun a : Fin 9 => qb b a = -1
    have hsum1 : (P1.card : ℤ) + Pm1.card = 3 := by
      have h : ∑ a : Fin 9, qb b a * qb b a = (P1.card : ℤ) + Pm1.card := by
        have hdisj : Disjoint P1 Pm1 := disjoint_filter.mpr fun a _ h1 h2 => by omega
        calc ∑ a : Fin 9, qb b a * qb b a = (∑ a ∈ P1, (1 : ℤ)) + ∑ a ∈ Pm1, (1 : ℤ) := by
              rw [sum_filter, sum_filter, ← sum_add_distrib]
              refine sum_congr rfl fun a _ => ?_
              rcases hqb_vals b a with h | h | h <;> simp [h]
          _ = (P1.card : ℤ) + Pm1.card := by simp
      rw [hqb_sq b] at h; exact h.symm
    have hsum2 : (P1.card : ℤ) - Pm1.card = 1 := by
      have h : ∑ a : Fin 9, qb b a = (P1.card : ℤ) - Pm1.card := by
        calc ∑ a : Fin 9, qb b a = (∑ a ∈ P1, (1 : ℤ)) + ∑ a ∈ Pm1, (-1 : ℤ) := by
              rw [sum_filter, sum_filter, ← sum_add_distrib]
              refine sum_congr rfl fun a _ => ?_
              rcases hqb_vals b a with h | h | h <;> simp [h]
          _ = (P1.card : ℤ) - Pm1.card := by simp; ring
      rw [hqb_sum b] at h; exact h.symm
    dsimp only [Pm1] at hsum1 hsum2; omega
  let t : Fin 144 → Fin 84 := fun b => e84 ⟨τb b, hτb_card b⟩
  -- For every u ∈ X b: ip9 (Sb b) (R u) = 2 ⇔ ∑_{a ∈ T u} qb b a = 1 ⇔ u ∈ D (t b) ∨ (u ∈ U (t b) ∧ k_b ∉ T u)!
  have hSb_ip_R : ∀ (b : Fin 144) (u : Fin 48), ip9 (Sb b) (R u) = 3 * (∑ a ∈ T u, qb b a) - 1 := by
    intro b u
    have h9 := nine_mul_ip9 (hSb_e8 b) (hR_e8 u)
    have hdot : dot9 (Sb b) (R u) = 27 * (∑ a ∈ T u, qb b a) - 9 := by
      unfold dot9
      calc ∑ a : Fin 9, Sb b a * R u a
          = ∑ a : Fin 9, (27 * (if a ∈ T u then qb b a else 0) - 9 * qb b a -
              3 * (if a ∈ T u then (1 : ℤ) else 0) + 1) := by
              refine sum_congr rfl fun a _ => ?_
              rw [hqb_eq b a, hR_eq_T u a]; split_ifs <;> ring
        _ = 27 * (∑ a ∈ T u, qb b a) - 9 * (∑ a : Fin 9, qb b a) - 3 * ((T u).card : ℤ) + 9 := by
              simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_filter, sum_boole,
                filter_mem_eq_inter, univ_inter]; simp
        _ = 27 * (∑ a ∈ T u, qb b a) - 9 := by rw [hqb_sum b, hT_card u]; norm_num
    omega
  have hXb_split : ∀ b : Fin 144,
      (X b ∩ D (t b)).card = 1 ∧ (X b ∩ U (t b)).card = 12 := by
    intro b
    obtain ⟨kb, hkb_mem⟩ := card_pos.mp (by rw [hqb_neg_one b]; decide)
    have hkb_val : qb b kb = -1 := (mem_filter.mp hkb_mem).2
    have hkb_uniq : ∀ a : Fin 9, qb b a = -1 → a = kb := fun a ha => by
      have hmem : a ∈ univ.filter (fun x : Fin 9 => qb b x = -1) := mem_filter.mpr ⟨mem_univ _, ha⟩
      have hcard1 := hqb_neg_one b
      obtain ⟨z, hz⟩ := card_eq_one.mp hcard1
      have h1 : a = z := mem_singleton.mp (hz ▸ hmem)
      have h2 : kb = z := mem_singleton.mp (hz ▸ hkb_mem)
      exact h1.trans h2.symm
    have hXb_class : ∀ u ∈ X b, (T u = τb b ∧ kb ∈ T u) ∨ ((T u ∩ τb b).card = 1 ∧ kb ∉ T u) := by
      intro u hu
      have hip2 : ip9 (Sb b) (R u) = 2 := by
        dsimp only [Sb]; rw [ip9_sum_left (X b) R (fun j _ => hR_e8 j) (hR_e8 u)]
        have : ∑ j ∈ X b, ip9 (R j) (R u) = ∑ j ∈ X b, G u j :=
          sum_congr rfl fun j _ => by rw [hR_ip j u, hsymm j u]
        rw [this]; exact hinc b u hu
      have hsum1 : ∑ a ∈ T u, qb b a = 1 := by have := hSb_ip_R b u; omega
      have hsub_sum : ∑ a ∈ T u ∩ τb b, qb b a = 1 := by
        rw [← hsum1]; refine sum_subset inter_subset_left fun a ha hnot => ?_
        by_contra hnz; exact hnot (mem_inter.mpr ⟨ha, mem_filter.mpr ⟨mem_univ _, hnz⟩⟩)
      -- Since qb on τb b has two +1's and one -1 (at kb), and |T u ∩ τb b| ≤ 3:
      by_cases hkb_in : kb ∈ T u
      · left
        have hkb_inter : kb ∈ T u ∩ τb b := mem_inter.mpr ⟨hkb_in, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
        have hrest : ∑ a ∈ (T u ∩ τb b).erase kb, qb b a = 2 := by
          have := add_sum_erase (T u ∩ τb b) (qb b) hkb_inter; rw [hkb_val, hsub_sum] at this; omega
        have hle1 : ∀ a ∈ (T u ∩ τb b).erase kb, qb b a ≤ 1 := fun a _ => by
          rcases hqb_vals b a with h | h | h <;> omega
        have hcard_ge2 : 2 ≤ ((T u ∩ τb b).erase kb).card := by
          have h := sum_le_sum hle1; rw [hrest, sum_const, nsmul_eq_mul, mul_one] at h; omega
        have hcard3 : (T u ∩ τb b).card = 3 := by
          rw [card_erase_of_mem hkb_inter] at hcard_ge2
          have hle3 : (T u ∩ τb b).card ≤ 3 := (card_le_card inter_subset_right).trans_eq (hτb_card b)
          omega
        have heq1 : T u ∩ τb b = T u := eq_of_subset_of_card_le inter_subset_left (by rw [hT_card u, hcard3])
        have heq2 : T u ∩ τb b = τb b := eq_of_subset_of_card_le inter_subset_right (by rw [hτb_card b, hcard3])
        exact ⟨heq1.symm.trans heq2, hkb_in⟩
      · right
        refine ⟨?_, hkb_in⟩
        have hall1 : ∀ a ∈ T u ∩ τb b, qb b a = 1 := fun a ha => by
          have hnz : qb b a ≠ 0 := (mem_filter.mp (mem_inter.mp ha).2).2
          have hne_m1 : qb b a ≠ -1 := fun h => hkb_in (hkb_uniq a h ▸ (mem_inter.mp ha).1)
          rcases hqb_vals b a with h | h | h; exact (hne_m1 h).elim; exact (hnz h).elim; exact h
        have hcard1 : ((T u ∩ τb b).card : ℤ) = 1 := by
          rw [← hsub_sum, sum_congr rfl hall1]; simp
        omega
    -- Therefore X b = (X b ∩ D (t b)) ∪ (X b ∩ U (t b)) (disjoint!), and summing R u kb over X b gives -10 = 3*|X b ∩ D| - 13!
    have hτ_tb : τOf (t b) = τb b := by simp [τOf, t]
    have hsub_DU : X b ⊆ D (t b) ∪ U (t b) := fun u hu => by
      rcases hXb_class u hu with ⟨heq, _⟩ | ⟨h1, _⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by rw [hτ_tb]; exact heq⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by rw [hτ_tb]; exact h1⟩)
    have hdisj_DU : Disjoint (X b ∩ D (t b)) (X b ∩ U (t b)) :=
      disjoint_left.mpr fun u h1 h2 => by
        have hD := (mem_filter.mp (mem_inter.mp h1).2).2
        have hU := (mem_filter.mp (mem_inter.mp h2).2).2
        rw [hD, inter_self, hτOf_card (t b)] at hU; omega
    have hunion_Xb : (X b ∩ D (t b)) ∪ (X b ∩ U (t b)) = X b := by
      rw [← inter_union_distrib_left]; exact inter_eq_left.mpr hsub_DU
    have hcard_sum : (X b ∩ D (t b)).card + (X b ∩ U (t b)).card = 13 := by
      rw [← card_union_of_disjoint hdisj_DU, hunion_Xb, hx b]
    have hkb_sum : Sb b kb = 2 * ((X b ∩ D (t b)).card : ℤ) - ((X b ∩ U (t b)).card : ℤ) := by
      have h1 : Sb b kb = ∑ u ∈ X b, R u kb := Finset.sum_apply kb (X b) R
      conv_lhs => rw [h1, ← hunion_Xb, sum_union hdisj_DU]
      have hD_val : ∑ u ∈ X b ∩ D (t b), R u kb = 2 * ((X b ∩ D (t b)).card : ℤ) := by
        calc _ = ∑ _u ∈ X b ∩ D (t b), (2 : ℤ) := sum_congr rfl fun u hu => by
                rw [hR_eq_T u kb]
                have hTu : T u = τb b := by rw [← hτ_tb]; exact (mem_filter.mp (mem_inter.mp hu).2).2
                rw [if_pos (hTu ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩)]
          _ = 2 * ((X b ∩ D (t b)).card : ℤ) := by rw [sum_const]; push_cast; ring
      have hU_val : ∑ u ∈ X b ∩ U (t b), R u kb = -((X b ∩ U (t b)).card : ℤ) := by
        calc _ = ∑ _u ∈ X b ∩ U (t b), (-1 : ℤ) := sum_congr rfl fun u hu => by
                rw [hR_eq_T u kb]
                have huX := (mem_inter.mp hu).1
                have huU : (T u ∩ τb b).card = 1 := by
                  rw [← hτ_tb]; exact (mem_filter.mp (mem_inter.mp hu).2).2
                rcases hXb_class u huX with ⟨heq, _⟩ | ⟨_, hnot⟩
                · rw [heq, inter_self, hτb_card b] at huU; omega
                · rw [if_neg hnot]
          _ = -((X b ∩ U (t b)).card : ℤ) := by rw [sum_const]; push_cast; ring
      rw [hD_val, hU_val]; ring
    have hSb_kb : Sb b kb = -10 := by rw [hqb_eq b kb, hkb_val]; norm_num
    omega
  -- Define f b as the unique element of X b ∩ D (t b)!
  have hex_f : ∀ b : Fin 144, ∃ u : Fin 48, u ∈ X b ∩ D (t b) := fun b =>
    card_pos.mp (by rw [(hXb_split b).1]; decide)
  let f : Fin 144 → Fin 48 := fun b => (hex_f b).choose
  have hf_mem : ∀ b, f b ∈ X b ∩ D (t b) := fun b => (hex_f b).choose_spec
  have htb_S : ∀ b, t b ∈ S := fun b => by
    have hTu : T (f b) = τOf (t b) := (mem_filter.mp (mem_inter.mp (hf_mem b)).2).2
    have hidx : idxOf (f b) = t b := e84.apply_eq_iff_eq_symm_apply.mpr (Subtype.ext hTu)
    rw [← hidx]; exact mem_image_of_mem idxOf (mem_univ (f b))
  -- Assemble ALL 5 conclusions of H3!
  refine ⟨S, m, t, D, U, f, hsum_m, hdefect, hfibre_props, ?_, ?_⟩
  · intro b
    exact ⟨htb_S b, (mem_inter.mp (hf_mem b)).1, (hXb_split b).1, (hXb_split b).2⟩
  · -- Final condition: S_b + S_x + S_y = 3 R_{f b} → t x = t y!
    intro b x y hline
    let diff : Fin 9 → ℤ := Sb b + Sb x + Sb y - fun a => 3 * R (f b) a
    have hdiff_e8 : IsE8 diff := isE8_sub (isE8_add (isE8_add (hSb_e8 b) (hSb_e8 x)) (hSb_e8 y))
      (isE8_smul 3 (hR_e8 (f b)))
    have hdiff_ip : ∀ i : Fin 48, ip9 diff (R i) = 0 := fun i => by
      dsimp only [diff]
      rw [ip9_sub_left (isE8_add (isE8_add (hSb_e8 b) (hSb_e8 x)) (hSb_e8 y)) (isE8_smul 3 (hR_e8 (f b))) (hR_e8 i),
        ip9_add_left (isE8_add (hSb_e8 b) (hSb_e8 x)) (hSb_e8 y) (hR_e8 i),
        ip9_add_left (hSb_e8 b) (hSb_e8 x) (hR_e8 i),
        ip9_smul_left 3 (hR_e8 (f b)) (hR_e8 i), hR_ip (f b) i, hsymm (f b) i]
      have hSb_ip : ∀ c : Fin 144, ip9 (Sb c) (R i) = ∑ j ∈ X c, G i j := fun c => by
        dsimp only [Sb]; rw [ip9_sum_left (X c) R (fun j _ => hR_e8 j) (hR_e8 i)]
        exact sum_congr rfl fun j _ => by rw [hR_ip j i, hsymm j i]
      rw [hSb_ip b, hSb_ip x, hSb_ip y, hline i]; ring
    have hdiff0 : diff = 0 := by
      have hfr := (hframe_R diff hdiff_e8).1
      rw [sum_eq_zero fun i _ => by rw [hdiff_ip i]; norm_num] at hfr
      have h9 := nine_mul_ip9 hdiff_e8 hdiff_e8
      exact eq_zero_of_dot9_self_eq_zero (by omega)
    have hTfb : T (f b) = τb b := by
      have h1 := (mem_filter.mp (mem_inter.mp (hf_mem b)).2).2
      simpa [τOf, t] using h1
    -- For every a : Fin 9, qb b a + qb x a + qb y a = (if a ∈ τb b then 1 else 0)!
    have hq_line : ∀ a : Fin 9, qb b a + qb x a + qb y a = if a ∈ τb b then 1 else 0 := fun a => by
      have ha := congrFun hdiff0 a
      simp only [diff, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at ha
      rw [hqb_eq b a, hqb_eq x a, hqb_eq y a, hR_eq_T (f b) a, hTfb] at ha
      split_ifs at ha ⊢ <;> omega
    -- Therefore qb x a ≠ 0 ↔ qb y a ≠ 0 for ALL a : Fin 9!
    have hsame_supp : τb x = τb y := by
      ext a
      simp only [τb, mem_filter, mem_univ, true_and]
      have hl := hq_line a
      have hba := hqb_vals b a; have hxa := hqb_vals x a; have hya := hqb_vals y a
      by_cases hmem : a ∈ τb b
      · rw [if_pos hmem] at hl
        have hbnz : qb b a ≠ 0 := (mem_filter.mp hmem).2
        rcases hba with hb1 | hb0 | hb2
        · -- qb b a = -1 ⇒ qb x a + qb y a = 2 ⇒ qb x a = 1 ∧ qb y a = 1!
          rcases hxa with hx | hx | hx <;> rcases hya with hy | hy | hy <;> omega
        · exact (hbnz hb0).elim
        · -- qb b a = 1 ⇒ qb x a + qb y a = 0 ⇒ qb x a = -qb y a!
          omega
      · rw [if_neg hmem] at hl
        have hb0 : qb b a = 0 := by by_contra h; exact hmem (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
    exact congrArg e84 (Subtype.ext hsame_supp)

end OMA.P_mo_191526_R3_H3

theorem OMA.solution : OMA.R_mo_191526_R3.H3 :=
  OMA.P_mo_191526_R3_H3.h3_proof



