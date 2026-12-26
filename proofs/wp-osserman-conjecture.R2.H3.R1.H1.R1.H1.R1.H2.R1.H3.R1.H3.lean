import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

open scoped BigOperators Matrix

namespace OMA.H3Proof

open Matrix

/-- Skew-symmetric matrix inner product identity. -/
private lemma skew_dot' {A : Matrix (Fin 16) (Fin 16) ℝ} (hA : A.transpose = -A)
    (x y : Fin 16 → ℝ) :
    A.mulVec x ⬝ᵥ y = -(x ⬝ᵥ A.mulVec y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct, neg_neg]

/-- Product of `J s` satisfies `J s * J t + J t * J s = -2 δ_{st} I`. -/
private lemma cliff_anticomm (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJ2 : ∀ s, J s * J s = -1)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (s t : Fin 8) :
    J s * J t + J t * J s = if s = t then (-2 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ) else 0 := by
  by_cases h : s = t
  · subst h
    simp only [if_true, hJ2]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [if_neg h, hJa s t h, neg_add_cancel]

/-- Orthonormality of `J s u` and `J t u`. -/
private lemma cliff_dot (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJt : ∀ s, (J s).transpose = -J s)
    (hJ2 : ∀ s, J s * J s = -1)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (s t : Fin 8) (u : Fin 16 → ℝ) :
    (J s).mulVec u ⬝ᵥ (J t).mulVec u = if s = t then u ⬝ᵥ u else 0 := by
  by_cases h : s = t
  · subst h
    rw [if_pos rfl, skew_dot' (hJt s), mulVec_mulVec, hJ2 s, neg_mulVec, one_mulVec,
      dotProduct_neg, neg_neg]
  · rw [if_neg h]
    have h1 : (J s).mulVec u ⬝ᵥ (J t).mulVec u = -(u ⬝ᵥ (J s * J t).mulVec u) := by
      rw [skew_dot' (hJt s), mulVec_mulVec]
    have h2 : (J t).mulVec u ⬝ᵥ (J s).mulVec u = -(u ⬝ᵥ (J t * J s).mulVec u) := by
      rw [skew_dot' (hJt t), mulVec_mulVec]
    rw [hJa s t h, neg_mulVec, dotProduct_neg, neg_neg] at h1
    rw [dotProduct_comm] at h2
    linarith

/-- Product of `J s` over a list of indices. -/
private def prodJ (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ) :
    List (Fin 8) → Matrix (Fin 16) (Fin 16) ℝ
  | [] => 1
  | a :: l => J a * prodJ J l

private lemma prodJ_mul_J (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (s : Fin 8) (l : List (Fin 8)) (hs : s ∉ l) :
    prodJ J l * J s = (-1 : ℝ) ^ l.length • (J s * prodJ J l) := by
  induction l with
  | nil => simp [prodJ]
  | cons a t ih =>
    have hne : a ≠ s := fun h => hs (by simp [h])
    have ht : s ∉ t := fun h => hs (by simp [h])
    simp only [prodJ, List.length_cons, pow_succ, mul_assoc]
    rw [ih ht]
    simp only [mul_smul_comm]
    rw [← mul_assoc (J a) (J s), hJa a s hne, neg_mul, mul_assoc, smul_neg, ← neg_smul]
    congr 1; ring

private lemma prodJ_transpose (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJt : ∀ s, (J s).transpose = -J s)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (l : List (Fin 8)) (hnd : l.Nodup) :
    (prodJ J l).transpose = (-1 : ℝ) ^ (l.length * (l.length + 1) / 2) • prodJ J l := by
  induction l with
  | nil => simp [prodJ]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    simp only [prodJ, transpose_mul, hJt a, ih ht, mul_neg, smul_mul_assoc,
      prodJ_mul_J J hJa a t ha, List.length_cons]
    rw [smul_smul, ← neg_smul]
    congr 1
    have hlen : (t.length + 1) * (t.length + 1 + 1) / 2 =
        t.length * (t.length + 1) / 2 + t.length + 1 := by
      have : (t.length + 1) * (t.length + 1 + 1) =
          t.length * (t.length + 1) + 2 * (t.length + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      omega
    rw [hlen, pow_add, pow_add, pow_one]
    ring

private lemma prodJ_sq (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJt : ∀ s, (J s).transpose = -J s)
    (hJ2 : ∀ s, J s * J s = -1)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (l : List (Fin 8)) (hnd : l.Nodup) :
    prodJ J l * prodJ J l = (-1 : ℝ) ^ (l.length * (l.length + 1) / 2) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  have h1 : ∀ (m : List (Fin 8)), m.Nodup →
      (prodJ J m).transpose * prodJ J m = 1 := by
    intro m hm
    induction m with
    | nil => simp [prodJ]
    | cons a t ih =>
      obtain ⟨_, ht⟩ := List.nodup_cons.mp hm
      simp only [prodJ, transpose_mul, hJt a]
      rw [mul_assoc, ← mul_assoc (-J a), neg_mul, hJ2 a, neg_neg, one_mul, ih ht]
  have h2 := h1 l hnd
  rw [prodJ_transpose J hJt hJa l hnd, smul_mul_assoc] at h2
  have hs := congrArg (fun M => (-1 : ℝ) ^ (l.length * (l.length + 1) / 2) • M) h2
  simpa only [smul_smul, ← pow_add, show l.length * (l.length + 1) / 2 +
    l.length * (l.length + 1) / 2 = 2 * (l.length * (l.length + 1) / 2) by ring,
    pow_mul, neg_one_sq, one_pow, one_smul] using hs

private def vol (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  prodJ J [0, 1, 2, 3, 4, 5, 6, 7]

private lemma vol_transpose (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJt : ∀ s, (J s).transpose = -J s)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) :
    (vol J).transpose = vol J := by
  have h := prodJ_transpose J hJt hJa [0, 1, 2, 3, 4, 5, 6, 7] (by decide)
  norm_num [vol] at h ⊢
  exact h

private lemma vol_sq (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJt : ∀ s, (J s).transpose = -J s)
    (hJ2 : ∀ s, J s * J s = -1)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s)) :
    vol J * vol J = 1 := by
  have h := prodJ_sq J hJt hJ2 hJa [0, 1, 2, 3, 4, 5, 6, 7] (by decide)
  norm_num [vol] at h ⊢
  exact h

private lemma prodJ_mul_J_mem (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (s : Fin 8) (l : List (Fin 8)) (hnd : l.Nodup) (hs : s ∈ l) :
    prodJ J l * J s = (-1 : ℝ) ^ (l.length - 1) • (J s * prodJ J l) := by
  induction l with
  | nil => simp at hs
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    simp only [List.mem_cons] at hs
    simp only [prodJ, List.length_cons, Nat.add_sub_cancel]
    rcases hs with rfl | hst
    · rw [mul_assoc, prodJ_mul_J J hJa s t ha, mul_smul_comm, ← mul_assoc]
    · have hne : a ≠ s := fun h => ha (h ▸ hst)
      rw [mul_assoc, ih ht hst, mul_smul_comm, ← mul_assoc (J a) (J s), hJa a s hne, neg_mul,
        mul_assoc, smul_neg, ← neg_smul]
      have htpos : 1 ≤ t.length := List.length_pos_of_mem hst
      conv_rhs => rw [show t.length = (t.length - 1) + 1 by omega, pow_succ]
      congr 1; ring

private lemma vol_mul_J (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (s : Fin 8) :
    vol J * J s = -(J s * vol J) := by
  have hmem : s ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by
    fin_cases s <;> decide
  have h := prodJ_mul_J_mem J hJa s [0, 1, 2, 3, 4, 5, 6, 7] (by decide) hmem
  norm_num [vol] at h ⊢
  exact h

/-- Homogeneous version of the span hypothesis. -/
private lemma span_homog (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ) (K : Matrix (Fin 16) (Fin 16) ℝ)
    (hspan : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      K.mulVec u = ∑ s, ((J s).mulVec u ⬝ᵥ K.mulVec u) • (J s).mulVec u)
    (u : Fin 16 → ℝ) :
    (u ⬝ᵥ u) • K.mulVec u = ∑ s, ((J s).mulVec u ⬝ᵥ K.mulVec u) • (J s).mulVec u := by
  by_cases hu : u = 0
  · subst hu; simp
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)
  set r := Real.sqrt (u ⬝ᵥ u)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hsq : r * r = u ⬝ᵥ u := Real.mul_self_sqrt hp.le
  have h1 := hspan (r⁻¹ • u) (by
    change (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      hsq, inv_mul_cancel₀ hp.ne'])
  have h2 := congrArg (fun v => r ^ 3 • v) h1
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.smul_sum,
    smul_smul] at h2
  have hc : r ^ 3 * r⁻¹ = u ⬝ᵥ u := by
    field_simp [hr.ne']
    nlinarith [hsq]
  rw [hc] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  field_simp [hr.ne']

/-- Householder orthogonal matrix `O` with `O 0 = c` for a unit vector `c : Fin 8 → ℝ`. -/
private noncomputable def householder (c : Fin 8 → ℝ) : Fin 8 → Fin 8 → ℝ :=
  let e0 : Fin 8 → ℝ := fun i => if i = 0 then 1 else 0
  if c = e0 then fun a s => if a = s then 1 else 0
  else
    let w : Fin 8 → ℝ := fun i => c i - e0 i
    let r : ℝ := ∑ i, w i * w i
    fun a s => (if a = s then 1 else 0) - 2 / r * (w a * w s)

private lemma householder_symm (c : Fin 8 → ℝ) (a s : Fin 8) :
    householder c a s = householder c s a := by
  unfold householder
  dsimp only
  split_ifs with h
  · simp [eq_comm]
  · simp only [eq_comm (a := a) (b := s)]; ring

private lemma householder_zero (c : Fin 8 → ℝ) (hc : ∑ i, c i * c i = 1) (s : Fin 8) :
    householder c 0 s = c s := by
  set e0 : Fin 8 → ℝ := fun i => if i = 0 then 1 else 0
  by_cases h : c = e0
  · unfold householder
    rw [if_pos h, h]
    simp [e0, eq_comm]
  · unfold householder
    dsimp only
    rw [if_neg h]
    set w : Fin 8 → ℝ := fun i => c i - e0 i
    have hw0 : w ≠ 0 := fun hz => h (funext fun i => sub_eq_zero.mp (congrFun hz i))
    have hrpos : 0 < ∑ i, w i * w i := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun hz => ?_
      exact hw0 (dotProduct_self_eq_zero.mp hz.symm)
    have hre : ∑ i, w i * w i = -2 * w 0 := by
      have expand : ∑ i, w i * w i =
          (∑ i, c i * c i) - 2 * (∑ i, c i * e0 i) + (∑ i, e0 i * e0 i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
      have hc0 : ∑ i, c i * e0 i = c 0 := by simp [e0]
      have he0 : ∑ i, e0 i * e0 i = 1 := by simp [e0]
      rw [expand, hc, hc0, he0]
      simp only [w, e0, if_true]; ring
    show (if (0 : Fin 8) = s then (1 : ℝ) else 0) - 2 / (∑ i, w i * w i) * (w 0 * w s) = c s
    rw [hre]
    have hw0ne : w 0 ≠ 0 := by intro hz; rw [hz] at hre; linarith
    have : 2 / (-2 * w 0) * (w 0 * w s) = -w s := by field_simp [hw0ne]
    rw [this]
    have he0s : (if (0 : Fin 8) = s then (1 : ℝ) else 0) = e0 s := by simp [e0, eq_comm]
    rw [he0s]
    simp only [w]; ring

private lemma householder_orth_row (c : Fin 8 → ℝ) (a b : Fin 8) :
    ∑ s, householder c a s * householder c b s = if a = b then 1 else 0 := by
  set e0 : Fin 8 → ℝ := fun i => if i = 0 then 1 else 0
  by_cases h : c = e0
  · unfold householder
    rw [if_pos h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> simp_all [eq_comm]
  · unfold householder
    dsimp only
    rw [if_neg h]
    set w : Fin 8 → ℝ := fun i => c i - e0 i
    set r : ℝ := ∑ i, w i * w i
    have hw0 : w ≠ 0 := fun hz => h (funext fun i => sub_eq_zero.mp (congrFun hz i))
    have hrpos : 0 < r := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun hz => ?_
      exact hw0 (dotProduct_self_eq_zero.mp hz.symm)
    have expand : ∑ s, ((if a = s then (1 : ℝ) else 0) - 2 / r * (w a * w s)) *
        ((if b = s then (1 : ℝ) else 0) - 2 / r * (w b * w s)) =
        (∑ s, (if a = s then (1 : ℝ) else 0) * (if b = s then 1 else 0)) -
        2 / r * w b * (∑ s, (if a = s then (1 : ℝ) else 0) * w s) -
        2 / r * w a * (∑ s, (if b = s then (1 : ℝ) else 0) * w s) +
        (2 / r) ^ 2 * (w a * w b) * (∑ s, w s * w s) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    change ∑ s, ((if a = s then (1 : ℝ) else 0) - 2 / r * (w a * w s)) *
        ((if b = s then (1 : ℝ) else 0) - 2 / r * (w b * w s)) =
        if a = b then 1 else 0
    rw [expand]
    have t1 : ∑ s, (if a = s then (1 : ℝ) else 0) * (if b = s then 1 else 0) =
        if a = b then 1 else 0 := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases hab : a = b <;> simp [hab, eq_comm]
    have t2 : ∑ s, (if a = s then (1 : ℝ) else 0) * w s = w a := by simp
    have t3 : ∑ s, (if b = s then (1 : ℝ) else 0) * w s = w b := by simp
    rw [t1, t2, t3]
    have hrne : r ≠ 0 := hrpos.ne'
    change (if a = b then 1 else 0) - 2 / r * w b * w a - 2 / r * w a * w b +
      (2 / r) ^ 2 * (w a * w b) * r = if a = b then 1 else 0
    field_simp [hrne]
    ring

private lemma householder_orth_col (c : Fin 8 → ℝ) (s t : Fin 8) :
    ∑ a, householder c a s * householder c a t = if s = t then 1 else 0 := by
  simpa only [householder_symm c _ s, householder_symm c _ t] using householder_orth_row c s t

/-- Given `O` orthogonal and `J` Clifford, `M a = ∑ s, O a s • J s` satisfies the Clifford relations
and preserves the curvature tensor sum. -/
private lemma rotated_frame_gen
    (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ) (K : Matrix (Fin 16) (Fin 16) ℝ)
    (hJt : ∀ s, (J s).transpose = -J s)
    (hJ2 : ∀ s, J s * J s = -1)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (O : Fin 8 → Fin 8 → ℝ)
    (hOrow : ∀ a b, ∑ s, O a s * O b s = if a = b then 1 else 0)
    (hOcol : ∀ s u, ∑ a, O a s * O a u = if s = u then 1 else 0)
    (hM0 : (∑ s, O 0 s • J s) = K) :
    ∃ L : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (L s).transpose = -L s) ∧
      (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s)) ∧
      (∀ s, L s * K = -(K * L s)) ∧
      ∀ i j k l, ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) +
        ∑ s, (L s i l * L s j k - L s j l * L s i k - 2 * (L s i j * L s k l)) := by
  let M : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ := fun a => ∑ s, O a s • J s
  have hMt : ∀ a, (M a).transpose = -M a := by
    intro a
    simp only [M, transpose_sum, transpose_smul, hJt, smul_neg, Finset.sum_neg_distrib]
  have hManti : ∀ a b, M a * M b + M b * M a =
      if a = b then (-2 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ) else 0 := by
    intro a b
    have hmul : ∀ x y : Fin 8, M x * M y = ∑ s, ∑ t, (O x s * O y t) • (J s * J t) := by
      intro x y
      change (∑ s, O x s • J s) * (∑ t, O y t • J t) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hmul a b, hmul b a]
    have hswap : ∑ s, ∑ t, (O b s * O a t) • (J s * J t) =
        ∑ s, ∑ t, (O a s * O b t) • (J t * J s) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun t _ => by rw [mul_comm (O b t) (O a s)]
    rw [hswap, ← Finset.sum_add_distrib]
    have h3 : ∑ s, (∑ t, (O a s * O b t) • (J s * J t) + ∑ t, (O a s * O b t) • (J t * J s)) =
        ∑ s, ∑ t, (O a s * O b t) • (J s * J t + J t * J s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => (smul_add _ _ _).symm
    rw [h3]
    simp only [cliff_anticomm J hJ2 hJa, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, smul_smul, ← Finset.sum_smul, ← Finset.sum_mul]
    rw [hOrow a b]
    split_ifs <;> simp
  have hM2 : ∀ a, M a * M a = -1 := by
    intro a
    have h := hManti a a
    simp only [if_true] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢
    linarith
  have hMa : ∀ a b, a ≠ b → M a * M b = -(M b * M a) := by
    intro a b hab
    have h := hManti a b
    simp only [if_neg hab] at h
    exact eq_neg_of_add_eq_zero_left h
  have hsum_eq : ∀ p q r t : Fin 16,
      ∑ a : Fin 8, M a p q * M a r t = ∑ s : Fin 8, J s p q * J s r t := by
    intro p q r t
    have hMa_apply : ∀ a x y, M a x y = ∑ s, O a s * J s x y := fun a x y => by
      simp [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [hMa_apply, Finset.sum_mul, Finset.mul_sum]
    calc ∑ a : Fin 8, ∑ u : Fin 8, ∑ s : Fin 8, (O a s * J s p q) * (O a u * J u r t)
        = ∑ u : Fin 8, ∑ s : Fin 8, (∑ a : Fin 8, O a s * O a u) * (J s p q * J u r t) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ u : Fin 8, J u p q * J u r t := by
          simp only [hOcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
  refine ⟨fun k => M k.succ,
    fun k => hMt k.succ,
    fun k => hM2 k.succ,
    fun k l hkl => hMa k.succ l.succ (fun h => hkl (Fin.succ_inj.mp h)),
    fun k => by rw [show K = M 0 from hM0.symm]; exact hMa k.succ 0 (Fin.succ_ne_zero k),
    fun i j k l => ?_⟩
  calc ∑ s : Fin 8, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))
      = (∑ s, J s i l * J s j k) - (∑ s, J s j l * J s i k) - 2 * (∑ s, J s i j * J s k l) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = (∑ a, M a i l * M a j k) - (∑ a, M a j l * M a i k) - 2 * (∑ a, M a i j * M a k l) := by
        rw [hsum_eq i l j k, hsum_eq j l i k, hsum_eq i j k l]
    _ = ∑ a : Fin 8, (M a i l * M a j k - M a j l * M a i k - 2 * (M a i j * M a k l)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) +
        ∑ s : Fin 7, (M s.succ i l * M s.succ j k - M s.succ j l * M s.succ i k -
          2 * (M s.succ i j * M s.succ k l)) := by
        rw [Fin.sum_univ_succ, show M 0 = K from hM0]

private lemma rotated_frame_ok
    (J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ) (K : Matrix (Fin 16) (Fin 16) ℝ)
    (hJt : ∀ s, (J s).transpose = -J s)
    (hJ2 : ∀ s, J s * J s = -1)
    (hJa : ∀ s t, s ≠ t → J s * J t = -(J t * J s))
    (c : Fin 8 → ℝ) (hcnorm : ∑ s, c s * c s = 1) (hKeq : K = ∑ s, c s • J s) :
    ∃ L : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (L s).transpose = -L s) ∧
      (∀ s, L s * L s = -1) ∧
      (∀ s t, s ≠ t → L s * L t = -(L t * L s)) ∧
      (∀ s, L s * K = -(K * L s)) ∧
      ∀ i j k l, ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        (K i l * K j k - K j l * K i k - 2 * (K i j * K k l)) +
        ∑ s, (L s i l * L s j k - L s j l * L s i k - 2 * (L s i j * L s k l)) :=
  rotated_frame_gen J K hJt hJ2 hJa (householder c)
    (householder_orth_row c) (householder_orth_col c)
    (by rw [hKeq]; exact Finset.sum_congr rfl fun s _ => by rw [householder_zero c hcnorm s])

end OMA.H3Proof

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro J K hJt hJ2 hJa hKt hK2 hspan
  open OMA.H3Proof Matrix in
  set ω := vol J
  have hωt : ω.transpose = ω := vol_transpose J hJt hJa
  have hω2 : ω * ω = 1 := vol_sq J hJt hJ2 hJa
  have hωJ : ∀ s, ω * J s = -(J s * ω) := vol_mul_J J hJa
  have hωJ_v : ∀ s v, ω.mulVec ((J s).mulVec v) = -((J s).mulVec (ω.mulVec v)) := by
    intro s v
    rw [mulVec_mulVec, hωJ s, neg_mulVec, ← mulVec_mulVec]
  -- Homogenized span identity
  have hhom : ∀ u : Fin 16 → ℝ,
      (u ⬝ᵥ u) • K.mulVec u = ∑ s, ((J s).mulVec u ⬝ᵥ K.mulVec u) • (J s).mulVec u :=
    span_homog J K hspan
  -- K maps V_+ to V_- and V_- to V_+
  have hK_plus : ∀ x : Fin 16 → ℝ, ω.mulVec x = x → ω.mulVec (K.mulVec x) = -(K.mulVec x) := by
    intro x hx
    by_cases hxz : x = 0
    · subst hxz; simp
    have hxp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      fun h => hxz (dotProduct_self_eq_zero.mp h.symm)
    have h1 := congrArg ω.mulVec (hhom x)
    rw [mulVec_smul, mulVec_sum] at h1
    simp only [mulVec_smul, hωJ_v, hx, smul_neg, Finset.sum_neg_distrib] at h1
    have h2 : (x ⬝ᵥ x) • ω.mulVec (K.mulVec x) = (x ⬝ᵥ x) • (-(K.mulVec x)) := by
      rw [h1, smul_neg, ← hhom x]
    exact smul_right_injective _ hxp.ne' h2
  have hK_minus : ∀ y : Fin 16 → ℝ, ω.mulVec y = -y → ω.mulVec (K.mulVec y) = K.mulVec y := by
    intro y hy
    by_cases hyz : y = 0
    · subst hyz; simp
    have hyp : 0 < y ⬝ᵥ y := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      fun h => hyz (dotProduct_self_eq_zero.mp h.symm)
    have h1 := congrArg ω.mulVec (hhom y)
    rw [mulVec_smul, mulVec_sum] at h1
    simp only [mulVec_smul, hωJ_v, hy, mulVec_neg, neg_neg] at h1
    have h2 : (y ⬝ᵥ y) • ω.mulVec (K.mulVec y) = (y ⬝ᵥ y) • K.mulVec y := by
      rw [h1, ← hhom y]
    exact smul_right_injective _ hyp.ne' h2
  -- Orthogonality of V_+ and V_-
  have horth : ∀ x y : Fin 16 → ℝ, ω.mulVec x = x → ω.mulVec y = -y → x ⬝ᵥ y = 0 := by
    intro x y hx hy
    have h : ω.mulVec x ⬝ᵥ y = x ⬝ᵥ ω.mulVec y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hωt]
    rw [hx, hy, dotProduct_neg] at h
    linarith
  -- Construct unit vectors x0 ∈ V_+ and y0 ∈ V_-
  have hex_x0 : ∃ x0 : Fin 16 → ℝ, ω.mulVec x0 = x0 ∧ x0 ⬝ᵥ x0 = 1 := by
    let e : Fin 16 → ℝ := Pi.single 0 1
    let p := e + ω.mulVec e
    let q := e - ω.mulVec e
    have hp : ω.mulVec p = p := by
      simp only [p, mulVec_add, mulVec_mulVec, hω2, one_mulVec, add_comm]
    have hq : ω.mulVec q = -q := by
      simp only [q, mulVec_sub, mulVec_mulVec, hω2, one_mulVec, neg_sub]
    have hnz : p ≠ 0 ∨ q ≠ 0 := by
      by_contra h
      push Not at h
      have he : e = 0 := by
        have : p + q = (2 : ℝ) • e := by
          simp only [p, q, add_add_sub_cancel, two_smul]
        rw [h.1, h.2, add_zero] at this
        exact smul_eq_zero.mp this.symm |>.resolve_left (by norm_num)
      have := congrFun he 0
      simp [e] at this
    rcases hnz with hp0 | hq0
    · have hpos : 0 < p ⬝ᵥ p := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        fun h => hp0 (dotProduct_self_eq_zero.mp h.symm)
      refine ⟨(Real.sqrt (p ⬝ᵥ p))⁻¹ • p, by rw [mulVec_smul, hp], ?_⟩
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · let r := (J 0).mulVec q
      have hrω : ω.mulVec r = r := by
        rw [show r = (J 0).mulVec q from rfl, hωJ_v, hq, mulVec_neg, neg_neg]
      have hpos : 0 < r ⬝ᵥ r := by
        rw [show r ⬝ᵥ r = q ⬝ᵥ q by
          simpa [r] using cliff_dot J hJt hJ2 hJa 0 0 q]
        exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
          fun h => hq0 (dotProduct_self_eq_zero.mp h.symm)
      refine ⟨(Real.sqrt (r ⬝ᵥ r))⁻¹ • r, by rw [mulVec_smul, hrω], ?_⟩
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨x0, hx0ω, hx0n⟩ := hex_x0
  let y0 : Fin 16 → ℝ := (J 0).mulVec x0
  have hy0ω : ω.mulVec y0 = -y0 := by
    rw [show y0 = (J 0).mulVec x0 from rfl, hωJ_v, hx0ω]
  have hy0n : y0 ⬝ᵥ y0 = 1 := by
    simpa [y0, hx0n] using cliff_dot J hJt hJ2 hJa 0 0 x0
  -- Define coefficients c s := (J s y0) ⬝ᵥ (K y0) and d s := (J s x0) ⬝ᵥ (K x0)
  let c : Fin 8 → ℝ := fun s => (J s).mulVec y0 ⬝ᵥ K.mulVec y0
  let d : Fin 8 → ℝ := fun s => (J s).mulVec x0 ⬝ᵥ K.mulVec x0
  -- Helper: ω action on sums of J s v
  have hω_sum_minus : ∀ (v : Fin 16 → ℝ) (a : Fin 8 → ℝ), ω.mulVec v = v →
      ω.mulVec (∑ s, a s • (J s).mulVec v) = -(∑ s, a s • (J s).mulVec v) := by
    intro v a hv
    rw [mulVec_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [mulVec_smul, hωJ_v, hv, smul_neg]
  have hω_sum_plus : ∀ (v : Fin 16 → ℝ) (a : Fin 8 → ℝ), ω.mulVec v = -v →
      ω.mulVec (∑ s, a s • (J s).mulVec v) = ∑ s, a s • (J s).mulVec v := by
    intro v a hv
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [mulVec_smul, hωJ_v, hv, mulVec_neg, neg_neg]
  -- Key identity: for all x ∈ V_+, K x = ∑ s, c s • J s x
  have hK_on_plus : ∀ x : Fin 16 → ℝ, ω.mulVec x = x →
      K.mulVec x = ∑ s, c s • (J s).mulVec x := by
    intro x hx
    have hxy := hhom (x + y0)
    have hnorm : (x + y0) ⬝ᵥ (x + y0) = x ⬝ᵥ x + 1 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, horth x y0 hx hy0ω,
        dotProduct_comm y0 x, horth x y0 hx hy0ω, hy0n]
      ring
    have hcoeff : ∀ s, (J s).mulVec (x + y0) ⬝ᵥ K.mulVec (x + y0) =
        ((J s).mulVec x ⬝ᵥ K.mulVec x) + c s := by
      intro s
      have hJsx : ω.mulVec ((J s).mulVec x) = -((J s).mulVec x) := by rw [hωJ_v, hx]
      have hJsy : ω.mulVec ((J s).mulVec y0) = (J s).mulVec y0 := by rw [hωJ_v, hy0ω, mulVec_neg, neg_neg]
      rw [mulVec_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        horth ((J s).mulVec y0) (K.mulVec x) hJsy (hK_plus x hx),
        dotProduct_comm ((J s).mulVec x) (K.mulVec y0),
        horth (K.mulVec y0) ((J s).mulVec x) (hK_minus y0 hy0ω) hJsx]
      ring
    rw [hnorm] at hxy
    have hR_eq : ∑ s, ((J s).mulVec (x + y0) ⬝ᵥ K.mulVec (x + y0)) • (J s).mulVec (x + y0) =
        (∑ s, ((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec x + ∑ s, c s • (J s).mulVec x) +
        (∑ s, ((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec y0 + ∑ s, c s • (J s).mulVec y0) := by
      calc ∑ s, ((J s).mulVec (x + y0) ⬝ᵥ K.mulVec (x + y0)) • (J s).mulVec (x + y0)
          = ∑ s, ((((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec x + c s • (J s).mulVec x) +
              (((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec y0 + c s • (J s).mulVec y0)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hcoeff s, mulVec_add, add_smul, smul_add, smul_add]
            abel
        _ = _ := by simp only [Finset.sum_add_distrib]
    rw [hR_eq, mulVec_add] at hxy
    -- Apply (v ↦ v - ω.mulVec v) to both sides
    have hproj := congrArg (fun v => v - ω.mulVec v) hxy
    have hL : (x ⬝ᵥ x + 1) • (K.mulVec x + K.mulVec y0) -
        ω.mulVec ((x ⬝ᵥ x + 1) • (K.mulVec x + K.mulVec y0)) =
        (2 : ℝ) • ((x ⬝ᵥ x + 1) • K.mulVec x) := by
      rw [mulVec_smul, ← smul_sub, mulVec_add, hK_plus x hx, hK_minus y0 hy0ω, smul_comm, two_smul]
      congr 1; abel
    have hR : ((∑ s, ((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec x + ∑ s, c s • (J s).mulVec x) +
        (∑ s, ((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec y0 + ∑ s, c s • (J s).mulVec y0)) -
        ω.mulVec ((∑ s, ((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec x + ∑ s, c s • (J s).mulVec x) +
        (∑ s, ((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec y0 + ∑ s, c s • (J s).mulVec y0)) =
        (2 : ℝ) • (∑ s, ((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec x + ∑ s, c s • (J s).mulVec x) := by
      rw [mulVec_add, mulVec_add, mulVec_add,
        hω_sum_minus x _ hx, hω_sum_minus x c hx,
        hω_sum_plus y0 _ hy0ω, hω_sum_plus y0 c hy0ω, two_smul]
      abel
    rw [hL, hR] at hproj
    have h2 : (x ⬝ᵥ x + 1) • K.mulVec x =
        ∑ s, ((J s).mulVec x ⬝ᵥ K.mulVec x) • (J s).mulVec x + ∑ s, c s • (J s).mulVec x :=
      smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) hproj
    rw [add_smul, one_smul, hhom x] at h2
    exact add_left_cancel h2
  -- Symmetric identity: for all y ∈ V_-, K y = ∑ s, d s • J s y
  have hK_on_minus : ∀ y : Fin 16 → ℝ, ω.mulVec y = -y →
      K.mulVec y = ∑ s, d s • (J s).mulVec y := by
    intro y hy
    have hxy := hhom (x0 + y)
    have hnorm : (x0 + y) ⬝ᵥ (x0 + y) = 1 + y ⬝ᵥ y := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, horth x0 y hx0ω hy,
        dotProduct_comm y x0, horth x0 y hx0ω hy, hx0n]
      ring
    have hcoeff : ∀ s, (J s).mulVec (x0 + y) ⬝ᵥ K.mulVec (x0 + y) =
        d s + ((J s).mulVec y ⬝ᵥ K.mulVec y) := by
      intro s
      have hJsx : ω.mulVec ((J s).mulVec x0) = -((J s).mulVec x0) := by rw [hωJ_v, hx0ω]
      have hJsy : ω.mulVec ((J s).mulVec y) = (J s).mulVec y := by rw [hωJ_v, hy, mulVec_neg, neg_neg]
      rw [mulVec_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        horth ((J s).mulVec y) (K.mulVec x0) hJsy (hK_plus x0 hx0ω),
        dotProduct_comm ((J s).mulVec x0) (K.mulVec y),
        horth (K.mulVec y) ((J s).mulVec x0) (hK_minus y hy) hJsx]
      ring
    rw [hnorm] at hxy
    have hR_eq : ∑ s, ((J s).mulVec (x0 + y) ⬝ᵥ K.mulVec (x0 + y)) • (J s).mulVec (x0 + y) =
        (∑ s, d s • (J s).mulVec x0 + ∑ s, ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec x0) +
        (∑ s, d s • (J s).mulVec y + ∑ s, ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec y) := by
      calc ∑ s, ((J s).mulVec (x0 + y) ⬝ᵥ K.mulVec (x0 + y)) • (J s).mulVec (x0 + y)
          = ∑ s, ((d s • (J s).mulVec x0 + ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec x0) +
              (d s • (J s).mulVec y + ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec y)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hcoeff s, mulVec_add, add_smul, smul_add, smul_add]
            abel
        _ = _ := by simp only [Finset.sum_add_distrib]
    rw [hR_eq, mulVec_add] at hxy
    -- Apply (v ↦ v + ω.mulVec v) to both sides
    have hproj := congrArg (fun v => v + ω.mulVec v) hxy
    have hL : (1 + y ⬝ᵥ y) • (K.mulVec x0 + K.mulVec y) +
        ω.mulVec ((1 + y ⬝ᵥ y) • (K.mulVec x0 + K.mulVec y)) =
        (2 : ℝ) • ((1 + y ⬝ᵥ y) • K.mulVec y) := by
      rw [mulVec_smul, ← smul_add, mulVec_add, hK_plus x0 hx0ω, hK_minus y hy, smul_comm, two_smul]
      congr 1; abel
    have hR : ((∑ s, d s • (J s).mulVec x0 + ∑ s, ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec x0) +
        (∑ s, d s • (J s).mulVec y + ∑ s, ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec y)) +
        ω.mulVec ((∑ s, d s • (J s).mulVec x0 + ∑ s, ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec x0) +
        (∑ s, d s • (J s).mulVec y + ∑ s, ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec y)) =
        (2 : ℝ) • (∑ s, d s • (J s).mulVec y + ∑ s, ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec y) := by
      rw [mulVec_add, mulVec_add, mulVec_add,
        hω_sum_minus x0 d hx0ω, hω_sum_minus x0 _ hx0ω,
        hω_sum_plus y d hy, hω_sum_plus y _ hy, two_smul]
      abel
    rw [hL, hR] at hproj
    have h2 : (1 + y ⬝ᵥ y) • K.mulVec y =
        ∑ s, d s • (J s).mulVec y + ∑ s, ((J s).mulVec y ⬝ᵥ K.mulVec y) • (J s).mulVec y :=
      smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) hproj
    rw [add_smul, one_smul, hhom y] at h2
    exact add_right_cancel h2
  -- Show d = c
  have hdc : d = c := by
    funext s
    change (J s).mulVec x0 ⬝ᵥ K.mulVec x0 = c s
    rw [hK_on_plus x0 hx0ω, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, cliff_dot J hJt hJ2 hJa, hx0n, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- Conclude K = ∑ s, c s • J s
  have hKeq : K = ∑ s, c s • J s := by
    have hvec : ∀ u : Fin 16 → ℝ, K.mulVec u = (∑ s, c s • J s).mulVec u := by
      intro u
      let xp := (1 / 2 : ℝ) • (u + ω.mulVec u)
      let ym := (1 / 2 : ℝ) • (u - ω.mulVec u)
      have hxp : ω.mulVec xp = xp := by
        simp only [xp, mulVec_smul, mulVec_add, mulVec_mulVec, hω2, one_mulVec, add_comm]
      have hym : ω.mulVec ym = -ym := by
        simp only [ym, mulVec_smul, mulVec_sub, mulVec_mulVec, hω2, one_mulVec, ← smul_neg,
          neg_sub]
      have hu : u = xp + ym := by
        ext i
        simp only [xp, ym, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hu, mulVec_add, hK_on_plus xp hxp, hK_on_minus ym hym, hdc]
      simp only [sum_mulVec, smul_mulVec, mulVec_add]
    ext i j
    have h := congrFun (hvec (Pi.single j 1)) i
    simpa [mulVec_single_one] using h
  -- Show ∑ s, c s * c s = 1
  have hcnorm : ∑ s, c s * c s = 1 := by
    have h1 : K.mulVec y0 ⬝ᵥ K.mulVec y0 = 1 := by
      rw [skew_dot' hKt, mulVec_mulVec, hK2, neg_mulVec, one_mulVec, dotProduct_neg, neg_neg,
        hy0n]
    rw [hKeq, sum_mulVec, sum_dotProduct] at h1
    simp only [smul_mulVec, smul_dotProduct, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      cliff_dot J hJt hJ2 hJa, hy0n, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h1
    exact h1
  exact rotated_frame_ok J K hJt hJ2 hJa c hcnorm hKeq
