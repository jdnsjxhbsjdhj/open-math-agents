import OMAStatements.S_mo_285761
import Mathlib

open Matrix

namespace OMA_Helpers

def q {n : ℕ} (i : Fin (n+1)) : ℤ := if i = 0 then 1 else -1

def sg (x : ℤ) : ℤ := if 0 ≤ x then 1 else -1

lemma sg_sq (x : ℤ) : sg x * sg x = 1 := by unfold sg; split_ifs <;> norm_num
lemma sg_mul (x : ℤ) : sg x * x = |x| := by
  unfold sg; split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (by omega)]; ring
lemma sg_abs (x : ℤ) : |sg x| ≤ 1 := by unfold sg; split_ifs <;> norm_num

lemma triple {n : ℕ} (h3 : 3 ≤ n) (c : Fin n → ℤ) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c j ≤ c i ∧ c k ≤ c j ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ k → c l ≤ c k := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) c
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have c1 : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  obtain ⟨j, hj', hj⟩ := Finset.exists_max_image ((Finset.univ : Finset (Fin n)).erase i) c
    (Finset.card_pos.mp (by omega))
  have c2 : (((Finset.univ : Finset (Fin n)).erase i).erase j).card = n - 2 := by
    rw [Finset.card_erase_of_mem hj']; omega
  obtain ⟨k, hk', hk⟩ := Finset.exists_max_image
    (((Finset.univ : Finset (Fin n)).erase i).erase j) c (Finset.card_pos.mp (by omega))
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hj' hk' hj hk
  exact ⟨i, j, k, fun h => hj' h.symm, fun h => hk'.2 h.symm, fun h => hk'.1 h.symm,
    hi _ (Finset.mem_univ _), hj _ hk'.2, fun l h1 h2 _ => hk l ⟨h2, h1⟩⟩

lemma arith (a x y z s : ℤ) (ha : 0 ≤ a) (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hs0 : 0 ≤ s) (hs : s ≤ 4 * z ^ 2) (h : a ^ 2 = 1 + (x^2 + y^2 + z^2 + s)) (ha1 : a ≠ 1) :
    a < x + y + z ∧ x + y + z < 2 * a := by
  have hy : 0 ≤ y := by omega
  have hx : 0 ≤ x := by omega
  constructor
  · by_contra hc
    push Not at hc
    have h1 : (x+y+z)^2 ≤ a^2 := by gcongr
    have e1 : z * z ≤ x * y := mul_le_mul (by omega) hyz hz hx
    have e2 : z * z ≤ x * z := mul_le_mul_of_nonneg_right (by omega) hz
    have e3 : z * z ≤ y * z := mul_le_mul_of_nonneg_right (by omega) hz
    have hz0 : z = 0 := by
      by_contra hne
      have : 1 ≤ z := by omega
      nlinarith
    subst hz0
    have hs' : s = 0 := by nlinarith
    subst hs'
    have hxy0 : 0 ≤ x * y := mul_nonneg hx hy
    have hxy1 : x * y = 0 := by nlinarith
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp hxy1 with h | h <;> omega
    subst hy0
    have hlt : x + 1 ≤ a := by nlinarith
    have hlt2 : (x + 1)^2 ≤ a^2 := by gcongr
    have hx0 : x = 0 := by nlinarith
    subst hx0
    have h5 : a * a = 1 := by linarith
    have : a < 2 := by nlinarith
    have : a = 0 := by omega
    subst this
    norm_num at h5
  · by_contra hc
    push Not at hc
    have h1 : (2*a)^2 ≤ (x+y+z)^2 := by gcongr
    nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]

lemma descent {n : ℕ} (h3 : 3 ≤ n) (h7 : n ≤ 7) (a : ℤ) (b : Fin n → ℤ)
    (h : a ^ 2 = 1 + ∑ l, b l ^ 2) (ha : |a| ≠ 1) :
    ∃ (v0 : ℤ) (v : Fin n → ℤ), v0 * v0 = 1 ∧ |v0| ≤ 1 ∧ (∀ l, |v l| ≤ 1) ∧
      ∑ l, v l * v l = 3 ∧ |a + v0 * (v0 * a - ∑ l, v l * b l)| < |a| := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, h1, h2, h4⟩ := triple h3 (fun l => |b l|)
  set T : Finset (Fin n) := {i, j, k} with hT
  have sumT : ∀ f : Fin n → ℤ, ∑ l ∈ T, f l = f i + f j + f k := by
    intro f
    rw [hT, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton]; ring
  have cT : T.card = 3 := by
    rw [hT, Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]
  have hsplit := Finset.sum_add_sum_compl T (fun l => b l ^ 2)
  have hs : ∑ l ∈ Tᶜ, b l ^ 2 ≤ 4 * |b k| ^ 2 := by
    have : ∑ l ∈ Tᶜ, b l ^ 2 ≤ ∑ l ∈ Tᶜ, |b k| ^ 2 := by
      apply Finset.sum_le_sum
      intro l hl
      simp only [hT, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      rw [← sq_abs (b l)]
      have := h4 l hl.1 hl.2.1 hl.2.2
      gcongr
    refine this.trans ?_
    rw [Finset.sum_const, Finset.card_compl, cT, Fintype.card_fin, nsmul_eq_mul]
    have : ((n - 3 : ℕ) : ℤ) ≤ 4 := by omega
    gcongr
  have hs0 : 0 ≤ ∑ l ∈ Tᶜ, b l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  rw [← hsplit, sumT] at h
  have key := arith |a| |b i| |b j| |b k| _ (abs_nonneg _) (abs_nonneg _) h2 h1 hs0 hs
    (by simp only [sq_abs]; exact h) ha
  refine ⟨sg a, fun l => if l ∈ T then sg (b l) else 0, sg_sq a, sg_abs a, ?_, ?_, ?_⟩
  · intro l
    dsimp only
    split_ifs
    · exact sg_abs _
    · simp
  · have : ∀ l, (if l ∈ T then sg (b l) else 0) * (if l ∈ T then sg (b l) else 0)
        = if l ∈ T then 1 else 0 := by
      intro l; split_ifs
      · exact sg_sq _
      · rfl
    simp only [this]
    simp [cT]
  · have e : ∑ l, (if l ∈ T then sg (b l) else 0) * b l = |b i| + |b j| + |b k| := by
      simp only [ite_mul, zero_mul, sg_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, sumT]
    rw [e, sg_mul]
    have e2 : a = sg a * |a| := by rw [← sg_mul, ← mul_assoc, sg_sq, one_mul]
    have e3 : a + sg a * (|a| - (|b i| + |b j| + |b k|))
        = sg a * (2 * |a| - (|b i| + |b j| + |b k|)) := by
      linear_combination e2
    rw [e3, abs_mul]
    have e4 : |sg a| = 1 := by unfold sg; split_ifs <;> norm_num
    rw [e4, one_mul, abs_lt]
    constructor <;> linarith [key.1, key.2]

def R {n : ℕ} (v : Fin (n+1) → ℤ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i j => (if i = j then 1 else 0) + v i * (v j * q j)

lemma R_mul {n : ℕ} (v : Fin (n+1) → ℤ) (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i j) :
    (R v * M) i j = M i j + v i * ∑ l, v l * q l * M l j := by
  simp only [Matrix.mul_apply, R, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma R_sq {n : ℕ} (v : Fin (n+1) → ℤ) (hv : ∑ l, v l * q l * v l = -2) : R v * R v = 1 := by
  ext i j
  rw [R_mul]
  have : ∑ l, v l * q l * R v l j = v j * q j + (∑ l, v l * q l * v l) * (v j * q j) := by
    simp only [R, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, hv, Matrix.one_apply]
  simp only [R]
  ring

lemma R_orth {n : ℕ} (v : Fin (n+1) → ℤ) (hv : ∑ l, v l * q l * v l = -2) :
    (R v)ᵀ * Matrix.diagonal q * R v = Matrix.diagonal q := by
  have : (R v)ᵀ * Matrix.diagonal q = Matrix.diagonal q * R v := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    simp only [R]
    by_cases h : i = j
    · subst h; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  rw [this, Matrix.mul_assoc, R_sq v hv, Matrix.mul_one]

lemma form {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : Mᵀ * Matrix.diagonal q * M = Matrix.diagonal q) (i j : Fin (n+1)) :
    M 0 i * M 0 j - ∑ l : Fin n, M l.succ i * M l.succ j = if i = j then q i else 0 := by
  have := congrFun (congrFun h i) j
  rw [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ] at this
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at this
  rw [← this]
  simp [q, Fin.succ_ne_zero, sub_eq_add_neg]

lemma base {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : Mᵀ * Matrix.diagonal q * M = Matrix.diagonal q) (h1 : |M 0 0| = 1) (i j) :
    |M i j| ≤ 2 := by
  have f := form M h
  have hsq : M 0 0 * M 0 0 = 1 := by rw [← abs_mul_abs_self, h1]; norm_num
  have hcol : ∀ l : Fin n, M l.succ 0 = 0 := by
    have h0 := f 0 0
    rw [hsq] at h0
    have h0' : ∑ l : Fin n, M l.succ 0 * M l.succ 0 = 0 := by simp [q] at h0; exact h0
    intro l
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_self_nonneg _)).mp h0' l
      (Finset.mem_univ _)
    exact mul_self_eq_zero.mp this
  have hne : M 0 0 ≠ 0 := by intro h; rw [h] at hsq; norm_num at hsq
  have hrow : ∀ l : Fin n, M 0 l.succ = 0 := by
    intro l
    have h0 := f 0 l.succ
    simp only [hcol, zero_mul, Finset.sum_const_zero, sub_zero,
      if_neg (Fin.succ_ne_zero l).symm] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [h1]; norm_num
  · rw [hrow]; norm_num
  · rw [hcol]; norm_num
  · have h0 := f j.succ j.succ
    rw [hrow] at h0
    simp only [q, if_true, if_neg (Fin.succ_ne_zero j)] at h0
    have h9 : M i.succ j.succ * M i.succ j.succ ≤ ∑ l : Fin n, M l.succ j.succ * M l.succ j.succ :=
      Finset.single_le_sum (f := fun l : Fin n => M l.succ j.succ * M l.succ j.succ)
      (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h8 : M i.succ j.succ * M i.succ j.succ ≤ 1 := by linarith
    rw [abs_le]
    constructor <;> nlinarith

lemma gen {n : ℕ} (h3 : 3 ≤ n) (h7 : n ≤ 7) (S : Subgroup (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ)
    (hS : ∀ g : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ,
      g.valᵀ * Matrix.diagonal q * g.val = Matrix.diagonal q → (∀ i j, |g.val i j| ≤ 2) → g ∈ S)
    (N : ℕ) : ∀ g : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ,
      g.valᵀ * Matrix.diagonal q * g.val = Matrix.diagonal q → (g.val 0 0).natAbs = N → g ∈ S := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hg hN
  by_cases h1 : |g.val 0 0| = 1
  · exact hS g hg (base _ hg h1)
  have f := form _ hg 0 0
  obtain ⟨v0, v, a1, a2, a3, a4, a5⟩ := descent h3 h7 (g.val 0 0) (fun l => g.val l.succ 0)
    (by simp only [q, if_true] at f; simp only [pow_two]; linarith) h1
  let w : Fin (n+1) → ℤ := Fin.cons v0 v
  have hw : ∑ l, w l * q l * w l = -2 := by
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, q, if_true, if_neg (Fin.succ_ne_zero _),
      mul_one, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [a1, a4]; norm_num
  have hw1 : ∀ l, |w l| ≤ 1 := by
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · simpa [w] using a2
    · simpa [w] using a3 l
  let r : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ := ⟨R w, R w, R_sq w hw, R_sq w hw⟩
  have hr : r ∈ S := by
    apply hS r (R_orth w hw)
    intro i j
    change |(if i = j then 1 else 0) + w i * (w j * q j)| ≤ 2
    have b1 : |(if i = j then (1:ℤ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have b2 : |q j| = 1 := by unfold q; split_ifs <;> norm_num
    have b3 : |w i * (w j * q j)| ≤ 1 := by
      rw [abs_mul, abs_mul, b2, mul_one]
      exact mul_le_one₀ (hw1 i) (abs_nonneg _) (hw1 j)
    exact (abs_add_le _ _).trans (by linarith)
  have hrg : r * g ∈ S := by
    apply ih _ _ (r * g) _ rfl
    · rw [← hN]
      have e : (r * g).val 0 0 = g.val 0 0 + v0 * (v0 * g.val 0 0 - ∑ l, v l * g.val l.succ 0) := by
        change (R w * g.val) 0 0 = _
        rw [R_mul, Fin.sum_univ_succ]
        simp [w, q, Fin.succ_ne_zero, sub_eq_add_neg]
      rw [e]
      zify
      exact a5
    · change (R w * g.val)ᵀ * Matrix.diagonal q * (R w * g.val) = _
      calc _ = g.valᵀ * ((R w)ᵀ * Matrix.diagonal q * R w) * g.val := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [R_orth w hw, hg]
  exact (Subgroup.mul_mem_cancel_left S hr).mp hrg

def O {n : ℕ} (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) :
    Subgroup (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ where
  carrier := {g | g.valᵀ * Q * g.val = Q}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq] at *
    calc _ = h.valᵀ * (g.valᵀ * Q * g.val) * h.val := by
          simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at *
    have e : g.val * (g⁻¹).val = 1 := g.mul_inv
    have e' : (g⁻¹).valᵀ * g.valᵀ = 1 := by rw [← Matrix.transpose_mul, e, Matrix.transpose_one]
    calc _ = (g⁻¹).valᵀ * (g.valᵀ * Q * g.val) * (g⁻¹).val := by rw [hg]
      _ = ((g⁻¹).valᵀ * g.valᵀ) * Q * (g.val * (g⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e, e', Matrix.one_mul, Matrix.mul_one]

lemma fin_small {n : ℕ} :
    {g : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ | ∀ i j, |g.val i j| ≤ 2}.Finite := by
  have h : {f : Fin (n+1) → Fin (n+1) → ℤ | ∀ i, f i ∈ {r : Fin (n+1) → ℤ |
      ∀ j, r j ∈ Set.Icc (-2:ℤ) 2}}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (Set.Finite.preimage (f := fun g : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ =>
    (g.val : Fin (n+1) → Fin (n+1) → ℤ)) ?_ h).subset ?_
  · intro a _ b _ hab
    exact Units.ext hab
  · intro g hg i j
    exact abs_le.mp (hg i j)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_285761.main := by
  intro n h3 h7 Q
  refine ⟨⟨O Q, fun g => Iff.rfl⟩, ?_⟩
  intro G hG
  have key : G = Subgroup.closure {g | g ∈ G ∧ ∀ i j, |g.val i j| ≤ 2} := by
    apply le_antisymm
    · intro g hg
      refine gen h3 h7 _ ?_ _ g ((hG g).mp hg) rfl
      intro g h1 h2
      exact Subgroup.subset_closure ⟨(hG g).mpr h1, h2⟩
    · rw [Subgroup.closure_le]
      exact fun g hg => hg.1
  exact ⟨key, (Subgroup.fg_iff G).mpr ⟨_, key.symm, fin_small.subset fun g hg => hg.2⟩⟩
