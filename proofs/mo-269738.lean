import OMAStatements.S_mo_269738
import Mathlib
namespace OMA_H_O
open OMA.S_mo_269738

lemma cv {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (cycNext hn i).1 = if i.1 + 1 = n then 0 else i.1 + 1 := by
  have := i.2
  unfold cycNext
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

lemma cross_lt (a b c d : ℂ) (h : properlyCross a b c d) :
    ‖a - c‖ + ‖b - d‖ < ‖a - b‖ + ‖c - d‖ := by
  obtain ⟨⟨s, t, hs, hs1, ht, ht1, he⟩, him⟩ := h
  have e1 : a - c = ((-s : ℝ) : ℂ) * (b - a) + ((t : ℝ) : ℂ) * (d - c) := by
    push_cast at he ⊢; linear_combination he
  have e2 : b - d = ((1 - s : ℝ) : ℂ) * (b - a) + ((-(1 - t) : ℝ) : ℂ) * (d - c) := by
    push_cast at he ⊢; linear_combination he
  have n2 : ‖b - d‖ ≤ (1 - s) * ‖b - a‖ + (1 - t) * ‖d - c‖ := by
    rw [e2]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  have n1 : ‖a - c‖ < s * ‖b - a‖ + t * ‖d - c‖ := by
    have hr : ¬ SameRay ℝ (((-s : ℝ) : ℂ) * (b - a)) (((t : ℝ) : ℂ) * (d - c)) := by
      intro hr
      apply him
      generalize b - a = u at hr ⊢
      generalize d - c = v at hr ⊢
      rcases hr with h | h | ⟨r1, r2, h1, h2, h⟩
      · have : u = 0 := by
          rcases mul_eq_zero.1 h with h | h
          · exact absurd (Complex.ofReal_eq_zero.1 h) (by linarith)
          · exact h
        simp [this]
      · have : v = 0 := by
          rcases mul_eq_zero.1 h with h | h
          · exact absurd (Complex.ofReal_eq_zero.1 h) (by linarith)
          · exact h
        simp [this]
      · have hre := congrArg Complex.re h
        have hi := congrArg Complex.im h
        simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hre hi
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        have : (r1 * s) * (u.re * -v.im + u.im * v.re) = 0 := by
          linear_combination v.im * hre - v.re * hi
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have := norm_add_lt_of_not_sameRay hr
    rw [← e1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_of_pos hs, abs_of_pos ht] at this
    exact this
  rw [norm_sub_rev a b, norm_sub_rev c d]
  linarith

def rf {n : ℕ} (i j : Fin n) (k : Fin n) : Fin n :=
  if h : i.1 < k.1 ∧ k.1 ≤ j.1 then ⟨i.1 + j.1 + 1 - k.1, by have := j.2; omega⟩ else k
def ef {n : ℕ} (i j : Fin n) (k : Fin n) : Fin n :=
  if h : i.1 < k.1 ∧ k.1 < j.1 then ⟨i.1 + j.1 - k.1, by have := j.2; omega⟩ else k
lemma rv {n : ℕ} (i j k : Fin n) :
    (rf i j k).1 = if i.1 < k.1 ∧ k.1 ≤ j.1 then i.1 + j.1 + 1 - k.1 else k.1 := by
  unfold rf; split_ifs <;> rfl
lemma ev {n : ℕ} (i j k : Fin n) :
    (ef i j k).1 = if i.1 < k.1 ∧ k.1 < j.1 then i.1 + j.1 - k.1 else k.1 := by
  unfold ef; split_ifs <;> rfl
lemma ri {n : ℕ} (i j : Fin n) : Function.Involutive (rf i j) := by
  intro k; apply Fin.ext; rw [rv, rv]; split_ifs <;> omega
lemma ei {n : ℕ} (i j : Fin n) : Function.Involutive (ef i j) := by
  intro k; apply Fin.ext; rw [ev, ev]; split_ifs <;> omega

lemma two_opt {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (hopt : ∀ τ : Equiv.Perm (Fin n), tourLength hn z σ ≤ tourLength hn z τ)
    (i j : Fin n) (hij : i.1 < j.1) (h1 : cycNext hn i ≠ j) :
    ¬ properlyCross (z (σ i)) (z (σ (cycNext hn i))) (z (σ j)) (z (σ (cycNext hn j))) := by
  intro hc
  have hlt := cross_lt _ _ _ _ hc
  have hj := j.2
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have ho := hopt ((ri i j).toPerm.trans σ)
  have hs : tourLength hn z σ =
      ∑ k, ‖z (σ (ef i j k)) - z (σ (cycNext hn (ef i j k)))‖ :=
    (Equiv.sum_comp (ei i j).toPerm (fun k => ‖z (σ k) - z (σ (cycNext hn k))‖)).symm
  have hi1 : rf i j i = i := by apply Fin.ext; rw [rv]; split_ifs <;> omega
  have hi2 : rf i j (cycNext hn i) = j := by
    apply Fin.ext; rw [rv, cv]; split_ifs <;> omega
  have hj1 : rf i j j = cycNext hn i := by
    apply Fin.ext; rw [rv, cv]; split_ifs <;> omega
  have hj2 : rf i j (cycNext hn j) = cycNext hn j := by
    apply Fin.ext; rw [rv, cv]; split_ifs <;> omega
  have ei1 : ef i j i = i := by apply Fin.ext; rw [ev]; split_ifs <;> omega
  have ej1 : ef i j j = j := by apply Fin.ext; rw [ev]; split_ifs <;> omega
  have hd : ∑ k, (‖z (σ (rf i j k)) - z (σ (rf i j (cycNext hn k)))‖
      - ‖z (σ (ef i j k)) - z (σ (cycNext hn (ef i j k)))‖) =
      (‖z (σ i) - z (σ j)‖ - ‖z (σ i) - z (σ (cycNext hn i))‖) +
      (‖z (σ (cycNext hn i)) - z (σ (cycNext hn j))‖ - ‖z (σ j) - z (σ (cycNext hn j))‖) := by
    rw [Finset.sum_eq_add i j hne]
    · rw [hi1, hi2, hj1, hj2, ei1, ej1]
    · rintro k - ⟨hki, hkj⟩
      have hki' : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
      have hkj' : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
      have hk := k.2
      by_cases hm : i.1 < k.1 ∧ k.1 < j.1
      · have a1 : rf i j k = cycNext hn (ef i j k) := by
          apply Fin.ext; rw [rv, cv, ev]; split_ifs <;> omega
        have a2 : rf i j (cycNext hn k) = ef i j k := by
          apply Fin.ext; rw [rv, cv, ev]; split_ifs <;> omega
        rw [a1, a2, norm_sub_rev, sub_self]
      · have a1 : rf i j k = k := by
          apply Fin.ext; rw [rv]; split_ifs <;> omega
        have a2 : rf i j (cycNext hn k) = cycNext hn k := by
          apply Fin.ext; rw [rv, cv]; split_ifs <;> omega
        have a3 : ef i j k = k := by
          apply Fin.ext; rw [ev]; split_ifs; rfl
        rw [a1, a2, a3, sub_self]
    · simp
    · simp
  rw [Finset.sum_sub_distrib, ← hs] at hd
  have ht : tourLength hn z ((ri i j).toPerm.trans σ) =
    ∑ k, ‖z (σ (rf i j k)) - z (σ (rf i j (cycNext hn k)))‖ := rfl
  rw [← ht] at hd
  linarith

lemma pc_symm {a b c d : ℂ} (h : properlyCross a b c d) : properlyCross c d a b := by
  obtain ⟨⟨s, t, hs, hs1, ht, ht1, he⟩, him⟩ := h
  refine ⟨⟨t, s, ht, ht1, hs, hs1, he.symm⟩, fun h => him ?_⟩
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
  linarith

lemma rd {n : ℕ} (hn : 0 < n) (k l : Fin n) :
    ‖rootsOfUnity n k - rootsOfUnity n l‖ =
      2 * |Real.sin (Real.pi * ((k.1 : ℝ) - l.1) / n)| := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : rootsOfUnity n k - rootsOfUnity n l =
      Complex.exp ((2 * Real.pi * l.1 / n : ℝ) * Complex.I) *
        (Complex.exp (Complex.I * (2 * Real.pi * ((k.1 : ℝ) - l.1) / n : ℝ)) - 1) := by
    unfold OMA.S_mo_269738.rootsOfUnity
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2 <;> (push_cast; field_simp; try ring)
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  congr 3
  ring

lemma sin_ge {n m : ℕ} (h1 : 1 ≤ m) (h2 : m + 1 ≤ n) :
    Real.sin (Real.pi / n) ≤ Real.sin (Real.pi * m / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp := Real.pi_pos
  have h1' : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h2
  have p1 : 0 < Real.pi / n := by positivity
  have hx : Real.pi / n ≤ Real.pi * m / n := by
    apply div_le_div_of_nonneg_right _ hn.le; nlinarith
  have hy : Real.pi / n ≤ Real.pi - Real.pi * m / n := by
    have : Real.pi - Real.pi * m / n = Real.pi * (n - m) / n := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ hn.le; nlinarith
  by_cases hc : Real.pi * m / n ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hc hx
  · rw [← Real.sin_pi_sub (Real.pi * m / n)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hy

lemma edge {n : ℕ} (k l : Fin n) (h : l.1 < k.1) :
    2 * Real.sin (Real.pi / n) ≤ ‖rootsOfUnity n k - rootsOfUnity n l‖ := by
  have hk := k.2
  rw [rd (by omega), ← Nat.cast_sub h.le]
  have := sin_ge (n := n) (m := k.1 - l.1) (by omega) (by omega)
  linarith [le_abs_self (Real.sin (Real.pi * ((k.1 - l.1 : ℕ) : ℝ) / n))]

lemma edge' {n : ℕ} (k l : Fin n) (h : k ≠ l) :
    2 * Real.sin (Real.pi / n) ≤ ‖rootsOfUnity n k - rootsOfUnity n l‖ := by
  rcases lt_or_gt_of_ne (fun e => h (Fin.ext e) : k.1 ≠ l.1) with h | h
  · rw [norm_sub_rev]; exact edge _ _ h
  · exact edge _ _ h

lemma edgeq {n : ℕ} (hn : 2 ≤ n) (h0 : 0 < n) (k : Fin n) :
    ‖rootsOfUnity n k - rootsOfUnity n (cycNext h0 k)‖ = 2 * Real.sin (Real.pi / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast h0
  have hs : 0 ≤ Real.sin (Real.pi / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n)))
  rw [rd h0, cv]
  split_ifs with h
  · have hk : (k.1 : ℝ) = n - 1 := by
      have : (k.1 : ℝ) + 1 = n := by exact_mod_cast h
      linarith
    have : Real.pi * ((k.1 : ℝ) - ((0 : ℕ) : ℝ)) / n = Real.pi - Real.pi / n := by
      rw [hk]; push_cast; field_simp; try ring
    rw [this, Real.sin_pi_sub, abs_of_nonneg hs]
  · have : Real.pi * ((k.1 : ℝ) - ((k.1 + 1 : ℕ) : ℝ)) / n = -(Real.pi / n) := by
      push_cast; ring
    rw [this, Real.sin_neg, abs_neg, abs_of_nonneg hs]
end OMA_H_O

open OMA.S_mo_269738 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_269738.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn z a b σ
    unfold tourLength
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← norm_mul]
    congr 1
    ring
  · intro n hn z σ hopt i j hij h1 h2 hc
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e) : i.1 ≠ j.1) with h | h
    · exact two_opt _ z σ hopt i j h h1 hc
    · exact two_opt _ z σ hopt j i h h2 (pc_symm hc)
  · intro n hn
    refine ⟨fun σ => ?_, ?_⟩
    · have : ∑ i : Fin n, 2 * Real.sin (Real.pi / n) ≤
          tourLength (by omega) (rootsOfUnity n) σ := by
        refine Finset.sum_le_sum fun i _ => edge' _ _ fun h => ?_
        have h := congrArg Fin.val (σ.injective h)
        rw [cv] at h
        split_ifs at h <;> omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    · unfold tourLength
      rw [Finset.sum_congr rfl fun i _ => edgeq hn (by omega) i]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
