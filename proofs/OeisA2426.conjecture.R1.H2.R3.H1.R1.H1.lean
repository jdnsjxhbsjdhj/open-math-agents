import OMAReductions.R_OeisA2426_conjecture_R1_H2_R3_H1_R1

namespace OeisA2426H1Proof

open OeisA2426

private def termStep (n k t : ℕ) : ℕ :=
  t * ((n - 2 * k) * (n - 2 * k - 1)) / ((k + 1) * (k + 1))

private lemma term_eq (n k : ℕ) (hk : 2 * k + 2 ≤ n) :
    termStep n k (n.choose (2 * k) * (2 * k).choose k) =
      n.choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) := by
  unfold termStep
  have hmul :
      n.choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) * ((k + 1) * (k + 1)) =
        n.choose (2 * k) * (2 * k).choose k * ((n - 2 * k) * (n - 2 * k - 1)) := by
    have h1 : n.choose (2 * k + 1) * (2 * k + 1) = n.choose (2 * k) * (n - 2 * k) :=
      Nat.choose_succ_right_eq n (2 * k)
    have h2 : n.choose (2 * k + 2) * (2 * k + 2) = n.choose (2 * k + 1) * (n - (2 * k + 1)) :=
      Nat.choose_succ_right_eq n (2 * k + 1)
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
      congr 1; omega
    have h4 : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      rw [Nat.choose_succ_succ, hsym]; ring
    have h5 : (2 * k + 1).choose k * (k + 1) = (2 * k).choose k * (2 * k + 1) := by
      have ha : (2 * k + 1).choose (k + 1) = (2 * k).choose k + (2 * k).choose (k + 1) :=
        Nat.choose_succ_succ (2 * k) k
      have hb : (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * (2 * k - k) :=
        Nat.choose_succ_right_eq (2 * k) k
      have hsub : 2 * k - k = k := by omega
      rw [hsub] at hb
      rw [← hsym, ha, add_mul, hb]
      ring
    have hsubn : n - (2 * k + 1) = n - 2 * k - 1 := by omega
    rw [hsubn] at h2
    have h6 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h6]
    have hpos : (2 * k + 1) * (2 * k + 2) > 0 := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      n.choose (2 * k + 2) * (2 * k + 2).choose (k + 1) * ((k + 1) * (k + 1)) *
          ((2 * k + 1) * (2 * k + 2))
        = (n.choose (2 * k + 2) * (2 * k + 2)) *
          ((2 * k + 2).choose (k + 1)) * ((k + 1) * (k + 1)) * (2 * k + 1) := by ring
      _ = (n.choose (2 * k + 1) * (n - 2 * k - 1)) *
          (2 * (2 * k + 1).choose k) * ((k + 1) * (k + 1)) * (2 * k + 1) := by rw [h2, h4]
      _ = (n.choose (2 * k + 1) * (2 * k + 1)) *
          ((2 * k + 1).choose k * (k + 1)) * (n - 2 * k - 1) * (2 * (k + 1)) := by ring
      _ = (n.choose (2 * k) * (n - 2 * k)) *
          ((2 * k).choose k * (2 * k + 1)) * (n - 2 * k - 1) * (2 * (k + 1)) := by rw [h1, h5]
      _ = n.choose (2 * k) * (2 * k).choose k * ((n - 2 * k) * (n - 2 * k - 1)) *
          ((2 * k + 1) * (2 * k + 2)) := by ring
  rw [← hmul, Nat.mul_div_cancel _ (by positivity)]

private def sumAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | m + 1, k, t, acc => sumAux n m (k + 1) (termStep n k t) (acc + t)

private lemma sumAux_eq (n : ℕ) : ∀ m k acc,
    2 * (k + m) ≤ n + 2 →
    sumAux n m k (n.choose (2 * k) * (2 * k).choose k) acc =
      acc + ∑ i ∈ Finset.range m, n.choose (2 * (k + i)) * (2 * (k + i)).choose (k + i)
  | 0, k, acc, _ => by simp [sumAux]
  | 1, k, acc, _ => by simp [sumAux]
  | m + 2, k, acc, hle => by
    rw [sumAux]
    have hk : 2 * k + 2 ≤ n := by omega
    rw [term_eq n k hk]
    rw [sumAux_eq n (m + 1) (k + 1) _ (by omega)]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : ∀ i, k + 1 + i = k + (i + 1) := fun i => by omega
    simp only [hshift]
    omega

private def aFast (n : ℕ) : ℕ :=
  sumAux n (n / 2 + 1) 0 1 0

private lemma aFast_eq (n : ℕ) : aFast n = a n := by
  have h := sumAux_eq n (n / 2 + 1) 0 0 (by omega)
  simpa [aFast, a] using h

private def cands : List ℕ :=
  [9, 12, 27, 30, 36, 39, 81, 84, 90, 93, 108, 111, 117, 120,
   243, 246, 252, 255, 270, 273, 279, 282]

set_option maxRecDepth 4096 in
private lemma check_cands : ∀ n ∈ cands, aFast n % (n ^ 2) ≠ 1 % (n ^ 2) := by
  decide

private lemma mem_cands (n : ℕ) (hlo : 3 < n) (hhi : n ≤ 303)
    (h3 : 3 ∣ n) (hno2 : 2 ∉ Nat.digits 3 n) : n ∈ cands := by
  have hmod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hk : n / 3 ∈ Finset.Icc 2 101 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcheck : ∀ m ∈ Finset.Icc 2 101, 2 ∉ Nat.digits 3 (3 * m) → 3 * m ∈ cands := by
    decide
  have heq : 3 * (n / 3) = n := by omega
  rw [← heq] at hno2 ⊢
  exact hcheck (n / 3) hk hno2

end OeisA2426H1Proof

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R3_H1_R1.H1 := by
  intro n hlo hhi _ h3 hno2 _ hcong
  have hmem := OeisA2426H1Proof.mem_cands n hlo hhi h3 hno2
  have hne := OeisA2426H1Proof.check_cands n hmem
  rw [OeisA2426H1Proof.aFast_eq] at hne
  exact hne hcong
