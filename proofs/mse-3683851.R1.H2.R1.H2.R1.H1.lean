import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

-- Credit: @bigdegenenergy
-- Finite window k ∈ {12, 13}, k ^ 2 < n ≤ 27720. Every prime p < k divides some term; a term
-- with a prime factor q ≥ k gives a prime that no other term has. So the product has at least
-- π(k - 1) + (k - s) prime factors, where s counts the terms whose prime factors are all < k.
-- Such a term m < 2 ^ 15 divides ((k - 1)!) ^ 15, and a kernel scan shows s ≤ π(k - 1) = 5 for
-- every window, except k = 13, n = 240, whose window contains the prime 241.

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H1

theorem smooth_dvd (m k E : ℕ) (hm : 0 < m) (hE : m < 2 ^ E)
    (h : ∀ p ∈ m.primeFactors, p < k) : m ∣ (Nat.factorial (k - 1)) ^ E := by
  have hF : (Nat.factorial (k - 1)) ^ E ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_le_iff_dvd (by omega) hF]
  intro p
  by_cases hp : p ∈ m.primeFactors
  · have hpk := h p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ (Nat.factorial (k - 1)).factorization p := by
      have hd : p ∣ Nat.factorial (k - 1) := Nat.dvd_factorial hpp.pos (by omega)
      exact (hpp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero _)).mp hd
    have h2 : m.factorization p < E := by
      have ha : p ^ m.factorization p ≤ m := Nat.ordProj_le p (by omega)
      have hb : 2 ^ m.factorization p ≤ p ^ m.factorization p :=
        Nat.pow_le_pow_left hpp.two_le _
      have hc : 2 ^ m.factorization p < 2 ^ E := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp hc
    rw [Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  · have h0 : m.factorization p = 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.notMem_support_iff.mp hp
    rw [h0]
    exact Nat.zero_le _

theorem prime_dvd_window (n p : ℕ) (hp : 0 < p) : ∃ j < p, p ∣ n + j := by
  have hr := Nat.mod_lt n hp
  have hd := Nat.div_add_mod n p
  by_cases h0 : n % p = 0
  · exact ⟨0, hp, by simpa using Nat.dvd_of_mod_eq_zero h0⟩
  · refine ⟨p - n % p, by omega, ⟨n / p + 1, ?_⟩⟩
    rw [mul_add, mul_one]
    omega

theorem le_of_two {n i j k q : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j)
    (h1 : q ∣ n + i) (h2 : q ∣ n + j) : q < k := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have hd : q ∣ (n + j) - (n + i) := Nat.dvd_sub h2 h1
    have he : (n + j) - (n + i) = j - i := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : q ∣ (n + i) - (n + j) := Nat.dvd_sub h1 h2
    have he : (n + i) - (n + j) = i - j := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

theorem count_lemma (n k E : ℕ) (hn : 0 < n) (hE : n + k < 2 ^ E)
    (hc : ((Finset.range k).filter (fun i => (n + i) ∣ (Nat.factorial (k - 1)) ^ E)).card ≤
      ((Finset.range k).filter Nat.Prime).card) :
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card := by
  classical
  set F := (Nat.factorial (k - 1)) ^ E with hFdef
  set P := ∏ i ∈ Finset.range k, (n + i) with hP
  have hP0 : P ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    intro a _
    omega
  set A := (Finset.range k).filter Nat.Prime with hA
  set NS := (Finset.range k).filter (fun i => ¬ (n + i) ∣ F) with hNS
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range k)
    (p := fun i => (n + i) ∣ F)
  rw [Finset.card_range] at hsplit
  have hbig : ∀ i ∈ NS, ∃ q, q.Prime ∧ q ∣ n + i ∧ k ≤ q := by
    intro i hi
    rw [hNS, Finset.mem_filter, Finset.mem_range] at hi
    by_contra hno
    push Not at hno
    apply hi.2
    apply smooth_dvd (n + i) k E (by omega) (by omega)
    intro p hp
    exact hno p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  choose! g hgp hgd hgk using hbig
  have hinj : Set.InjOn g NS := by
    intro i hi j hj hij
    by_contra hne
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have h1 := hgd i hi
    have h2 := hgd j hj
    rw [hij] at h1
    have := le_of_two hi' hj' hne h1 h2
    have := hgk j hj
    omega
  have hAsub : A ⊆ P.primeFactors := by
    intro p hp
    rw [hA, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨j, hj, hdj⟩ := prime_dvd_window n p hp.2.pos
    rw [Nat.mem_primeFactors]
    exact ⟨hp.2, hdj.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))), hP0⟩
  have hGsub : NS.image g ⊆ P.primeFactors := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [Nat.mem_primeFactors]
    exact ⟨hgp i hi, (hgd i hi).trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hik)), hP0⟩
  have hdisj : Disjoint A (NS.image g) := by
    rw [Finset.disjoint_left]
    intro p hpA hpG
    rw [hA, Finset.mem_filter, Finset.mem_range] at hpA
    rw [Finset.mem_image] at hpG
    obtain ⟨i, hi, rfl⟩ := hpG
    have := hgk i hi
    omega
  have hNSeq : NS.card = ((Finset.range k).filter (fun a => ¬ (n + a) ∣ F)).card := rfl
  have hcardG : (NS.image g).card = NS.card := Finset.card_image_of_injOn hinj
  have hU := Finset.card_le_card (Finset.union_subset hAsub hGsub)
  rw [Finset.card_union_of_disjoint hdisj, hcardG] at hU
  omega

/-- 1 when m divides F, else 0. -/
def bit (F m : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) (F % m)

theorem bit_eq (F m : ℕ) : bit F m = if m ∣ F then 1 else 0 := by
  by_cases hd : m ∣ F
  · have h0 : F % m = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [if_pos hd]
    unfold bit
    rw [h0]
    rfl
  · have hne : F % m ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    obtain ⟨r, hr⟩ : ∃ r, F % m = r + 1 := ⟨F % m - 1, by omega⟩
    rw [if_neg hd]
    unfold bit
    rw [hr]

def cntS (F n k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + bit F (n + i)) k

theorem cntS_eq (F n : ℕ) : ∀ k, cntS F n k = ((Finset.range k).filter (fun i => (n + i) ∣ F)).card := by
  classical
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : cntS F n (k + 1) = cntS F n k + bit F (n + k) := rfl
    rw [hs, ih, bit_eq, Finset.range_add_one, Finset.filter_insert]
    by_cases hd : (n + k) ∣ F
    · rw [if_pos hd, if_pos hd, Finset.card_insert_of_notMem]
      simp
    · rw [if_neg hd, if_neg hd]
      simp

def chk (F c k n len : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih m => Nat.ble (cntS F m k) c && ih (m + 1)) len n

theorem chk_spec (F c k : ℕ) : ∀ len n, chk F c k n len = true →
    ∀ m, n ≤ m → m < n + len → cntS F m k ≤ c := by
  intro len
  induction len with
  | zero => intro n _ m h1 h2; omega
  | succ len ih =>
    intro n h m h1 h2
    have hs : chk F c k n (len + 1) = (Nat.ble (cntS F n k) c && chk F c k (n + 1) len) := rfl
    rw [hs, Bool.and_eq_true] at h
    by_cases hm : m = n
    · subst hm; exact Nat.le_of_ble_eq_true h.1
    · exact ih (n + 1) h.2 m (by omega) (by omega)

def F12 : ℕ := 1040724480804538234894103893676137139945844496581817902794084954770168656059990802432000000000000000000000000000000
def F13 : ℕ := 16034464528955716994481733770984032996055372532961002630259589177758364702293538385827980354808446976000000000000000000000000000000

theorem F12_eq : Nat.factorial (12 - 1) ^ 15 = F12 := by decide +kernel
theorem F13_eq : Nat.factorial (13 - 1) ^ 15 = F13 := by decide +kernel
theorem pi12 : ((Finset.range 12).filter Nat.Prime).card = 5 := by decide
theorem pi13 : ((Finset.range 13).filter Nat.Prime).card = 5 := by decide
theorem lcm12 : (Finset.Icc 1 (12 - 1)).lcm id = 27720 := by decide +kernel
theorem lcm13 : (Finset.Icc 1 (13 - 1)).lcm id = 27720 := by decide +kernel
theorem k12_0 : chk F12 5 12 145 7000 = true := by decide +kernel
theorem k12_1 : chk F12 5 12 7145 7000 = true := by decide +kernel
theorem k12_2 : chk F12 5 12 14145 7000 = true := by decide +kernel
theorem k12_3 : chk F12 5 12 21145 6576 = true := by decide +kernel
theorem k13_0 : chk F13 5 13 170 70 = true := by decide +kernel
theorem k13_1 : chk F13 5 13 241 7000 = true := by decide +kernel
theorem k13_2 : chk F13 5 13 7241 7000 = true := by decide +kernel
theorem k13_3 : chk F13 5 13 14241 7000 = true := by decide +kernel
theorem k13_4 : chk F13 5 13 21241 6480 = true := by decide +kernel

theorem all12 (n : ℕ) (h1 : 145 ≤ n) (h2 : n ≤ 27720) : cntS F12 n 12 ≤ 5 := by
  by_cases c0 : n < 7145
  · exact chk_spec F12 5 12 7000 145 k12_0 n (by omega) (by omega)
  by_cases c1 : n < 14145
  · exact chk_spec F12 5 12 7000 7145 k12_1 n (by omega) (by omega)
  by_cases c2 : n < 21145
  · exact chk_spec F12 5 12 7000 14145 k12_2 n (by omega) (by omega)
  exact chk_spec F12 5 12 6576 21145 k12_3 n (by omega) (by omega)

theorem all13 (n : ℕ) (h1 : 170 ≤ n) (h2 : n ≤ 27720) (h3 : n ≠ 240) : cntS F13 n 13 ≤ 5 := by
  by_cases c0 : n < 240
  · exact chk_spec F13 5 13 70 170 k13_0 n (by omega) (by omega)
  by_cases c1 : n < 7241
  · exact chk_spec F13 5 13 7000 241 k13_1 n (by omega) (by omega)
  by_cases c2 : n < 14241
  · exact chk_spec F13 5 13 7000 7241 k13_2 n (by omega) (by omega)
  by_cases c3 : n < 21241
  · exact chk_spec F13 5 13 7000 14241 k13_3 n (by omega) (by omega)
  exact chk_spec F13 5 13 6480 21241 k13_4 n (by omega) (by omega)

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H1

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1.H1 := by
  intro n k h hsq hL hk1 hk2
  have hn0 : 0 < n := by nlinarith
  interval_cases k
  · rw [lcm12] at hL
    apply count_lemma n 12 15 hn0 (by omega)
    rw [pi12, F12_eq, ← cntS_eq]
    exact all12 n (by omega) hL
  · rw [lcm13] at hL
    by_cases h240 : n = 240
    · subst h240
      exact absurd (by norm_num : Nat.Prime 241) (h 1 (by omega)).2
    apply count_lemma n 13 15 hn0 (by omega)
    rw [pi13, F13_eq, ← cntS_eq]
    exact all13 n (by omega) hL h240
