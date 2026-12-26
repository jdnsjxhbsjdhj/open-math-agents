import OMAReductions.R_mo_144208_R1_H4_R1_H2_R1

-- Reduction mo-144208.R1.H4.R1.H2.R1.H2.R1
-- Credit: @moussan
-- Source: https://mathoverflow.net/questions/144208
/-!
For n congruent to 5 modulo 8 write n + 3 = 2^t m with m odd.
If 4 divides b and the two power sums agree in this branch, then c
is odd and t = a + v₂(b). In particular n lies in just one residue
class modulo 2^(a+v₂(b)+1).

We use @wispiANt's endpoint expansion and lifting lemmas from the parent
reduction, and the earlier block estimate F3 and fourth-power lemma stepA.
The key point is to retain one more binary digit on the right. The full
block vanishes modulo 2^(t+1), as do its two even endpoints, so only
(1 - 2^t m)^c contributes. This gives the exact order t after subtracting 1.
-/

namespace OMA.R_mo_144208_R1_H4_R1_H2_R1_H2_R1

open Finset OMA.R_mo_144208_R1_H4_R1 OMA.R_mo_144208_R1_H4_R1_H2_R1

lemma endpoint (i m n c : ℕ) (hn : n + 3 = 2 ^ (i + 3) * m) (hm : Odd m)
    (hc : Odd c) (hl : i + 4 ≤ c) :
    ∃ u : ℤ, Odd u ∧ (∑ k ∈ range (n + 1), (k : ℤ) ^ c) = 1 + 2 ^ (i + 3) * u := by
  have hf := F3 i c m hc (by omega)
  rw [← hn] at hf
  have he : (∑ k ∈ range (n + 3 + 1), (k : ℤ) ^ c) =
      (∑ k ∈ range (n + 1), (k : ℤ) ^ c) + ((n : ℤ) + 1) ^ c +
        ((n : ℤ) + 2) ^ c + ((n : ℤ) + 3) ^ c := by
    rw [P_succ, P_succ, P_succ]
    push_cast
    ring
  rw [he] at hf
  have evenpow (x : ℤ) (h : 2 ∣ x) : (2 : ℤ) ^ (i+4) ∣ x ^ c :=
    (pow_dvd_pow 2 hl).trans (pow_dvd_pow_of_dvd h c)
  have hn' : (n : ℤ) + 3 = 2 ^ (i+3) * (m : ℤ) := by exact_mod_cast hn
  have h3 : (2 : ℤ) ∣ (n : ℤ) + 3 := by
    rw [hn']
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : i + 3 ≠ 0)) _
  obtain ⟨w, hw⟩ := dvd_sub (dvd_sub hf (evenpow (n+3 : ℤ) h3))
    (evenpow (n+1 : ℤ) (by omega))
  have hm' : Odd (m : ℤ) := by exact_mod_cast hm
  have hc' : Odd (c : ℤ) := by exact_mod_cast hc
  obtain ⟨v, hv, hpow⟩ := fsg_pow (i+3) 0 (-(m : ℤ)) c (by omega) hm'.neg hc' c rfl
  simp only [pow_zero, one_mul, Nat.add_zero] at hpow
  have h2 : ((n : ℤ) + 2) ^ c = -(1 + 2 ^ (i+3) * v) := by
    rw [show (n : ℤ) + 2 = -(1 + 2 ^ (i+3) * (-(m : ℤ))) by linear_combination hn',
      hc.neg_pow, hpow]
  refine ⟨v + 2*w, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hv
    exact ⟨j+w, by omega⟩
  · rw [h2] at hw
    linear_combination hw

lemma cannot_lift {i : ℕ} {u : ℤ} (hu : Odd u) :
    ¬ (2 : ℤ) ^ (i + 1) ∣ 2 ^ i * u := by
  rintro ⟨v, h⟩
  rw [pow_succ, mul_assoc] at h
  have hh := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ i ≠ 0) h
  obtain ⟨j, hj⟩ := hu
  omega

lemma match_orders (i j : ℕ) (u v : ℤ) (hu : Odd u) (hv : Odd v)
    (h : (2 : ℤ)^i * u = 2^j * v) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact False.elim (cannot_lift (i := i) hu (h.symm ▸
      dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (show i+1 ≤ j from lt)) v))
  · exact eq
  · apply False.elim
    apply cannot_lift (i := j) hv
    rw [← h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (show j+1 ≤ i from gt)) u

lemma sign_mod_four (i m n a : ℕ) (hn : n+3 = 2^(i+3)*m) (ha : 2 ≤ a) :
    (4 : ℤ) ∣ (∑ k ∈ range (n+1), (k : ℤ)^a) + (-1)^a := by
  obtain ⟨r, hr⟩ := fsg_cls i a m n hn (by omega)
  have da : (4 : ℤ) ∣ 2^a := pow_dvd_pow (2 : ℤ) ha
  have di : (4 : ℤ) ∣ 2^(i+2) := pow_dvd_pow (2 : ℤ) (show 2 ≤ i+2 by omega)
  rw [hr]
  rw [show -( (-1 : ℤ)^a * (1 + 2^a * (1 - 2^(i+2) * (m : ℤ))^a)) +
      2^(i+2)*r + (-1)^a = 2^(i+2)*r -
        2^a * ((-1)^a * (1 - 2^(i+2) * (m : ℤ))^a) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left di _) (dvd_mul_of_dvd_left da _)

lemma exact_order (i m n a b c s q : ℕ)
    (hn : n+3 = 2^(i+3)*m) (hm : Odd m) (ha : 2 ≤ a)
    (hq : Odd q) (hb : b = 2^s*q) (hs : 1 ≤ s) (hc : i+4 ≤ c)
    (he : (∑ k ∈ range (n+1), (k : ℤ)^a)^b = ∑ k ∈ range (n+1), (k : ℤ)^c) :
    Odd c ∧ (i+3 = a+s ∨ (s = 1 ∧ i+3 ≤ a)) := by
  have hb2 : Even b := by
    apply even_iff_two_dvd.mpr
    rw [hb]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : s ≠ 0)) _
  have ho : Odd c := by
    rcases Nat.even_or_odd c with h | h
    · have ha4 := sign_mod_four i m n a hn ha
      have hc4 := sign_mod_four i m n c hn (by omega)
      have hh := (show (4 : ℤ) ∣ (∑ k ∈ range (n+1), (k : ℤ)^a) - -((-1)^a)
        by simpa only [sub_neg_eq_add] using ha4).trans (sub_dvd_pow_sub_pow _ _ b)
      have hsign : (-((-1 : ℤ)^a))^b = 1 := by
        rw [hb2.neg_pow, ← pow_mul, mul_comm a b, pow_mul, hb2.neg_one_pow, one_pow]
      rw [he, hsign] at hh
      rw [h.neg_one_pow] at hc4
      omega
    · exact h
  refine ⟨ho, ?_⟩
  obtain ⟨u, hu, H⟩ := endpoint i m n c hn hm ho hc
  rw [H] at he
  have sign (ε : ℤ) (h : ε = 1 ∨ ε = -1) : ε^b = 1 := by
    rcases h with rfl | rfl
    · exact one_pow b
    · exact hb2.neg_one_pow
  by_cases small : a ≤ i+1
  · obtain ⟨ε, v, heps, hv, hA⟩ := fsg_A i a m n hn (by omega) small
    rw [hA, mul_pow, sign ε heps, one_mul] at he
    have hq' : Odd (q : ℤ) := by exact_mod_cast hq
    obtain ⟨w, hw, hw'⟩ := fsg_pow a s v q ha hv hq' q rfl
    rw [hb, hw'] at he
    exact Or.inl (match_orders _ _ _ _ hu hw (add_left_cancel he.symm))
  · by_cases one : s = 1
    · omega
    have hb4 : 4 ∣ b := by
      rw [hb]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ s by omega)) q
    obtain ⟨ε, v, heps, hA⟩ := fsg_C i a m n (i+1) hn (by omega) (by omega)
    rw [hA, mul_pow, sign ε heps, one_mul] at he
    have hh := stepA i b (2^(i+2)*v) 1 hb4 (dvd_mul_right _ _)
    rw [he, one_pow, add_sub_cancel_left] at hh
    exact False.elim (cannot_lift (i := i+3) hu hh)

/-- Odd b requires a and c to have the same parity. -/
lemma odd_case (i m n a b c : ℕ) (hn : n+3 = 2^(i+3)*m)
    (ha : 2 ≤ a) (hb : Odd b) (hc : 2 ≤ c)
    (he : (∑ k ∈ range (n+1), (k : ℤ)^a)^b = ∑ k ∈ range (n+1), (k : ℤ)^c) :
    Even a ↔ Even c := by
  have ha4 := sign_mod_four i m n a hn ha
  have hc4 := sign_mod_four i m n c hn hc
  have hh := (show (4 : ℤ) ∣ (∑ k ∈ range (n+1), (k : ℤ)^a) - -((-1)^a)
    by simpa only [sub_neg_eq_add] using ha4).trans (sub_dvd_pow_sub_pow _ _ b)
  rw [he, hb.neg_pow] at hh
  rcases Nat.even_or_odd a with ea | oa
  · rw [ea.neg_one_pow, one_pow] at hh
    refine iff_of_true ea ?_
    rcases Nat.even_or_odd c with ec | oc
    · exact ec
    · rw [oc.neg_one_pow] at hc4
      omega
  · rw [oa.neg_one_pow, hb.neg_one_pow] at hh
    refine iff_of_false (Nat.not_even_iff_odd.mpr oa) ?_
    intro ec
    rw [ec.neg_one_pow] at hc4
    omega

/-- An odd outer exponent and matching parities. -/
def H1 : Prop := ∀ a b c n : ℕ, 2 ≤ a → Odd b → 5 ≤ b → (Even a ↔ Even c) →
    a*b < c → c+2 ≤ a*b+b → n%8 = 5 → ¬ 2^(a+2) ∣ n+3 →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^c

/-- A single factor of two in b, and the order of n+3 strictly below a+1. -/
def H2 : Prop := ∀ a q c n : ℕ, 2 ≤ a → Odd q → 4 ≤ 2*q → Odd c →
    a*(2*q) < c → c+2 ≤ a*(2*q)+2*q → n%8 = 5 → ¬ 2^(a+1) ∣ n+3 →
    (∑ k ∈ Icc 1 n, k^a)^(2*q) ≠ ∑ k ∈ Icc 1 n, k^c

/-- The matched orders. This is the only possible case for b divisible by four. -/
def H3 : Prop := ∀ a b c n s q m : ℕ, 2 ≤ a → 1 ≤ s → Odd q → b = 2^s*q →
    4 ≤ b → Odd c → a*b < c → c+2 ≤ a*b+b → Odd m → n+3 = 2^(a+s)*m →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^c

theorem main : H1 → H2 → H3 → OMA.R_mo_144208_R1_H4_R1_H2_R1.H2 := by
  intro low once matched a b c n s q ha hq hb hb4 hc upper hn hdv he
  obtain ⟨t, m, hm, htm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n+3 ≠ 0)
  have ht : 3 ≤ t := by
    by_contra! h
    obtain ⟨j, hj⟩ := hm
    interval_cases t <;> norm_num at htm <;> omega
  obtain ⟨i, rfl⟩ : ∃ i, t = i+3 := ⟨t-3, by omega⟩
  have hi : i+3 < a+s+2 := by
    by_contra! h
    apply hdv
    rw [htm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
  have hs : s < b := by
    have hpow : s < 2^s := Nat.lt_two_pow_self
    have hle : 2^s ≤ b := hb ▸ Nat.le_mul_of_pos_right _ hq.pos
    omega
  have hab : a+b ≤ a*b := by nlinarith
  have he' := congrArg (fun x : ℕ => (x : ℤ)) he
  simp only [Nat.cast_pow] at he'
  rw [icc_eq_P _ _ (by omega), icc_eq_P _ _ (by omega)] at he'
  by_cases hz : s = 0
  · subst s
    simp only [pow_zero, one_mul] at hb
    subst b
    have h5 : 5 ≤ q := by obtain ⟨j, hj⟩ := hq; omega
    exact low a q c n ha hq h5 (odd_case i m n a q c htm ha hq (by omega) he')
      hc upper hn hdv he
  obtain ⟨oc, heq | ⟨one, lt⟩⟩ :=
    exact_order i m n a b c s q htm hm ha hq hb (by omega) (by omega) he'
  · exact matched a b c n s q m ha (by omega) hq hb hb4 oc hc upper hm
      (by rw [htm, heq]) he
  · subst s
    rw [pow_one] at hb
    subst b
    apply once a q c n ha hq hb4 oc hc upper hn _ he
    intro h
    have hh := dvd_trans (pow_dvd_pow 2 (show i+3+1 ≤ a+1 by omega)) h
    rw [htm, pow_succ] at hh
    obtain ⟨j, hj⟩ := hh
    rw [mul_assoc] at hj
    have := mul_left_cancel₀ (by positivity : (2 : ℕ)^(i+3) ≠ 0) hj
    obtain ⟨k, hk⟩ := hm
    omega

end OMA.R_mo_144208_R1_H4_R1_H2_R1_H2_R1
