import OMAReductions.R_oeis_a266214_R1_H2_R1

-- Step oeis-a266214.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a266214.R1.H2.R1 (Kummer's congruence)
-- Credit: @ordinarybob

open Finset

namespace KummerCongruence

/-- `q : ℚ` is `p`-integral (`q = a / b` with `p ∤ b`). -/
private def IsPInt (p : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ (p ∣ b) ∧ q = (a : ℚ) / (b : ℚ)

/-- `q : ℚ` vanishes modulo `p` (`q = (p * a) / b` with `p ∤ b`). -/
private def IsPZero (p : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ (p ∣ b) ∧ q = ((p : ℤ) * a : ℚ) / (b : ℚ)

private lemma isPInt_of_isPZero {p : ℕ} {q : ℚ} (h : IsPZero p q) : IsPInt p q := by
  obtain ⟨a, b, hb, hq⟩ := h
  exact ⟨(p : ℤ) * a, b, hb, by simpa using hq⟩

private lemma isPInt_intCast {p : ℕ} (hp : p.Prime) (a : ℤ) : IsPInt p (a : ℚ) :=
  ⟨a, 1, hp.not_dvd_one, by simp⟩

private lemma isPZero_zero {p : ℕ} (hp : p.Prime) : IsPZero p 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

private lemma isPZero_intCast {p : ℕ} (hp : p.Prime) {a : ℤ} (hd : (p : ℤ) ∣ a) :
    IsPZero p (a : ℚ) := by
  obtain ⟨c, rfl⟩ := hd
  exact ⟨c, 1, hp.not_dvd_one, by push_cast; ring⟩

private lemma isPInt_add {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : IsPInt p q₁) (h₂ : IsPInt p q₂) : IsPInt p (q₁ + q₂) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := h₂
  have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb₁ (h0 ▸ dvd_zero p))
  have hb₂0 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb₂ (h0 ▸ dvd_zero p))
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  push_cast
  field_simp [hb₁0, hb₂0]

private lemma isPInt_neg {p : ℕ} {q : ℚ} (h : IsPInt p q) : IsPInt p (-q) := by
  obtain ⟨a, b, hb, rfl⟩ := h
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma isPInt_sub {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : IsPInt p q₁) (h₂ : IsPInt p q₂) : IsPInt p (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact isPInt_add hp h₁ (isPInt_neg h₂)

private lemma isPInt_mul {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : IsPInt p q₁) (h₂ : IsPInt p q₂) : IsPInt p (q₁ * q₂) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := h₂
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  push_cast
  ring

private lemma isPInt_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPInt_intCast hp 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPInt_add hp (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma isPZero_add {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : IsPZero p q₁) (h₂ : IsPZero p q₂) : IsPZero p (q₁ + q₂) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := h₂
  have hb₁0 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb₁ (h0 ▸ dvd_zero p))
  have hb₂0 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb₂ (h0 ▸ dvd_zero p))
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  push_cast
  field_simp [hb₁0, hb₂0]

private lemma isPZero_neg {p : ℕ} {q : ℚ} (h : IsPZero p q) : IsPZero p (-q) := by
  obtain ⟨a, b, hb, rfl⟩ := h
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma isPZero_sub {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : IsPZero p q₁) (h₂ : IsPZero p q₂) : IsPZero p (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact isPZero_add hp h₁ (isPZero_neg h₂)

private lemma isPZero_mul_left {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : IsPInt p q₁) (h₂ : IsPZero p q₂) : IsPZero p (q₁ * q₂) := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := h₂
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  push_cast
  ring

private lemma isPZero_mul_right {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : IsPZero p q₁) (h₂ : IsPInt p q₂) : IsPZero p (q₁ * q₂) := by
  rw [mul_comm]
  exact isPZero_mul_left hp h₂ h₁

private lemma isPZero_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPZero p (f i)) : IsPZero p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPZero_zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPZero_add hp (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma isPZero_cancel_nat_mul {p c : ℕ} (hp : p.Prime) (hc : ¬ (p ∣ c)) {q : ℚ}
    (h : IsPZero p ((c : ℚ) * q)) : IsPZero p q := by
  obtain ⟨a, b, hb, hq⟩ := h
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hc (h0 ▸ dvd_zero p))
  refine ⟨a, b * c, fun hd => (hp.dvd_mul.mp hd).elim hb hc, ?_⟩
  have h1 : q = ((c : ℚ) * q) / (c : ℚ) := by field_simp [hc0]
  rw [h1, hq]
  push_cast
  ring

private lemma not_dvd_den_of_isPInt {p : ℕ} (hp : p.Prime) {q : ℚ} (h : IsPInt p q) :
    ¬ (p ∣ q.den) := by
  obtain ⟨a, b, hb, hq⟩ := h
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb (h0 ▸ dvd_zero p))
  have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hrat : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den, hq]
  have hcross : (q.num : ℚ) * (b : ℚ) = (q.den : ℚ) * (a : ℚ) := by
    field_simp [hqden0, hb0] at hrat
    linarith
  have hz : q.num * (b : ℤ) = (q.den : ℤ) * a := by exact_mod_cast hcross
  have hnat : q.num.natAbs * b = q.den * a.natAbs := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using this
  intro hpd
  have hdiv : p ∣ q.num.natAbs * b := by
    rw [hnat]
    exact dvd_mul_of_dvd_left hpd _
  have hpn : p ∣ q.num.natAbs := (hp.dvd_mul.mp hdiv).resolve_right hb
  have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpn hpd
  rw [q.reduced] at hgcd
  exact hp.not_dvd_one hgcd

private lemma dvd_num_of_isPZero {p : ℕ} (hp : p.Prime) {q : ℚ} (h : IsPZero p q) :
    p ∣ q.num.natAbs := by
  obtain ⟨a, b, hb, hq⟩ := h
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb (h0 ▸ dvd_zero p))
  have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hrat : (q.num : ℚ) / (q.den : ℚ) = ((p : ℤ) * a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den, hq]
  have hcross : (q.num : ℚ) * (b : ℚ) = (q.den : ℚ) * ((p : ℤ) * a : ℚ) := by
    field_simp [hqden0, hb0] at hrat
    linarith
  have hz : q.num * (b : ℤ) = (q.den : ℤ) * ((p : ℤ) * a) := by exact_mod_cast hcross
  have hnat : q.num.natAbs * b = q.den * (p * a.natAbs) := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul] using this
  have hdiv : p ∣ q.num.natAbs * b := by
    rw [hnat]
    exact ⟨q.den * a.natAbs, by ring⟩
  exact (hp.dvd_mul.mp hdiv).resolve_right hb

private lemma isPZero_of_isPInt_of_dvd_num {p : ℕ} (hp : p.Prime) {q : ℚ}
    (hint : IsPInt p q) (hdvd : p ∣ q.num.natAbs) : IsPZero p q := by
  have hnd : ¬ (p ∣ q.den) := not_dvd_den_of_isPInt hp hint
  have hzd : (p : ℤ) ∣ q.num := Int.ofNat_dvd_left.mpr hdvd
  obtain ⟨a, ha⟩ := hzd
  refine ⟨a, q.den, hnd, ?_⟩
  conv_lhs => rw [← Rat.num_div_den q, ha]
  push_cast
  rfl

/-! ### Block 1: Faulhaber's formula -/

private lemma choose_mul_choose_comm (n i r : ℕ) (hi : i ≤ n) (hr : r ≤ n - i) :
    n.choose i * (n - i).choose r = n.choose r * (n - r).choose i := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hi
  have h2 := Nat.choose_mul_factorial_mul_factorial hr
  have h3 := Nat.choose_mul_factorial_mul_factorial (show r ≤ n by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show i ≤ n - r by omega)
  have hsub : n - r - i = n - i - r := by omega
  rw [hsub] at h4
  have hpos : 0 < i.factorial * r.factorial * (n - i - r).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc n.choose i * (n - i).choose r * (i.factorial * r.factorial * (n - i - r).factorial)
      = n.choose i * i.factorial * ((n - i).choose r * r.factorial * (n - i - r).factorial) := by ring
    _ = n.choose i * i.factorial * (n - i).factorial := by rw [h2]
    _ = n.factorial := h1
    _ = n.choose r * r.factorial * (n - r).factorial := h3.symm
    _ = n.choose r * r.factorial * ((n - r).choose i * i.factorial * (n - i - r).factorial) := by rw [← h4]
    _ = n.choose r * (n - r).choose i * (i.factorial * r.factorial * (n - i - r).factorial) := by ring

private lemma faulhaber_step (k M : ℕ) :
    (∑ i ∈ range (k + 1), ((k + 1).choose i : ℚ) * bernoulli i * ((M + 1 : ℚ)) ^ (k + 1 - i)) -
    (∑ i ∈ range (k + 1), ((k + 1).choose i : ℚ) * bernoulli i * (M : ℚ) ^ (k + 1 - i)) =
      ((k + 1 : ℕ) : ℚ) * (M : ℚ) ^ k := by
  have hexpand : ∀ i ∈ range (k + 1),
      ((M + 1 : ℚ)) ^ (k + 1 - i) - (M : ℚ) ^ (k + 1 - i) =
        ∑ r ∈ range (k + 1 - i), (((k + 1 - i).choose r : ℕ) : ℚ) * (M : ℚ) ^ r := by
    intro i hi
    have hhi : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpow := add_pow (M : ℚ) (1 : ℚ) (k + 1 - i)
    rw [Finset.sum_range_succ] at hpow
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hpow
    rw [hpow, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  calc
    (∑ i ∈ range (k + 1), ((k + 1).choose i : ℚ) * bernoulli i * ((M + 1 : ℚ)) ^ (k + 1 - i)) -
    (∑ i ∈ range (k + 1), ((k + 1).choose i : ℚ) * bernoulli i * (M : ℚ) ^ (k + 1 - i))
      = ∑ i ∈ range (k + 1), ((k + 1).choose i : ℚ) * bernoulli i *
          (((M + 1 : ℚ)) ^ (k + 1 - i) - (M : ℚ) ^ (k + 1 - i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ range (k + 1), ∑ r ∈ range (k + 1 - i),
          ((k + 1).choose i : ℚ) * (((k + 1 - i).choose r : ℕ) : ℚ) *
            bernoulli i * (M : ℚ) ^ r := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hexpand i hi, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ i ∈ range (k + 1), ∑ r ∈ range (k + 1),
          if i + r ≤ k then
            ((k + 1).choose i : ℚ) * (((k + 1 - i).choose r : ℕ) : ℚ) *
              bernoulli i * (M : ℚ) ^ r
          else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hhi : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r
        simp only [mem_range, mem_filter]
        omega
    _ = ∑ r ∈ range (k + 1), ∑ i ∈ range (k + 1),
          if i + r ≤ k then
            ((k + 1).choose i : ℚ) * (((k + 1 - i).choose r : ℕ) : ℚ) *
              bernoulli i * (M : ℚ) ^ r
          else 0 := Finset.sum_comm
    _ = ∑ r ∈ range (k + 1),
          ((k + 1).choose r : ℚ) * (M : ℚ) ^ r *
            (∑ i ∈ range (k + 1 - r), (((k + 1 - r).choose i : ℕ) : ℚ) * bernoulli i) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hhr : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hset : (range (k + 1)).filter (fun i => i + r ≤ k) = range (k + 1 - r) := by
          ext i; simp only [mem_filter, mem_range]; omega
        rw [hset]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hhi : i + r ≤ k := by have := mem_range.mp hi; omega
        have hbin : ((k + 1).choose i : ℚ) * (((k + 1 - i).choose r : ℕ) : ℚ) =
            ((k + 1).choose r : ℚ) * (((k + 1 - r).choose i : ℕ) : ℚ) := by
          exact_mod_cast choose_mul_choose_comm (k + 1) i r (by omega) (by omega)
        calc ((k + 1).choose i : ℚ) * (((k + 1 - i).choose r : ℕ) : ℚ) *
              bernoulli i * (M : ℚ) ^ r
            = (((k + 1).choose r : ℚ) * (((k + 1 - r).choose i : ℕ) : ℚ)) *
              bernoulli i * (M : ℚ) ^ r := by rw [hbin]
          _ = ((k + 1).choose r : ℚ) * (M : ℚ) ^ r *
              ((((k + 1 - r).choose i : ℕ) : ℚ) * bernoulli i) := by ring
    _ = ((k + 1 : ℕ) : ℚ) * (M : ℚ) ^ k := by
        rw [Finset.sum_range_succ]
        have hzero : ∑ r ∈ range k,
            ((k + 1).choose r : ℚ) * (M : ℚ) ^ r *
              (∑ i ∈ range (k + 1 - r), (((k + 1 - r).choose i : ℕ) : ℚ) * bernoulli i) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hhr : r < k := mem_range.mp hr
          have hne : k + 1 - r ≠ 1 := by omega
          rw [sum_bernoulli (k + 1 - r), if_neg hne, mul_zero]
        rw [hzero, zero_add]
        have hsub : k + 1 - k = 1 := by omega
        rw [hsub, sum_bernoulli 1, if_pos rfl, mul_one, Nat.choose_succ_self_right]

private lemma faulhaber_rat (k M : ℕ) :
    ((k + 1 : ℕ) : ℚ) * (∑ j ∈ range M, (j : ℚ) ^ k) =
      ∑ i ∈ range (k + 1), ((k + 1).choose i : ℚ) * bernoulli i * (M : ℚ) ^ (k + 1 - i) := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hhi : k + 1 - i ≠ 0 := by have := mem_range.mp hi; omega
    rw [zero_pow hhi, mul_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep := faulhaber_step k M
    push_cast at hstep ⊢
    linarith

/-! ### Block 2: Denominators of `bernoulli j` via von Staudt-Clausen -/

private lemma isPInt_mul_p_bernoulli {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    IsPInt p ((p : ℚ) * bernoulli j) := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · cases t with
    | zero =>
      simp only [mul_zero, bernoulli_zero, mul_one]
      exact isPInt_intCast hp (p : ℤ)
    | succ t =>
      obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen (t + 1)
      let S := (range (2 * (t + 1) + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * (t + 1))
      have hterm : ∀ l ∈ S, IsPInt p ((p : ℚ) * ((1 : ℚ) / (l : ℚ))) := by
        intro l hl
        simp only [S, mem_filter, mem_range] at hl
        by_cases hlp : l = p
        · subst hlp
          have hp0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have h1 : (l : ℚ) * ((1 : ℚ) / (l : ℚ)) = 1 := by field_simp [hp0]
          rw [h1]
          exact isPInt_intCast hp 1
        · refine ⟨(p : ℤ), l, ?_, by push_cast; ring⟩
          intro hdl
          exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl.2.1).mp hdl).symm
      have hsum : IsPInt p (∑ l ∈ S, (p : ℚ) * ((1 : ℚ) / (l : ℚ))) :=
        isPInt_sum hp S _ hterm
      have heq : (p : ℚ) * bernoulli (2 * (t + 1)) =
          (((p : ℤ) * m : ℤ) : ℚ) - ∑ l ∈ S, (p : ℚ) * ((1 : ℚ) / (l : ℚ)) := by
        rw [← Finset.mul_sum]
        have hm' : (m : ℚ) = bernoulli (2 * (t + 1)) + ∑ l ∈ S, (1 : ℚ) / (l : ℚ) := hm
        push_cast
        linarith [congrArg (fun x : ℚ => (p : ℚ) * x) hm']
      rw [heq]
      exact isPInt_sub hp (isPInt_intCast hp ((p : ℤ) * m)) hsum
  · cases t with
    | zero =>
      simp only [mul_zero, zero_add, bernoulli_one]
      refine ⟨-(p : ℤ), 2, ?_, by push_cast; ring⟩
      intro hd2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
    | succ t =>
      have hodd : bernoulli (2 * (t + 1) + 1) = 0 :=
        bernoulli_eq_zero_of_odd (by exact ⟨t + 1, rfl⟩) (by omega)
      rw [hodd, mul_zero]
      exact isPInt_intCast hp 0

private lemma isPInt_bernoulli_of_not_pred_dvd {p n : ℕ} (hp : p.Prime)
    (hnot : ¬ ((p - 1) ∣ 2 * n)) : IsPInt p (bernoulli (2 * n)) := by
  cases n with
  | zero =>
    exfalso; exact hnot (dvd_zero _)
  | succ n =>
    obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen (n + 1)
    let S := (range (2 * (n + 1) + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * (n + 1))
    have hterm : ∀ l ∈ S, IsPInt p ((1 : ℚ) / (l : ℚ)) := by
      intro l hl
      simp only [S, mem_filter, mem_range] at hl
      refine ⟨1, l, ?_, by simp⟩
      intro hdl
      have hlp : p = l := (Nat.prime_dvd_prime_iff_eq hp hl.2.1).mp hdl
      subst hlp
      exact hnot hl.2.2
    have hsum : IsPInt p (∑ l ∈ S, (1 : ℚ) / (l : ℚ)) := isPInt_sum hp S _ hterm
    have heq : bernoulli (2 * (n + 1)) = (m : ℚ) - ∑ l ∈ S, (1 : ℚ) / (l : ℚ) := by
      have hm' : (m : ℚ) = bernoulli (2 * (n + 1)) + ∑ l ∈ S, (1 : ℚ) / (l : ℚ) := hm
      linarith
    rw [heq]
    exact isPInt_sub hp (isPInt_intCast hp m) hsum

/-! ### Block 3: Valuation bounds for `p ≥ 5` -/

private lemma lt_pow_pred_of_ge_five {p : ℕ} (hp5 : 5 ≤ p) :
    ∀ u : ℕ, 2 ≤ u → u + 1 < p ^ (u - 1) := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    simp only [Nat.reduceSub, pow_one]
    omega
  | succ u hu ih =>
    have hsub : u + 1 - 1 = (u - 1) + 1 := by omega
    rw [hsub, pow_succ]
    nlinarith

private lemma lt_pow_sub_two_of_ge_five {p : ℕ} (hp5 : 5 ≤ p) :
    ∀ t : ℕ, 3 ≤ t → t < p ^ (t - 2) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    simp only [Nat.reduceSub, pow_one]
    omega
  | succ t ht ih =>
    have hsub : t + 1 - 2 = (t - 2) + 1 := by omega
    rw [hsub, pow_succ]
    nlinarith

private lemma isPZero_div_mul_succ {p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : 2 ≤ u) :
    IsPZero p ((p : ℚ) ^ (u - 1) / ((u * (u + 1) : ℕ) : ℚ)) := by
  set m := u * (u + 1)
  have hm0 : m ≠ 0 := by positivity
  set e := m.factorization p
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  obtain ⟨d, hd⟩ := hpe_dvd
  have hnd : ¬ (p ∣ d) := by
    intro hpd
    have h1 : p ^ (e + 1) ∣ m := by
      rw [hd, pow_succ]
      obtain ⟨c, rfl⟩ := hpd
      exact ⟨c, by ring⟩
    have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hm0).mp h1
    omega
  have he_lt : e < u - 1 := by
    have hcop : Nat.Coprime u (u + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)
    have hfac : e = u.factorization p + (u + 1).factorization p := by
      change (u * (u + 1)).factorization p = _
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hpow_le : p ^ e ≤ u + 1 := by
      by_cases hpu : p ∣ u
      · have hnpu1 : ¬ (p ∣ u + 1) := fun h =>
          hp.not_dvd_one ((Nat.dvd_add_right hpu).mp h)
        have h0 : (u + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnpu1
        rw [hfac, h0, add_zero]
        exact (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd u p)).trans (by omega)
      · have h0 : u.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpu
        rw [hfac, h0, zero_add]
        exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (u + 1) p)
    have hlt := lt_pow_pred_of_ge_five hp5 u hu
    by_contra hge
    have hle' : u - 1 ≤ e := Nat.le_of_not_lt hge
    have h1 : p ^ (u - 1) ≤ p ^ e := Nat.pow_le_pow_right hp.pos hle'
    omega
  refine ⟨((p ^ (u - 1 - e - 1) : ℕ) : ℤ), d, hnd, ?_⟩
  have hsplit : u - 1 = e + 1 + (u - 1 - e - 1) := by omega
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hnd (h0 ▸ dvd_zero p))
  have hm_eq : (m : ℚ) = (p : ℚ) ^ e * (d : ℚ) := by exact_mod_cast hd
  change (p : ℚ) ^ (u - 1) / (m : ℚ) = _
  conv_lhs => rw [hm_eq, hsplit, pow_add, pow_add, pow_one]
  push_cast
  field_simp [hp0, hd0]

private lemma isPZero_pow_div_t {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 2 ≤ t) :
    IsPZero p ((p : ℚ) ^ (t - 1) / (t : ℚ)) := by
  by_cases ht2 : t = 2
  · subst ht2
    refine ⟨1, 2, ?_, by simp⟩
    intro hd2
    have := Nat.le_of_dvd (by decide) hd2
    omega
  · have ht3 : 3 ≤ t := by omega
    have ht0 : t ≠ 0 := by omega
    set e := t.factorization p
    obtain ⟨d, hd⟩ := Nat.ordProj_dvd t p
    have hnd : ¬ (p ∣ d) := by
      intro hpd
      have h1 : p ^ (e + 1) ∣ t := by
        rw [hd, pow_succ]
        obtain ⟨c, rfl⟩ := hpd
        exact ⟨c, by ring⟩
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization ht0).mp h1
      omega
    have he_lt : e < t - 2 := by
      have hle : p ^ e ≤ t := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd t p)
      have hlt := lt_pow_sub_two_of_ge_five hp5 t ht3
      by_contra hge
      have h1 : p ^ (t - 2) ≤ p ^ e := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hge)
      omega
    refine ⟨((p ^ (t - 2 - e) : ℕ) : ℤ), d, hnd, ?_⟩
    have hsplit : t - 1 = e + 1 + (t - 2 - e) := by omega
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hnd (h0 ▸ dvd_zero p))
    have ht_eq : (t : ℚ) = (p : ℚ) ^ e * (d : ℚ) := by exact_mod_cast hd
    rw [ht_eq, hsplit, pow_add, pow_add, pow_one]
    push_cast
    field_simp [hp0, hd0]

/-! ### Block 4: Voronoi's congruence mod `p` -/

private lemma sum_mod_pow_eq {p a k : ℕ} (hp : 0 < p) (hcop : a.Coprime p) :
    ∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ k = ∑ j ∈ range p, (j : ℚ) ^ k := by
  refine Finset.sum_bij (fun j _ => (a * j) % p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    exact mem_range.mpr (Nat.mod_lt _ hp)
  · intro j₁ hj₁ j₂ hj₂ hEq
    have h1 : j₁ < p := mem_range.mp hj₁
    have h2 : j₂ < p := mem_range.mp hj₂
    have : NeZero p := ⟨hp.ne'⟩
    have hu : IsUnit (a : ZMod p) := (ZMod.isUnit_iff_coprime a p).mpr hcop
    have hz : ((a * j₁ : ℕ) : ZMod p) = ((a * j₂ : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hEq
    rw [Nat.cast_mul, Nat.cast_mul] at hz
    have hjz : (j₁ : ZMod p) = (j₂ : ZMod p) := hu.mul_left_cancel hz
    have hval := congrArg ZMod.val hjz
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  · intro r hr
    have hrp : r < p := mem_range.mp hr
    have : NeZero p := ⟨hp.ne'⟩
    have hu : IsUnit (a : ZMod p) := (ZMod.isUnit_iff_coprime a p).mpr hcop
    obtain ⟨u, hu_eq⟩ := hu
    let j : ℕ := ((u⁻¹ : (ZMod p)ˣ) * (r : ZMod p)).val
    refine ⟨j, mem_range.mpr (ZMod.val_lt _), ?_⟩
    have hz : ((a * j : ℕ) : ZMod p) = (r : ZMod p) := by
      simp only [Nat.cast_mul, j, ZMod.natCast_zmod_val, ← hu_eq]
      rw [← mul_assoc]
      have hmul : (u : ZMod p) * (u⁻¹ : (ZMod p)ˣ) = 1 := by
        exact_mod_cast Units.mul_inv u
      rw [hmul, one_mul]
    have hmod : a * j % p = r % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    rw [hmod, Nat.mod_eq_of_lt hrp]

private lemma choose_absorption_one {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    t * k.choose t = k * (k - 1).choose (t - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [mul_comm]
  simpa [Nat.succ_eq_add_one] using (Nat.add_one_mul_choose_eq k' t').symm

private lemma choose_absorption_two {k u : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u) (huk : u ≤ k) :
    u * (u + 1) * (k + 1).choose (k - u) = k * (k + 1) * (k - 1).choose (u - 1) := by
  have hsymm : (k + 1).choose (k - u) = (k + 1).choose (u + 1) := by
    rw [← Nat.choose_symm (by omega : k - u ≤ k + 1)]
    congr 1
    omega
  rw [hsymm]
  have h1 : (u + 1) * (k + 1).choose (u + 1) = (k + 1) * k.choose u :=
    choose_absorption_one (by omega) (by omega)
  have h2 : u * k.choose u = k * (k - 1).choose (u - 1) :=
    choose_absorption_one hk hu
  calc u * (u + 1) * (k + 1).choose (u + 1)
      = u * ((u + 1) * (k + 1).choose (u + 1)) := by ring
    _ = u * ((k + 1) * k.choose u) := by rw [h1]
    _ = (k + 1) * (u * k.choose u) := by ring
    _ = (k + 1) * (k * (k - 1).choose (u - 1)) := by rw [h2]
    _ = k * (k + 1) * (k - 1).choose (u - 1) := by ring

private lemma voronoi_mod_p {p a k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcop : a.Coprime p)
    (hk2 : 2 ≤ k) (hkeven : Even k) :
    IsPZero p (((a : ℚ) ^ k - 1) * (bernoulli k / (k : ℚ)) -
      ∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ)) := by
  have hp2 : p ≠ 2 := by omega
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk10 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Step 1: Binomial expansion of (a * j)^k = (r_j + p * q_j)^k summed over j ∈ range p
  have hbin_sum :
      ((a : ℚ) ^ k - 1) * (∑ j ∈ range p, (j : ℚ) ^ k) =
        (k : ℚ) * (p : ℚ) *
          (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ)) +
        ∑ t ∈ Icc 2 k, (k.choose t : ℚ) * (p : ℚ) ^ t *
          (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t) := by
    have hpow_j : ∀ j ∈ range p,
        ((a : ℚ) * (j : ℚ)) ^ k =
          (((a * j) % p : ℕ) : ℚ) ^ k +
          (k : ℚ) * (p : ℚ) * (((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ) +
          ∑ t ∈ Icc 2 k, (k.choose t : ℚ) * (p : ℚ) ^ t *
            (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t := by
      intro j _
      have hdiv : (a : ℚ) * (j : ℚ) =
          (((a * j) % p : ℕ) : ℚ) + (p : ℚ) * (((a * j) / p : ℕ) : ℚ) := by
        have hnat : a * j = (a * j) % p + p * ((a * j) / p) := by
          have := Nat.mod_add_div (a * j) p
          omega
        exact_mod_cast hnat
      rw [hdiv, add_comm (((a * j) % p : ℕ) : ℚ), add_pow]
      have hsplit : ∑ t ∈ range (k + 1),
            ((p : ℚ) * (((a * j) / p : ℕ) : ℚ)) ^ t *
              (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (k.choose t : ℚ) =
          (((a * j) % p : ℕ) : ℚ) ^ k +
          (k : ℚ) * (p : ℚ) * (((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ) +
          ∑ t ∈ Icc 2 k, ((p : ℚ) * (((a * j) / p : ℕ) : ℚ)) ^ t *
              (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (k.choose t : ℚ) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        rw [show k' + 2 + 1 = (k' + 1) + 2 by omega]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.sub_zero, Nat.cast_one, mul_one, pow_one, Nat.choose_one_right,
          Nat.choose_zero_right, pow_zero, one_mul]
        have hshift :
            ∑ t ∈ range (k' + 1),
              ((p : ℚ) * (((a * j) / p : ℕ) : ℚ)) ^ (t + 2) *
                (((a * j) % p : ℕ) : ℚ) ^ (k' + 2 - (t + 2)) * ((k' + 2).choose (t + 2) : ℚ) =
            ∑ t ∈ Icc 2 (k' + 2),
              ((p : ℚ) * (((a * j) / p : ℕ) : ℚ)) ^ t *
                (((a * j) % p : ℕ) : ℚ) ^ (k' + 2 - t) * ((k' + 2).choose t : ℚ) := by
          refine Finset.sum_bij (fun t _ => t + 2) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro t ht; simp only [mem_range, mem_Icc] at ht ⊢; omega
          · intro t₁ _ t₂ _ h; omega
          · intro b hb; simp only [mem_Icc] at hb; exact ⟨b - 2, mem_range.mpr (by omega), by omega⟩
        rw [hshift]
        have hsub1 : k' + 2 - 1 = k' + 1 := by omega
        rw [hsub1]
        ring
      rw [hsplit]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow]
      ring
    have hsum_all := Finset.sum_congr rfl hpow_j
    have hlhs : ∑ j ∈ range p, ((a : ℚ) * (j : ℚ)) ^ k =
        (a : ℚ) ^ k * ∑ j ∈ range p, (j : ℚ) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
    rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_mod_pow_eq hp.pos hcop] at hsum_all
    have hterm1 : ∑ j ∈ range p,
        (k : ℚ) * (p : ℚ) * (((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ) =
      (k : ℚ) * (p : ℚ) *
        ∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hterm2 : ∑ j ∈ range p, ∑ t ∈ Icc 2 k,
        (k.choose t : ℚ) * (p : ℚ) ^ t *
          (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t =
      ∑ t ∈ Icc 2 k, (k.choose t : ℚ) * (p : ℚ) ^ t *
        ∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hterm1, hterm2] at hsum_all
    linarith
  -- Step 2: Combine with Faulhaber's formula
  have hfaul := faulhaber_rat k p
  rw [Finset.sum_range_succ] at hfaul
  have htop : ((k + 1).choose k : ℚ) * bernoulli k * (p : ℚ) ^ (k + 1 - k) =
      ((k + 1 : ℕ) : ℚ) * bernoulli k * (p : ℚ) := by
    rw [Nat.choose_succ_self_right, show k + 1 - k = 1 by omega, pow_one]
  rw [htop] at hfaul
  -- Divide hfaul by (k + 1) * p to isolate (1 / p) * ∑ j^k
  have hS_eq : (∑ j ∈ range p, (j : ℚ) ^ k) / (p : ℚ) =
      bernoulli k + ∑ u ∈ Icc 1 k,
        (((k + 1).choose (k - u) : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) *
          bernoulli (k - u) * (p : ℚ) ^ u := by
    have hreindex :
        ∑ i ∈ range k, ((k + 1).choose i : ℚ) * bernoulli i * (p : ℚ) ^ (k + 1 - i) =
        ∑ u ∈ Icc 1 k, ((k + 1).choose (k - u) : ℚ) * bernoulli (k - u) * (p : ℚ) ^ (u + 1) := by
      refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_range] at hi₁ hi₂; omega
      · intro u hu; simp only [mem_Icc] at hu; exact ⟨k - u, mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have hhi : i < k := mem_range.mp hi
        rw [show k - (k - i) = i by omega, show k - i + 1 = k + 1 - i by omega]
    rw [hreindex] at hfaul
    have hdiv : ((k + 1 : ℕ) : ℚ) * ((∑ j ∈ range p, (j : ℚ) ^ k) / (p : ℚ)) =
        ((k + 1 : ℕ) : ℚ) * (bernoulli k + ∑ u ∈ Icc 1 k,
          (((k + 1).choose (k - u) : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) *
            bernoulli (k - u) * (p : ℚ) ^ u) := by
      rw [mul_add, Finset.mul_sum]
      have hterm_eq : ∀ u ∈ Icc 1 k,
          ((k + 1 : ℕ) : ℚ) * ((((k + 1).choose (k - u) : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) *
            bernoulli (k - u) * (p : ℚ) ^ u) =
          (((k + 1).choose (k - u) : ℕ) : ℚ) * bernoulli (k - u) * (p : ℚ) ^ (u + 1) / (p : ℚ) := by
        intro u _
        rw [pow_succ]
        field_simp [hk10, hp0]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div]
      have h1 : ((k + 1 : ℕ) : ℚ) * ((∑ j ∈ range p, (j : ℚ) ^ k) / (p : ℚ)) =
          (((k + 1 : ℕ) : ℚ) * (∑ j ∈ range p, (j : ℚ) ^ k)) / (p : ℚ) := by ring
      rw [h1, hfaul, add_div, mul_div_cancel_right₀ _ hp0, add_comm]
    exact mul_left_cancel₀ hk10 hdiv
  -- Step 3: Express the target difference as (RHS t ≥ 2 sum) - (a^k - 1) * (LHS u ≥ 1 sum)
  let Rsum : ℚ := ∑ t ∈ Icc 2 k,
    ((k - 1).choose (t - 1) : ℚ) * ((p : ℚ) ^ (t - 1) / (t : ℚ)) *
      (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t)
  let Lsum : ℚ := ∑ u ∈ Icc 1 k,
    ((k - 1).choose (u - 1) : ℚ) * ((p : ℚ) * bernoulli (k - u)) *
      ((p : ℚ) ^ (u - 1) / ((u * (u + 1) : ℕ) : ℚ))
  have hdiff_eq :
      ((a : ℚ) ^ k - 1) * (bernoulli k / (k : ℚ)) -
        ∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ) =
      Rsum - ((a : ℚ) ^ k - 1) * Lsum := by
    have hR : (∑ t ∈ Icc 2 k, (k.choose t : ℚ) * (p : ℚ) ^ t *
          (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t)) /
          ((k : ℚ) * (p : ℚ)) = Rsum := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : 1 ≤ t := by have := (mem_Icc.mp ht).1; omega
      have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have habs : (t : ℚ) * (k.choose t : ℚ) = (k : ℚ) * ((k - 1).choose (t - 1) : ℚ) := by
        exact_mod_cast choose_absorption_one (by omega) ht1
      have hcoef : (k.choose t : ℚ) / (k : ℚ) = ((k - 1).choose (t - 1) : ℚ) / (t : ℚ) := by
        field_simp [hk0, ht0]
        linarith
      have hpow : (p : ℚ) ^ t = (p : ℚ) * (p : ℚ) ^ (t - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ht1]
      calc (k.choose t : ℚ) * (p : ℚ) ^ t *
            (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t) /
            ((k : ℚ) * (p : ℚ))
          = ((k.choose t : ℚ) / (k : ℚ)) * ((p : ℚ) ^ t / (p : ℚ)) *
            (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t) := by
            ring
        _ = (((k - 1).choose (t - 1) : ℚ) / (t : ℚ)) * (p : ℚ) ^ (t - 1) *
            (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t) := by
            rw [hcoef, hpow, mul_div_cancel_left₀ _ hp0]
        _ = ((k - 1).choose (t - 1) : ℚ) * ((p : ℚ) ^ (t - 1) / (t : ℚ)) *
            (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t) := by
            ring
    have hL : (∑ u ∈ Icc 1 k,
          (((k + 1).choose (k - u) : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) *
            bernoulli (k - u) * (p : ℚ) ^ u) / (k : ℚ) = Lsum := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
      have huk : u ≤ k := (mem_Icc.mp hu).2
      have hu0 : ((u * (u + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have habs : ((u * (u + 1) : ℕ) : ℚ) * (((k + 1).choose (k - u) : ℕ) : ℚ) =
          (k : ℚ) * ((k + 1 : ℕ) : ℚ) * ((k - 1).choose (u - 1) : ℚ) := by
        exact_mod_cast choose_absorption_two (by omega) hu1 huk
      have hcoef : (((k + 1).choose (k - u) : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) / (k : ℚ) =
          ((k - 1).choose (u - 1) : ℚ) / ((u * (u + 1) : ℕ) : ℚ) := by
        field_simp [hk0, hk10, hu0]
        linarith
      have hpow : (p : ℚ) ^ u = (p : ℚ) * (p : ℚ) ^ (u - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hu1]
      calc (((k + 1).choose (k - u) : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) *
            bernoulli (k - u) * (p : ℚ) ^ u / (k : ℚ)
          = ((((k + 1).choose (k - u) : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) / (k : ℚ)) *
            bernoulli (k - u) * ((p : ℚ) * (p : ℚ) ^ (u - 1)) := by
            rw [← hpow]; ring
        _ = (((k - 1).choose (u - 1) : ℚ) / ((u * (u + 1) : ℕ) : ℚ)) *
            bernoulli (k - u) * ((p : ℚ) * (p : ℚ) ^ (u - 1)) := by
            rw [hcoef]
        _ = ((k - 1).choose (u - 1) : ℚ) * ((p : ℚ) * bernoulli (k - u)) *
            ((p : ℚ) ^ (u - 1) / ((u * (u + 1) : ℕ) : ℚ)) := by
            ring
    have hkp0 : (k : ℚ) * (p : ℚ) ≠ 0 := mul_ne_zero hk0 hp0
    have hdiv_bin := congrArg (fun x : ℚ => x / ((k : ℚ) * (p : ℚ))) hbin_sum
    rw [add_div, mul_div_cancel_left₀ _ hkp0, hR] at hdiv_bin
    have hlhs_rw : (((a : ℚ) ^ k - 1) * (∑ j ∈ range p, (j : ℚ) ^ k)) / ((k : ℚ) * (p : ℚ)) =
        ((a : ℚ) ^ k - 1) * (((∑ j ∈ range p, (j : ℚ) ^ k) / (p : ℚ)) / (k : ℚ)) := by
      ring
    rw [hlhs_rw, hS_eq, add_div, hL, mul_add] at hdiv_bin
    linarith
  rw [hdiff_eq]
  -- Step 4: Show both Rsum and (a^k - 1) * Lsum satisfy IsPZero p
  have hR_zero : IsPZero p Rsum := by
    refine isPZero_sum hp (Icc 2 k) _ fun t ht => ?_
    have ht2 : 2 ≤ t := (mem_Icc.mp ht).1
    have h1 : IsPInt p ((k - 1).choose (t - 1) : ℚ) := by
      exact_mod_cast isPInt_intCast hp (((k - 1).choose (t - 1) : ℕ) : ℤ)
    have h2 : IsPZero p ((p : ℚ) ^ (t - 1) / (t : ℚ)) := isPZero_pow_div_t hp hp5 ht2
    have h3 : IsPInt p (∑ j ∈ range p,
        (((a * j) % p : ℕ) : ℚ) ^ (k - t) * (((a * j) / p : ℕ) : ℚ) ^ t) := by
      refine isPInt_sum hp (range p) _ fun j _ => ?_
      exact_mod_cast isPInt_intCast hp
        ((((a * j) % p) ^ (k - t) * ((a * j) / p) ^ t : ℕ) : ℤ)
    exact isPZero_mul_right hp (isPZero_mul_left hp h1 h2) h3
  have hL_zero : IsPZero p Lsum := by
    refine isPZero_sum hp (Icc 1 k) _ fun u hu => ?_
    have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
    have huk : u ≤ k := (mem_Icc.mp hu).2
    by_cases hu_eq1 : u = 1
    · subst hu_eq1
      by_cases hk_eq2 : k = 2
      · subst hk_eq2
        simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.cast_one, one_mul, bernoulli_one,
          pow_zero, Nat.reduceAdd]
        refine ⟨-1, 4, ?_, by push_cast; ring⟩
        intro hd4
        have := Nat.le_of_dvd (by decide) hd4
        omega
      · have hodd_ku : Odd (k - 1) := by
          obtain ⟨m, rfl⟩ := hkeven
          exact ⟨m - 1, by omega⟩
        have hb0 : bernoulli (k - 1) = 0 := bernoulli_eq_zero_of_odd hodd_ku (by omega)
        rw [hb0, mul_zero, mul_zero, zero_mul]
        exact isPZero_zero hp
    · have hu2 : 2 ≤ u := by omega
      have h1 : IsPInt p ((k - 1).choose (u - 1) : ℚ) := by
        exact_mod_cast isPInt_intCast hp (((k - 1).choose (u - 1) : ℕ) : ℤ)
      have h2 : IsPInt p ((p : ℚ) * bernoulli (k - u)) := isPInt_mul_p_bernoulli hp hp2 (k - u)
      have h3 : IsPZero p ((p : ℚ) ^ (u - 1) / ((u * (u + 1) : ℕ) : ℚ)) :=
        isPZero_div_mul_succ hp hp5 hu2
      exact isPZero_mul_left hp (isPInt_mul hp h1 h2) h3
  have hak_int : IsPInt p ((a : ℚ) ^ k - 1) := by
    exact_mod_cast isPInt_intCast hp (((a ^ k : ℕ) : ℤ) - 1)
  exact isPZero_sub hp hR_zero (isPZero_mul_left hp hak_int hL_zero)

/-! ### Block 5: Primitive root and Kummer's congruence -/

private lemma exists_prim_root_not_dvd {p m : ℕ} (hp : p.Prime) (hm0 : 0 < m) (hm : m < p - 1) :
    ∃ a : ℕ, a.Coprime p ∧ 1 ≤ a ∧ ¬ (p ∣ (a ^ m - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let a : ℕ := (g : ZMod p).val
  have ha_cast : (a : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  have ha_ne0 : (a : ZMod p) ≠ 0 := by rw [ha_cast]; exact g.ne_zero
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    rw [this, Nat.cast_zero] at ha_ne0
    exact ha_ne0 rfl
  have hcop : a.Coprime p := (ZMod.isUnit_iff_coprime a p).mp (by rw [ha_cast]; exact g.isUnit)
  have hndvd : ¬ (p ∣ (a ^ m - 1)) := by
    intro hd
    have hpow1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha_pos
    have hmod : ((a ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one, ha_cast, sub_eq_zero] at hmod
    have hgm : g ^ m = 1 := Units.ext (by simpa using hmod)
    have hord_dvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hgm
    have hord_eq : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    rw [hord_eq] at hord_dvd
    have := Nat.le_of_dvd hm0 hord_dvd
    omega
  exact ⟨a, hcop, ha_pos, hndvd⟩

private lemma modEq_pow_of_modEq_pred {p x k m : ℕ} (hp : p.Prime) (hcop : x.Coprime p)
    (hkm : m ≤ k) (hdvd : (p - 1) ∣ (k - m)) :
    x ^ k ≡ x ^ m [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs⟩ := hdvd
  have hk_eq : k = m + (p - 1) * s := by omega
  rw [← ZMod.natCast_eq_natCast_iff, hk_eq, pow_add, pow_mul]
  push_cast
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h0
    have := Nat.dvd_gcd hd (dvd_refl p)
    rw [hcop] at this
    exact hp.not_dvd_one this
  rw [ZMod.pow_card_sub_one_eq_one hx0, one_pow, mul_one]

end KummerCongruence

theorem OMA.solution : OMA.R_oeis_a266214_R1_H2_R1.H1 := by
  intro n p hn hp hp2 hnot hbm
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have hp_eq3 : p = 3 := by omega
    subst hp_eq3
    exact hnot ⟨n, by omega⟩
  let k : ℕ := 2 * n
  let m : ℕ := k % (p - 1)
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp1_even : Even (p - 1) := by
    obtain ⟨t, ht⟩ := hp_odd
    exact ⟨t, by omega⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0))
  have hm_lt : m < p - 1 := Nat.mod_lt k (by omega)
  have hm_even : Even m := by
    obtain ⟨t, ht⟩ := hp1_even
    set q := k / (p - 1)
    have hdiv : (p - 1) * q + m = 2 * n := Nat.div_add_mod k (p - 1)
    have hpm : p - 1 = 2 * t := by omega
    rw [hpm] at hdiv
    have hmul : 2 * (t * q) + m = 2 * n := by linarith
    exact ⟨n - t * q, by omega⟩
  have hm2 : 2 ≤ m := by
    obtain ⟨t, ht⟩ := hm_even
    omega
  have hmk : m ≤ k := Nat.mod_le k (p - 1)
  have hdvd_km : (p - 1) ∣ (k - m) := by
    have hdiv := Nat.div_add_mod k (p - 1)
    exact ⟨k / (p - 1), by change (p - 1) * (k / (p - 1)) + m = k at hdiv; omega⟩
  have hnot_m : ¬ ((p - 1) ∣ m) := by
    intro hd
    have := Nat.le_of_dvd hm_pos hd
    omega
  obtain ⟨a, hcop, ha1, ha_ndvd⟩ := KummerCongruence.exists_prim_root_not_dvd hp hm_pos hm_lt
  have hvk := KummerCongruence.voronoi_mod_p hp hp5 hcop (by omega : 2 ≤ k) ⟨n, by omega⟩
  have hvm := KummerCongruence.voronoi_mod_p hp hp5 hcop hm2 hm_even
  -- The Voronoi sums for k and m agree mod p by Fermat's Little Theorem
  have hsum_eq : KummerCongruence.IsPZero p
      ((∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ)) -
       (∑ j ∈ range p, (((a * j) % p : ℕ) : ℚ) ^ (m - 1) * (((a * j) / p : ℕ) : ℚ))) := by
    rw [← Finset.sum_sub_distrib]
    refine KummerCongruence.isPZero_sum hp (range p) _ fun j hj => ?_
    by_cases hj0 : j = 0
    · subst hj0
      simp only [mul_zero, Nat.zero_mod, Nat.zero_div, Nat.cast_zero, mul_zero, sub_self]
      exact KummerCongruence.isPZero_zero hp
    · have hjp : j < p := mem_range.mp hj
      have hr_cop : ((a * j) % p).Coprime p := by
        have haj : (a * j).Coprime p :=
          hcop.mul_left (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr
            (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)))
        refine Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun hd => ?_)
        have hdiv : a * j = (a * j) % p + p * ((a * j) / p) := by
          have := Nat.mod_add_div (a * j) p
          omega
        have hpaj : p ∣ a * j := by
          rw [hdiv]
          exact dvd_add hd (dvd_mul_right p _)
        exact (hp.coprime_iff_not_dvd.mp haj.symm) hpaj
      have hpow_mod : ((a * j) % p) ^ (k - 1) ≡ ((a * j) % p) ^ (m - 1) [MOD p] :=
        KummerCongruence.modEq_pow_of_modEq_pred hp hr_cop (by omega) (by
          rw [show k - 1 - (m - 1) = k - m by omega]; exact hdvd_km)
      let zval : ℤ :=
        (((((a * j) % p) ^ (k - 1) : ℕ) : ℤ) - ((((a * j) % p) ^ (m - 1) : ℕ) : ℤ)) *
          (((a * j) / p : ℕ) : ℤ)
      have hz_dvd : (p : ℤ) ∣ zval := by
        apply dvd_mul_of_dvd_left
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          Int.cast_natCast, sub_eq_zero]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow_mod
      have hcast :
          ((((a * j) % p : ℕ) : ℚ) ^ (k - 1) * (((a * j) / p : ℕ) : ℚ) -
           (((a * j) % p : ℕ) : ℚ) ^ (m - 1) * (((a * j) / p : ℕ) : ℚ)) = (zval : ℚ) := by
        dsimp only [zval]
        rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
          Nat.cast_pow, Nat.cast_pow]
        ring
      rw [hcast]
      exact KummerCongruence.isPZero_intCast hp hz_dvd
  -- Combine Voronoi congruences for k and m
  have hcomb : KummerCongruence.IsPZero p
      (((a : ℚ) ^ k - 1) * (bernoulli k / (k : ℚ)) -
       ((a : ℚ) ^ m - 1) * (bernoulli m / (m : ℚ))) := by
    have h1 := KummerCongruence.isPZero_add hp (KummerCongruence.isPZero_sub hp hvk hvm) hsum_eq
    convert h1 using 1
    ring
  -- Also a^k ≡ a^m (mod p), and B_m / m is p-integral
  have hBm_int : KummerCongruence.IsPInt p (bernoulli m / (m : ℚ)) := by
    obtain ⟨t, ht⟩ := hm_even
    have hm_eq : m = 2 * t := by omega
    have hB : KummerCongruence.IsPInt p (bernoulli m) := by
      rw [hm_eq]
      exact KummerCongruence.isPInt_bernoulli_of_not_pred_dvd hp (by rwa [← hm_eq])
    obtain ⟨x, y, hy, hBx⟩ := hB
    have hnm : ¬ (p ∣ m) := fun hd => by have := Nat.le_of_dvd hm_pos hd; omega
    refine ⟨x, y * m, fun hd => (hp.dvd_mul.mp hd).elim hy hnm, ?_⟩
    rw [hBx]
    push_cast
    ring
  have hakm_zero : KummerCongruence.IsPZero p (((a : ℚ) ^ k - 1) - ((a : ℚ) ^ m - 1)) := by
    have hpow_mod : a ^ k ≡ a ^ m [MOD p] :=
      KummerCongruence.modEq_pow_of_modEq_pred hp hcop hmk hdvd_km
    let dval : ℤ := ((a ^ k : ℕ) : ℤ) - ((a ^ m : ℕ) : ℤ)
    have hz_dvd : (p : ℤ) ∣ dval := by
      dsimp only [dval]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        Int.cast_natCast, sub_eq_zero]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow_mod
    have hcast : ((a : ℚ) ^ k - 1) - ((a : ℚ) ^ m - 1) = (dval : ℚ) := by
      dsimp only [dval]
      push_cast
      ring
    rw [hcast]
    exact KummerCongruence.isPZero_intCast hp hz_dvd
  have hmul_diff : KummerCongruence.IsPZero p
      (((a ^ k - 1 : ℕ) : ℚ) * (bernoulli k / (k : ℚ) - bernoulli m / (m : ℚ))) := by
    have h1 := KummerCongruence.isPZero_sub hp hcomb
      (KummerCongruence.isPZero_mul_right hp hakm_zero hBm_int)
    have hpow1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
    convert h1 using 1
    rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one]
    ring
  have hak_ndvd : ¬ (p ∣ (a ^ k - 1)) := by
    intro hd
    have hpow_mod : a ^ k ≡ a ^ m [MOD p] :=
      KummerCongruence.modEq_pow_of_modEq_pred hp hcop hmk hdvd_km
    have h1k : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
    have h1m : 1 ≤ a ^ m := Nat.one_le_pow m a ha1
    have hmod_z : ((a ^ k - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub h1k, Nat.cast_one, sub_eq_zero] at hmod_z
    have hmod_m : ((a ^ m : ℕ) : ZMod p) = 1 := by
      rw [← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow_mod, hmod_z]
    have hm0 : ((a ^ m - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub h1m, Nat.cast_one, hmod_m, sub_self]
    exact ha_ndvd ((ZMod.natCast_eq_zero_iff _ _).mp hm0)
  -- Kummer's congruence: B_k / k ≡ B_m / m (mod p)!
  have hkummer : KummerCongruence.IsPZero p (bernoulli k / (k : ℚ) - bernoulli m / (m : ℚ)) :=
    KummerCongruence.isPZero_cancel_nat_mul hp hak_ndvd hmul_diff
  -- Derive contradiction if p ∣ (bernoulli k / k).num.natAbs
  intro hpk
  have hBk_int : KummerCongruence.IsPInt p (bernoulli k / (k : ℚ)) := by
    have h1 := KummerCongruence.isPInt_add hp (KummerCongruence.isPInt_of_isPZero hkummer) hBm_int
    simpa only [sub_add_cancel] using h1
  have hBk_zero : KummerCongruence.IsPZero p (bernoulli k / (k : ℚ)) :=
    KummerCongruence.isPZero_of_isPInt_of_dvd_num hp hBk_int (by simpa [k] using hpk)
  have hBm_zero : KummerCongruence.IsPZero p (bernoulli m / (m : ℚ)) := by
    have h1 := KummerCongruence.isPZero_sub hp hBk_zero hkummer
    simpa only [sub_sub_cancel] using h1
  have hBm_pure : KummerCongruence.IsPZero p (bernoulli m) := by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have h1 := KummerCongruence.isPZero_mul_left hp
      (by exact_mod_cast KummerCongruence.isPInt_intCast hp (m : ℤ)) hBm_zero
    rwa [mul_div_cancel₀ _ hm0] at h1
  exact hbm (KummerCongruence.dvd_num_of_isPZero hp hBm_pure)
