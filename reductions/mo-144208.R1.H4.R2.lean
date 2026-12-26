import OMAReductions.R_mo_144208_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Separate the outer exponents two and three from the remaining range.
The residual hypothesis includes size bounds and congruences at endpoint primes. -/

open Finset

namespace OMA.R_mo_144208_R1_H4_R2

private abbrev P (e n : ℕ) : ℕ := ∑ k ∈ range (n + 1), k ^ e

lemma target_sum {e : ℕ} (he : 0 < e) (n : ℕ) :
    (∑ k ∈ Icc 1 n, k ^ e) = P e n := by
  unfold P
  rw [Nat.range_succ_eq_Icc_zero]
  have hs : insert 0 (Icc 1 n) = Icc 0 n := by
    ext k
    simp
    omega
  rw [← hs, sum_insert (by simp), zero_pow (by omega : e ≠ 0), zero_add]

lemma P_succ (e n : ℕ) : P e (n + 1) = P e n + (n + 1) ^ e := by
  unfold P
  rw [sum_range_succ]

lemma twice_linear (n : ℕ) : 2 * P 1 n = n * (n + 1) := by
  unfold P
  simpa [pow_one, mul_comm] using sum_range_id_mul_two (n + 1)

lemma lt_power {n e f : ℕ} (hn : 2 ≤ n) (he : 0 < e) (hef : e < f) : P e n < P f n := by
  unfold P
  refine sum_lt_sum (fun k hk => ?_) ⟨2, mem_range.mpr (by omega), ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp [zero_pow he.ne', zero_pow (by omega : f ≠ 0)]
    · exact Nat.pow_le_pow_right hk' hef.le
  · exact Nat.pow_lt_pow_right (by decide) hef

private abbrev F (e N : ℕ) : ℤ := ∑ k ∈ range N, (k : ℤ) ^ e

lemma cast_P (e n : ℕ) : (P e n : ℤ) = F e (n + 1) := by
  simp [P, F]

private lemma F_succ (e N : ℕ) : F e (N + 1) = F e N + (N : ℤ) ^ e := by
  unfold F
  rw [sum_range_succ]

lemma sum_mod {m : ℤ} {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma pow_linear (x y : ℤ) (e : ℕ) :
    (x + y) ^ (e + 1) ≡ x ^ (e + 1) + (e + 1 : ℕ) * x ^ e * y [ZMOD y ^ 2] := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ (x + y) (e + 1)]
    refine (ih.mul (Int.ModEq.refl (x + y))).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((e + 1 : ℕ) : ℤ) * x ^ e, ?_⟩
    push_cast
    rw [pow_succ x e, pow_succ x (e + 1)]
    ring

private lemma base_sum_mod_two (e : ℕ) (he : 0 < e) (m : ℕ) :
    F e (2 * m) ≡ (m : ℤ) [ZMOD 2] := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, F_succ, F_succ, Nat.cast_succ]
    have hz : ((2 * m : ℕ) : ℤ) ≡ 0 [ZMOD 2] := by
      apply Int.modEq_zero_iff_dvd.mpr
      exact ⟨m, by push_cast; ring⟩
    have ho : ((2 * m + 1 : ℕ) : ℤ) ≡ 1 [ZMOD 2] := by
      simpa using hz.add_right 1
    simpa [zero_pow (by omega : e ≠ 0)] using (ih.add (hz.pow e)).add (ho.pow e)

private lemma shift_even (e : ℕ) (he : 0 < e) (heven : Even e) (x y m : ℤ)
    (hm : m ∣ y) (hm2 : 2 ∣ y) :
    (x + y) ^ e ≡ x ^ e [ZMOD 2 * m] := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  obtain ⟨r, hr⟩ := hm
  obtain ⟨s, hs⟩ := hm2
  obtain ⟨k, hk⟩ := heven
  have hmod : 2 * m ∣ y ^ 2 := ⟨r * s, by
    calc y ^ 2 = (m * r) * (2 * s) := by rw [← hr, ← hs, pow_two]
       _ = _ := by ring⟩
  refine ((pow_linear x y d).of_dvd hmod).trans ?_
  apply Int.add_modEq_left_iff.mpr
  refine ⟨(k : ℤ) * x ^ d * r, ?_⟩
  rw [hr, hk]
  push_cast
  ring

lemma even_sum_mod (e : ℕ) (he : 0 < e) (heven : Even e) (m t : ℕ) :
    F e (2 ^ (t + 1) * m) ≡ (2 : ℤ) ^ t * m [ZMOD 2 ^ (t + 1)] := by
  induction t with
  | zero => simpa using base_sum_mod_two e he m
  | succ t ih =>
    let N := 2 ^ (t + 1) * m
    have hsum : F e (N + N) ≡ 2 * F e N [ZMOD 2 * 2 ^ (t + 1)] := by
      unfold F
      rw [sum_range_add, two_mul (∑ k ∈ range N, (k : ℤ) ^ e)]
      apply (Int.ModEq.refl _).add
      apply sum_mod
      intro k hk
      push_cast
      rw [add_comm (N : ℤ) (k : ℤ)]
      apply shift_even e he heven
      · exact ⟨m, by simp [N]⟩
      · refine ⟨((2 : ℤ) ^ t * m), ?_⟩
        simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        ring
    rw [show 2 ^ (t + 1 + 1) * m = N + N by simp only [N, pow_succ']; ring,
      show (2 : ℤ) ^ (t + 1 + 1) = 2 * 2 ^ (t + 1) by rw [pow_succ']]
    exact hsum.trans (by simpa only [N, pow_succ' (2 : ℤ) t, mul_assoc] using ih.mul_left' (c := 2))


lemma endpoint (e N : ℕ) (M : ℤ) (hM : M ∣ (N : ℤ) ^ e) :
    F e (N + 1) ≡ F e N [ZMOD M] := by
  rw [F_succ]
  exact Int.add_modEq_left_iff.mpr hM

private lemma reflect_odd (d N : ℕ) (hd : Even d) :
    2 * F (d + 1) (N + 1) ≡ (d + 1 : ℕ) * (N : ℤ) * F d (N + 1)
      [ZMOD (N : ℤ) ^ 2] := by
  have href :
      (∑ k ∈ range (N + 1), ((N : ℤ) - k) ^ (d + 1)) = F (d + 1) (N + 1) := by
    unfold F
    rw [← sum_range_reflect (fun k : ℕ => (k : ℤ) ^ (d + 1)) (N + 1)]
    apply sum_congr rfl
    intro k hk
    rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hk))]
  have ho : Odd (d + 1) := hd.add_one
  have hleft : 2 * F (d + 1) (N + 1) =
      ∑ k ∈ range (N + 1), ((k : ℤ) ^ (d + 1) + ((N : ℤ) - k) ^ (d + 1)) := by
    rw [sum_add_distrib, href, ← F, two_mul]
  rw [hleft, F, mul_sum]
  apply sum_mod
  intro k hk
  have h := pow_linear (-(k : ℤ)) (N : ℤ) d
  rw [ho.neg_pow, hd.neg_pow] at h
  convert h.add_left ((k : ℤ) ^ (d + 1)) using 1 <;> ring

lemma odd_sum_mod (d : ℕ) (hd : 0 < d) (heven : Even d) (m t : ℕ) :
    F (d + 1) (2 ^ (t + 1) * m + 1) ≡
      (2 : ℤ) ^ (2 * t) * ((d + 1 : ℕ) * (m : ℤ) ^ 2) [ZMOD 2 ^ (2 * t + 1)] := by
  let N : ℕ := 2 ^ (t + 1) * m
  have hN : (N : ℤ) = 2 ^ (t + 1) * (m : ℤ) := by simp [N]
  have hp : (2 : ℤ) ^ (2 * t + 1) * 2 = (2 ^ (t + 1)) ^ 2 := by
    rw [← pow_succ, ← pow_mul]
    congr 1
    omega
  have hsq : (2 : ℤ) ^ (2 * t + 1) * 2 ∣ (N : ℤ) ^ 2 := by
    rw [hp, hN, mul_pow]
    exact dvd_mul_right _ _
  have hdvd : (2 : ℤ) ^ (t + 1) ∣ (N : ℤ) ^ d :=
    (show (2 : ℤ) ^ (t + 1) ∣ (N : ℤ) by rw [hN]; exact dvd_mul_right _ _).trans
      (dvd_pow_self _ (by omega))
  have hE := (endpoint d N (2 ^ (t + 1)) hdvd).trans (even_sum_mod d hd heven m t)
  have hE' := hE.mul_left' (c := ((d + 1 : ℕ) : ℤ) * (N : ℤ))
  rw [hN] at hE'
  have hmod : (2 : ℤ) ^ (2 * t + 1) * 2 ∣ (((d + 1 : ℕ) : ℤ) *
      (2 ^ (t + 1) * (m : ℤ))) * 2 ^ (t + 1) := by
    rw [hp, pow_two]
    exact ⟨((d + 1 : ℕ) : ℤ) * m, by ring⟩
  have h := ((reflect_odd d N heven).of_dvd hsq).trans (hE'.of_dvd hmod)
  have hr : ((d + 1 : ℕ) : ℤ) * (2 ^ (t + 1) * (m : ℤ)) *
      (2 ^ t * (m : ℤ)) = 2 * (2 ^ (2 * t) * (((d + 1 : ℕ) : ℤ) * (m : ℤ) ^ 2)) := by
    rw [pow_succ, show 2 * t = t + t by omega, pow_add (2 : ℤ) t t]
    ring
  rw [hr, mul_comm (2 ^ (2 * t + 1) : ℤ) 2] at h
  exact h.mul_left_cancel' (by decide)

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma val_two_of_congr {x r t : ℕ} (hx : x ≠ 0) (hr : Odd r)
    (h : (x : ℤ) ≡ (2 : ℤ) ^ t * (r : ℤ) [ZMOD 2 ^ (t + 1)]) :
    padicValNat 2 x = t := by
  have hn : ¬ 2 ∣ r := by
    obtain ⟨k, hk⟩ := hr
    omega
  have hr0 : r ≠ 0 := by
    intro hz
    exact hn (hz ▸ dvd_zero 2)
  have hv : padicValNat 2 (2 ^ t * r) = t := by
    rw [padicValNat.mul (by positivity) hr0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hn, add_zero]
  have hlow := (h.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ t))).dvd_iff
  have hhigh := h.dvd_iff
  replace hlow : (2 : ℕ) ^ t ∣ x ↔ (2 : ℕ) ^ t ∣ 2 ^ t * r := by exact_mod_cast hlow
  replace hhigh : (2 : ℕ) ^ (t + 1) ∣ x ↔ (2 : ℕ) ^ (t + 1) ∣ 2 ^ t * r := by exact_mod_cast hhigh
  rw [padicValNat_dvd_iff_le hx, padicValNat_dvd_iff_le (by positivity), hv] at hlow hhigh
  omega

lemma P_pos (e n : ℕ) (hn : 1 ≤ n) : 0 < P e n := by
  unfold P
  have h := single_le_sum (f := fun k : ℕ => k ^ e) (s := range (n + 1))
    (fun _ _ => Nat.zero_le _) (a := 1) (mem_range.mpr (by omega))
  simp only [one_pow] at h
  omega

private lemma choose_endpoint (n : ℕ) (hn : 5 ≤ n) (hres : n % 4 = 0 ∨ n % 4 = 3) :
    ∃ t m N : ℕ, 0 < t ∧ Odd m ∧ N = 2 ^ (t + 1) * m ∧ (N = n ∨ N = n + 1) := by
  let N := if n % 4 = 0 then n else n + 1
  have hN : N = n ∨ N = n + 1 := by simp only [N]; split <;> omega
  have hfour : 2 ^ 2 ∣ N := by
    norm_num
    simp only [N]
    split <;> omega
  have hN0 : N ≠ 0 := by omega
  let v := padicValNat 2 N
  have hv : 2 ≤ v := (padicValNat_dvd_iff_le hN0).mp hfour
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := 2) (n := N)
  have hodd : Odd m := by
    apply Nat.odd_iff.mpr
    have hn2 : ¬ 2 ∣ m := by
      intro h
      obtain ⟨r, hr⟩ := h
      apply pow_succ_padicValNat_not_dvd (p := 2) hN0
      refine ⟨r, ?_⟩
      calc N = 2 ^ padicValNat 2 N * m := hm
        _ = 2 ^ (padicValNat 2 N + 1) * r := by rw [hr, pow_succ, mul_assoc]
    omega
  exact ⟨v - 1, m, N, by omega, hodd, by rwa [show v - 1 + 1 = v by omega], hN⟩

private lemma F_to_P {q n N : ℕ} {M r : ℤ} (hN : N = n ∨ N = n + 1)
    (hdiv : M ∣ (N : ℤ) ^ q) (h : F q N ≡ r [ZMOD M]) :
    (P q n : ℤ) ≡ r [ZMOD M] := by
  rw [cast_P]
  rcases hN with hN | hN
  · rw [← hN]
    exact (endpoint q N M hdiv).trans h
  · rwa [← hN]

private lemma valuations (n t m N q : ℕ) (hn : 5 ≤ n) (hm : Odd m)
    (hN : N = 2 ^ (t + 1) * m) (hpair : N = n ∨ N = n + 1) (hq : 0 < q) :
    padicValNat 2 (P q n) = if q = 1 ∨ Even q then t else 2 * t := by
  have hp : P q n ≠ 0 := (P_pos q n (by omega)).ne'
  have hcast : (N : ℤ) = (2 : ℤ) ^ (t + 1) * m := by exact_mod_cast hN
  have hdvd : (2 : ℤ) ^ (t + 1) ∣ (N : ℤ) ^ q :=
    (show (2 : ℤ) ^ (t + 1) ∣ (N : ℤ) by rw [hcast]; exact dvd_mul_right _ _).trans
      (dvd_pow_self _ hq.ne')
  by_cases hq1 : q = 1
  · subst q
    simp only [true_or, if_true]
    let R := if N = n then n + 1 else n
    have hprod : n * (n + 1) = N * R := by
      simp only [R]
      split <;> rcases hpair with hp | hp <;> (first | omega | simp [hp, mul_comm])
    have hR : Odd R := by
      have heN : 2 ∣ N := by
        rw [hN, pow_succ']
        exact ⟨2 ^ t * m, by ring⟩
      apply Nat.odd_iff.mpr
      simp only [R]
      split <;> omega
    have hz : P 1 n = 2 ^ t * (m * R) := by
      have h := twice_linear n
      rw [hprod, hN, pow_succ'] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by simpa only [mul_assoc] using h)
    have hod := hm.mul hR
    have hno : ¬ 2 ∣ m * R := by
      obtain ⟨k, hk⟩ := hod
      omega
    have hne : m * R ≠ 0 := fun h => hno (h ▸ dvd_zero 2)
    rw [hz, padicValNat.mul (by positivity) hne, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hno, add_zero]
  · by_cases hqe : Even q
    · simp only [hq1, hqe, or_true, if_true]
      have h := even_sum_mod q hq hqe m t
      rw [← hN] at h
      exact val_two_of_congr hp hm (F_to_P hpair hdvd h)
    · simp only [hq1, hqe, or_false, if_false]
      obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
      have hd : 0 < d := by omega
      have he : Even d := by
        obtain ⟨k, hk⟩ : Odd (d + 1) := Nat.not_even_iff_odd.mp hqe
        exact ⟨k, by omega⟩
      have hodd := odd_sum_mod d hd he m t
      rw [← hN] at hodd
      have hh : (2 : ℤ) ^ (2 * t + 1) ∣ (N : ℤ) ^ (d + 1) := by
        have hmod : (2 : ℤ) ^ (2 * t + 1) ∣ (N : ℤ) ^ 2 := by
          rw [hcast, mul_pow, ← pow_mul]
          exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
        exact hmod.trans (pow_dvd_pow _ (by omega))
      have hc := (endpoint (d + 1) N _ hh).symm.trans hodd
      have hc' := F_to_P hpair hh hc
      have hr : Odd ((d + 1) * m ^ 2) := (Nat.not_even_iff_odd.mp hqe).mul hm.pow
      exact val_two_of_congr hp hr (by simpa using hc')

private lemma peak_bound {a n : ℕ} (ha : 0 < a) (hn : 2 ≤ n) : P a n < n ^ (a + 1) := by
  rw [← target_sum ha n]
  calc
    (∑ k ∈ Icc 1 n, k ^ a) < ∑ _k ∈ Icc 1 n, n ^ a := by
      refine sum_lt_sum (fun k hk => Nat.pow_le_pow_left (mem_Icc.mp hk).2 _) ?_
      exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩,
        Nat.pow_lt_pow_left (by omega) (by omega)⟩
    _ = n ^ (a + 1) := by simp [pow_succ, mul_comm]

private lemma b_two_of_residue {a b c n : ℕ} (ha : 0 < a) (hb : 2 ≤ b)
    (hc : a * b < c) (hn : 5 ≤ n) (hr : n % 4 = 0 ∨ n % 4 = 3)
    (h : P a n ^ b = P c n) : b = 2 := by
  obtain ⟨t, m, N, ht, hm, hN, hpair⟩ := choose_endpoint n hn hr
  have hval := congrArg (padicValNat 2) h
  rw [padicValNat.pow, valuations n t m N a hn hm hN hpair ha,
    valuations n t m N c hn hm hN hpair (by omega)] at hval
  by_contra hne
  have hb3 : 3 ≤ b := by omega
  have hm1 := Nat.mul_le_mul_right t hb3
  have hm2 := Nat.mul_le_mul_right (2 * t) hb3
  split at hval <;> split at hval <;> nlinarith only [hval, ht, hm1, hm2]


private lemma power_increment (x y b : ℕ) :
    (x + y) ^ (b + 1) ≤ x ^ (b + 1) + y * (2 * x + y) ^ b ∧
    (0 < x → 0 < y → 2 ≤ b →
      (x + y) ^ (b + 1) < x ^ (b + 1) + y * (2 * x + y) ^ b) := by
  induction b with
  | zero => exact ⟨by simp, by omega⟩
  | succ b ih =>
    have hmono : x ^ b ≤ (2 * x + y) ^ b := Nat.pow_le_pow_left (by omega) _
    have hA := Nat.mul_le_mul_right (x + y) ih.1
    have hB := Nat.mul_le_mul_right (x * y) hmono
    constructor
    · simp only [pow_succ] at hA ⊢
      nlinarith only [hA, hB]
    · intro hx hy hb
      have hlt : x ^ b < (2 * x + y) ^ b := Nat.pow_lt_pow_left (by omega) (by omega)
      have hB' := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hx hy)
      simp only [pow_succ] at hA ⊢
      nlinarith only [hA, hB']

private lemma prefix_coef (a n : ℕ) (ha : 0 < a) :
    2 * P a n + (n + 1) ^ a ≤ (n + 1) ^ (a + 1) := by
  have hsum : P a n ≤ P 1 n * (n + 1) ^ (a - 1) := by
    rw [P, P, sum_mul]
    apply sum_le_sum
    intro k hk
    rw [pow_one]
    calc
      k ^ a = k * k ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
      _ ≤ k * (n + 1) ^ (a - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt (mem_range.mp hk)) _)
  have hh := Nat.mul_le_mul_left 2 hsum
  have hcoef : 2 * P a n ≤ n * (n + 1) ^ a := by
    rwa [← mul_assoc, twice_linear, mul_right_comm, mul_assoc, ← pow_succ,
      show a - 1 + 1 = a by omega] at hh
  rw [pow_succ]
  nlinarith only [hcoef]

private lemma upper_power_sum (a b n : ℕ) (ha : 0 < a) :
    P a n ^ (b + 1) ≤ P (a + (a + 1) * b) n ∧
      (2 ≤ b → 2 ≤ n → P a n ^ (b + 1) < P (a + (a + 1) * b) n) := by
  induction n with
  | zero =>
    have hpos : a + (a + 1) * b ≠ 0 := by omega
    exact ⟨by simp [P, zero_pow ha.ne', zero_pow hpos], by omega⟩
  | succ n ih =>
    have hcoef := prefix_coef a n ha
    have hstep := power_increment (P a n) ((n + 1) ^ a) b
    have hmono :
        (n + 1) ^ a * (2 * P a n + (n + 1) ^ a) ^ b ≤
          (n + 1) ^ (a + (a + 1) * b) := by
      rw [pow_add, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcoef b)
    rw [P_succ, P_succ]
    constructor
    · omega
    · intro hb hn
      have hlt := hstep.2 (P_pos _ _ (by omega)) (pow_pos (by omega) _) hb
      omega

private lemma sharper_band {a b c n : ℕ} (ha : 0 < a) (hb : 3 ≤ b) (hn : 2 ≤ n)
    (h : P a n ^ b = P c n) : c + 1 < (a + 1) * b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
  have hlt := (upper_power_sum a d n ha).2 (by omega) hn
  have ht : c < a + (a + 1) * d := by
    by_contra hle
    have hz : P (a + (a + 1) * d) n ≤ P c n := by
      rcases (show a + (a + 1) * d = c ∨ a + (a + 1) * d < c by omega) with he | he
      · rw [he]
      · exact (lt_power hn (by omega) he).le
    omega
  rw [Nat.mul_succ]
  omega


private lemma lower_power_sum (a n : ℕ) : n ^ (a + 1) ≤ (a + 1) * P a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := geom_sum₂_mul_add (1 : ℕ) n (a + 1)
    have hs : (∑ i ∈ range (a + 1), (1 + n) ^ i * n ^ (a + 1 - 1 - i)) ≤
        (a + 1) * (n + 1) ^ a := by
      calc
        _ ≤ ∑ _i ∈ range (a + 1), (n + 1) ^ a := by
          apply sum_le_sum
          intro i hi
          have hia : i ≤ a := by simpa using Nat.le_of_lt_succ (mem_range.mp hi)
          rw [add_comm 1 n, Nat.add_sub_cancel]
          calc
            (n + 1) ^ i * n ^ (a - i) ≤ (n + 1) ^ i * (n + 1) ^ (a - i) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)
            _ = (n + 1) ^ a := by rw [← pow_add, Nat.add_sub_of_le hia]
        _ = _ := by simp
    rw [P_succ, Nat.mul_add]
    simp only [mul_one, add_comm 1 n] at hd hs
    omega

private lemma n_bound {a b c n : ℕ} (hc : 0 < c) (hn : 2 ≤ n)
    (hband : c + 1 < (a + 1) * b) (h : P a n ^ b = P c n) :
    n < (a + 1) ^ b := by
  have hl := Nat.pow_le_pow_left (lower_power_sum a n) b
  rw [← pow_mul, mul_pow, h] at hl
  have hu := peak_bound hc hn
  have hdvd : n ^ (c + 2) ≤ n ^ ((a + 1) * b) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  by_contra hle
  have hle' : (a + 1) ^ b ≤ n := by omega
  have hh := calc
    n ^ (c + 2) ≤ n ^ ((a + 1) * b) := hdvd
    _ ≤ (a + 1) ^ b * P c n := hl
    _ ≤ n * P c n := Nat.mul_le_mul_right _ hle'
    _ < n * n ^ (c + 1) := Nat.mul_lt_mul_of_pos_left hu (by omega)
    _ = n ^ (c + 2) := (pow_succ' _ _).symm
  exact (lt_irrefl _) hh


private lemma prime_block (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    (∑ k ∈ range p, (k : ZMod p) ^ e) = if (p - 1) ∣ e then -1 else 0 := by
  have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
  have hset : insert 0 (Ico 1 p) = range p := by
    ext k
    simp only [mem_insert, mem_Ico, mem_range]
    omega
  rw [← hset, sum_insert (by simp), Nat.cast_zero, zero_pow he.ne', zero_add]
  -- Match the range with the units as in Mathlib’s Bernoulli proof.
  have hbij : (∑ k ∈ Ico 1 p, (k : ZMod p) ^ e) =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e := by
    classical
    refine sum_bij' (fun k hk => Units.mk0 (k : ZMod p) ?_) (fun u _ => (u : ZMod p).val)
      (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · intro h
      exact (not_le_of_gt (mem_Ico.mp hk).2)
        (Nat.le_of_dvd (mem_Ico.mp hk).1 ((ZMod.natCast_eq_zero_iff k p).mp h))
    · intro u hu
      exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr u.ne_zero), ZMod.val_lt _⟩
    · intro k hk
      simp [ZMod.val_cast_of_lt (mem_Ico.mp hk).2]
    · intro u hu
      exact Units.ext (ZMod.natCast_zmod_val _)
    · intros
      rfl
  rw [hbij, FiniteField.sum_pow_units, ZMod.card]

private lemma prime_multiple_sum (p e m : ℕ) [Fact p.Prime] (he : 0 < e) :
    (∑ k ∈ range (p * m), (k : ZMod p) ^ e) =
      (m : ZMod p) * (if (p - 1) ∣ e then -1 else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      prime_block p e he, add_mul, Nat.cast_one, one_mul, add_comm]

private lemma prime_residue (p e m n : ℕ) [Fact p.Prime] (he : 0 < e)
    (hn : p * m = n ∨ p * m = n + 1) :
    (P e n : ZMod p) = if (p - 1) ∣ e then -(m : ZMod p) else 0 := by
  have h := prime_multiple_sum p e m he
  change (∑ k ∈ range (p * m), (k : ZMod p) ^ e) =
    (m : ZMod p) * (if (p - 1) ∣ e then -1 else 0) at h
  simp only [P, Nat.cast_sum, Nat.cast_pow]
  rcases hn with hn | hn
  · rw [← hn, sum_range_succ, h]
    simp [Nat.cast_mul, zero_pow he.ne']
  · rw [← hn, h]
    split <;> simp_all

private lemma prime_screen {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : P a n ^ b = P c n) (p m : ℕ) (hp : p.Prime) (hm : ¬p ∣ m)
    (hn : p * m = n ∨ p * m = n + 1) :
    ((p - 1) ∣ a ↔ (p - 1) ∣ c) ∧ ((p - 1) ∣ a → (-(m : ZMod p)) ^ (b - 1) = 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hm0 : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp hm
  have h := congrArg (fun x : ℕ => (x : ZMod p)) heq
  simp only [Nat.cast_pow, prime_residue p a m n ha hn, prime_residue p c m n hc hn] at h
  by_cases hd : (p - 1) ∣ a <;> by_cases hd' : (p - 1) ∣ c <;>
    simp [hd, hd', zero_pow hb.ne', hm0] at h ⊢
  have hb' : b - 1 + 1 = b := by omega
  rw [← hb', pow_succ] at h
  exact (mul_right_cancel₀ (neg_ne_zero.mpr hm0)) (by simpa using h)


/-- Uniqueness when the outer exponent is two. -/
def H1 : Prop :=
  ∀ a c n : ℕ, 0 < a → a * 2 < c → 5 ≤ n →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 2 = ∑ k ∈ Finset.Icc 1 n, k ^ c →
    a = 1 ∧ c = 3

/-- The case when the outer exponent is three, with the resulting size bounds. -/
def H2 : Prop :=
  ∀ a n : ℕ, 0 < a → 5 ≤ n → n < (a + 1) ^ 3 → (n % 4 = 1 ∨ n % 4 = 2) →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 ≠ ∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1)

/-- The remaining case with size bounds and the congruences at primes occurring once
in either endpoint. -/
def H3 : Prop :=
  ∀ a b c n : ℕ, 0 < a → 4 ≤ b → a * b < c → c + 1 < (a + 1) * b →
    5 ≤ n → n < (a + 1) ^ b → (n % 4 = 1 ∨ n % 4 = 2) →
    (∀ p m : ℕ, p.Prime → ¬ p ∣ m → (p * m = n ∨ p * m = n + 1) →
      ((p - 1) ∣ a ↔ (p - 1) ∣ c) ∧
      ((p - 1) ∣ a → (-(m : ZMod p)) ^ (b - 1) = 1)) →
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c → False

theorem main : H1 → H2 → H3 → OMA.R_mo_144208_R1.H4 := by
  intro h1 h2 h3 a b c n ha hb hc hn heq
  have hcpos : 0 < c := by omega
  have heq' := heq
  rw [target_sum ha n, target_sum hcpos n] at heq'
  by_cases hb2 : b = 2
  · subst b
    obtain ⟨rfl, rfl⟩ := h1 a c n ha hc hn heq
    rfl
  · have hb3 : 3 ≤ b := by omega
    have hr : n % 4 = 1 ∨ n % 4 = 2 := by
      by_contra hnr
      have hz := b_two_of_residue ha hb hc hn (by omega) heq'
      exact hb2 hz
    have hband := sharper_band ha hb3 (by omega) heq'
    have hn' := n_bound hcpos (by omega) hband heq'
    by_cases hb_eq : b = 3
    · subst b
      have hc_eq : c = 3 * a + 1 := by omega
      subst c
      exact (h2 a n ha hn hn' hr heq).elim
    · exact (h3 a b c n ha (by omega) hc hband hn hn' hr
        (prime_screen ha (by omega) hcpos heq') heq).elim

end OMA.R_mo_144208_R1_H4_R2
