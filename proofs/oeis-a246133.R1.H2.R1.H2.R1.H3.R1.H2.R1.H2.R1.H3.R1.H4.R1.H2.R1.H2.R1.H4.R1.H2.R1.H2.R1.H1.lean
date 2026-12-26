import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Credit: @Pampasgras

/-!
Two-digit top-right corner exclusion modulo `q ^ 3` (`H1`).
For a prime `q >= 5` and an odd two-digit cofactor `q < c < q ^ 2` with `q` not dividing `c`,
`2 * (c / q) < q`, `2 * (c % q) < q`, and `j1 + j0 <= 17` where `h = q / 2`, `j1 = h - c / q`,
`j0 = h - c % q`:
1. Modulo `q`, Lucas and central-binomial reflection give `q | 2 * 16 ^ (j1 + j0) - cb j1 * cb j0`,
   with `j1 + j0` odd.
2. Modulo `q ^ 2`, factoring out multiples of `q` from `(2 * a * q + 2 * h)! / ((a * q + h)!)^2`,
   expanding `prod_{r=1}^h (a * q + r)` linearly in `q`, using `2 ^ q - 2 = -q * H_h` in
   `ZMod (q ^ 2)` to identify `16 ^ (2 * a * h) = 1 - 2 * a * q * H_h`, and applying Morley's
   congruence `cb h = (-16) ^ h` gives
     `cb (a * q + h) = cb a * (-1) ^ h * 16 ^ ((2 * a + 1) * h)` in `ZMod (q ^ 2)`.
   Combined with backward ratio steps from `a * q + h` to `c` and from `h` to `a`, every prime
   factor across all 45 unordered odd pairs `(j1, j0)` is eliminated modulo `q ^ 2` except
   `(q, j1, j0) = (17, 0, 7)` (`c = 137`), which fails modulo `17 ^ 3 = 4913`.
-/

namespace TwoDigitTopRight

open Nat Finset

def cb : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powMod m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

def lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) && decide (p < 2 ^ 128) && ((fs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    (powMod p 128 a (p - 1) 1 == 1) && fs.all (fun x => powMod p 128 a ((p - 1) / x.1) 1 != 1)

def P1 (q : ℕ) : ℕ → ℕ := Nat.rec 1 (fun i a => a * (q - 1 - 2 * i))

def P4 (q : ℕ) : ℕ → ℕ := Nat.rec 1 (fun i a => a * (4 * (q - 2 - 2 * i)))

def Dn1 (i j : ℕ) : ℕ := 2 * 16 ^ (i + j) - cb i * cb j

def so1 (q j1 j0 : ℕ) : Bool :=
  if q < 2 ^ 64 then
    let h := q / 2
    let a := h - j1
    let Q := (2 * a + 1) * q
    (2 * P4 Q j0 * P4 q j1) % q ^ 2 ==
      (powMod (q ^ 2) 128 16 ((2 * a + 2) * h) 1 * P1 q j1 * P1 Q j0) % q ^ 2
  else true

def okp1 (i j p : ℕ) : Bool :=
  decide (p < 2 * j + 3 ∨ p < 5 ∨ (so1 p i j = false ∧ so1 p j i = false) ∨
    (p = 17 ∧ i = 0 ∧ j = 7))

lemma cb_eq : ∀ d, cb d = Nat.centralBinom d := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have h : cb (k + 1) = cb k * (4 * k + 2) / (k + 1) := rfl
    rw [h, ih]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have := Nat.succ_mul_centralBinom_succ k
    rw [mul_comm (Nat.centralBinom (k + 1)), this]
    ring

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · simp only [powMod, h0, if_false]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      split_ifs with h1
      · rw [h1, pow_one]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        rw [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

theorem prime_of_lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) (h : lucasOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h2, hbig⟩, hprod⟩, hpow⟩, hall⟩ := h
  have : Fact (1 < p) := ⟨h2⟩
  have hpm : ∀ k, k ≤ p - 1 → powMod p 128 a k 1 = a ^ k % p := by
    intro k hk; rw [powMod_eq p 128 a k 1 (by omega), one_mul]
  apply lucas_primality p (a : ZMod p)
  · have h1 : a ^ (p - 1) % p = 1 := by rw [← hpm _ le_rfl]; exact hpow
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd heq
    rw [← hprod] at hqd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hfs x hx)).mp (hq.dvd_of_dvd_pow hqy)
    subst hqx
    apply hall x hx
    rw [hpm _ (Nat.div_le_self _ _)]
    have := congrArg ZMod.val heq
    rwa [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at this

lemma np_nil : ∀ p ∈ ([] : List ℕ), p.Prime := by simp

lemma np_cons {a : ℕ} {l : List ℕ} (ha : a.Prime) (hl : ∀ p ∈ l, p.Prime) :
    ∀ p ∈ a :: l, p.Prime := by
  intro p hp
  rcases List.mem_cons.mp hp with h | h
  · rw [h]; exact ha
  · exact hl p h

lemma fs_nil : ∀ x ∈ ([] : List (ℕ × ℕ)), x.1.Prime := by simp

lemma fs_cons {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (ha : a.1.Prime) (hl : ∀ x ∈ l, x.1.Prime) :
    ∀ x ∈ a :: l, x.1.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · rw [h]; exact ha
  · exact hl x h

lemma mem_of_dvd {q : ℕ} (hq : q.Prime) {L : List ℕ} (hL : ∀ p ∈ L, p.Prime) (h : q ∣ L.prod) :
    q ∈ L := by
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL a ha)).mp hqa]
  exact ha

lemma okp1_elim {i j q : ℕ} (hq5 : 5 ≤ q) (hbound : 2 * j + 3 ≤ q)
    (hso : so1 q i j = true ∨ so1 q j i = true) (h : okp1 i j q = true) :
    q = 17 ∧ i = 0 ∧ j = 7 := by
  rcases of_decide_eq_true h with h | h | ⟨h1, h2⟩ | h
  · omega
  · omega
  · rcases hso with hs | hs
    · rw [hs] at h1; exact absurd h1 (by decide)
    · rw [hs] at h2; exact absurd h2 (by decide)
  · exact h

/-! ### Reflection modulo q -/

theorem cb_eq_neg_four_pow (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (m : ℕ) (hm : m ≤ (q - 1) / 2) :
    (Nat.centralBinom m : ZMod q) = (-4) ^ m * (Nat.choose ((q - 1) / 2) m : ZMod q) := by
  have hp : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  induction m with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have h1 : ((k : ZMod q) + 1) * (Nat.centralBinom (k + 1) : ZMod q) =
        2 * (2 * (k : ZMod q) + 1) * (Nat.centralBinom k : ZMod q) := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) (Nat.succ_mul_centralBinom_succ k)
      push_cast at h
      exact h
    have h2 : (Nat.choose ((q - 1) / 2) (k + 1) : ZMod q) * ((k : ZMod q) + 1) =
        (Nat.choose ((q - 1) / 2) k : ZMod q) * (((q - 1) / 2 - k : ℕ) : ZMod q) := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) (Nat.choose_succ_right_eq ((q - 1) / 2) k)
      push_cast at h
      exact h
    have h3 : 2 * (((q - 1) / 2 - k : ℕ) : ZMod q) = -(2 * (k : ZMod q) + 1) := by
      have e : 2 * ((q - 1) / 2 - k) + (2 * k + 1) = q := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod q) e
      push_cast at h
      rw [ZMod.natCast_self] at h
      linear_combination h
    have hu : ((k : ZMod q) + 1) ≠ 0 := by
      have h : ((k + 1 : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      push_cast at h
      exact h
    apply mul_left_cancel₀ hu
    rw [h1, ih']
    have h4 : ((k : ZMod q) + 1) * ((-4) ^ (k + 1) * (Nat.choose ((q - 1) / 2) (k + 1) : ZMod q)) =
        (-4) ^ k * (-2) * (2 * ((Nat.choose ((q - 1) / 2) (k + 1) : ZMod q) * ((k : ZMod q) + 1))) := by
      ring
    rw [h4, h2]
    linear_combination 2 * (-4) ^ k * (Nat.choose ((q - 1) / 2) k : ZMod q) * h3

theorem cb_reflect (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (j : ℕ) (hj : j ≤ (q - 1) / 2) :
    (16 : ZMod q) ^ j * (Nat.centralBinom ((q - 1) / 2 - j) : ZMod q) =
      (-1) ^ ((q - 1) / 2) * (Nat.centralBinom j : ZMod q) := by
  have hp : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  have hA := cb_eq_neg_four_pow q hq2 ((q - 1) / 2 - j) (Nat.sub_le _ _)
  have hB := cb_eq_neg_four_pow q hq2 j hj
  rw [hA, hB, Nat.choose_symm hj]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h2h : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hF : (-4 : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2) := by
    calc (-4 : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2) * (2 ^ 2) ^ ((q - 1) / 2) := by
          rw [← mul_pow]; norm_num
      _ = (-1) ^ ((q - 1) / 2) * 2 ^ (q - 1) := by rw [← pow_mul, h2h]
      _ = (-1) ^ ((q - 1) / 2) := by rw [hf, mul_one]
  have hsplit : (-4 : ZMod q) ^ ((q - 1) / 2) = (-4) ^ ((q - 1) / 2 - j) * (-4) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h16 : (16 : ZMod q) ^ j = (-4) ^ j * (-4) ^ j := by
    rw [← mul_pow]; norm_num
  rw [h16, ← hF, hsplit]
  ring

theorem cb_two_digit_mod_q (q a b : ℕ) (hq : q.Prime) (hb : 2 * b < q) :
    Nat.centralBinom (a * q + b) ≡ Nat.centralBinom a * Nat.centralBinom b [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := q) (n := 2 * (a * q + b))
    (k := a * q + b)
  have h1 : 2 * (a * q + b) % q = 2 * b := by
    rw [show 2 * (a * q + b) = (2 * a) * q + 2 * b by ring, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hb]
  have h2 : (a * q + b) % q = b := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h3 : 2 * (a * q + b) / q = 2 * a := by
    rw [show 2 * (a * q + b) = 2 * b + (2 * a) * q by ring,
      Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt hb, zero_add]
  have h4 : (a * q + b) / q = a := by
    rw [show a * q + b = b + a * q by ring,
      Nat.add_mul_div_right _ _ hq.pos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [h1, h2, h3, h4] at h
  simpa only [Nat.centralBinom, mul_comm] using h

theorem first_order_h1 (q j1 j0 : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hj1 : j1 < (q - 1) / 2) (hj0 : j0 < (q - 1) / 2)
    (hm : Nat.centralBinom (((q - 1) / 2 - j1) * q + ((q - 1) / 2 - j0)) ≡ 2 [MOD q]) :
    q ∣ Dn1 j1 j0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  have hluc := cb_two_digit_mod_q q ((q - 1) / 2 - j1) ((q - 1) / 2 - j0) hq (by omega)
  have hprod : Nat.centralBinom ((q - 1) / 2 - j1) * Nat.centralBinom ((q - 1) / 2 - j0) ≡ 2 [MOD q] :=
    hluc.symm.trans hm
  have hprodz : (Nat.centralBinom ((q - 1) / 2 - j1) : ZMod q) *
      (Nat.centralBinom ((q - 1) / 2 - j0) : ZMod q) = 2 := by
    have h := (ZMod.natCast_eq_natCast_iff _ 2 q).mpr hprod
    push_cast at h
    exact h
  have hr1 := cb_reflect q hq2 j1 (by omega)
  have hr0 := cb_reflect q hq2 j0 (by omega)
  have heq : (2 : ZMod q) * 16 ^ (j1 + j0) =
      (Nat.centralBinom j1 : ZMod q) * (Nat.centralBinom j0 : ZMod q) := by
    have hsign : (-1 : ZMod q) ^ ((q - 1) / 2) * (-1 : ZMod q) ^ ((q - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (2 : ZMod q) * 16 ^ (j1 + j0)
        = (16 ^ j1 * (Nat.centralBinom ((q - 1) / 2 - j1) : ZMod q)) *
            (16 ^ j0 * (Nat.centralBinom ((q - 1) / 2 - j0) : ZMod q)) := by
          rw [← hprodz, pow_add]; ring
      _ = ((-1) ^ ((q - 1) / 2) * (Nat.centralBinom j1 : ZMod q)) *
            ((-1) ^ ((q - 1) / 2) * (Nat.centralBinom j0 : ZMod q)) := by rw [hr1, hr0]
      _ = ((-1) ^ ((q - 1) / 2) * (-1) ^ ((q - 1) / 2)) *
            ((Nat.centralBinom j1 : ZMod q) * (Nat.centralBinom j0 : ZMod q)) := by ring
      _ = (Nat.centralBinom j1 : ZMod q) * (Nat.centralBinom j0 : ZMod q) := by rw [hsign, one_mul]
  have hle : Nat.centralBinom j1 * Nat.centralBinom j0 ≤ 2 * 16 ^ (j1 + j0) := by
    have hle1 : Nat.centralBinom j1 ≤ 2 ^ (2 * j1) := by
      rw [Nat.centralBinom_eq_two_mul_choose]; exact Nat.choose_le_two_pow _ _
    have hle0 : Nat.centralBinom j0 ≤ 2 ^ (2 * j0) := by
      rw [Nat.centralBinom_eq_two_mul_choose]; exact Nat.choose_le_two_pow _ _
    have h416 : ∀ k, 2 ^ (2 * k) ≤ 16 ^ k := fun k => by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
    have hmul : Nat.centralBinom j1 * Nat.centralBinom j0 ≤ 16 ^ (j1 + j0) := by
      rw [pow_add]
      exact Nat.mul_le_mul (hle1.trans (h416 j1)) (hle0.trans (h416 j0))
    omega
  unfold Dn1
  rw [cb_eq, cb_eq]
  have hz : ((2 * 16 ^ (j1 + j0) - Nat.centralBinom j1 * Nat.centralBinom j0 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub hle]
    push_cast
    linear_combination heq
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

/-! ### Morley and two-digit central binomial congruence modulo q^2 -/

lemma central_factorial (n : ℕ) : Nat.centralBinom n * n.factorial ^ 2 = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  simpa only [Nat.centralBinom, show 2 * n - n = n by omega, pow_two, mul_assoc] using h

theorem fact_cb_odd (h : ℕ) :
    h.factorial * Nat.centralBinom h = 2 ^ h * ∏ k ∈ Finset.range h, (2 * k + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e := Nat.succ_mul_centralBinom_succ h
    rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    calc (h + 1) * h.factorial * Nat.centralBinom (h + 1)
        = h.factorial * ((h + 1) * Nat.centralBinom (h + 1)) := by ring
      _ = h.factorial * (2 * (2 * h + 1) * Nat.centralBinom h) := by rw [e]
      _ = (h.factorial * Nat.centralBinom h) * (2 * (2 * h + 1)) := by ring
      _ = (2 ^ h * ∏ k ∈ Finset.range h, (2 * k + 1)) * (2 * (2 * h + 1)) := by rw [ih]
      _ = 2 ^ h * 2 * ((∏ k ∈ Finset.range h, (2 * k + 1)) * (2 * h + 1)) := by ring

theorem pair_prod (h : ℕ) : ∀ t, t ≤ h →
    (h - t).factorial * ∏ k ∈ Finset.range t, ((h - k) * (h + k + 1)) = (h + t).factorial := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨m, hm⟩ : ∃ m, h - t = m + 1 := ⟨h - t - 1, by omega⟩
    have hm' : h - (t + 1) = m := by omega
    have ih' := ih (by omega)
    rw [hm, Nat.factorial_succ] at ih'
    have e : (h + (t + 1)).factorial = (h + t + 1) * (h + t).factorial := Nat.factorial_succ (h + t)
    rw [Finset.prod_range_succ, hm', hm, e, ← ih']
    ring

theorem odd_sq (h : ℕ) :
    ((∏ k ∈ Finset.range h, (2 * k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 =
      (-4) ^ h * (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
  have hp0 : (2 * (h : ZMod ((2 * h + 1) ^ 2)) + 1) ^ 2 = 0 := by
    have h0 := ZMod.natCast_self ((2 * h + 1) ^ 2)
    push_cast at h0
    exact h0
  have term : ∀ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 =
      (-4) * (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    intro k hk
    have hk' : k ≤ h := (Finset.mem_range.mp hk).le
    push_cast [Nat.cast_sub hk']
    linear_combination hp0
  have hpair := pair_prod h h le_rfl
  rw [Nat.sub_self, Nat.factorial_zero, one_mul, ← two_mul] at hpair
  calc ((∏ k ∈ Finset.range h, (2 * k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2
      = (∏ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2))) ^ 2 := by
        rw [Nat.cast_prod]
    _ = ∏ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 :=
        (Finset.prod_pow _ _ _).symm
    _ = ∏ k ∈ Finset.range h, ((-4) * (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2))) :=
        Finset.prod_congr rfl term
    _ = (-4) ^ h * ∏ k ∈ Finset.range h, (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = (-4) ^ h * (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
        rw [← Nat.cast_prod, hpair]

theorem morley (h : ℕ) (hp : (2 * h + 1).Prime) :
    ((Nat.centralBinom h : ℕ) : ZMod ((2 * h + 1) ^ 2)) = (-16) ^ h := by
  have hcop : ∀ x : ℕ, ¬ (2 * h + 1) ∣ x → IsUnit ((x : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    intro x hx
    rw [ZMod.isUnit_iff_coprime]
    exact ((hp.coprime_iff_not_dvd.mpr hx).symm).pow_right 2
  have hfac : ¬ (2 * h + 1) ∣ (2 * h).factorial := by
    rw [hp.dvd_factorial]; omega
  have hmain := fact_cb_odd h
  have hcf := central_factorial h
  have hO2 := odd_sq h
  generalize hO : ∏ k ∈ Finset.range h, (2 * k + 1) = O at hmain hO2
  have h2h : (2 * h).factorial = 2 ^ h * O * h.factorial := by
    rw [← hcf, ← hmain]; ring
  have hOu : IsUnit ((O : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    apply hcop; intro hd; apply hfac; rw [h2h]; exact (hd.mul_left _).mul_right _
  have hfu : IsUnit ((h.factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    apply hcop; intro hd; apply hfac; rw [h2h]; exact hd.mul_left _
  rw [h2h] at hO2
  push_cast at hO2
  have e8 : (-8 : ZMod ((2 * h + 1) ^ 2)) ^ h = (-4) ^ h * 2 ^ h := by
    rw [← mul_pow]; norm_num
  have e16 : (-16 : ZMod ((2 * h + 1) ^ 2)) ^ h = 2 ^ h * (-8) ^ h := by
    rw [← mul_pow]; norm_num
  have h1 : (O : ZMod ((2 * h + 1) ^ 2)) * (O : ZMod ((2 * h + 1) ^ 2)) =
      (O : ZMod ((2 * h + 1) ^ 2)) * ((-8) ^ h * (h.factorial : ZMod ((2 * h + 1) ^ 2))) := by
    rw [e8]; linear_combination hO2
  have h2 := hOu.mul_left_cancel h1
  have h3 : (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (Nat.centralBinom h : ZMod ((2 * h + 1) ^ 2)) =
      (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (-16) ^ h := by
    have hc := congrArg (Nat.cast : ℕ → ZMod ((2 * h + 1) ^ 2)) hmain
    push_cast at hc
    rw [hc, h2, e16]; ring
  exact hfu.mul_left_cancel h3

theorem ratio (h : ℕ) : ∀ j, j ≤ h →
    Nat.centralBinom (h - j) * P4 (2 * h + 1) j = Nat.centralBinom h * P1 (2 * h + 1) j := by
  intro j
  induction j with
  | zero =>
    intro _
    show Nat.centralBinom (h - 0) * 1 = Nat.centralBinom h * 1
    rw [Nat.sub_zero]
  | succ j ih =>
    intro hj
    obtain ⟨m, hm⟩ : ∃ m, h - j = m + 1 := ⟨h - j - 1, by omega⟩
    have hm' : h - (j + 1) = m := by omega
    have ih' := ih (by omega)
    rw [hm] at ih'
    have e := Nat.succ_mul_centralBinom_succ m
    have e1 : 2 * h + 1 - 2 - 2 * j = 2 * m + 1 := by omega
    have e2 : 2 * h + 1 - 1 - 2 * j = 2 * m + 2 := by omega
    have s4 : P4 (2 * h + 1) (j + 1) = P4 (2 * h + 1) j * (4 * (2 * h + 1 - 2 - 2 * j)) := rfl
    have s1 : P1 (2 * h + 1) (j + 1) = P1 (2 * h + 1) j * (2 * h + 1 - 1 - 2 * j) := rfl
    rw [hm', s4, s1, e1, e2]
    calc Nat.centralBinom m * (P4 (2 * h + 1) j * (4 * (2 * m + 1)))
        = 2 * P4 (2 * h + 1) j * (2 * (2 * m + 1) * Nat.centralBinom m) := by ring
      _ = 2 * P4 (2 * h + 1) j * ((m + 1) * Nat.centralBinom (m + 1)) := by rw [e]
      _ = (2 * m + 2) * (Nat.centralBinom (m + 1) * P4 (2 * h + 1) j) := by ring
      _ = (2 * m + 2) * (Nat.centralBinom h * P1 (2 * h + 1) j) := by rw [ih']
      _ = Nat.centralBinom h * (P1 (2 * h + 1) j * (2 * m + 2)) := by ring

def prodQ (q n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, ∏ r ∈ Finset.Ico 1 q, (k * q + r)

lemma factorial_add_prod (m d : ℕ) :
    (m + d).factorial = m.factorial * ∏ r ∈ Finset.Ico 1 (d + 1), (m + r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show m + (d + 1) = (m + d) + 1 by omega, Nat.factorial_succ, ih,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ d + 1)]
    ring

lemma factorial_mul_q (q : ℕ) (hq : 1 ≤ q) :
    ∀ n, (n * q).factorial = q ^ n * n.factorial * prodQ q n := by
  intro n
  induction n with
  | zero => simp [prodQ]
  | succ n ih =>
    have h1 := factorial_add_prod (n * q) q
    have h2 : ∏ r ∈ Finset.Ico 1 (q + 1), (n * q + r) =
        (∏ r ∈ Finset.Ico 1 q, (n * q + r)) * (n * q + q) :=
      Finset.prod_Ico_succ_top hq (fun r => n * q + r)
    rw [show (n + 1) * q = n * q + q by ring, h1, h2, ih, Nat.factorial_succ, pow_succ]
    unfold prodQ
    rw [Finset.prod_range_succ]
    ring

lemma prod_ico_pair (h : ℕ) (f : ℕ → ℕ) :
    ∏ r ∈ Finset.Ico 1 (2 * h + 1), f r =
      ∏ r ∈ Finset.range h, (f (r + 1) * f (2 * h - r)) := by
  have hsplit : ∏ r ∈ Finset.Ico 1 (2 * h + 1), f r =
      (∏ r ∈ Finset.Ico 1 (h + 1), f r) * (∏ r ∈ Finset.Ico (h + 1) (2 * h + 1), f r) :=
    (Finset.prod_Ico_consecutive f (by omega) (by omega)).symm
  rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro b hb; simp only [Finset.mem_range] at hb
      exact ⟨b + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro r hr; simp only [Finset.mem_Ico] at hr; congr 1; omega
  · refine Finset.prod_bij (fun r _ => 2 * h - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico] at hr; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro b hb; simp only [Finset.mem_range] at hb
      exact ⟨2 * h - b, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro r hr; simp only [Finset.mem_Ico] at hr; congr 1; omega

lemma block_prod_mod_q2 (h k : ℕ) :
    ((∏ r ∈ Finset.Ico 1 (2 * h + 1), (k * (2 * h + 1) + r) : ℕ) : ZMod ((2 * h + 1) ^ 2)) =
      (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
  have hfac : (2 * h).factorial = ∏ r ∈ Finset.Ico 1 (2 * h + 1), r := by
    simpa only [zero_add, Nat.factorial_zero, one_mul] using factorial_add_prod 0 (2 * h)
  rw [hfac, prod_ico_pair h (fun r => k * (2 * h + 1) + r), prod_ico_pair h (fun r => r)]
  push_cast
  refine Finset.prod_congr rfl ?_
  intro r hr
  have hr' : r < h := Finset.mem_range.mp hr
  have hq0 : (2 * (h : ZMod ((2 * h + 1) ^ 2)) + 1) ^ 2 = 0 := by
    have h0 := ZMod.natCast_self ((2 * h + 1) ^ 2)
    push_cast at h0
    exact h0
  have heq : (k * (2 * h + 1) + (r + 1)) * (k * (2 * h + 1) + (2 * h - r)) =
      (r + 1) * (2 * h - r) + k * (k + 1) * (2 * h + 1) ^ 2 := by
    have hsum : (r + 1) + (2 * h - r) = 2 * h + 1 := by omega
    calc (k * (2 * h + 1) + (r + 1)) * (k * (2 * h + 1) + (2 * h - r))
        = (r + 1) * (2 * h - r) + k * (2 * h + 1) * ((r + 1) + (2 * h - r)) +
            k ^ 2 * (2 * h + 1) ^ 2 := by ring
      _ = (r + 1) * (2 * h - r) + k * (k + 1) * (2 * h + 1) ^ 2 := by rw [hsum]; ring
  have hcast := congrArg (Nat.cast : ℕ → ZMod ((2 * h + 1) ^ 2)) heq
  push_cast at hcast
  rw [hq0] at hcast
  linear_combination hcast

lemma prodQ_mod_q2 (h n : ℕ) :
    ((prodQ (2 * h + 1) n : ℕ) : ZMod ((2 * h + 1) ^ 2)) =
      (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ n := by
  unfold prodQ
  rw [Nat.cast_prod]
  calc ∏ k ∈ Finset.range n,
        ((∏ r ∈ Finset.Ico 1 (2 * h + 1), (k * (2 * h + 1) + r) : ℕ) : ZMod ((2 * h + 1) ^ 2))
      = ∏ _k ∈ Finset.range n, (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) :=
        Finset.prod_congr rfl (fun k _ => block_prod_mod_q2 h k)
    _ = (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ n := by
        rw [Finset.prod_const, Finset.card_range]

lemma unit_of_not_dvd (q x : ℕ) (hq : q.Prime) (hx : ¬ q ∣ x) :
    IsUnit ((x : ℕ) : ZMod (q ^ 2)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((hq.coprime_iff_not_dvd.mpr hx).symm).pow_right 2

lemma mul_inv_of_lt (q r : ℕ) (hq : q.Prime) (hr1 : 1 ≤ r) (hrq : r < q) :
    (r : ZMod (q ^ 2)) * (r : ZMod (q ^ 2))⁻¹ = 1 := by
  have hcop : Nat.Coprime r (q ^ 2) :=
    ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hrq)).symm).pow_right 2
  exact ZMod.coe_mul_inv_eq_one r hcop

lemma linear_prod_mod_q2 (q a : ℕ) (hq : q.Prime) :
    ∀ t, t < q →
      ∏ r ∈ Finset.Ico 1 (t + 1), ((a * q + r : ℕ) : ZMod (q ^ 2)) =
        (t.factorial : ZMod (q ^ 2)) *
          (1 + (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) *
            ∑ r ∈ Finset.Ico 1 (t + 1), (r : ZMod (q ^ 2))⁻¹) := by
  have hq0 : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    have h0 := ZMod.natCast_self (q ^ 2)
    push_cast at h0
    exact h0
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ t + 1),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1), ih (by omega), Nat.factorial_succ]
    have hinv : ((t + 1 : ℕ) : ZMod (q ^ 2)) * ((t + 1 : ℕ) : ZMod (q ^ 2))⁻¹ = 1 :=
      mul_inv_of_lt q (t + 1) hq (by omega) ht
    set S : ZMod (q ^ 2) := ∑ r ∈ Finset.Ico 1 (t + 1), (r : ZMod (q ^ 2))⁻¹
    push_cast
    have hinv' : ((t : ZMod (q ^ 2)) + 1) * ((t : ZMod (q ^ 2)) + 1)⁻¹ = 1 := by
      simpa using hinv
    calc (t.factorial : ZMod (q ^ 2)) * (1 + (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * S) *
            ((a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) + ((t : ZMod (q ^ 2)) + 1))
        = ((t : ZMod (q ^ 2)) + 1) * (t.factorial : ZMod (q ^ 2)) *
            (1 + (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * S) +
          (t.factorial : ZMod (q ^ 2)) * ((a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) * 1 +
          (t.factorial : ZMod (q ^ 2)) * (a : ZMod (q ^ 2)) ^ 2 * S * (q : ZMod (q ^ 2)) ^ 2 := by ring
      _ = ((t : ZMod (q ^ 2)) + 1) * (t.factorial : ZMod (q ^ 2)) *
            (1 + (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * S) +
          (t.factorial : ZMod (q ^ 2)) * ((a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) *
            (((t : ZMod (q ^ 2)) + 1) * ((t : ZMod (q ^ 2)) + 1)⁻¹) +
          (t.factorial : ZMod (q ^ 2)) * (a : ZMod (q ^ 2)) ^ 2 * S * 0 := by rw [hinv', hq0]
      _ = ((t : ZMod (q ^ 2)) + 1) * (t.factorial : ZMod (q ^ 2)) *
            (1 + (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * (S + ((t : ZMod (q ^ 2)) + 1)⁻¹)) := by ring

lemma choose_pred_mod_q (q : ℕ) [Fact q.Prime] :
    ∀ m, m < q → ((q - 1).choose m : ZMod q) = (-1) ^ m := by
  have hq : q.Prime := Fact.out
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := congrArg (Nat.cast : ℕ → ZMod q) (Nat.choose_succ_right_eq (q - 1) m)
    push_cast at h1
    have h2 : (((q - 1 - m : ℕ) : ZMod q)) = -((m : ZMod q) + 1) := by
      have e : (q - 1 - m) + (m + 1) = q := by omega
      have hc := congrArg (Nat.cast : ℕ → ZMod q) e
      push_cast at hc
      rw [ZMod.natCast_self] at hc
      linear_combination hc
    have hu : ((m : ZMod q) + 1) ≠ 0 := by
      have h : ((m + 1 : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      push_cast at h
      exact h
    rw [ih (by omega), h2] at h1
    apply mul_right_cancel₀ hu
    rw [h1, pow_succ]
    ring

lemma q_mul_choose_pred_mod_q2 (q m : ℕ) (hq : q.Prime) (hm : m < q) :
    (q : ZMod (q ^ 2)) * ((q - 1).choose m : ZMod (q ^ 2)) = (q : ZMod (q ^ 2)) * (-1) ^ m := by
  have : Fact q.Prime := ⟨hq⟩
  have hmod := choose_pred_mod_q q m hm
  have hq0 : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
    have h0 := ZMod.natCast_self (q ^ 2)
    push_cast at h0
    linear_combination h0
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow] at hmod ⊢
    have h1 : (((q - 1).choose m : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using hmod
    have hpos : 1 ≤ (q - 1).choose m := Nat.choose_pos (by omega)
    have hdvd : q ∣ (q - 1).choose m - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos]
      simpa using sub_eq_zero.mpr h1
    obtain ⟨t, ht⟩ := hdvd
    have heq : (q - 1).choose m = 1 + q * t := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) heq
    push_cast at hc
    rw [hc]
    linear_combination (t : ZMod (q ^ 2)) * hq0
  · rw [ho.neg_one_pow] at hmod ⊢
    have h1 : (((q - 1).choose m + 1 : ℕ) : ZMod q) = 0 := by
      push_cast; linear_combination hmod
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hc := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) ht
    push_cast at hc
    have hsub : ((q - 1).choose m : ZMod (q ^ 2)) = (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) - 1 := by
      linear_combination hc
    rw [hsub]
    linear_combination (t : ZMod (q ^ 2)) * hq0

lemma harmonic_full_zero (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹ = 0 := by
  have hq0 : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
    have h0 := ZMod.natCast_self (q ^ 2)
    push_cast at h0
    linear_combination h0
  have hpair : ∀ k ∈ Finset.Ico 1 q,
      (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹ +
        (q : ZMod (q ^ 2)) * ((q - k : ℕ) : ZMod (q ^ 2))⁻¹ = 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkq : k < q := (Finset.mem_Ico.mp hk).2
    have huk : IsUnit ((k : ℕ) : ZMod (q ^ 2)) :=
      unit_of_not_dvd q k hq (Nat.not_dvd_of_pos_of_lt (by omega) hkq)
    have huqk : IsUnit (((q - k : ℕ) : ZMod (q ^ 2))) :=
      unit_of_not_dvd q (q - k) hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hinv1 := mul_inv_of_lt q k hq hk1 hkq
    have hinv2 := mul_inv_of_lt q (q - k) hq (by omega) (by omega)
    have hsum : ((k : ℕ) : ZMod (q ^ 2)) + ((q - k : ℕ) : ZMod (q ^ 2)) = (q : ZMod (q ^ 2)) := by
      have e : k + (q - k) = q := by omega
      have hc := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) e
      push_cast at hc
      exact hc
    apply huk.mul_left_cancel
    apply huqk.mul_left_cancel
    rw [mul_zero, mul_zero]
    calc ((q - k : ℕ) : ZMod (q ^ 2)) * ((k : ZMod (q ^ 2)) *
            ((q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹ +
              (q : ZMod (q ^ 2)) * ((q - k : ℕ) : ZMod (q ^ 2))⁻¹))
        = (q : ZMod (q ^ 2)) * ((q - k : ℕ) : ZMod (q ^ 2)) *
            ((k : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹) +
          (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2)) *
            (((q - k : ℕ) : ZMod (q ^ 2)) * ((q - k : ℕ) : ZMod (q ^ 2))⁻¹) := by ring
      _ = (q : ZMod (q ^ 2)) * ((q - k : ℕ) : ZMod (q ^ 2)) * 1 +
          (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2)) * 1 := by rw [hinv1, hinv2]
      _ = (q : ZMod (q ^ 2)) * ((k : ZMod (q ^ 2)) + ((q - k : ℕ) : ZMod (q ^ 2))) := by ring
      _ = (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by rw [hsum]
      _ = 0 := hq0
  have hrev : ∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * ((q - k : ℕ) : ZMod (q ^ 2))⁻¹ =
      ∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹ := by
    refine Finset.sum_bij (fun k _ => q - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro b hb; simp only [Finset.mem_Ico] at hb
      exact ⟨q - b, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro k _; rfl
  have h2sum : (2 : ZMod (q ^ 2)) *
      ∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹ = 0 := by
    calc (2 : ZMod (q ^ 2)) * ∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹
        = (∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹) +
          (∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * ((q - k : ℕ) : ZMod (q ^ 2))⁻¹) := by
            rw [hrev, two_mul]
      _ = ∑ k ∈ Finset.Ico 1 q, ((q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹ +
            (q : ZMod (q ^ 2)) * ((q - k : ℕ) : ZMod (q ^ 2))⁻¹) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ _k ∈ Finset.Ico 1 q, (0 : ZMod (q ^ 2)) := Finset.sum_congr rfl hpair
      _ = 0 := Finset.sum_const_zero
  have hu2 : IsUnit ((2 : ℕ) : ZMod (q ^ 2)) := by
    apply unit_of_not_dvd q 2 hq
    intro hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hq.two_le
    omega
  apply hu2.mul_left_cancel
  simpa using h2sum

lemma two_pow_q_sub_two (h : ℕ) (hq : (2 * h + 1).Prime) :
    (2 : ZMod ((2 * h + 1) ^ 2)) ^ (2 * h + 1) - 2 =
      -((2 * h + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) *
        ∑ r ∈ Finset.Ico 1 (h + 1), (r : ZMod ((2 * h + 1) ^ 2))⁻¹ := by
  set q := 2 * h + 1 with hqdef
  have hq2 : q ≠ 2 := by omega
  have hbinom : (2 : ZMod (q ^ 2)) ^ q = ∑ k ∈ Finset.range (q + 1), (q.choose k : ZMod (q ^ 2)) := by
    have := add_pow (1 : ZMod (q ^ 2)) 1 q
    norm_num at this
    simpa using this
  have hsplit : (2 : ZMod (q ^ 2)) ^ q - 2 = ∑ k ∈ Finset.Ico 1 q, (q.choose k : ZMod (q ^ 2)) := by
    rw [hbinom, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one]
    have h0 : ∑ k ∈ Finset.range q, (q.choose k : ZMod (q ^ 2)) =
        1 + ∑ k ∈ Finset.Ico 1 q, (q.choose k : ZMod (q ^ 2)) := by
      have := Finset.sum_eq_sum_Ico_succ_bot (f := fun k => (q.choose k : ZMod (q ^ 2))) (by omega : 0 < q)
      simpa using this
    rw [h0]; ring
  have hterm : ∀ k ∈ Finset.Ico 1 q,
      (q.choose k : ZMod (q ^ 2)) =
        (q : ZMod (q ^ 2)) * (-1) ^ (k - 1) * (k : ZMod (q ^ 2))⁻¹ := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkq : k < q := (Finset.mem_Ico.mp hk).2
    have hrec : k * q.choose k = q * (q - 1).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (q - 1) (k - 1)
      have e1 : q - 1 + 1 = q := by omega
      have e2 : k - 1 + 1 = k := by omega
      rw [e1, e2] at this
      linarith
    have hc := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) hrec
    push_cast at hc
    rw [q_mul_choose_pred_mod_q2 q (k - 1) hq (by omega)] at hc
    have hinv := mul_inv_of_lt q k hq hk1 hkq
    calc (q.choose k : ZMod (q ^ 2))
        = (k : ZMod (q ^ 2)) * (q.choose k : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹ := by
          rw [mul_right_comm, hinv, one_mul]
      _ = (q : ZMod (q ^ 2)) * (-1) ^ (k - 1) * (k : ZMod (q ^ 2))⁻¹ := by rw [hc]
  have hzero := harmonic_full_zero q hq hq2
  have hdiff : (2 : ZMod (q ^ 2)) ^ q - 2 =
      ∑ k ∈ Finset.Ico 1 q,
        (q : ZMod (q ^ 2)) * ((-1) ^ (k - 1) - 1) * (k : ZMod (q ^ 2))⁻¹ := by
    rw [hsplit]
    calc ∑ k ∈ Finset.Ico 1 q, (q.choose k : ZMod (q ^ 2))
        = (∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * (-1) ^ (k - 1) * (k : ZMod (q ^ 2))⁻¹) -
          (∑ k ∈ Finset.Ico 1 q, (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹) := by
            rw [hzero, sub_zero]
            exact Finset.sum_congr rfl hterm
      _ = ∑ k ∈ Finset.Ico 1 q,
            ((q : ZMod (q ^ 2)) * (-1) ^ (k - 1) * (k : ZMod (q ^ 2))⁻¹ -
              (q : ZMod (q ^ 2)) * (k : ZMod (q ^ 2))⁻¹) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ k ∈ Finset.Ico 1 q,
            (q : ZMod (q ^ 2)) * ((-1) ^ (k - 1) - 1) * (k : ZMod (q ^ 2))⁻¹ := by
            refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hdiff]
  have heven_sum : ∑ k ∈ Finset.Ico 1 q,
        (q : ZMod (q ^ 2)) * ((-1) ^ (k - 1) - 1) * (k : ZMod (q ^ 2))⁻¹ =
      ∑ r ∈ Finset.Ico 1 (h + 1),
        ((q : ZMod (q ^ 2)) * ((-1) ^ (2 * r - 1) - 1) * ((2 * r : ℕ) : ZMod (q ^ 2))⁻¹) := by
    have hsplit2 : ∑ k ∈ Finset.Ico 1 q,
          (q : ZMod (q ^ 2)) * ((-1) ^ (k - 1) - 1) * (k : ZMod (q ^ 2))⁻¹ =
        ∑ r ∈ Finset.Ico 1 (h + 1),
          ((q : ZMod (q ^ 2)) * ((-1) ^ (2 * r - 1 - 1) - 1) * ((2 * r - 1 : ℕ) : ZMod (q ^ 2))⁻¹ +
           (q : ZMod (q ^ 2)) * ((-1) ^ (2 * r - 1) - 1) * ((2 * r : ℕ) : ZMod (q ^ 2))⁻¹) := by
      clear hdiff hterm hsplit hbinom hzero
      have hgen : ∀ n (f : ℕ → ZMod (q ^ 2)),
          ∑ k ∈ Finset.Ico 1 (2 * n + 1), f k =
            ∑ r ∈ Finset.Ico 1 (n + 1), (f (2 * r - 1) + f (2 * r)) := by
        intro n f
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
            Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * n + 2),
            Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * n + 1),
            Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ih]
          have e1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
          have e2 : 2 * (n + 1) = 2 * n + 2 := by omega
          rw [e1, e2]; ring
      exact hgen h (fun k => (q : ZMod (q ^ 2)) * ((-1) ^ (k - 1) - 1) * (k : ZMod (q ^ 2))⁻¹)
    rw [hsplit2]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hev : Even (2 * r - 1 - 1) := ⟨r - 1, by omega⟩
    rw [hev.neg_one_pow, sub_self, mul_zero, zero_mul, zero_add]
  rw [heven_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hrh : r ≤ h := by have := (Finset.mem_Ico.mp hr).2; omega
  have hodd : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
  rw [hodd.neg_one_pow]
  have h2r_inv : ((2 * r : ℕ) : ZMod (q ^ 2)) * ((2 * r : ℕ) : ZMod (q ^ 2))⁻¹ = 1 :=
    mul_inv_of_lt q (2 * r) hq (by omega) (by omega)
  have hr_inv : (r : ZMod (q ^ 2)) * (r : ZMod (q ^ 2))⁻¹ = 1 :=
    mul_inv_of_lt q r hq hr1 (by omega)
  have hu2r : IsUnit ((2 * r : ℕ) : ZMod (q ^ 2)) :=
    unit_of_not_dvd q (2 * r) hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply hu2r.mul_left_cancel
  calc ((2 * r : ℕ) : ZMod (q ^ 2)) *
          ((q : ZMod (q ^ 2)) * (-1 - 1) * ((2 * r : ℕ) : ZMod (q ^ 2))⁻¹)
      = (q : ZMod (q ^ 2)) * (-2) *
          (((2 * r : ℕ) : ZMod (q ^ 2)) * ((2 * r : ℕ) : ZMod (q ^ 2))⁻¹) := by ring
    _ = (q : ZMod (q ^ 2)) * (-2) * 1 := by rw [h2r_inv]
    _ = -2 * (q : ZMod (q ^ 2)) * ((r : ZMod (q ^ 2)) * (r : ZMod (q ^ 2))⁻¹) := by rw [hr_inv]; ring
    _ = ((2 * r : ℕ) : ZMod (q ^ 2)) * (-(q : ZMod (q ^ 2)) * (r : ZMod (q ^ 2))⁻¹) := by
        push_cast; ring

theorem cb_mul_q_add_half_mod_q2 (h a : ℕ) (hq : (2 * h + 1).Prime) (ha : a < 2 * h + 1) :
    (Nat.centralBinom (a * (2 * h + 1) + h) : ZMod ((2 * h + 1) ^ 2)) =
      (Nat.centralBinom a : ZMod ((2 * h + 1) ^ 2)) * (-1) ^ h * 16 ^ ((2 * a + 1) * h) := by
  set q := 2 * h + 1 with hqdef
  have hq0 : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    have h0 := ZMod.natCast_self (q ^ 2)
    push_cast at h0
    exact h0
  set F := ∏ r ∈ Finset.Ico 1 (h + 1), (a * q + r) with hFdef
  have hfac1 : (a * q + h).factorial = q ^ a * a.factorial * prodQ q a * F := by
    rw [factorial_add_prod (a * q) h, factorial_mul_q q (by omega) a]
  have hfac2 : (2 * (a * q + h)).factorial = q ^ (2 * a) * (2 * a).factorial * prodQ q (2 * a + 1) := by
    have e1 : 2 * (a * q + h) = (2 * a) * q + 2 * h := by ring
    rw [e1, factorial_add_prod ((2 * a) * q) (2 * h), factorial_mul_q q (by omega) (2 * a)]
    have e2 : 2 * h + 1 = q := rfl
    rw [e2]
    unfold prodQ
    rw [Finset.prod_range_succ]
    ring
  have hcf := central_factorial (a * q + h)
  rw [hfac1, hfac2] at hcf
  have hcancel : Nat.centralBinom (a * q + h) * a.factorial ^ 2 * prodQ q a ^ 2 * F ^ 2 =
      (2 * a).factorial * prodQ q (2 * a + 1) := by
    have hqpow : 0 < q ^ (2 * a) := by positivity
    apply Nat.eq_of_mul_eq_mul_left hqpow
    have e : q ^ (2 * a) * (Nat.centralBinom (a * q + h) * a.factorial ^ 2 * prodQ q a ^ 2 * F ^ 2) =
        Nat.centralBinom (a * q + h) * (q ^ a * a.factorial * prodQ q a * F) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm a 2]; ring
    rw [e, hcf]; ring
  have hcz := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) hcancel
  push_cast at hcz
  rw [prodQ_mod_q2 h a, prodQ_mod_q2 h (2 * a + 1)] at hcz
  have hcfa := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (central_factorial a)
  push_cast at hcfa
  have hcfh := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (central_factorial h)
  push_cast at hcfh
  rw [← hcfa] at hcz
  have hpow2a : (((2 * h).factorial : ℕ) : ZMod (q ^ 2)) ^ (2 * a + 1) =
      ((((2 * h).factorial : ℕ) : ZMod (q ^ 2)) ^ a) ^ 2 * (((2 * h).factorial : ℕ) : ZMod (q ^ 2)) := by
    rw [pow_succ _ (2 * a), mul_comm 2 a, pow_mul]
  rw [hpow2a] at hcz
  have hprod_unit : IsUnit ((((2 * h).factorial : ℕ) : ZMod (q ^ 2)) ^ a) :=
    (unit_of_not_dvd q (2 * h).factorial hq (by rw [hq.dvd_factorial]; omega)).pow a
  have ha_unit : IsUnit ((a.factorial : ℕ) : ZMod (q ^ 2)) :=
    unit_of_not_dvd q a.factorial hq (by rw [hq.dvd_factorial]; omega)
  have hh_unit : IsUnit ((h.factorial : ℕ) : ZMod (q ^ 2)) :=
    unit_of_not_dvd q h.factorial hq (by rw [hq.dvd_factorial]; omega)
  have hstep1 : (Nat.centralBinom (a * q + h) : ZMod (q ^ 2)) * (F : ZMod (q ^ 2)) ^ 2 =
      (Nat.centralBinom a : ZMod (q ^ 2)) * (Nat.centralBinom h : ZMod (q ^ 2)) *
        (h.factorial : ZMod (q ^ 2)) ^ 2 := by
    have hstep0 : (Nat.centralBinom (a * q + h) : ZMod (q ^ 2)) * (F : ZMod (q ^ 2)) ^ 2 =
        (Nat.centralBinom a : ZMod (q ^ 2)) * (((2 * h).factorial : ℕ) : ZMod (q ^ 2)) := by
      apply (ha_unit.pow 2).mul_left_cancel
      apply (hprod_unit.pow 2).mul_left_cancel
      linear_combination hcz
    rw [hstep0, ← hcfh]; ring
  set H : ZMod (q ^ 2) := ∑ r ∈ Finset.Ico 1 (h + 1), (r : ZMod (q ^ 2))⁻¹
  have hFlin : (F : ZMod (q ^ 2)) =
      (h.factorial : ZMod (q ^ 2)) * (1 + (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * H) := by
    rw [hFdef, Nat.cast_prod]
    exact linear_prod_mod_q2 q a hq h (by omega)
  have hFsq : (F : ZMod (q ^ 2)) ^ 2 =
      (h.factorial : ZMod (q ^ 2)) ^ 2 * (1 + 2 * (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * H) := by
    rw [hFlin, mul_pow]
    congr 1
    linear_combination (a : ZMod (q ^ 2)) ^ 2 * H ^ 2 * hq0
  rw [hFsq] at hstep1
  have hstep2 : (Nat.centralBinom (a * q + h) : ZMod (q ^ 2)) *
      (1 + 2 * (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * H) =
      (Nat.centralBinom a : ZMod (q ^ 2)) * (Nat.centralBinom h : ZMod (q ^ 2)) := by
    apply (hh_unit.pow 2).mul_left_cancel
    linear_combination hstep1
  have h2q := two_pow_q_sub_two h hq
  have hdelta : (2 : ZMod (q ^ 2)) * ((2 : ZMod (q ^ 2)) ^ (2 * h) - 1) =
      -(q : ZMod (q ^ 2)) * H := by
    have e : (2 : ZMod (q ^ 2)) ^ (2 * h + 1) - 2 =
        2 * ((2 : ZMod (q ^ 2)) ^ (2 * h) - 1) := by rw [pow_succ]; ring
    rw [← e]; exact h2q
  have hd_sq : ((2 : ZMod (q ^ 2)) ^ (2 * h) - 1) ^ 2 = 0 := by
    have hu4 : IsUnit ((4 : ℕ) : ZMod (q ^ 2)) := by
      apply unit_of_not_dvd q 4 hq
      intro hdvd
      have h2dvd : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by simpa using hdvd)
      have := Nat.le_of_dvd (by norm_num) h2dvd
      have := hq.two_le
      omega
    apply hu4.mul_left_cancel
    rw [mul_zero]
    calc ((4 : ℕ) : ZMod (q ^ 2)) * ((2 : ZMod (q ^ 2)) ^ (2 * h) - 1) ^ 2
        = ((2 : ZMod (q ^ 2)) * ((2 : ZMod (q ^ 2)) ^ (2 * h) - 1)) ^ 2 := by push_cast; ring
      _ = (-(q : ZMod (q ^ 2)) * H) ^ 2 := by rw [hdelta]
      _ = H ^ 2 * (q : ZMod (q ^ 2)) ^ 2 := by ring
      _ = 0 := by rw [hq0, mul_zero]
  have h16h : (16 : ZMod (q ^ 2)) ^ h = 1 - (q : ZMod (q ^ 2)) * H := by
    have h16e : (16 : ZMod (q ^ 2)) ^ h = ((2 : ZMod (q ^ 2)) ^ (2 * h)) ^ 2 := by
      calc (16 : ZMod (q ^ 2)) ^ h = ((2 : ZMod (q ^ 2)) ^ 4) ^ h := by norm_num
        _ = (2 : ZMod (q ^ 2)) ^ (4 * h) := by rw [← pow_mul]
        _ = ((2 : ZMod (q ^ 2)) ^ (2 * h)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [h16e]
    linear_combination hd_sq + hdelta
  have hpow : ∀ m : ℕ, (1 - (q : ZMod (q ^ 2)) * H) ^ m = 1 - (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * H := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (1 - (q : ZMod (q ^ 2)) * H) m, ih]
      push_cast
      linear_combination (m : ZMod (q ^ 2)) * H ^ 2 * hq0
  have h16_2ah : (16 : ZMod (q ^ 2)) ^ (2 * a * h) =
      1 - 2 * (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * H := by
    rw [mul_comm (2 * a) h, pow_mul, h16h, hpow (2 * a)]
    push_cast; ring
  have hmor := morley h hq
  have hmor' : (Nat.centralBinom h : ZMod (q ^ 2)) = (-1) ^ h * 16 ^ h := by
    rw [hmor, ← mul_pow]; norm_num
  calc (Nat.centralBinom (a * q + h) : ZMod (q ^ 2))
      = (Nat.centralBinom (a * q + h) : ZMod (q ^ 2)) *
          ((1 + 2 * (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * H) *
            (1 - 2 * (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * H)) := by
        linear_combination 4 * (Nat.centralBinom (a * q + h) : ZMod (q ^ 2)) *
          (a : ZMod (q ^ 2)) ^ 2 * H ^ 2 * hq0
    _ = ((Nat.centralBinom (a * q + h) : ZMod (q ^ 2)) *
          (1 + 2 * (a : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * H)) *
          (16 : ZMod (q ^ 2)) ^ (2 * a * h) := by rw [← h16_2ah]; ring
    _ = (Nat.centralBinom a : ZMod (q ^ 2)) * ((-1) ^ h * 16 ^ h) * 16 ^ (2 * a * h) := by
          rw [hstep2, hmor']
    _ = (Nat.centralBinom a : ZMod (q ^ 2)) * (-1) ^ h * 16 ^ ((2 * a + 1) * h) := by
          rw [show (2 * a + 1) * h = h + 2 * a * h by ring, pow_add]; ring

theorem so1_spec (h j1 j0 : ℕ) (hq : (2 * h + 1).Prime) (hj1 : j1 < h) (hj0 : j0 < h)
    (hm : Nat.centralBinom ((h - j1) * (2 * h + 1) + (h - j0)) ≡ 2 [MOD (2 * h + 1) ^ 2]) :
    so1 (2 * h + 1) j1 j0 = true := by
  set q := 2 * h + 1 with hqdef
  set a := h - j1 with hadef
  have hh : q / 2 = h := by omega
  have hQ : 2 * (a * q + h) + 1 = (2 * a + 1) * q := by rw [hqdef]; ring
  have hr0 := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (ratio (a * q + h) j0 (by omega))
  have hr1 := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (ratio h j1 (by omega))
  push_cast at hr0 hr1
  have hc_eq : a * q + h - j0 = a * q + (h - j0) := by omega
  rw [hc_eq, hQ] at hr0
  have hc2 : ((Nat.centralBinom (a * q + (h - j0)) : ℕ) : ZMod (q ^ 2)) = 2 := by
    have h' := (ZMod.natCast_eq_natCast_iff _ 2 _).mpr hm
    exact_mod_cast h'
  rw [hc2, cb_mul_q_add_half_mod_q2 h a hq (by omega)] at hr0
  rw [morley h hq] at hr1
  have hsign : (-1 : ZMod (q ^ 2)) ^ h * (-1) ^ h = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hmor_split : (-16 : ZMod (q ^ 2)) ^ h = (-1) ^ h * 16 ^ h := by
    rw [← mul_pow]; norm_num
  have hcomb : (2 : ZMod (q ^ 2)) * (P4 ((2 * a + 1) * q) j0 : ZMod (q ^ 2)) * (P4 q j1 : ZMod (q ^ 2)) =
      (16 : ZMod (q ^ 2)) ^ ((2 * a + 2) * h) * (P1 q j1 : ZMod (q ^ 2)) *
        (P1 ((2 * a + 1) * q) j0 : ZMod (q ^ 2)) := by
    calc (2 : ZMod (q ^ 2)) * (P4 ((2 * a + 1) * q) j0 : ZMod (q ^ 2)) * (P4 q j1 : ZMod (q ^ 2))
        = ((Nat.centralBinom a : ZMod (q ^ 2)) * (P4 q j1 : ZMod (q ^ 2))) *
            (-1) ^ h * 16 ^ ((2 * a + 1) * h) * (P1 ((2 * a + 1) * q) j0 : ZMod (q ^ 2)) := by
          linear_combination (P4 q j1 : ZMod (q ^ 2)) * hr0
      _ = ((-16) ^ h * (P1 q j1 : ZMod (q ^ 2))) *
            (-1) ^ h * 16 ^ ((2 * a + 1) * h) * (P1 ((2 * a + 1) * q) j0 : ZMod (q ^ 2)) := by
          rw [hr1]
      _ = ((-1) ^ h * (-1) ^ h) * (16 ^ h * 16 ^ ((2 * a + 1) * h)) *
            (P1 q j1 : ZMod (q ^ 2)) * (P1 ((2 * a + 1) * q) j0 : ZMod (q ^ 2)) := by
          rw [hmor_split]; ring
      _ = (16 : ZMod (q ^ 2)) ^ ((2 * a + 2) * h) * (P1 q j1 : ZMod (q ^ 2)) *
            (P1 ((2 * a + 1) * q) j0 : ZMod (q ^ 2)) := by
          rw [hsign, one_mul, ← pow_add, show h + (2 * a + 1) * h = (2 * a + 2) * h by ring]
  unfold so1
  dsimp only
  rw [hh]
  split_ifs with hb
  · have hexp : (2 * a + 2) * h < 2 ^ 128 := by
      have h1 : 2 * a + 2 ≤ q + 1 := by omega
      have h2 : h ≤ q := by omega
      have h3 : (2 * a + 2) * h ≤ (q + 1) * q := Nat.mul_le_mul h1 h2
      nlinarith
    have hpm : powMod (q ^ 2) 128 16 ((2 * a + 2) * h) 1 = 16 ^ ((2 * a + 2) * h) % q ^ 2 := by
      rw [powMod_eq (q ^ 2) 128 16 ((2 * a + 2) * h) 1 hexp, one_mul]
    rw [beq_iff_eq, hpm]
    have hnat : ((2 * P4 ((2 * a + 1) * q) j0 * P4 q j1 : ℕ) : ZMod (q ^ 2)) =
        ((16 ^ ((2 * a + 2) * h) * P1 q j1 * P1 ((2 * a + 1) * q) j0 : ℕ) : ZMod (q ^ 2)) := by
      push_cast; exact hcomb
    rw [ZMod.natCast_eq_natCast_iff'] at hnat
    rw [hnat]
    exact (((Nat.mod_modEq (16 ^ ((2 * a + 2) * h)) (q ^ 2)).mul_right _).mul_right _).symm
  · rfl

/-! ### Exact modulo 17^3 exclusion of (q = 17, c = 137) -/

lemma prod_add_nilp {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R) (δ : R) (hδ : δ ^ 2 = 0) :
    ∏ r ∈ s, (f r + δ) = (∏ r ∈ s, f r) + δ * ∑ r ∈ s, ∏ t ∈ s.erase r, f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    have hsum : ∑ r ∈ s, ∏ t ∈ (insert a s).erase r, f t =
        f a * ∑ r ∈ s, ∏ t ∈ s.erase r, f t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r hr
      have hne : r ≠ a := fun h => ha (h ▸ hr)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [hsum]
    linear_combination (∑ r ∈ s, ∏ t ∈ s.erase r, f t) * hδ

lemma block_prod_mod_17_cube (k : ℕ) :
    ((∏ r ∈ Finset.Ico 1 17, (k * 17 + r) : ℕ) : ZMod (17 ^ 3)) =
      ((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) := by
  have hfac : Nat.factorial 16 = ∏ r ∈ Finset.Ico 1 17, r := by
    simpa only [zero_add, Nat.factorial_zero, one_mul] using factorial_add_prod 0 16
  rw [hfac, prod_ico_pair 8 (fun r => k * 17 + r), prod_ico_pair 8 (fun r => r)]
  push_cast
  have hterm : ∀ r ∈ Finset.range 8,
      ((k : ZMod (17 ^ 3)) * 17 + ((r : ZMod (17 ^ 3)) + 1)) *
          ((k : ZMod (17 ^ 3)) * 17 + ((16 - r : ℕ) : ZMod (17 ^ 3))) =
        (((r + 1) * (16 - r) : ℕ) : ZMod (17 ^ 3)) + (k * (k + 1) : ZMod (17 ^ 3)) * (17 ^ 2 : ZMod (17 ^ 3)) := by
    intro r hr
    have hr' : r < 8 := Finset.mem_range.mp hr
    have heq : (k * 17 + (r + 1)) * (k * 17 + (16 - r)) =
        (r + 1) * (16 - r) + k * (k + 1) * 17 ^ 2 := by
      have hsum : (r + 1) + (16 - r) = 17 := by omega
      nlinarith
    have hc := congrArg (Nat.cast : ℕ → ZMod (17 ^ 3)) heq
    push_cast at hc ⊢
    linear_combination hc
  rw [Finset.prod_congr rfl hterm]
  have hδ : ((k * (k + 1) : ZMod (17 ^ 3)) * (17 ^ 2 : ZMod (17 ^ 3))) ^ 2 = 0 := by
    have h17 : (17 : ZMod (17 ^ 3)) ^ 3 = 0 := by
      have h0 := ZMod.natCast_self (17 ^ 3)
      push_cast at h0
      exact h0
    calc ((k * (k + 1) : ZMod (17 ^ 3)) * (17 ^ 2 : ZMod (17 ^ 3))) ^ 2
        = (k * (k + 1) : ZMod (17 ^ 3)) ^ 2 * 17 * (17 : ZMod (17 ^ 3)) ^ 3 := by ring
      _ = 0 := by rw [h17, mul_zero]
  rw [prod_add_nilp (Finset.range 8) (fun r => (((r + 1) * (16 - r) : ℕ) : ZMod (17 ^ 3))) _ hδ]
  have hS : (17 ^ 2 : ZMod (17 ^ 3)) *
      ∑ r ∈ Finset.range 8, ∏ t ∈ (Finset.range 8).erase r,
        (((t + 1) * (16 - t) : ℕ) : ZMod (17 ^ 3)) = 0 := by
    decide
  calc (∏ r ∈ Finset.range 8, (((r + 1) * (16 - r) : ℕ) : ZMod (17 ^ 3))) +
        (k * (k + 1) : ZMod (17 ^ 3)) * (17 ^ 2 : ZMod (17 ^ 3)) *
          ∑ r ∈ Finset.range 8, ∏ t ∈ (Finset.range 8).erase r,
            (((t + 1) * (16 - t) : ℕ) : ZMod (17 ^ 3))
      = (∏ r ∈ Finset.range 8, (((r + 1) * (16 - r) : ℕ) : ZMod (17 ^ 3))) +
        (k * (k + 1) : ZMod (17 ^ 3)) * ((17 ^ 2 : ZMod (17 ^ 3)) *
          ∑ r ∈ Finset.range 8, ∏ t ∈ (Finset.range 8).erase r,
            (((t + 1) * (16 - t) : ℕ) : ZMod (17 ^ 3))) := by ring
    _ = ∏ r ∈ Finset.range 8, (((r + 1) * (16 - r) : ℕ) : ZMod (17 ^ 3)) := by
        rw [hS, mul_zero, add_zero]
    _ = ∏ r ∈ Finset.range 8, ((r + 1 : ZMod (17 ^ 3)) * ((16 - r : ℕ) : ZMod (17 ^ 3))) := by
        refine Finset.prod_congr rfl (fun r _ => by push_cast; rfl)

lemma exc_17_137 : ¬ Nat.centralBinom 137 ≡ 2 [MOD 17 ^ 3] := by
  intro hm
  have hprodQ : ∀ n, ((prodQ 17 n : ℕ) : ZMod (17 ^ 3)) = ((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) ^ n := by
    intro n
    unfold prodQ
    rw [Nat.cast_prod]
    calc ∏ k ∈ Finset.range n, ((∏ r ∈ Finset.Ico 1 17, (k * 17 + r) : ℕ) : ZMod (17 ^ 3))
        = ∏ _k ∈ Finset.range n, ((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) :=
          Finset.prod_congr rfl (fun k _ => block_prod_mod_17_cube k)
      _ = ((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) ^ n := by
          rw [Finset.prod_const, Finset.card_range]
  have hcf := central_factorial (8 * 17)
  rw [show 2 * (8 * 17) = 16 * 17 by norm_num, factorial_mul_q 17 (by omega) 8,
    factorial_mul_q 17 (by omega) 16] at hcf
  have hcancel : Nat.centralBinom (8 * 17) * (Nat.factorial 8) ^ 2 * (prodQ 17 8) ^ 2 =
      Nat.factorial 16 * prodQ 17 16 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 17 ^ 16 by positivity)
    calc 17 ^ 16 * (Nat.centralBinom (8 * 17) * (Nat.factorial 8) ^ 2 * (prodQ 17 8) ^ 2)
        = Nat.centralBinom (8 * 17) * (17 ^ 8 * Nat.factorial 8 * prodQ 17 8) ^ 2 := by ring
      _ = 17 ^ 16 * Nat.factorial 16 * prodQ 17 16 := hcf
      _ = 17 ^ 16 * (Nat.factorial 16 * prodQ 17 16) := by ring
  have hcz := congrArg (Nat.cast : ℕ → ZMod (17 ^ 3)) hcancel
  push_cast at hcz
  rw [hprodQ 8, hprodQ 16] at hcz
  have hcf8 := congrArg (Nat.cast : ℕ → ZMod (17 ^ 3)) (central_factorial 8)
  push_cast at hcf8
  have h17 : Nat.Prime 17 := by norm_num
  have hu16_base : IsUnit ((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((h17.coprime_iff_not_dvd.mpr (by rw [h17.dvd_factorial]; omega)).symm).pow_right 3
  have hu8_base : IsUnit ((Nat.factorial 8 : ℕ) : ZMod (17 ^ 3)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((h17.coprime_iff_not_dvd.mpr (by rw [h17.dvd_factorial]; omega)).symm).pow_right 3
  have hstep1 : (Nat.centralBinom 136 : ZMod (17 ^ 3)) * ((Nat.factorial 8 : ℕ) : ZMod (17 ^ 3)) ^ 2 =
      ((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) := by
    apply (hu16_base.pow 16).mul_left_cancel
    have hcz' : (Nat.centralBinom 136 : ZMod (17 ^ 3)) * ((Nat.factorial 8 : ℕ) : ZMod (17 ^ 3)) ^ 2 *
        (((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) ^ 8) ^ 2 =
        ((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) * ((Nat.factorial 16 : ℕ) : ZMod (17 ^ 3)) ^ 16 := hcz
    linear_combination hcz'
  have h136 : (Nat.centralBinom 136 : ZMod (17 ^ 3)) = (Nat.centralBinom 8 : ZMod (17 ^ 3)) := by
    apply (hu8_base.pow 2).mul_left_cancel
    linear_combination hstep1 - hcf8
  have hstep := congrArg (Nat.cast : ℕ → ZMod (17 ^ 3)) (Nat.succ_mul_centralBinom_succ 136)
  push_cast at hstep
  have hm' : (Nat.centralBinom 137 : ZMod (17 ^ 3)) = 2 := by
    have := (ZMod.natCast_eq_natCast_iff _ 2 _).mpr hm
    exact_mod_cast this
  rw [hm', h136] at hstep
  have hcb8 : (Nat.centralBinom 8 : ZMod (17 ^ 3)) = 12870 := by
    rw [← cb_eq]; decide
  rw [hcb8] at hstep
  exact absurd hstep (by decide)

/-! ### Primes -/

theorem sp2 : Nat.Prime 2 := by norm_num

theorem sp3 : Nat.Prime 3 := by norm_num

theorem sp5 : Nat.Prime 5 := by norm_num

theorem sp7 : Nat.Prime 7 := by norm_num

theorem sp11 : Nat.Prime 11 := by norm_num

theorem sp13 : Nat.Prime 13 := by norm_num

theorem sp17 : Nat.Prime 17 := by norm_num

theorem sp19 : Nat.Prime 19 := by norm_num

theorem sp23 : Nat.Prime 23 := by norm_num

theorem sp29 : Nat.Prime 29 := by norm_num

theorem sp31 : Nat.Prime 31 := by norm_num

theorem sp37 : Nat.Prime 37 := by norm_num

theorem sp41 : Nat.Prime 41 := by norm_num

theorem sp43 : Nat.Prime 43 := by norm_num

theorem sp47 : Nat.Prime 47 := by norm_num

theorem sp53 : Nat.Prime 53 := by norm_num

theorem sp59 : Nat.Prime 59 := by norm_num

theorem sp61 : Nat.Prime 61 := by norm_num

theorem sp67 : Nat.Prime 67 := by norm_num

theorem sp71 : Nat.Prime 71 := by norm_num

theorem sp73 : Nat.Prime 73 := by norm_num

theorem sp79 : Nat.Prime 79 := by norm_num

theorem sp83 : Nat.Prime 83 := by norm_num

theorem sp89 : Nat.Prime 89 := by norm_num

theorem sp97 : Nat.Prime 97 := by norm_num

theorem sp103 : Nat.Prime 103 := by norm_num

theorem sp107 : Nat.Prime 107 := by norm_num

theorem sp109 : Nat.Prime 109 := by norm_num

theorem sp113 : Nat.Prime 113 := by norm_num

theorem sp127 : Nat.Prime 127 := by norm_num

theorem sp131 : Nat.Prime 131 := by norm_num

theorem sp137 : Nat.Prime 137 := by norm_num

theorem sp139 : Nat.Prime 139 := by norm_num

theorem sp149 : Nat.Prime 149 := by norm_num

theorem sp163 : Nat.Prime 163 := by norm_num

theorem sp173 : Nat.Prime 173 := by norm_num

theorem sp181 : Nat.Prime 181 := by norm_num

theorem sp223 : Nat.Prime 223 := by norm_num

theorem sp227 : Nat.Prime 227 := by norm_num

theorem sp233 : Nat.Prime 233 := by norm_num

theorem sp257 : Nat.Prime 257 := by norm_num

theorem sp281 : Nat.Prime 281 := by norm_num

theorem sp311 : Nat.Prime 311 := by norm_num

theorem sp313 : Nat.Prime 313 := by norm_num

theorem sp349 : Nat.Prime 349 := by norm_num

theorem sp373 : Nat.Prime 373 := by norm_num

theorem sp383 : Nat.Prime 383 := by norm_num

theorem sp409 : Nat.Prime 409 := by norm_num

theorem sp421 : Nat.Prime 421 := by norm_num

theorem sp431 : Nat.Prime 431 := by norm_num

theorem sp487 : Nat.Prime 487 := by norm_num

theorem sp491 : Nat.Prime 491 := by norm_num

theorem sp601 : Nat.Prime 601 := by norm_num

theorem sp613 : Nat.Prime 613 := by norm_num

theorem sp617 : Nat.Prime 617 := by norm_num

theorem sp619 : Nat.Prime 619 := by norm_num

theorem sp653 : Nat.Prime 653 := by norm_num

theorem sp691 : Nat.Prime 691 := by norm_num

theorem sp701 : Nat.Prime 701 := by norm_num

theorem sp733 : Nat.Prime 733 := by norm_num

theorem sp797 : Nat.Prime 797 := by norm_num

theorem sp811 : Nat.Prime 811 := by norm_num

theorem sp887 : Nat.Prime 887 := by norm_num

theorem sp1049 : Nat.Prime 1049 := by norm_num

theorem sp1097 : Nat.Prime 1097 := by norm_num

theorem sp1123 : Nat.Prime 1123 := by norm_num

theorem sp1217 : Nat.Prime 1217 := by norm_num

theorem sp1409 : Nat.Prime 1409 := by norm_num

theorem sp1499 : Nat.Prime 1499 := by norm_num

theorem sp1597 : Nat.Prime 1597 := by norm_num

theorem sp1613 : Nat.Prime 1613 := by norm_num

theorem sp1723 : Nat.Prime 1723 := by norm_num

theorem sp1777 : Nat.Prime 1777 := by norm_num

theorem sp1789 : Nat.Prime 1789 := by norm_num

theorem sp1811 : Nat.Prime 1811 := by norm_num

theorem sp1861 : Nat.Prime 1861 := by norm_num

theorem sp2017 : Nat.Prime 2017 := by norm_num

theorem sp2143 : Nat.Prime 2143 := by norm_num

theorem sp2267 : Nat.Prime 2267 := by norm_num

theorem sp2293 : Nat.Prime 2293 := by norm_num

theorem sp2393 : Nat.Prime 2393 := by norm_num

theorem sp2441 : Nat.Prime 2441 := by norm_num

theorem sp2521 : Nat.Prime 2521 := by norm_num

theorem sp2591 : Nat.Prime 2591 := by norm_num

theorem sp2663 : Nat.Prime 2663 := by norm_num

theorem sp3371 : Nat.Prime 3371 := by norm_num

theorem sp3373 : Nat.Prime 3373 := by norm_num

theorem sp3673 : Nat.Prime 3673 := by norm_num

theorem sp4007 : Nat.Prime 4007 := by norm_num

theorem sp4019 : Nat.Prime 4019 := by norm_num

theorem sp4283 : Nat.Prime 4283 := by norm_num

theorem sp4723 : Nat.Prime 4723 := by norm_num

theorem sp4751 : Nat.Prime 4751 := by norm_num

theorem sp4793 : Nat.Prime 4793 := by norm_num

theorem sp4919 : Nat.Prime 4919 := by norm_num

theorem sp5297 : Nat.Prime 5297 := by norm_num

theorem sp5333 : Nat.Prime 5333 := by norm_num

theorem sp5419 : Nat.Prime 5419 := by norm_num

theorem sp5851 : Nat.Prime 5851 := by norm_num

theorem sp6763 : Nat.Prime 6763 := by norm_num

theorem sp6779 : Nat.Prime 6779 := by norm_num

theorem sp6791 : Nat.Prime 6791 := by norm_num

theorem sp7019 : Nat.Prime 7019 := by norm_num

theorem sp8171 : Nat.Prime 8171 := by norm_num

theorem sp10847 : Nat.Prime 10847 := by norm_num

theorem sp12637 : Nat.Prime 12637 := by norm_num

theorem sp13159 : Nat.Prime 13159 := by norm_num

theorem sp13619 : Nat.Prime 13619 := by norm_num

theorem sp13913 : Nat.Prime 13913 := by norm_num

theorem sp14033 : Nat.Prime 14033 := by norm_num

theorem sp14149 : Nat.Prime 14149 := by norm_num

theorem sp14293 : Nat.Prime 14293 := by norm_num

theorem sp14621 : Nat.Prime 14621 := by norm_num

theorem sp14887 : Nat.Prime 14887 := by norm_num

theorem sp14929 : Nat.Prime 14929 := by norm_num

theorem sp17137 : Nat.Prime 17137 := by norm_num

theorem sp26317 : Nat.Prime 26317 := by norm_num

theorem sp26669 : Nat.Prime 26669 := by norm_num

theorem sp29411 : Nat.Prime 29411 := by norm_num

theorem sp30313 : Nat.Prime 30313 := by norm_num

theorem sp32429 : Nat.Prime 32429 := by norm_num

theorem sp37139 : Nat.Prime 37139 := by norm_num

theorem sp37447 : Nat.Prime 37447 := by norm_num

theorem sp37507 : Nat.Prime 37507 := by norm_num

theorem sp39383 : Nat.Prime 39383 := by norm_num

theorem sp45161 : Nat.Prime 45161 := by norm_num

theorem pr50093 : Nat.Prime 50093 :=
  prime_of_lucasOK 50093 2 [(2, 2), (7, 1), (1789, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp1789 fs_nil)))

theorem pr51239 : Nat.Prime 51239 :=
  prime_of_lucasOK 51239 23 [(2, 1), (11, 1), (17, 1), (137, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp11 (fs_cons sp17 (fs_cons sp137 fs_nil))))

theorem pr52511 : Nat.Prime 52511 :=
  prime_of_lucasOK 52511 7 [(2, 1), (5, 1), (59, 1), (89, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp59 (fs_cons sp89 fs_nil))))

theorem pr63913 : Nat.Prime 63913 :=
  prime_of_lucasOK 63913 13 [(2, 3), (3, 1), (2663, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp2663 fs_nil)))

theorem pr106621 : Nat.Prime 106621 :=
  prime_of_lucasOK 106621 10 [(2, 2), (3, 1), (5, 1), (1777, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp1777 fs_nil))))

theorem pr116969 : Nat.Prime 116969 :=
  prime_of_lucasOK 116969 3 [(2, 3), (14621, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp14621 fs_nil))

theorem pr117671 : Nat.Prime 117671 :=
  prime_of_lucasOK 117671 11 [(2, 1), (5, 1), (7, 1), (41, 2)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp7 (fs_cons sp41 fs_nil))))

theorem pr128983 : Nat.Prime 128983 :=
  prime_of_lucasOK 128983 3 [(2, 1), (3, 1), (7, 1), (37, 1), (83, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons sp37 (fs_cons sp83 fs_nil)))))

theorem pr137909 : Nat.Prime 137909 :=
  prime_of_lucasOK 137909 2 [(2, 2), (23, 1), (1499, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp23 (fs_cons sp1499 fs_nil)))

theorem pr222977 : Nat.Prime 222977 :=
  prime_of_lucasOK 222977 6 [(2, 8), (13, 1), (67, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp13 (fs_cons sp67 fs_nil)))

theorem pr231461 : Nat.Prime 231461 :=
  prime_of_lucasOK 231461 2 [(2, 2), (5, 1), (71, 1), (163, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp71 (fs_cons sp163 fs_nil))))

theorem pr261451 : Nat.Prime 261451 :=
  prime_of_lucasOK 261451 7 [(2, 1), (3, 2), (5, 2), (7, 1), (83, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp7 (fs_cons sp83 fs_nil)))))

theorem pr285533 : Nat.Prime 285533 :=
  prime_of_lucasOK 285533 2 [(2, 2), (13, 1), (17, 2), (19, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp13 (fs_cons sp17 (fs_cons sp19 fs_nil))))

theorem pr448367 : Nat.Prime 448367 :=
  prime_of_lucasOK 448367 10 [(2, 1), (37, 1), (73, 1), (83, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp37 (fs_cons sp73 (fs_cons sp83 fs_nil))))

theorem pr481067 : Nat.Prime 481067 :=
  prime_of_lucasOK 481067 2 [(2, 1), (17, 1), (14149, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp17 (fs_cons sp14149 fs_nil)))

theorem pr490627 : Nat.Prime 490627 :=
  prime_of_lucasOK 490627 2 [(2, 1), (3, 2), (97, 1), (281, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp97 (fs_cons sp281 fs_nil))))

theorem pr549319 : Nat.Prime 549319 :=
  prime_of_lucasOK 549319 3 [(2, 1), (3, 1), (7, 1), (11, 1), (29, 1), (41, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons sp11 (fs_cons sp29 (fs_cons sp41 fs_nil))))))

theorem pr569323 : Nat.Prime 569323 :=
  prime_of_lucasOK 569323 2 [(2, 1), (3, 3), (13, 1), (811, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp13 (fs_cons sp811 fs_nil))))

theorem pr577009 : Nat.Prime 577009 :=
  prime_of_lucasOK 577009 14 [(2, 4), (3, 2), (4007, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp4007 fs_nil)))

theorem pr789511 : Nat.Prime 789511 :=
  prime_of_lucasOK 789511 7 [(2, 1), (3, 1), (5, 1), (26317, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp26317 fs_nil))))

theorem pr900169 : Nat.Prime 900169 :=
  prime_of_lucasOK 900169 11 [(2, 3), (3, 1), (37507, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp37507 fs_nil)))

theorem pr967721 : Nat.Prime 967721 :=
  prime_of_lucasOK 967721 3 [(2, 3), (5, 1), (13, 1), (1861, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp13 (fs_cons sp1861 fs_nil))))

theorem pr1565023 : Nat.Prime 1565023 :=
  prime_of_lucasOK 1565023 3 [(2, 1), (3, 1), (109, 1), (2393, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp109 (fs_cons sp2393 fs_nil))))

theorem pr1842229 : Nat.Prime 1842229 :=
  prime_of_lucasOK 1842229 2 [(2, 2), (3, 2), (73, 1), (701, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp73 (fs_cons sp701 fs_nil))))

theorem pr1935443 : Nat.Prime 1935443 :=
  prime_of_lucasOK 1935443 2 [(2, 1), (967721, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr967721 fs_nil))

theorem pr2485507 : Nat.Prime 2485507 :=
  prime_of_lucasOK 2485507 2 [(2, 1), (3, 1), (61, 1), (6791, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp61 (fs_cons sp6791 fs_nil))))

theorem pr2684347 : Nat.Prime 2684347 :=
  prime_of_lucasOK 2684347 2 [(2, 1), (3, 1), (7, 1), (63913, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons pr63913 fs_nil))))

theorem pr2813519 : Nat.Prime 2813519 :=
  prime_of_lucasOK 2813519 7 [(2, 1), (383, 1), (3673, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp383 (fs_cons sp3673 fs_nil)))

theorem pr3278557 : Nat.Prime 3278557 :=
  prime_of_lucasOK 3278557 6 [(2, 2), (3, 5), (3373, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp3373 fs_nil)))

theorem pr5919107 : Nat.Prime 5919107 :=
  prime_of_lucasOK 5919107 2 [(2, 1), (691, 1), (4283, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp691 (fs_cons sp4283 fs_nil)))

theorem pr6684773 : Nat.Prime 6684773 :=
  prime_of_lucasOK 6684773 2 [(2, 2), (127, 1), (13159, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp127 (fs_cons sp13159 fs_nil)))

theorem pr7155961 : Nat.Prime 7155961 :=
  prime_of_lucasOK 7155961 11 [(2, 3), (3, 1), (5, 1), (7, 2), (1217, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp7 (fs_cons sp1217 fs_nil)))))

theorem pr8659207 : Nat.Prime 8659207 :=
  prime_of_lucasOK 8659207 3 [(2, 1), (3, 2), (481067, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons pr481067 fs_nil)))

theorem pr8911241 : Nat.Prime 8911241 :=
  prime_of_lucasOK 8911241 3 [(2, 3), (5, 1), (13, 1), (17137, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp13 (fs_cons sp17137 fs_nil))))

theorem pr12033037 : Nat.Prime 12033037 :=
  prime_of_lucasOK 12033037 2 [(2, 2), (3, 4), (37139, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp37139 fs_nil)))

theorem pr22081849 : Nat.Prime 22081849 :=
  prime_of_lucasOK 22081849 14 [(2, 3), (3, 1), (653, 1), (1409, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp653 (fs_cons sp1409 fs_nil))))

theorem pr29634691 : Nat.Prime 29634691 :=
  prime_of_lucasOK 29634691 3 [(2, 1), (3, 1), (5, 1), (71, 1), (13913, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp71 (fs_cons sp13913 fs_nil)))))

theorem pr60247553 : Nat.Prime 60247553 :=
  prime_of_lucasOK 60247553 3 [(2, 9), (117671, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr117671 fs_nil))

theorem pr67108633 : Nat.Prime 67108633 :=
  prime_of_lucasOK 67108633 5 [(2, 3), (3, 1), (71, 1), (39383, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp71 (fs_cons sp39383 fs_nil))))

theorem pr88327397 : Nat.Prime 88327397 :=
  prime_of_lucasOK 88327397 2 [(2, 2), (22081849, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr22081849 fs_nil))

theorem pr103816267 : Nat.Prime 103816267 :=
  prime_of_lucasOK 103816267 2 [(2, 1), (3, 1), (19, 1), (61, 1), (14929, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp19 (fs_cons sp61 (fs_cons sp14929 fs_nil)))))

theorem pr138547313 : Nat.Prime 138547313 :=
  prime_of_lucasOK 138547313 3 [(2, 4), (8659207, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr8659207 fs_nil))

theorem pr139583603 : Nat.Prime 139583603 :=
  prime_of_lucasOK 139583603 2 [(2, 1), (313, 1), (222977, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp313 (fs_cons pr222977 fs_nil)))

theorem pr156653479 : Nat.Prime 156653479 :=
  prime_of_lucasOK 156653479 3 [(2, 1), (3, 2), (31, 1), (53, 1), (5297, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp31 (fs_cons sp53 (fs_cons sp5297 fs_nil)))))

theorem pr195225761 : Nat.Prime 195225761 :=
  prime_of_lucasOK 195225761 3 [(2, 5), (5, 1), (19, 1), (149, 1), (431, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp19 (fs_cons sp149 (fs_cons sp431 fs_nil)))))

theorem pr200658401 : Nat.Prime 200658401 :=
  prime_of_lucasOK 200658401 3 [(2, 5), (5, 2), (37, 1), (6779, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp37 (fs_cons sp6779 fs_nil))))

theorem pr211196651 : Nat.Prime 211196651 :=
  prime_of_lucasOK 211196651 2 [(2, 1), (5, 2), (7, 1), (43, 1), (14033, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp7 (fs_cons sp43 (fs_cons sp14033 fs_nil)))))

theorem pr253544513 : Nat.Prime 253544513 :=
  prime_of_lucasOK 253544513 5 [(2, 6), (13, 1), (19, 1), (43, 1), (373, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp13 (fs_cons sp19 (fs_cons sp43 (fs_cons sp373 fs_nil)))))

theorem pr258347039 : Nat.Prime 258347039 :=
  prime_of_lucasOK 258347039 11 [(2, 1), (2521, 1), (51239, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp2521 (fs_cons pr51239 fs_nil)))

theorem pr277094627 : Nat.Prime 277094627 :=
  prime_of_lucasOK 277094627 2 [(2, 1), (138547313, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr138547313 fs_nil))

theorem pr326320469 : Nat.Prime 326320469 :=
  prime_of_lucasOK 326320469 2 [(2, 2), (107, 1), (421, 1), (1811, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp107 (fs_cons sp421 (fs_cons sp1811 fs_nil))))

theorem pr348029317 : Nat.Prime 348029317 :=
  prime_of_lucasOK 348029317 5 [(2, 2), (3, 2), (2017, 1), (4793, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp2017 (fs_cons sp4793 fs_nil))))

theorem pr1561806089 : Nat.Prime 1561806089 :=
  prime_of_lucasOK 1561806089 3 [(2, 3), (195225761, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr195225761 fs_nil))

theorem pr1731880567 : Nat.Prime 1731880567 :=
  prime_of_lucasOK 1731880567 3 [(2, 1), (3, 2), (13, 2), (569323, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp13 (fs_cons pr569323 fs_nil))))

theorem pr2312661067 : Nat.Prime 2312661067 :=
  prime_of_lucasOK 2312661067 3 [(2, 1), (3, 1), (109, 1), (1049, 1), (3371, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp109 (fs_cons sp1049 (fs_cons sp3371 fs_nil)))))

theorem pr2708556623 : Nat.Prime 2708556623 :=
  prime_of_lucasOK 2708556623 5 [(2, 1), (5851, 1), (231461, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5851 (fs_cons pr231461 fs_nil)))

theorem pr4708002251 : Nat.Prime 4708002251 :=
  prime_of_lucasOK 4708002251 7 [(2, 1), (5, 3), (7, 1), (23, 1), (116969, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp7 (fs_cons sp23 (fs_cons pr116969 fs_nil)))))

theorem pr7688892451 : Nat.Prime 7688892451 :=
  prime_of_lucasOK 7688892451 7 [(2, 1), (3, 1), (5, 2), (19, 1), (89, 1), (30313, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp19 (fs_cons sp89 (fs_cons sp30313 fs_nil))))))

theorem pr8065763351 : Nat.Prime 8065763351 :=
  prime_of_lucasOK 8065763351 7 [(2, 1), (5, 2), (617, 1), (261451, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp617 (fs_cons pr261451 fs_nil))))

theorem pr9416004503 : Nat.Prime 9416004503 :=
  prime_of_lucasOK 9416004503 5 [(2, 1), (4708002251, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr4708002251 fs_nil))

theorem pr15820311083 : Nat.Prime 15820311083 :=
  prime_of_lucasOK 15820311083 2 [(2, 1), (61, 1), (67, 1), (1935443, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp61 (fs_cons sp67 (fs_cons pr1935443 fs_nil))))

theorem pr18307419751 : Nat.Prime 18307419751 :=
  prime_of_lucasOK 18307419751 17 [(2, 1), (3, 2), (5, 3), (59, 1), (137909, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp59 (fs_cons pr137909 fs_nil)))))

theorem pr34359731933 : Nat.Prime 34359731933 :=
  prime_of_lucasOK 34359731933 2 [(2, 2), (14887, 1), (577009, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp14887 (fs_cons pr577009 fs_nil)))

theorem pr81836015873 : Nat.Prime 81836015873 :=
  prime_of_lucasOK 81836015873 3 [(2, 8), (13, 1), (2267, 1), (10847, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp13 (fs_cons sp2267 (fs_cons sp10847 fs_nil))))

theorem pr123222633319 : Nat.Prime 123222633319 :=
  prime_of_lucasOK 123222633319 7 [(2, 1), (3, 5), (253544513, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons pr253544513 fs_nil)))

theorem pr160097923913 : Nat.Prime 160097923913 :=
  prime_of_lucasOK 160097923913 5 [(2, 3), (17, 1), (2143, 1), (549319, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp17 (fs_cons sp2143 (fs_cons pr549319 fs_nil))))

theorem pr169155633923 : Nat.Prime 169155633923 :=
  prime_of_lucasOK 169155633923 2 [(2, 1), (11, 1), (7688892451, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp11 (fs_cons pr7688892451 fs_nil)))

theorem pr501781600261 : Nat.Prime 501781600261 :=
  prime_of_lucasOK 501781600261 10 [(2, 2), (3, 2), (5, 1), (311, 1), (1097, 1), (8171, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp311 (fs_cons sp1097 (fs_cons sp8171 fs_nil))))))

theorem pr2274545264983 : Nat.Prime 2274545264983 :=
  prime_of_lucasOK 2274545264983 3 [(2, 1), (3, 1), (47, 1), (8065763351, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp47 (fs_cons pr8065763351 fs_nil))))

theorem pr4159845193451 : Nat.Prime 4159845193451 :=
  prime_of_lucasOK 4159845193451 2 [(2, 1), (5, 2), (45161, 1), (1842229, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp45161 (fs_cons pr1842229 fs_nil))))

theorem pr21309357987989 : Nat.Prime 21309357987989 :=
  prime_of_lucasOK 21309357987989 3 [(2, 2), (7, 1), (61, 1), (421, 1), (29634691, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp61 (fs_cons sp421 (fs_cons pr29634691 fs_nil)))))

theorem pr81262115803247 : Nat.Prime 81262115803247 :=
  prime_of_lucasOK 81262115803247 5 [(2, 1), (7, 1), (2143, 1), (2708556623, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp2143 (fs_cons pr2708556623 fs_nil))))

theorem pr608080962331121 : Nat.Prime 608080962331121 :=
  prime_of_lucasOK 608080962331121 3 [(2, 4), (5, 1), (79, 1), (1597, 1), (60247553, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp79 (fs_cons sp1597 (fs_cons pr60247553 fs_nil)))))

theorem pr965494822238521 : Nat.Prime 965494822238521 :=
  prime_of_lucasOK 965494822238521 17 [(2, 3), (3, 1), (5, 1), (7, 1), (128983, 1), (8911241, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp7 (fs_cons pr128983 (fs_cons pr8911241 fs_nil))))))

theorem pr11265187220572981 : Nat.Prime 11265187220572981 :=
  prime_of_lucasOK 11265187220572981 2 [(2, 2), (3, 1), (5, 1), (43, 1), (173, 1), (181, 1), (311, 1), (448367, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp43 (fs_cons sp173 (fs_cons sp181 (fs_cons sp311 (fs_cons pr448367 fs_nil))))))))

theorem pr163245522775933337 : Nat.Prime 163245522775933337 :=
  prime_of_lucasOK 163245522775933337 3 [(2, 3), (431, 1), (491, 1), (29411, 1), (3278557, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp431 (fs_cons sp491 (fs_cons sp29411 (fs_cons pr3278557 fs_nil)))))

theorem pr449920587163150787 : Nat.Prime 449920587163150787 :=
  prime_of_lucasOK 449920587163150787 2 [(2, 1), (233, 1), (965494822238521, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp233 (fs_cons pr965494822238521 fs_nil)))

/-! ### The 45 unordered odd-sum cases -/

lemma case_0_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 1)
    (hb : 2 * 1 + 3 ≤ q) (hso : so1 q 0 1 = true ∨ so1 q 1 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 1 = 7 := by
  have hprod : ([2, 3, 5] : List ℕ).prod = Dn1 0 1 := by decide +kernel
  have hall : ([2, 3, 5] : List ℕ).all (okp1 0 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 3, 5] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp3 (np_cons sp5 np_nil))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_0_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 3)
    (hb : 2 * 3 + 3 ≤ q) (hso : so1 q 0 3 = true ∨ so1 q 3 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 3 = 7 := by
  have hprod : ([2, 2, 3, 3, 227] : List ℕ).prod = Dn1 0 3 := by decide +kernel
  have hall : ([2, 2, 3, 3, 227] : List ℕ).all (okp1 0 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 227] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp227 np_nil))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_0_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 5)
    (hb : 2 * 5 + 3 ≤ q) (hso : so1 q 0 5 = true ∨ so1 q 5 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 5 = 7 := by
  have hprod : ([2, 2, 5, 5, 13, 1613] : List ℕ).prod = Dn1 0 5 := by decide +kernel
  have hall : ([2, 2, 5, 5, 13, 1613] : List ℕ).all (okp1 0 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 5, 5, 13, 1613] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons sp13 (np_cons sp1613 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_0_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 7)
    (hb : 2 * 7 + 3 ≤ q) (hso : so1 q 0 7 = true ∨ so1 q 7 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 7 = 7 := by
  have hprod : ([2, 2, 2, 5, 17, 789511] : List ℕ).prod = Dn1 0 7 := by decide +kernel
  have hall : ([2, 2, 2, 5, 17, 789511] : List ℕ).all (okp1 0 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 5, 17, 789511] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp17 (np_cons pr789511 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_0_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 9)
    (hb : 2 * 9 + 3 ≤ q) (hso : so1 q 0 9 = true ∨ so1 q 9 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 9 = 7 := by
  have hprod : ([2, 2, 3, 3, 37, 53, 73, 26669] : List ℕ).prod = Dn1 0 9 := by decide +kernel
  have hall : ([2, 2, 3, 3, 37, 53, 73, 26669] : List ℕ).all (okp1 0 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 37, 53, 73, 26669] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp37 (np_cons sp53 (np_cons sp73 (np_cons sp26669 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_0_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 11)
    (hb : 2 * 11 + 3 ≤ q) (hso : so1 q 0 11 = true ∨ so1 q 11 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 11 = 7 := by
  have hprod : ([2, 2, 2, 5, 5, 1123, 156653479] : List ℕ).prod = Dn1 0 11 := by decide +kernel
  have hall : ([2, 2, 2, 5, 5, 1123, 156653479] : List ℕ).all (okp1 0 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 5, 5, 1123, 156653479] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons sp1123 (np_cons pr156653479 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_0_13 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 13)
    (hb : 2 * 13 + 3 ≤ q) (hso : so1 q 0 13 = true ∨ so1 q 13 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 13 = 7 := by
  have hprod : ([2, 2, 2, 3, 29, 50093, 258347039] : List ℕ).prod = Dn1 0 13 := by decide +kernel
  have hall : ([2, 2, 2, 3, 29, 50093, 258347039] : List ℕ).all (okp1 0 13) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 29, 50093, 258347039] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp29 (np_cons pr50093 (np_cons pr258347039 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_0_15 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 15)
    (hb : 2 * 15 + 3 ≤ q) (hso : so1 q 0 15 = true ∨ so1 q 15 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 15 = 7 := by
  have hprod : ([2, 2, 2, 2, 53, 5419, 501781600261] : List ℕ).prod = Dn1 0 15 := by decide +kernel
  have hall : ([2, 2, 2, 2, 53, 5419, 501781600261] : List ℕ).all (okp1 0 15) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 53, 5419, 501781600261] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp53 (np_cons sp5419 (np_cons pr501781600261 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_0_17 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 0 17)
    (hb : 2 * 17 + 3 ≤ q) (hso : so1 q 0 17 = true ∨ so1 q 17 0 = true) :
    q = 17 ∧ 0 = 0 ∧ 17 = 7 := by
  have hprod : ([2, 2, 7, 37, 109, 285533, 18307419751] : List ℕ).prod = Dn1 0 17 := by decide +kernel
  have hall : ([2, 2, 7, 37, 109, 285533, 18307419751] : List ℕ).all (okp1 0 17) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 7, 37, 109, 285533, 18307419751] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp37 (np_cons sp109 (np_cons pr285533 (np_cons pr18307419751 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_1_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 1 2)
    (hb : 2 * 2 + 3 ≤ q) (hso : so1 q 1 2 = true ∨ so1 q 2 1 = true) :
    q = 17 ∧ 1 = 0 ∧ 2 = 7 := by
  have hprod : ([2, 2, 5, 409] : List ℕ).prod = Dn1 1 2 := by decide +kernel
  have hall : ([2, 2, 5, 409] : List ℕ).all (okp1 1 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 5, 409] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp409 np_nil)))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_1_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 1 4)
    (hb : 2 * 4 + 3 ≤ q) (hso : so1 q 1 4 = true ∨ so1 q 4 1 = true) :
    q = 17 ∧ 1 = 0 ∧ 4 = 7 := by
  have hprod : ([2, 2, 3, 37, 4723] : List ℕ).prod = Dn1 1 4 := by decide +kernel
  have hall : ([2, 2, 3, 37, 4723] : List ℕ).all (okp1 1 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 37, 4723] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp37 (np_cons sp4723 np_nil))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_1_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 1 6)
    (hb : 2 * 6 + 3 ≤ q) (hso : so1 q 1 6 = true ∨ so1 q 6 1 = true) :
    q = 17 ∧ 1 = 0 ∧ 6 = 7 := by
  have hprod : ([2, 2, 2, 67108633] : List ℕ).prod = Dn1 1 6 := by decide +kernel
  have hall : ([2, 2, 2, 67108633] : List ℕ).all (okp1 1 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 67108633] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr67108633 np_nil)))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_1_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 1 8)
    (hb : 2 * 8 + 3 ≤ q) (hso : so1 q 1 8 = true ∨ so1 q 8 1 = true) :
    q = 17 ∧ 1 = 0 ∧ 8 = 7 := by
  have hprod : ([2, 2, 34359731933] : List ℕ).prod = Dn1 1 8 := by decide +kernel
  have hall : ([2, 2, 34359731933] : List ℕ).all (okp1 1 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 34359731933] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons pr34359731933 np_nil))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_1_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 1 10)
    (hb : 2 * 10 + 3 ≤ q) (hso : so1 q 1 10 = true ∨ so1 q 10 1 = true) :
    q = 17 ∧ 1 = 0 ∧ 10 = 7 := by
  have hprod : ([2, 2, 2, 3, 3, 5, 349, 5333, 52511] : List ℕ).prod = Dn1 1 10 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 5, 349, 5333, 52511] : List ℕ).all (okp1 1 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 5, 349, 5333, 52511] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp5 (np_cons sp349 (np_cons sp5333 (np_cons pr52511 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_1_12 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 1 12)
    (hb : 2 * 12 + 3 ≤ q) (hso : so1 q 1 12 = true ∨ so1 q 12 1 = true) :
    q = 17 ∧ 1 = 0 ∧ 12 = 7 := by
  have hprod : ([2, 2, 2, 3, 3, 5, 11, 2274545264983] : List ℕ).prod = Dn1 1 12 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 5, 11, 2274545264983] : List ℕ).all (okp1 1 12) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 5, 11, 2274545264983] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp5 (np_cons sp11 (np_cons pr2274545264983 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_1_14 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 1 14)
    (hb : 2 * 14 + 3 ≤ q) (hso : so1 q 1 14 = true ∨ so1 q 14 1 = true) :
    q = 17 ∧ 1 = 0 ∧ 14 = 7 := by
  have hprod : ([2, 2, 2, 2, 900169, 160097923913] : List ℕ).prod = Dn1 1 14 := by decide +kernel
  have hall : ([2, 2, 2, 2, 900169, 160097923913] : List ℕ).all (okp1 1 14) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 900169, 160097923913] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr900169 (np_cons pr160097923913 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_1_16 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 1 16)
    (hb : 2 * 16 + 3 ≤ q) (hso : so1 q 1 16 = true ∨ so1 q 16 1 = true) :
    q = 17 ∧ 1 = 0 ∧ 16 = 7 := by
  have hprod : ([2, 2, 2441, 490627, 123222633319] : List ℕ).prod = Dn1 1 16 := by decide +kernel
  have hall : ([2, 2, 2441, 490627, 123222633319] : List ℕ).all (okp1 1 16) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2441, 490627, 123222633319] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2441 (np_cons pr490627 (np_cons pr123222633319 np_nil))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_2_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 2 3)
    (hb : 2 * 3 + 3 ≤ q) (hso : so1 q 2 3 = true ∨ so1 q 3 2 = true) :
    q = 17 ∧ 2 = 0 ∧ 3 = 7 := by
  have hprod : ([2, 2, 2, 7, 37447] : List ℕ).prod = Dn1 2 3 := by decide +kernel
  have hall : ([2, 2, 2, 7, 37447] : List ℕ).all (okp1 2 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 7, 37447] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp37447 np_nil))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_2_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 2 5)
    (hb : 2 * 5 + 3 ≤ q) (hso : so1 q 2 5 = true ∨ so1 q 5 2 = true) :
    q = 17 ∧ 2 = 0 ∧ 5 = 7 := by
  have hprod : ([2, 2, 2, 5, 5, 2684347] : List ℕ).prod = Dn1 2 5 := by decide +kernel
  have hall : ([2, 2, 2, 5, 5, 2684347] : List ℕ).all (okp1 2 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 5, 5, 2684347] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons pr2684347 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_2_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 2 7)
    (hb : 2 * 7 + 3 ≤ q) (hso : so1 q 2 7 = true ∨ so1 q 7 2 = true) :
    q = 17 ∧ 2 = 0 ∧ 7 = 7 := by
  have hprod : ([2, 2, 2, 2, 5, 257, 6684773] : List ℕ).prod = Dn1 2 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 257, 6684773] : List ℕ).all (okp1 2 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 257, 6684773] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp257 (np_cons pr6684773 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_2_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 2 9)
    (hb : 2 * 9 + 3 ≤ q) (hso : so1 q 2 9 = true ∨ so1 q 9 2 = true) :
    q = 17 ∧ 2 = 0 ∧ 9 = 7 := by
  have hprod : ([2, 2, 2, 43, 14293, 7155961] : List ℕ).prod = Dn1 2 9 := by decide +kernel
  have hall : ([2, 2, 2, 43, 14293, 7155961] : List ℕ).all (okp1 2 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 43, 14293, 7155961] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp43 (np_cons sp14293 (np_cons pr7155961 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_2_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 2 11)
    (hb : 2 * 11 + 3 ≤ q) (hso : so1 q 2 11 = true ∨ so1 q 11 2 = true) :
    q = 17 ∧ 2 = 0 ∧ 11 = 7 := by
  have hprod : ([2, 2, 2, 2, 5, 5, 106621, 211196651] : List ℕ).prod = Dn1 2 11 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 5, 106621, 211196651] : List ℕ).all (okp1 2 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 5, 106621, 211196651] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons pr106621 (np_cons pr211196651 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_2_13 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 2 13)
    (hb : 2 * 13 + 3 ≤ q) (hso : so1 q 2 13 = true ∨ so1 q 13 2 = true) :
    q = 17 ∧ 2 = 0 ∧ 13 = 7 := by
  have hprod : ([2, 2, 2, 2, 59, 613, 1723, 2312661067] : List ℕ).prod = Dn1 2 13 := by decide +kernel
  have hall : ([2, 2, 2, 2, 59, 613, 1723, 2312661067] : List ℕ).all (okp1 2 13) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 59, 613, 1723, 2312661067] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp59 (np_cons sp613 (np_cons sp1723 (np_cons pr2312661067 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_2_15 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 2 15)
    (hb : 2 * 15 + 3 ≤ q) (hso : so1 q 2 15 = true ∨ so1 q 15 2 = true) :
    q = 17 ∧ 2 = 0 ∧ 15 = 7 := by
  have hprod : ([2, 2, 2, 2, 2, 113, 163245522775933337] : List ℕ).prod = Dn1 2 15 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 113, 163245522775933337] : List ℕ).all (okp1 2 15) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 113, 163245522775933337] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp113 (np_cons pr163245522775933337 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_3_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 3 4)
    (hb : 2 * 4 + 3 ≤ q) (hso : so1 q 3 4 = true ∨ so1 q 4 3 = true) :
    q = 17 ∧ 3 = 0 ∧ 4 = 7 := by
  have hprod : ([2, 2, 2, 3, 3, 3, 2485507] : List ℕ).prod = Dn1 3 4 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 3, 2485507] : List ℕ).all (okp1 3 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 3, 2485507] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp3 (np_cons pr2485507 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_3_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 3 6)
    (hb : 2 * 6 + 3 ≤ q) (hso : so1 q 3 6 = true ∨ so1 q 6 3 = true) :
    q = 17 ∧ 3 = 0 ∧ 6 = 7 := by
  have hprod : ([2, 2, 2, 2, 31, 277094627] : List ℕ).prod = Dn1 3 6 := by decide +kernel
  have hall : ([2, 2, 2, 2, 31, 277094627] : List ℕ).all (okp1 3 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 31, 277094627] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp31 (np_cons pr277094627 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_3_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 3 8)
    (hb : 2 * 8 + 3 ≤ q) (hso : so1 q 3 8 = true ∨ so1 q 8 3 = true) :
    q = 17 ∧ 3 = 0 ∧ 8 = 7 := by
  have hprod : ([2, 2, 2, 12637, 348029317] : List ℕ).prod = Dn1 3 8 := by decide +kernel
  have hall : ([2, 2, 2, 12637, 348029317] : List ℕ).all (okp1 3 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 12637, 348029317] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp12637 (np_cons pr348029317 np_nil))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_3_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 3 10)
    (hb : 2 * 10 + 3 ≤ q) (hso : so1 q 3 10 = true ∨ so1 q 10 3 = true) :
    q = 17 ∧ 3 = 0 ∧ 10 = 7 := by
  have hprod : ([2, 2, 2, 2, 3, 2293, 81836015873] : List ℕ).prod = Dn1 3 10 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 2293, 81836015873] : List ℕ).all (okp1 3 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 2293, 81836015873] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp2293 (np_cons pr81836015873 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_3_12 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 3 12)
    (hb : 2 * 12 + 3 ≤ q) (hso : so1 q 3 12 = true ∨ so1 q 12 3 = true) :
    q = 17 ∧ 3 = 0 ∧ 12 = 7 := by
  have hprod : ([2, 2, 2, 2, 3, 79, 608080962331121] : List ℕ).prod = Dn1 3 12 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 79, 608080962331121] : List ℕ).all (okp1 3 12) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 79, 608080962331121] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp79 (np_cons pr608080962331121 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_3_14 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 3 14)
    (hb : 2 * 14 + 3 ≤ q) (hso : so1 q 3 14 = true ∨ so1 q 14 3 = true) :
    q = 17 ∧ 3 = 0 ∧ 14 = 7 := by
  have hprod : ([2, 2, 2, 2, 2, 7, 32429, 81262115803247] : List ℕ).prod = Dn1 3 14 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 7, 32429, 81262115803247] : List ℕ).all (okp1 3 14) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 7, 32429, 81262115803247] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp32429 (np_cons pr81262115803247 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_4_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 4 5)
    (hb : 2 * 5 + 3 ≤ q) (hso : so1 q 4 5 = true ∨ so1 q 5 4 = true) :
    q = 17 ∧ 4 = 0 ∧ 5 = 7 := by
  have hprod : ([2, 2, 2, 11, 1561806089] : List ℕ).prod = Dn1 4 5 := by decide +kernel
  have hall : ([2, 2, 2, 11, 1561806089] : List ℕ).all (okp1 4 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 11, 1561806089] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp11 (np_cons pr1561806089 np_nil))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_4_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 4 7)
    (hb : 2 * 7 + 3 ≤ q) (hso : so1 q 4 7 = true ∨ so1 q 7 4 = true) :
    q = 17 ∧ 4 = 0 ∧ 7 = 7 := by
  have hprod : ([2, 2, 2, 2, 139, 15820311083] : List ℕ).prod = Dn1 4 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 139, 15820311083] : List ℕ).all (okp1 4 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 139, 15820311083] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp139 (np_cons pr15820311083 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_4_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 4 9)
    (hb : 2 * 9 + 3 ≤ q) (hso : so1 q 4 9 = true ∨ so1 q 9 4 = true) :
    q = 17 ∧ 4 = 0 ∧ 9 = 7 := by
  have hprod : ([2, 2, 2, 3, 3, 223, 4019, 139583603] : List ℕ).prod = Dn1 4 9 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 223, 4019, 139583603] : List ℕ).all (okp1 4 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 223, 4019, 139583603] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp223 (np_cons sp4019 (np_cons pr139583603 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_4_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 4 11)
    (hb : 2 * 11 + 3 ≤ q) (hso : so1 q 4 11 = true ∨ so1 q 11 4 = true) :
    q = 17 ∧ 4 = 0 ∧ 11 = 7 := by
  have hprod : ([2, 2, 2, 2, 6763, 21309357987989] : List ℕ).prod = Dn1 4 11 := by decide +kernel
  have hall : ([2, 2, 2, 2, 6763, 21309357987989] : List ℕ).all (okp1 4 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 6763, 21309357987989] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp6763 (np_cons pr21309357987989 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_4_13 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 4 13)
    (hb : 2 * 13 + 3 ≤ q) (hso : so1 q 4 13 = true ∨ so1 q 13 4 = true) :
    q = 17 ∧ 4 = 0 ∧ 13 = 7 := by
  have hprod : ([2, 2, 2, 2, 3, 601, 4919, 4159845193451] : List ℕ).prod = Dn1 4 13 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 601, 4919, 4159845193451] : List ℕ).all (okp1 4 13) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 601, 4919, 4159845193451] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp601 (np_cons sp4919 (np_cons pr4159845193451 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_5_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 5 6)
    (hb : 2 * 6 + 3 ≤ q) (hso : so1 q 5 6 = true ∨ so1 q 6 5 = true) :
    q = 17 ∧ 5 = 0 ∧ 6 = 7 := by
  have hprod : ([2, 2, 2, 2, 13, 169155633923] : List ℕ).prod = Dn1 5 6 := by decide +kernel
  have hall : ([2, 2, 2, 2, 13, 169155633923] : List ℕ).all (okp1 5 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 13, 169155633923] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp13 (np_cons pr169155633923 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_5_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 5 8)
    (hb : 2 * 8 + 3 ≤ q) (hso : so1 q 5 8 = true ∨ so1 q 8 5 = true) :
    q = 17 ∧ 5 = 0 ∧ 8 = 7 := by
  have hprod : ([2, 2, 2, 109, 1097, 9416004503] : List ℕ).prod = Dn1 5 8 := by decide +kernel
  have hall : ([2, 2, 2, 109, 1097, 9416004503] : List ℕ).all (okp1 5 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 109, 1097, 9416004503] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp109 (np_cons sp1097 (np_cons pr9416004503 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_5_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 5 10)
    (hb : 2 * 10 + 3 ≤ q) (hso : so1 q 5 10 = true ∨ so1 q 10 5 = true) :
    q = 17 ∧ 5 = 0 ∧ 10 = 7 := by
  have hprod : ([2, 2, 2, 2, 5, 88327397, 326320469] : List ℕ).prod = Dn1 5 10 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 88327397, 326320469] : List ℕ).all (okp1 5 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 88327397, 326320469] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons pr88327397 (np_cons pr326320469 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_5_12 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 5 12)
    (hb : 2 * 12 + 3 ≤ q) (hso : so1 q 5 12 = true ∨ so1 q 12 5 = true) :
    q = 17 ∧ 5 = 0 ∧ 12 = 7 := by
  have hprod : ([2, 2, 2, 2, 5, 5, 131, 11265187220572981] : List ℕ).prod = Dn1 5 12 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 5, 131, 11265187220572981] : List ℕ).all (okp1 5 12) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 5, 131, 11265187220572981] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons sp131 (np_cons pr11265187220572981 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_6_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 6 7)
    (hb : 2 * 7 + 3 ≤ q) (hso : so1 q 6 7 = true ∨ so1 q 7 6 = true) :
    q = 17 ∧ 6 = 0 ∧ 7 = 7 := by
  have hprod : ([2, 2, 2, 2, 2, 103, 13619, 200658401] : List ℕ).prod = Dn1 6 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 103, 13619, 200658401] : List ℕ).all (okp1 6 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 103, 13619, 200658401] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp103 (np_cons sp13619 (np_cons pr200658401 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_6_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 6 9)
    (hb : 2 * 9 + 3 ≤ q) (hso : so1 q 6 9 = true ∨ so1 q 9 6 = true) :
    q = 17 ∧ 6 = 0 ∧ 9 = 7 := by
  have hprod : ([2, 2, 2, 2, 887, 1565023, 103816267] : List ℕ).prod = Dn1 6 9 := by decide +kernel
  have hall : ([2, 2, 2, 2, 887, 1565023, 103816267] : List ℕ).all (okp1 6 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 887, 1565023, 103816267] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp887 (np_cons pr1565023 (np_cons pr103816267 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_6_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 6 11)
    (hb : 2 * 11 + 3 ≤ q) (hso : so1 q 6 11 = true ∨ so1 q 11 6 = true) :
    q = 17 ∧ 6 = 0 ∧ 11 = 7 := by
  have hprod : ([2, 2, 2, 2, 2, 41, 449920587163150787] : List ℕ).prod = Dn1 6 11 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 41, 449920587163150787] : List ℕ).all (okp1 6 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 41, 449920587163150787] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp41 (np_cons pr449920587163150787 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_7_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 7 8)
    (hb : 2 * 8 + 3 ≤ q) (hso : so1 q 7 8 = true ∨ so1 q 8 7 = true) :
    q = 17 ∧ 7 = 0 ∧ 8 = 7 := by
  have hprod : ([2, 2, 2, 2, 17, 487, 619, 4751, 5919107] : List ℕ).prod = Dn1 7 8 := by decide +kernel
  have hall : ([2, 2, 2, 2, 17, 487, 619, 4751, 5919107] : List ℕ).all (okp1 7 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 17, 487, 619, 4751, 5919107] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp17 (np_cons sp487 (np_cons sp619 (np_cons sp4751 (np_cons pr5919107 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_7_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 7 10)
    (hb : 2 * 10 + 3 ≤ q) (hso : so1 q 7 10 = true ∨ so1 q 10 7 = true) :
    q = 17 ∧ 7 = 0 ∧ 10 = 7 := by
  have hprod : ([2, 2, 2, 2, 2, 5, 23, 733, 2591, 7019, 12033037] : List ℕ).prod = Dn1 7 10 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 5, 23, 733, 2591, 7019, 12033037] : List ℕ).all (okp1 7 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 5, 23, 733, 2591, 7019, 12033037] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp23 (np_cons sp733 (np_cons sp2591 (np_cons sp7019 (np_cons pr12033037 np_nil))))))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma case_8_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn1 8 9)
    (hb : 2 * 9 + 3 ≤ q) (hso : so1 q 8 9 = true ∨ so1 q 9 8 = true) :
    q = 17 ∧ 8 = 0 ∧ 9 = 7 := by
  have hprod : ([2, 2, 2, 19, 797, 2813519, 1731880567] : List ℕ).prod = Dn1 8 9 := by decide +kernel
  have hall : ([2, 2, 2, 19, 797, 2813519, 1731880567] : List ℕ).all (okp1 8 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 19, 797, 2813519, 1731880567] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp19 (np_cons sp797 (np_cons pr2813519 (np_cons pr1731880567 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp1_elim hq5 hb hso (List.all_eq_true.mp hall q hmem)

lemma dispatch (i j q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hle : i ≤ j) (hsum : i + j ≤ 17) (hpar : (i + j) % 2 = 1)
    (hd : q ∣ Dn1 i j) (hb : 2 * j + 3 ≤ q)
    (hso : so1 q i j = true ∨ so1 q j i = true) :
    q = 17 ∧ i = 0 ∧ j = 7 := by
  have hi : i ≤ 8 := by omega
  interval_cases i
  · have hj : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 9 ∨ j = 11 ∨ j = 13 ∨ j = 15 ∨ j = 17 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_0_1 q hq hq5 hd hb hso
    · exact case_0_3 q hq hq5 hd hb hso
    · exact case_0_5 q hq hq5 hd hb hso
    · exact case_0_7 q hq hq5 hd hb hso
    · exact case_0_9 q hq hq5 hd hb hso
    · exact case_0_11 q hq hq5 hd hb hso
    · exact case_0_13 q hq hq5 hd hb hso
    · exact case_0_15 q hq hq5 hd hb hso
    · exact case_0_17 q hq hq5 hd hb hso
  · have hj : j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 10 ∨ j = 12 ∨ j = 14 ∨ j = 16 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_1_2 q hq hq5 hd hb hso
    · exact case_1_4 q hq hq5 hd hb hso
    · exact case_1_6 q hq hq5 hd hb hso
    · exact case_1_8 q hq hq5 hd hb hso
    · exact case_1_10 q hq hq5 hd hb hso
    · exact case_1_12 q hq hq5 hd hb hso
    · exact case_1_14 q hq hq5 hd hb hso
    · exact case_1_16 q hq hq5 hd hb hso
  · have hj : j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 9 ∨ j = 11 ∨ j = 13 ∨ j = 15 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_2_3 q hq hq5 hd hb hso
    · exact case_2_5 q hq hq5 hd hb hso
    · exact case_2_7 q hq hq5 hd hb hso
    · exact case_2_9 q hq hq5 hd hb hso
    · exact case_2_11 q hq hq5 hd hb hso
    · exact case_2_13 q hq hq5 hd hb hso
    · exact case_2_15 q hq hq5 hd hb hso
  · have hj : j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 10 ∨ j = 12 ∨ j = 14 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_3_4 q hq hq5 hd hb hso
    · exact case_3_6 q hq hq5 hd hb hso
    · exact case_3_8 q hq hq5 hd hb hso
    · exact case_3_10 q hq hq5 hd hb hso
    · exact case_3_12 q hq hq5 hd hb hso
    · exact case_3_14 q hq hq5 hd hb hso
  · have hj : j = 5 ∨ j = 7 ∨ j = 9 ∨ j = 11 ∨ j = 13 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact case_4_5 q hq hq5 hd hb hso
    · exact case_4_7 q hq hq5 hd hb hso
    · exact case_4_9 q hq hq5 hd hb hso
    · exact case_4_11 q hq hq5 hd hb hso
    · exact case_4_13 q hq hq5 hd hb hso
  · have hj : j = 6 ∨ j = 8 ∨ j = 10 ∨ j = 12 := by omega
    rcases hj with rfl | rfl | rfl | rfl
    · exact case_5_6 q hq hq5 hd hb hso
    · exact case_5_8 q hq hq5 hd hb hso
    · exact case_5_10 q hq hq5 hd hb hso
    · exact case_5_12 q hq hq5 hd hb hso
  · have hj : j = 7 ∨ j = 9 ∨ j = 11 := by omega
    rcases hj with rfl | rfl | rfl
    · exact case_6_7 q hq hq5 hd hb hso
    · exact case_6_9 q hq hq5 hd hb hso
    · exact case_6_11 q hq hq5 hd hb hso
  · have hj : j = 8 ∨ j = 10 := by omega
    rcases hj with rfl | rfl
    · exact case_7_8 q hq hq5 hd hb hso
    · exact case_7_10 q hq hq5 hd hb hso
  · have hj : j = 9 := by omega
    rcases hj with rfl
    · exact case_8_9 q hq hq5 hd hb hso

theorem family (q c : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hodd : Odd c) (hndvd : ¬ q ∣ c)
    (hgt : q < c) (hlt : c < q ^ 2) (hd1 : 2 * (c / q) < q) (hd0 : 2 * (c % q) < q)
    (hsum : (q / 2 - c / q) + (q / 2 - c % q) ≤ 17) :
    ¬ Nat.centralBinom c ≡ 2 [MOD q ^ 3] := by
  intro hm
  have hq2 : q ≠ 2 := by omega
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  obtain ⟨h, rfl⟩ : ∃ h, q = 2 * h + 1 := ⟨q / 2, by omega⟩
  have hh : (2 * h + 1) / 2 = h := by omega
  set a := c / (2 * h + 1) with hadef
  set b := c % (2 * h + 1) with hbdef
  have hc_decomp : c = a * (2 * h + 1) + b := by
    have := Nat.div_add_mod c (2 * h + 1)
    rw [← hadef, ← hbdef] at this
    linarith
  have ha_pos : 1 ≤ a := Nat.div_pos (by omega) (by omega)
  have hb_pos : 1 ≤ b := by
    by_contra hb0
    have : b = 0 := by omega
    exact hndvd (Nat.dvd_of_mod_eq_zero this)
  have ha_le : a ≤ h := by omega
  have hb_le : b ≤ h := by omega
  set j1 := h - a with hj1def
  set j0 := h - b with hj0def
  have hj1_lt : j1 < h := by omega
  have hj0_lt : j0 < h := by omega
  have ha_eq : h - j1 = a := by omega
  have hb_eq : h - j0 = b := by omega
  have hsum' : j1 + j0 ≤ 17 := by rw [hh] at hsum; exact hsum
  have hpar : (j1 + j0) % 2 = 1 := by
    obtain ⟨kc, hkc⟩ := hodd
    have : (a + b) % 2 = 1 := by
      have e : 2 * (a * h) + (a + b) = 2 * kc + 1 := by linarith
      omega
    omega
  have hm2 : Nat.centralBinom c ≡ 2 [MOD (2 * h + 1) ^ 2] :=
    hm.of_dvd (pow_dvd_pow (2 * h + 1) (by decide : 2 ≤ 3))
  have hm1 : Nat.centralBinom c ≡ 2 [MOD (2 * h + 1)] :=
    hm.of_dvd (dvd_pow_self (2 * h + 1) (by decide))
  have hm_rw : Nat.centralBinom ((h - j1) * (2 * h + 1) + (h - j0)) ≡ 2 [MOD (2 * h + 1) ^ 2] := by
    rwa [ha_eq, hb_eq, ← hc_decomp]
  have hm1_rw : Nat.centralBinom (((2 * h + 1 - 1) / 2 - j1) * (2 * h + 1) +
      ((2 * h + 1 - 1) / 2 - j0)) ≡ 2 [MOD (2 * h + 1)] := by
    have eh : (2 * h + 1 - 1) / 2 = h := by omega
    rwa [eh, ha_eq, hb_eq, ← hc_decomp]
  have hd := first_order_h1 (2 * h + 1) j1 j0 hq hq2 (by omega) (by omega) hm1_rw
  have hso := so1_spec h j1 j0 hq hj1_lt hj0_lt hm_rw
  have hsym : Dn1 j1 j0 = Dn1 j0 j1 := by unfold Dn1; rw [add_comm j1 j0, mul_comm (cb j1) (cb j0)]
  have hex : (2 * h + 1) = 17 ∧ ((j1 = 0 ∧ j0 = 7) ∨ (j0 = 0 ∧ j1 = 7)) := by
    by_cases hle : j1 ≤ j0
    · obtain ⟨hq17, hi0, hj7⟩ := dispatch j1 j0 (2 * h + 1) hq hq5 hle hsum' hpar hd
        (by omega) (Or.inl hso)
      exact ⟨hq17, Or.inl ⟨hi0, hj7⟩⟩
    · have hle' : j0 ≤ j1 := by omega
      obtain ⟨hq17, hi0, hj7⟩ := dispatch j0 j1 (2 * h + 1) hq hq5 hle' (by omega) (by omega)
        (by rwa [← hsym]) (by omega) (Or.inr hso)
      exact ⟨hq17, Or.inr ⟨hi0, hj7⟩⟩
  obtain ⟨hq17, hor⟩ := hex
  have hh8 : h = 8 := by omega
  rcases hor with ⟨hj1_0, hj0_7⟩ | ⟨hj0_0, hj1_7⟩
  · have hc137 : c = 137 := by rw [hc_decomp, hq17, ← ha_eq, ← hb_eq, hh8, hj1_0, hj0_7]
    rw [hq17, hc137] at hm
    exact exc_17_137 hm
  · rw [hq17, hj1_7, hj0_0] at hso
    exact absurd hso (by decide)

end TwoDigitTopRight

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro q c hq hq5 hodd hndvd hgt hlt hd1 hd0 hsum
  exact TwoDigitTopRight.family q c hq hq5 hodd hndvd hgt hlt hd1 hd0 hsum

