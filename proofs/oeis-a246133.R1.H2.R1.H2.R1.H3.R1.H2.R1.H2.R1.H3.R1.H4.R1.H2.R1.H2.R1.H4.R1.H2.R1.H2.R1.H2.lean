import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Credit: @Pampasgras

/-!
Two-digit mixed corners exclusion modulo `q ^ 3` (`H2`).
For a prime `q >= 5` and an odd two-digit cofactor `q < c < q ^ 2` with `q` not dividing `c`,
`2 * (c / q) < q`, `2 * (c % q) < q`, where either:
- Branch 1: `a = c / q`, `j = h - c % q`, `a + j <= 16`, and `(q % 4 = 3 \/ c != q + h)`, or
- Branch 2: `a = c % q`, `j = h - c / q`, `a + j <= 16`, and `(q % 4 = 3 \/ c != h * q + 1)`,
where `h = q / 2`:
1. Modulo `q`, Lucas and reflection force `h % 2 = (a + j + 1) % 2` (ruling out `(a, j) = (1, 0)`
   unconditionally) and `q | Dn2 a j`, where `Dn2 a j = |2 * 16 ^ j - cb a * cb j|` for odd `a + j`
   and `2 * 16 ^ j + cb a * cb j` for even `a + j`.
2. Modulo `q ^ 2`:
   - Branch 1 uses `cb (a * q + h) = cb a * (-1) ^ h * 16 ^ ((2 * a + 1) * h)` in `ZMod (q ^ 2)`
     together with backward ratio steps from `a * q + h` to `a * q + h - j`.
   - Branch 2 uses `cb ((h - j) * q) = cb (h - j)` in `ZMod (q ^ 2)` (proved in fact modulo `q ^ 3`
     via Babbage-Wolstenholme `sum_{r=1}^h (r * (q - r))^-1 = 0` in `ZMod q`), Morley's congruence
     `cb h = (-16) ^ h`, backward ratio steps from `h` to `h - j`, and forward ratio steps from
     `(h - j) * q` to `(h - j) * q + a`.
3. Across all 135 non-zero pairs `(a, j)`, every prime factor is eliminated modulo `q ^ 2` except
   `(q, a, j) = (17, 8, 7)` (Branch 1, `c = 137`) and `(113, 4, 7)` (Branch 2, `c = 5541`), both
   of which fail modulo `q ^ 3` via `cb (A * q) = cb A` in `ZMod (q ^ 3)` and forward steps.
-/

namespace TwoDigitMixed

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

def Fnum (A q : ℕ) : ℕ → ℕ := Nat.rec 1 (fun t acc => acc * (4 * (A * q + t) + 2))

def Fden (A q : ℕ) : ℕ → ℕ := Nat.rec 1 (fun t acc => acc * (A * q + t + 1))

def Dn2 (a j : ℕ) : ℕ :=
  if (a + j) % 2 = 1 then
    if cb a * cb j ≤ 2 * 16 ^ j then 2 * 16 ^ j - cb a * cb j else cb a * cb j - 2 * 16 ^ j
  else
    2 * 16 ^ j + cb a * cb j

def so2_b1 (q a j : ℕ) : Bool :=
  if q < 2 ^ 64 then
    let h := q / 2
    let Q := (2 * a + 1) * q
    let rhs := cb a * powMod (q ^ 2) 128 16 ((2 * a + 1) * h) 1 * P1 Q j
    if h % 2 = 0 then
      (2 * P4 Q j) % q ^ 2 == rhs % q ^ 2
    else
      (2 * P4 Q j + rhs) % q ^ 2 == 0
  else true

def so2_b2 (q a j : ℕ) : Bool :=
  if q < 2 ^ 64 then
    let h := q / 2
    let A := h - j
    let lhs := 2 * P4 q j * Fden A q a
    let rhs := powMod (q ^ 2) 128 16 h 1 * P1 q j * Fnum A q a
    if h % 2 = 0 then
      lhs % q ^ 2 == rhs % q ^ 2
    else
      (lhs + rhs) % q ^ 2 == 0
  else true

def okp2 (a j p : ℕ) : Bool :=
  decide (p < 2 * a + 1 ∨ p < 2 * j + 3 ∨ p < 5 ∨ (p / 2) % 2 ≠ (a + j + 1) % 2 ∨
    (so2_b1 p a j = false ∧ so2_b2 p a j = false) ∨
    (p = 17 ∧ a = 8 ∧ j = 7) ∨ (p = 113 ∧ a = 4 ∧ j = 7))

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

lemma okp2_elim {a j q : ℕ} (hq5 : 5 ≤ q) (ha : 2 * a + 1 ≤ q) (hj : 2 * j + 3 ≤ q)
    (hpar : (q / 2) % 2 = (a + j + 1) % 2)
    (hso : so2_b1 q a j = true ∨ so2_b2 q a j = true) (h : okp2 a j q = true) :
    (q = 17 ∧ a = 8 ∧ j = 7) ∨ (q = 113 ∧ a = 4 ∧ j = 7) := by
  rcases of_decide_eq_true h with h | h | h | h | ⟨h1, h2⟩ | h | h
  · omega
  · omega
  · omega
  · exact absurd hpar h
  · rcases hso with hs | hs
    · rw [hs] at h1; exact absurd h1 (by decide)
    · rw [hs] at h2; exact absurd h2 (by decide)
  · exact Or.inl h
  · exact Or.inr h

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

theorem first_order_h2 (h a j : ℕ) (hq : (2 * h + 1).Prime) (hj : j < h)
    (hpar : h % 2 = (a + j + 1) % 2)
    (hprod : Nat.centralBinom a * Nat.centralBinom (h - j) ≡ 2 [MOD 2 * h + 1]) :
    (2 * h + 1) ∣ Dn2 a j := by
  set q := 2 * h + 1 with hqdef
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hhalf : (q - 1) / 2 = h := by omega
  have hprodz : (Nat.centralBinom a : ZMod q) * (Nat.centralBinom (h - j) : ZMod q) = 2 := by
    have h1 := (ZMod.natCast_eq_natCast_iff _ 2 q).mpr hprod
    push_cast at h1
    exact h1
  have hr := cb_reflect q hq2 j (by omega)
  rw [hhalf] at hr
  have heq : (2 : ZMod q) * 16 ^ j =
      (-1) ^ h * (Nat.centralBinom a : ZMod q) * (Nat.centralBinom j : ZMod q) := by
    calc (2 : ZMod q) * 16 ^ j
        = (Nat.centralBinom a : ZMod q) * (16 ^ j * (Nat.centralBinom (h - j) : ZMod q)) := by
          rw [← hprodz]; ring
      _ = (Nat.centralBinom a : ZMod q) * ((-1) ^ h * (Nat.centralBinom j : ZMod q)) := by rw [hr]
      _ = (-1) ^ h * (Nat.centralBinom a : ZMod q) * (Nat.centralBinom j : ZMod q) := by ring
  unfold Dn2
  rw [cb_eq, cb_eq]
  split_ifs with h1 h2
  · have hev : Even h := Nat.even_iff.mpr (by omega)
    rw [hev.neg_one_pow, one_mul] at heq
    have hz : ((2 * 16 ^ j - Nat.centralBinom a * Nat.centralBinom j : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub h2]; push_cast; linear_combination heq
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  · have hev : Even h := Nat.even_iff.mpr (by omega)
    rw [hev.neg_one_pow, one_mul] at heq
    have h2' : 2 * 16 ^ j ≤ Nat.centralBinom a * Nat.centralBinom j := by omega
    have hz : ((Nat.centralBinom a * Nat.centralBinom j - 2 * 16 ^ j : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub h2']; push_cast; linear_combination -heq
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  · have hodd : Odd h := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow] at heq
    have hz : ((2 * 16 ^ j + Nat.centralBinom a * Nat.centralBinom j : ℕ) : ZMod q) = 0 := by
      push_cast; linear_combination heq
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz

/-! ### Morley, Babbage-Wolstenholme mod q^3, and two-digit congruences mod q^2 -/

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

theorem fwd_ratio (A q : ℕ) : ∀ b,
    Nat.centralBinom (A * q + b) * Fden A q b = Nat.centralBinom (A * q) * Fnum A q b := by
  intro b
  induction b with
  | zero =>
    show Nat.centralBinom (A * q + 0) * 1 = Nat.centralBinom (A * q) * 1
    rw [Nat.add_zero]
  | succ b ih =>
    have sden : Fden A q (b + 1) = Fden A q b * (A * q + b + 1) := rfl
    have snum : Fnum A q (b + 1) = Fnum A q b * (4 * (A * q + b) + 2) := rfl
    have e := Nat.succ_mul_centralBinom_succ (A * q + b)
    rw [show A * q + (b + 1) = (A * q + b) + 1 by omega, sden, snum]
    calc Nat.centralBinom (A * q + b + 1) * (Fden A q b * (A * q + b + 1))
        = Fden A q b * ((A * q + b + 1) * Nat.centralBinom (A * q + b + 1)) := by ring
      _ = Fden A q b * (2 * (2 * (A * q + b) + 1) * Nat.centralBinom (A * q + b)) := by rw [e]
      _ = (Nat.centralBinom (A * q + b) * Fden A q b) * (4 * (A * q + b) + 2) := by ring
      _ = Nat.centralBinom (A * q) * (Fnum A q b * (4 * (A * q + b) + 2)) := by rw [ih]; ring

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

theorem cb_mul_q_mod_q2 (h a : ℕ) (hq : (2 * h + 1).Prime) (ha : a < 2 * h + 1) :
    (Nat.centralBinom (a * (2 * h + 1)) : ZMod ((2 * h + 1) ^ 2)) =
      (Nat.centralBinom a : ZMod ((2 * h + 1) ^ 2)) := by
  set q := 2 * h + 1 with hqdef
  have hcf := central_factorial (a * q)
  rw [show 2 * (a * q) = (2 * a) * q by ring, factorial_mul_q q (by omega) a,
    factorial_mul_q q (by omega) (2 * a)] at hcf
  have hcancel : Nat.centralBinom (a * q) * a.factorial ^ 2 * prodQ q a ^ 2 =
      (2 * a).factorial * prodQ q (2 * a) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q ^ (2 * a) by positivity)
    have e : q ^ (2 * a) * (Nat.centralBinom (a * q) * a.factorial ^ 2 * prodQ q a ^ 2) =
        Nat.centralBinom (a * q) * (q ^ a * a.factorial * prodQ q a) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm a 2]; ring
    rw [e, hcf]; ring
  have hcz := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) hcancel
  push_cast at hcz
  rw [prodQ_mod_q2 h a, prodQ_mod_q2 h (2 * a)] at hcz
  have hcfa := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (central_factorial a)
  push_cast at hcfa
  rw [← hcfa, mul_comm 2 a, pow_mul] at hcz
  have hprod_unit : IsUnit ((((2 * h).factorial : ℕ) : ZMod (q ^ 2)) ^ a) :=
    (unit_of_not_dvd q (2 * h).factorial hq (by rw [hq.dvd_factorial]; omega)).pow a
  have ha_unit : IsUnit ((a.factorial : ℕ) : ZMod (q ^ 2)) :=
    unit_of_not_dvd q a.factorial hq (by rw [hq.dvd_factorial]; omega)
  apply (ha_unit.pow 2).mul_left_cancel
  apply (hprod_unit.pow 2).mul_left_cancel
  linear_combination hcz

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

theorem so2_b1_spec (h a j : ℕ) (hq : (2 * h + 1).Prime) (ha : a ≤ h) (hj : j < h)
    (hm : Nat.centralBinom (a * (2 * h + 1) + (h - j)) ≡ 2 [MOD (2 * h + 1) ^ 2]) :
    so2_b1 (2 * h + 1) a j = true := by
  set q := 2 * h + 1 with hqdef
  have hh : q / 2 = h := by omega
  have hQ : 2 * (a * q + h) + 1 = (2 * a + 1) * q := by rw [hqdef]; ring
  have hr := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (ratio (a * q + h) j (by omega))
  push_cast at hr
  have hc_eq : a * q + h - j = a * q + (h - j) := by omega
  rw [hc_eq, hQ] at hr
  have hc2 : ((Nat.centralBinom (a * q + (h - j)) : ℕ) : ZMod (q ^ 2)) = 2 := by
    have h' := (ZMod.natCast_eq_natCast_iff _ 2 _).mpr hm
    exact_mod_cast h'
  rw [hc2, cb_mul_q_add_half_mod_q2 h a hq (by omega)] at hr
  unfold so2_b1
  dsimp only
  rw [hh, cb_eq]
  split_ifs with hb hpar
  · have hexp : (2 * a + 1) * h < 2 ^ 128 := by
      have h1 : 2 * a + 1 ≤ q := by omega
      have h2 : h ≤ q := by omega
      have h3 : (2 * a + 1) * h ≤ q * q := Nat.mul_le_mul h1 h2
      nlinarith
    have hpm : powMod (q ^ 2) 128 16 ((2 * a + 1) * h) 1 = 16 ^ ((2 * a + 1) * h) % q ^ 2 := by
      rw [powMod_eq (q ^ 2) 128 16 ((2 * a + 1) * h) 1 hexp, one_mul]
    rw [beq_iff_eq, hpm]
    have hev : Even h := Nat.even_iff.mpr hpar
    rw [hev.neg_one_pow, mul_one] at hr
    have hnat : ((2 * P4 ((2 * a + 1) * q) j : ℕ) : ZMod (q ^ 2)) =
        ((Nat.centralBinom a * 16 ^ ((2 * a + 1) * h) * P1 ((2 * a + 1) * q) j : ℕ) : ZMod (q ^ 2)) := by
      push_cast; exact hr
    rw [ZMod.natCast_eq_natCast_iff'] at hnat
    rw [hnat]
    exact (((Nat.mod_modEq (16 ^ ((2 * a + 1) * h)) (q ^ 2)).mul_left _).mul_right _).symm
  · have hexp : (2 * a + 1) * h < 2 ^ 128 := by
      have h1 : 2 * a + 1 ≤ q := by omega
      have h2 : h ≤ q := by omega
      have h3 : (2 * a + 1) * h ≤ q * q := Nat.mul_le_mul h1 h2
      nlinarith
    have hpm : powMod (q ^ 2) 128 16 ((2 * a + 1) * h) 1 = 16 ^ ((2 * a + 1) * h) % q ^ 2 := by
      rw [powMod_eq (q ^ 2) 128 16 ((2 * a + 1) * h) 1 hexp, one_mul]
    rw [beq_iff_eq, hpm]
    have hodd : Odd h := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow] at hr
    have hnat : ((2 * P4 ((2 * a + 1) * q) j +
        Nat.centralBinom a * 16 ^ ((2 * a + 1) * h) * P1 ((2 * a + 1) * q) j : ℕ) : ZMod (q ^ 2)) = 0 := by
      push_cast; linear_combination hr
    rw [ZMod.natCast_eq_zero_iff] at hnat
    have h1 : (2 * P4 ((2 * a + 1) * q) j +
        Nat.centralBinom a * 16 ^ ((2 * a + 1) * h) * P1 ((2 * a + 1) * q) j) % q ^ 2 = 0 :=
      Nat.mod_eq_zero_of_dvd hnat
    have h2 : 2 * P4 ((2 * a + 1) * q) j +
        Nat.centralBinom a * (16 ^ ((2 * a + 1) * h) % q ^ 2) * P1 ((2 * a + 1) * q) j ≡
        2 * P4 ((2 * a + 1) * q) j +
        Nat.centralBinom a * 16 ^ ((2 * a + 1) * h) * P1 ((2 * a + 1) * q) j [MOD q ^ 2] :=
      (((Nat.mod_modEq (16 ^ ((2 * a + 1) * h)) (q ^ 2)).mul_left _).mul_right _).add_left _
    unfold Nat.ModEq at h2
    exact h2.trans h1
  · rfl

theorem so2_b2_spec (h a j : ℕ) (hq : (2 * h + 1).Prime) (hj : j < h)
    (hm : Nat.centralBinom ((h - j) * (2 * h + 1) + a) ≡ 2 [MOD (2 * h + 1) ^ 2]) :
    so2_b2 (2 * h + 1) a j = true := by
  set q := 2 * h + 1 with hqdef
  set A := h - j with hAdef
  have hh : q / 2 = h := by omega
  have hfwd := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (fwd_ratio A q a)
  have hrat := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (ratio h j (by omega))
  push_cast at hfwd hrat
  have hc2 : ((Nat.centralBinom (A * q + a) : ℕ) : ZMod (q ^ 2)) = 2 := by
    have h' := (ZMod.natCast_eq_natCast_iff _ 2 _).mpr hm
    exact_mod_cast h'
  rw [hc2, cb_mul_q_mod_q2 h A hq (by omega)] at hfwd
  rw [morley h hq] at hrat
  have hcomb : (2 : ZMod (q ^ 2)) * (P4 q j : ZMod (q ^ 2)) * (Fden A q a : ZMod (q ^ 2)) =
      (-16 : ZMod (q ^ 2)) ^ h * (P1 q j : ZMod (q ^ 2)) * (Fnum A q a : ZMod (q ^ 2)) := by
    calc (2 : ZMod (q ^ 2)) * (P4 q j : ZMod (q ^ 2)) * (Fden A q a : ZMod (q ^ 2))
        = (P4 q j : ZMod (q ^ 2)) * ((2 : ZMod (q ^ 2)) * (Fden A q a : ZMod (q ^ 2))) := by ring
      _ = (P4 q j : ZMod (q ^ 2)) * ((Nat.centralBinom A : ZMod (q ^ 2)) * (Fnum A q a : ZMod (q ^ 2))) := by
          rw [hfwd]
      _ = ((Nat.centralBinom A : ZMod (q ^ 2)) * (P4 q j : ZMod (q ^ 2))) * (Fnum A q a : ZMod (q ^ 2)) := by ring
      _ = (-16 : ZMod (q ^ 2)) ^ h * (P1 q j : ZMod (q ^ 2)) * (Fnum A q a : ZMod (q ^ 2)) := by
          rw [hrat]
  unfold so2_b2
  dsimp only
  rw [hh]
  split_ifs with hb hpar
  · have hpm : powMod (q ^ 2) 128 16 h 1 = 16 ^ h % q ^ 2 := by
      rw [powMod_eq (q ^ 2) 128 16 h 1 (by omega), one_mul]
    rw [beq_iff_eq, hpm]
    have hev : Even h := Nat.even_iff.mpr hpar
    rw [hev.neg_pow] at hcomb
    have hnat : ((2 * P4 q j * Fden A q a : ℕ) : ZMod (q ^ 2)) =
        ((16 ^ h * P1 q j * Fnum A q a : ℕ) : ZMod (q ^ 2)) := by
      push_cast; exact hcomb
    rw [ZMod.natCast_eq_natCast_iff'] at hnat
    rw [hnat]
    exact (((Nat.mod_modEq (16 ^ h) (q ^ 2)).mul_right _).mul_right _).symm
  · have hpm : powMod (q ^ 2) 128 16 h 1 = 16 ^ h % q ^ 2 := by
      rw [powMod_eq (q ^ 2) 128 16 h 1 (by omega), one_mul]
    rw [beq_iff_eq, hpm]
    have hodd : Odd h := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_pow] at hcomb
    have hnat : ((2 * P4 q j * Fden A q a + 16 ^ h * P1 q j * Fnum A q a : ℕ) : ZMod (q ^ 2)) = 0 := by
      push_cast; linear_combination hcomb
    rw [ZMod.natCast_eq_zero_iff] at hnat
    have h1 : (2 * P4 q j * Fden A q a + 16 ^ h * P1 q j * Fnum A q a) % q ^ 2 = 0 :=
      Nat.mod_eq_zero_of_dvd hnat
    have h2 : 2 * P4 q j * Fden A q a + 16 ^ h % q ^ 2 * P1 q j * Fnum A q a ≡
        2 * P4 q j * Fden A q a + 16 ^ h * P1 q j * Fnum A q a [MOD q ^ 2] :=
      (((Nat.mod_modEq (16 ^ h) (q ^ 2)).mul_right _).mul_right _).add_left _
    unfold Nat.ModEq at h2
    exact h2.trans h1
  · rfl

/-! ### Babbage-Wolstenholme mod q^3 for the two concrete exceptions (17, 137) and (113, 5541) -/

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

lemma six_sum_sq (n : ℕ) :
    6 * ∑ x ∈ Finset.range (n + 1), x ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma sum_half_inv_sq_zero (h : ℕ) (hq : (2 * h + 1).Prime) (hq5 : 5 ≤ 2 * h + 1) :
    ∑ r ∈ Finset.range h, (((r + 1 : ℕ) : ZMod (2 * h + 1))⁻¹) ^ 2 = 0 := by
  set q := 2 * h + 1 with hqdef
  have : Fact q.Prime := ⟨hq⟩
  have hsum_range : ∑ x ∈ Finset.range q, (x : ZMod q) ^ 2 = 0 := by
    have h6 := congrArg (Nat.cast : ℕ → ZMod q) (six_sum_sq (2 * h))
    push_cast at h6
    have hq0 : (2 * (h : ZMod q) + 1) = 0 := by
      have h0 := ZMod.natCast_self q
      rw [hqdef] at h0; push_cast at h0; exact h0
    have h6' : (6 : ZMod q) * ∑ x ∈ Finset.range q, (x : ZMod q) ^ 2 = 0 := by
      change (6 : ZMod q) * ∑ x ∈ Finset.range (2 * h + 1), (x : ZMod q) ^ 2 = 0
      calc (6 : ZMod q) * ∑ x ∈ Finset.range (2 * h + 1), (x : ZMod q) ^ 2
          = (2 * (h : ZMod q)) * (2 * (h : ZMod q) + 1) * (2 * (2 * (h : ZMod q)) + 1) := h6
        _ = 0 := by rw [hq0, mul_zero, zero_mul]
    have h6ne : (6 : ZMod q) ≠ 0 := by
      intro h0
      have h0' : ((6 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
      rw [ZMod.natCast_eq_zero_iff] at h0'
      have := Nat.le_of_dvd (by norm_num) h0'
      have h6np : ¬ Nat.Prime 6 := by decide
      have : q = 5 ∨ q = 6 := by omega
      rcases this with h5 | h6eq
      · rw [h5] at h0'; exact absurd h0' (by decide)
      · rw [h6eq] at hq; exact h6np hq
    exact (mul_eq_zero.mp h6').resolve_left h6ne
  have hsum_univ : ∑ x : ZMod q, x ^ 2 = 0 := by
    have hbij : ∑ x : ZMod q, x ^ 2 = ∑ x ∈ Finset.range q, (x : ZMod q) ^ 2 := by
      symm
      refine Finset.sum_bij (fun x _ => (x : ZMod q)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' : a < q := Finset.mem_range.mp ha
        have hb' : b < q := Finset.mem_range.mp hb
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
      · intro y _
        exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
      · intro _ _; rfl
    rw [hbij, hsum_range]
  have hinv_univ : ∑ x : ZMod q, (x⁻¹) ^ 2 = 0 := by
    have := Equiv.sum_comp (Equiv.inv (ZMod q)) (fun x : ZMod q => x ^ 2)
    simpa [hsum_univ] using this
  have hinv_ico : ∑ k ∈ Finset.Ico 1 q, ((k : ZMod q)⁻¹) ^ 2 = 0 := by
    have hbij : ∑ x : ZMod q, (x⁻¹) ^ 2 = ∑ k ∈ Finset.range q, ((k : ZMod q)⁻¹) ^ 2 := by
      symm
      refine Finset.sum_bij (fun k _ => (k : ZMod q)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' : a < q := Finset.mem_range.mp ha
        have hb' : b < q := Finset.mem_range.mp hb
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
      · intro y _
        exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
      · intro _ _; rfl
    rw [hbij, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (f := fun k => ((k : ZMod q)⁻¹) ^ 2) (by omega : 0 < q)] at hinv_univ
    simp only [Nat.cast_zero, inv_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hinv_univ
    exact hinv_univ
  have hpair : ∑ k ∈ Finset.Ico 1 q, ((k : ZMod q)⁻¹) ^ 2 =
      2 * ∑ r ∈ Finset.range h, (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2 := by
    have hsplit : ∑ k ∈ Finset.Ico 1 q, ((k : ZMod q)⁻¹) ^ 2 =
        (∑ k ∈ Finset.Ico 1 (h + 1), ((k : ZMod q)⁻¹) ^ 2) +
        (∑ k ∈ Finset.Ico (h + 1) (2 * h + 1), ((k : ZMod q)⁻¹) ^ 2) := by
      change ∑ k ∈ Finset.Ico 1 (2 * h + 1), ((k : ZMod q)⁻¹) ^ 2 = _
      exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.Ico 1 (h + 1), ((k : ZMod q)⁻¹) ^ 2 =
        ∑ r ∈ Finset.range h, (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2 := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro b hb; simp only [Finset.mem_range] at hb
        exact ⟨b + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Ico] at hk; congr 3; omega
    have h2 : ∑ k ∈ Finset.Ico (h + 1) (2 * h + 1), ((k : ZMod q)⁻¹) ^ 2 =
        ∑ r ∈ Finset.range h, (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2 := by
      refine Finset.sum_bij (fun k _ => 2 * h - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro b hb; simp only [Finset.mem_range] at hb
        exact ⟨2 * h - b, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hneg : (k : ZMod q) = -((2 * h - k + 1 : ℕ) : ZMod q) := by
          have e : k + (2 * h - k + 1) = q := by omega
          have hc := congrArg (Nat.cast : ℕ → ZMod q) e
          push_cast at hc ⊢
          rw [ZMod.natCast_self] at hc
          linear_combination hc
        rw [hneg, inv_neg, neg_sq]
    rw [h1, h2, two_mul]
  rw [hpair] at hinv_ico
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  exact (mul_eq_zero.mp hinv_ico).resolve_left h2ne

lemma block_prod_mod_q3 (h k : ℕ) (hq : (2 * h + 1).Prime) (hq5 : 5 ≤ 2 * h + 1) :
    ((∏ r ∈ Finset.Ico 1 (2 * h + 1), (k * (2 * h + 1) + r) : ℕ) : ZMod ((2 * h + 1) ^ 3)) =
      (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 3)) := by
  set q := 2 * h + 1 with hqdef
  have : Fact q.Prime := ⟨hq⟩
  have hfac : (2 * h).factorial = ∏ r ∈ Finset.Ico 1 q, r := by
    simpa only [zero_add, Nat.factorial_zero, one_mul] using factorial_add_prod 0 (2 * h)
  rw [hfac, prod_ico_pair h (fun r => k * q + r), prod_ico_pair h (fun r => r)]
  have hterm : ∀ r ∈ Finset.range h,
      (((k * q + (r + 1)) * (k * q + (2 * h - r)) : ℕ) : ZMod (q ^ 3)) =
        (((r + 1) * (2 * h - r) : ℕ) : ZMod (q ^ 3)) +
          (k * (k + 1) : ZMod (q ^ 3)) * ((q : ZMod (q ^ 3)) ^ 2) := by
    intro r hr
    have hr' : r < h := Finset.mem_range.mp hr
    have heq : (k * q + (r + 1)) * (k * q + (2 * h - r)) =
        (r + 1) * (2 * h - r) + k * (k + 1) * q ^ 2 := by
      have hsum : (r + 1) + (2 * h - r) = q := by omega
      calc (k * q + (r + 1)) * (k * q + (2 * h - r))
          = (r + 1) * (2 * h - r) + k * q * ((r + 1) + (2 * h - r)) + k ^ 2 * q ^ 2 := by ring
        _ = (r + 1) * (2 * h - r) + k * (k + 1) * q ^ 2 := by rw [hsum]; ring
    have hc := congrArg (Nat.cast : ℕ → ZMod (q ^ 3)) heq
    push_cast at hc ⊢
    linear_combination hc
  rw [Nat.cast_prod, Finset.prod_congr rfl hterm]
  have hδ : ((k * (k + 1) : ZMod (q ^ 3)) * ((q : ZMod (q ^ 3)) ^ 2)) ^ 2 = 0 := by
    have hq3 : (q : ZMod (q ^ 3)) ^ 3 = 0 := by
      have h0 := ZMod.natCast_self (q ^ 3)
      push_cast at h0
      exact h0
    calc ((k * (k + 1) : ZMod (q ^ 3)) * ((q : ZMod (q ^ 3)) ^ 2)) ^ 2
        = (k * (k + 1) : ZMod (q ^ 3)) ^ 2 * (q : ZMod (q ^ 3)) * (q : ZMod (q ^ 3)) ^ 3 := by ring
      _ = 0 := by rw [hq3, mul_zero]
  rw [prod_add_nilp (Finset.range h) (fun r => (((r + 1) * (2 * h - r) : ℕ) : ZMod (q ^ 3))) _ hδ]
  set S : ℕ := ∑ r ∈ Finset.range h, ∏ t ∈ (Finset.range h).erase r, ((t + 1) * (2 * h - t))
  have hS_dvd : q ∣ S := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold S
    push_cast
    have hP : ∏ t ∈ Finset.range h, ((((t + 1) * (2 * h - t) : ℕ) : ZMod q)) =
        ((2 * h).factorial : ZMod q) := by
      rw [hfac, prod_ico_pair h (fun r => r), Nat.cast_prod]
    have hterm_q : ∀ r ∈ Finset.range h,
        ∏ t ∈ (Finset.range h).erase r, (((t + 1 : ZMod q)) * ((2 * h - t : ℕ) : ZMod q)) =
          -((2 * h).factorial : ZMod q) * (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2 := by
      intro r hr
      have hr' : r < h := Finset.mem_range.mp hr
      have hmul : (((r + 1) * (2 * h - r) : ℕ) : ZMod q) *
          ∏ t ∈ (Finset.range h).erase r, (((t + 1 : ZMod q)) * ((2 * h - t : ℕ) : ZMod q)) =
          ((2 * h).factorial : ZMod q) := by
        rw [← hP]
        have := Finset.mul_prod_erase (Finset.range h)
          (fun t => (((t + 1) * (2 * h - t) : ℕ) : ZMod q)) hr
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this
      have hneg : (((r + 1) * (2 * h - r) : ℕ) : ZMod q) = -((r + 1 : ℕ) : ZMod q) ^ 2 := by
        have e : (r + 1) + (2 * h - r) = q := by omega
        have hc := congrArg (Nat.cast : ℕ → ZMod q) e
        push_cast at hc
        rw [ZMod.natCast_self] at hc
        have hsub : ((2 * h - r : ℕ) : ZMod q) = -((r + 1 : ℕ) : ZMod q) := by
          push_cast; linear_combination hc
        push_cast at hsub ⊢
        rw [hsub]; ring
      have hne : ((r + 1 : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hinv : ((r + 1 : ℕ) : ZMod q) ^ 2 * (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
      rw [hneg] at hmul
      calc ∏ t ∈ (Finset.range h).erase r, (((t + 1 : ZMod q)) * ((2 * h - t : ℕ) : ZMod q))
          = -(-((r + 1 : ℕ) : ZMod q) ^ 2 *
              ∏ t ∈ (Finset.range h).erase r, (((t + 1 : ZMod q)) * ((2 * h - t : ℕ) : ZMod q))) *
              (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2 := by
            calc ∏ t ∈ (Finset.range h).erase r, (((t + 1 : ZMod q)) * ((2 * h - t : ℕ) : ZMod q))
                = 1 * ∏ t ∈ (Finset.range h).erase r, (((t + 1 : ZMod q)) * ((2 * h - t : ℕ) : ZMod q)) := by ring
              _ = (((r + 1 : ℕ) : ZMod q) ^ 2 * (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2) *
                    ∏ t ∈ (Finset.range h).erase r, (((t + 1 : ZMod q)) * ((2 * h - t : ℕ) : ZMod q)) := by rw [hinv]
              _ = -(-((r + 1 : ℕ) : ZMod q) ^ 2 *
                    ∏ t ∈ (Finset.range h).erase r, (((t + 1 : ZMod q)) * ((2 * h - t : ℕ) : ZMod q))) *
                    (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2 := by ring
        _ = -((2 * h).factorial : ZMod q) * (((r + 1 : ℕ) : ZMod q)⁻¹) ^ 2 := by rw [hmul]
    rw [Finset.sum_congr rfl hterm_q, ← Finset.mul_sum, sum_half_inv_sq_zero h hq hq5, mul_zero]
  obtain ⟨m, hm⟩ := hS_dvd
  have hq2S : ((q : ZMod (q ^ 3)) ^ 2) * (S : ZMod (q ^ 3)) = 0 := by
    have hq3 : (q : ZMod (q ^ 3)) ^ 3 = 0 := by
      have h0 := ZMod.natCast_self (q ^ 3)
      push_cast at h0
      exact h0
    rw [hm]; push_cast
    calc (q : ZMod (q ^ 3)) ^ 2 * ((q : ZMod (q ^ 3)) * (m : ZMod (q ^ 3)))
        = (q : ZMod (q ^ 3)) ^ 3 * (m : ZMod (q ^ 3)) := by ring
      _ = 0 := by rw [hq3, zero_mul]
  have hScast : (S : ZMod (q ^ 3)) =
      ∑ r ∈ Finset.range h, ∏ t ∈ (Finset.range h).erase r, (((t + 1) * (2 * h - t) : ℕ) : ZMod (q ^ 3)) := by
    unfold S; rw [Nat.cast_sum]; refine Finset.sum_congr rfl (fun r _ => Nat.cast_prod _ _)
  rw [← hScast, mul_assoc, hq2S, mul_zero, add_zero, Nat.cast_prod]

theorem cb_mul_q_mod_q3 (h a : ℕ) (hq : (2 * h + 1).Prime) (hq5 : 5 ≤ 2 * h + 1) (ha : a < 2 * h + 1) :
    Nat.centralBinom (a * (2 * h + 1)) ≡ Nat.centralBinom a [MOD (2 * h + 1) ^ 3] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  set q := 2 * h + 1 with hqdef
  have hprodQ : ∀ n, ((prodQ q n : ℕ) : ZMod (q ^ 3)) = (((2 * h).factorial : ℕ) : ZMod (q ^ 3)) ^ n := by
    intro n
    unfold prodQ
    rw [Nat.cast_prod]
    calc ∏ k ∈ Finset.range n, ((∏ r ∈ Finset.Ico 1 q, (k * q + r) : ℕ) : ZMod (q ^ 3))
        = ∏ _k ∈ Finset.range n, (((2 * h).factorial : ℕ) : ZMod (q ^ 3)) :=
          Finset.prod_congr rfl (fun k _ => block_prod_mod_q3 h k hq hq5)
      _ = (((2 * h).factorial : ℕ) : ZMod (q ^ 3)) ^ n := by
          rw [Finset.prod_const, Finset.card_range]
  have hcf := central_factorial (a * q)
  rw [show 2 * (a * q) = (2 * a) * q by ring, factorial_mul_q q (by omega) a,
    factorial_mul_q q (by omega) (2 * a)] at hcf
  have hcancel : Nat.centralBinom (a * q) * a.factorial ^ 2 * prodQ q a ^ 2 =
      (2 * a).factorial * prodQ q (2 * a) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q ^ (2 * a) by positivity)
    have e : q ^ (2 * a) * (Nat.centralBinom (a * q) * a.factorial ^ 2 * prodQ q a ^ 2) =
        Nat.centralBinom (a * q) * (q ^ a * a.factorial * prodQ q a) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm a 2]; ring
    rw [e, hcf]; ring
  have hcz := congrArg (Nat.cast : ℕ → ZMod (q ^ 3)) hcancel
  push_cast at hcz
  rw [hprodQ a, hprodQ (2 * a)] at hcz
  have hcfa := congrArg (Nat.cast : ℕ → ZMod (q ^ 3)) (central_factorial a)
  push_cast at hcfa
  rw [← hcfa, mul_comm 2 a, pow_mul] at hcz
  have hunit3 : ∀ x, ¬ q ∣ x → IsUnit ((x : ℕ) : ZMod (q ^ 3)) := fun x hx => by
    rw [ZMod.isUnit_iff_coprime]
    exact ((hq.coprime_iff_not_dvd.mpr hx).symm).pow_right 3
  have hprod_unit : IsUnit ((((2 * h).factorial : ℕ) : ZMod (q ^ 3)) ^ a) :=
    (hunit3 (2 * h).factorial (by rw [hq.dvd_factorial]; omega)).pow a
  have ha_unit : IsUnit ((a.factorial : ℕ) : ZMod (q ^ 3)) :=
    hunit3 a.factorial (by rw [hq.dvd_factorial]; omega)
  apply (ha_unit.pow 2).mul_left_cancel
  apply (hprod_unit.pow 2).mul_left_cancel
  linear_combination hcz

def facMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => (n + 1) * facMod m n % m

lemma facMod_modEq (m : ℕ) : ∀ n, facMod m n ≡ n.factorial [MOD m] := by
  intro n
  induction n with
  | zero => exact Nat.mod_modEq 1 m
  | succ n ih =>
    have h1 : facMod m (n + 1) ≡ (n + 1) * facMod m n [MOD m] := Nat.mod_modEq _ m
    exact h1.trans (ih.mul_left (n + 1))

lemma exc_17_137 : ¬ Nat.centralBinom 137 ≡ 2 [MOD 17 ^ 3] := by
  intro hm
  have hbase_raw := cb_mul_q_mod_q3 8 8 (by norm_num) (by omega) (by omega)
  have hbase : Nat.centralBinom 136 ≡ Nat.centralBinom 8 [MOD 17 ^ 3] := by
    rw [show (136 : ℕ) = 8 * (2 * 8 + 1) by norm_num,
      show (17 : ℕ) ^ 3 = (2 * 8 + 1) ^ 3 by norm_num]
    exact hbase_raw
  have hstep := Nat.succ_mul_centralBinom_succ 136
  have h1 : 137 * 2 ≡ 546 * Nat.centralBinom 8 [MOD 17 ^ 3] := by
    have ha := hm.symm.mul_left 137
    rw [show 137 * Nat.centralBinom 137 = 546 * Nat.centralBinom 136 by
      simpa using hstep] at ha
    exact ha.trans (hbase.mul_left 546)
  have hcb8 : Nat.centralBinom 8 = 12870 := by rw [← cb_eq]; decide +kernel
  rw [hcb8] at h1
  have hne : (137 * 2) % 17 ^ 3 ≠ (546 * 12870) % 17 ^ 3 := by decide +kernel
  exact hne h1

lemma exc_113_5541 : ¬ Nat.centralBinom 5541 ≡ 2 [MOD 113 ^ 3] := by
  intro hm
  have hbase_raw := cb_mul_q_mod_q3 56 49 (by norm_num) (by omega) (by omega)
  have hbase : Nat.centralBinom (49 * 113) ≡ Nat.centralBinom 49 [MOD 113 ^ 3] := by
    rw [show (49 * 113 : ℕ) = 49 * (2 * 56 + 1) by norm_num,
      show (113 : ℕ) ^ 3 = (2 * 56 + 1) ^ 3 by norm_num]
    exact hbase_raw
  rw [show (5541 : ℕ) = 49 * 113 + 4 by norm_num] at hm
  have hfwd := fwd_ratio 49 113 4
  have hcf49 := central_factorial 49
  have hfac49 := facMod_modEq (113 ^ 3) 49
  have hfac98 := facMod_modEq (113 ^ 3) 98
  have h1 : 2 * Fden 49 113 4 ≡ Nat.centralBinom 49 * Fnum 49 113 4 [MOD 113 ^ 3] := by
    have ha := hm.symm.mul_right (Fden 49 113 4)
    rw [hfwd] at ha
    exact ha.trans (hbase.mul_right (Fnum 49 113 4))
  have h2 : 2 * (Nat.factorial 49) ^ 2 * Fden 49 113 4 ≡
      Nat.factorial 98 * Fnum 49 113 4 [MOD 113 ^ 3] := by
    have hb := h1.mul_right ((Nat.factorial 49) ^ 2)
    have e1 : 2 * Fden 49 113 4 * (Nat.factorial 49) ^ 2 =
        2 * (Nat.factorial 49) ^ 2 * Fden 49 113 4 := by ring
    have e2 : Nat.centralBinom 49 * Fnum 49 113 4 * (Nat.factorial 49) ^ 2 =
        Nat.factorial 98 * Fnum 49 113 4 := by
      rw [show (98 : ℕ) = 2 * 49 by norm_num, ← hcf49]; ring
    rwa [e1, e2] at hb
  have h3 : 2 * (facMod (113 ^ 3) 49) ^ 2 * Fden 49 113 4 ≡
      facMod (113 ^ 3) 98 * Fnum 49 113 4 [MOD 113 ^ 3] := by
    have hl := ((hfac49.pow 2).mul_left 2).mul_right (Fden 49 113 4)
    have hr := hfac98.symm.mul_right (Fnum 49 113 4)
    exact (hl.trans h2).trans hr
  have hne : (2 * (facMod (113 ^ 3) 49) ^ 2 * Fden 49 113 4) % 113 ^ 3 ≠
      (facMod (113 ^ 3) 98 * Fnum 49 113 4) % 113 ^ 3 := by
    decide +kernel
  exact hne h3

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

theorem sp101 : Nat.Prime 101 := by norm_num

theorem sp103 : Nat.Prime 103 := by norm_num

theorem sp107 : Nat.Prime 107 := by norm_num

theorem sp109 : Nat.Prime 109 := by norm_num

theorem sp113 : Nat.Prime 113 := by norm_num

theorem sp127 : Nat.Prime 127 := by norm_num

theorem sp137 : Nat.Prime 137 := by norm_num

theorem sp139 : Nat.Prime 139 := by norm_num

theorem sp151 : Nat.Prime 151 := by norm_num

theorem sp157 : Nat.Prime 157 := by norm_num

theorem sp167 : Nat.Prime 167 := by norm_num

theorem sp173 : Nat.Prime 173 := by norm_num

theorem sp179 : Nat.Prime 179 := by norm_num

theorem sp181 : Nat.Prime 181 := by norm_num

theorem sp193 : Nat.Prime 193 := by norm_num

theorem sp197 : Nat.Prime 197 := by norm_num

theorem sp211 : Nat.Prime 211 := by norm_num

theorem sp223 : Nat.Prime 223 := by norm_num

theorem sp227 : Nat.Prime 227 := by norm_num

theorem sp229 : Nat.Prime 229 := by norm_num

theorem sp233 : Nat.Prime 233 := by norm_num

theorem sp241 : Nat.Prime 241 := by norm_num

theorem sp251 : Nat.Prime 251 := by norm_num

theorem sp257 : Nat.Prime 257 := by norm_num

theorem sp263 : Nat.Prime 263 := by norm_num

theorem sp269 : Nat.Prime 269 := by norm_num

theorem sp271 : Nat.Prime 271 := by norm_num

theorem sp283 : Nat.Prime 283 := by norm_num

theorem sp293 : Nat.Prime 293 := by norm_num

theorem sp311 : Nat.Prime 311 := by norm_num

theorem sp313 : Nat.Prime 313 := by norm_num

theorem sp331 : Nat.Prime 331 := by norm_num

theorem sp383 : Nat.Prime 383 := by norm_num

theorem sp397 : Nat.Prime 397 := by norm_num

theorem sp409 : Nat.Prime 409 := by norm_num

theorem sp419 : Nat.Prime 419 := by norm_num

theorem sp431 : Nat.Prime 431 := by norm_num

theorem sp433 : Nat.Prime 433 := by norm_num

theorem sp439 : Nat.Prime 439 := by norm_num

theorem sp443 : Nat.Prime 443 := by norm_num

theorem sp463 : Nat.Prime 463 := by norm_num

theorem sp467 : Nat.Prime 467 := by norm_num

theorem sp491 : Nat.Prime 491 := by norm_num

theorem sp503 : Nat.Prime 503 := by norm_num

theorem sp587 : Nat.Prime 587 := by norm_num

theorem sp613 : Nat.Prime 613 := by norm_num

theorem sp641 : Nat.Prime 641 := by norm_num

theorem sp643 : Nat.Prime 643 := by norm_num

theorem sp647 : Nat.Prime 647 := by norm_num

theorem sp659 : Nat.Prime 659 := by norm_num

theorem sp661 : Nat.Prime 661 := by norm_num

theorem sp739 : Nat.Prime 739 := by norm_num

theorem sp743 : Nat.Prime 743 := by norm_num

theorem sp757 : Nat.Prime 757 := by norm_num

theorem sp809 : Nat.Prime 809 := by norm_num

theorem sp827 : Nat.Prime 827 := by norm_num

theorem sp839 : Nat.Prime 839 := by norm_num

theorem sp857 : Nat.Prime 857 := by norm_num

theorem sp863 : Nat.Prime 863 := by norm_num

theorem sp883 : Nat.Prime 883 := by norm_num

theorem sp967 : Nat.Prime 967 := by norm_num

theorem sp1009 : Nat.Prime 1009 := by norm_num

theorem sp1013 : Nat.Prime 1013 := by norm_num

theorem sp1039 : Nat.Prime 1039 := by norm_num

theorem sp1051 : Nat.Prime 1051 := by norm_num

theorem sp1091 : Nat.Prime 1091 := by norm_num

theorem sp1097 : Nat.Prime 1097 := by norm_num

theorem sp1117 : Nat.Prime 1117 := by norm_num

theorem sp1259 : Nat.Prime 1259 := by norm_num

theorem sp1277 : Nat.Prime 1277 := by norm_num

theorem sp1289 : Nat.Prime 1289 := by norm_num

theorem sp1307 : Nat.Prime 1307 := by norm_num

theorem sp1367 : Nat.Prime 1367 := by norm_num

theorem sp1433 : Nat.Prime 1433 := by norm_num

theorem sp1523 : Nat.Prime 1523 := by norm_num

theorem sp1609 : Nat.Prime 1609 := by norm_num

theorem sp1627 : Nat.Prime 1627 := by norm_num

theorem sp1657 : Nat.Prime 1657 := by norm_num

theorem sp1663 : Nat.Prime 1663 := by norm_num

theorem sp1787 : Nat.Prime 1787 := by norm_num

theorem sp1801 : Nat.Prime 1801 := by norm_num

theorem sp1913 : Nat.Prime 1913 := by norm_num

theorem sp2341 : Nat.Prime 2341 := by norm_num

theorem sp2347 : Nat.Prime 2347 := by norm_num

theorem sp2377 : Nat.Prime 2377 := by norm_num

theorem sp2617 : Nat.Prime 2617 := by norm_num

theorem sp2689 : Nat.Prime 2689 := by norm_num

theorem sp3079 : Nat.Prime 3079 := by norm_num

theorem sp3119 : Nat.Prime 3119 := by norm_num

theorem sp3529 : Nat.Prime 3529 := by norm_num

theorem sp3637 : Nat.Prime 3637 := by norm_num

theorem sp3889 : Nat.Prime 3889 := by norm_num

theorem sp4139 : Nat.Prime 4139 := by norm_num

theorem sp5023 : Nat.Prime 5023 := by norm_num

theorem sp5179 : Nat.Prime 5179 := by norm_num

theorem sp5347 : Nat.Prime 5347 := by norm_num

theorem sp5741 : Nat.Prime 5741 := by norm_num

theorem sp5843 : Nat.Prime 5843 := by norm_num

theorem sp6427 : Nat.Prime 6427 := by norm_num

theorem sp6823 : Nat.Prime 6823 := by norm_num

theorem sp7193 : Nat.Prime 7193 := by norm_num

theorem sp8563 : Nat.Prime 8563 := by norm_num

theorem sp8731 : Nat.Prime 8731 := by norm_num

theorem sp8963 : Nat.Prime 8963 := by norm_num

theorem sp9547 : Nat.Prime 9547 := by norm_num

theorem sp9661 : Nat.Prime 9661 := by norm_num

theorem sp9967 : Nat.Prime 9967 := by norm_num

theorem sp10973 : Nat.Prime 10973 := by norm_num

theorem sp11527 : Nat.Prime 11527 := by norm_num

theorem sp11597 : Nat.Prime 11597 := by norm_num

theorem sp11923 : Nat.Prime 11923 := by norm_num

theorem sp12841 : Nat.Prime 12841 := by norm_num

theorem sp12919 : Nat.Prime 12919 := by norm_num

theorem sp13681 : Nat.Prime 13681 := by norm_num

theorem sp13687 : Nat.Prime 13687 := by norm_num

theorem sp13829 : Nat.Prime 13829 := by norm_num

theorem sp13933 : Nat.Prime 13933 := by norm_num

theorem sp13997 : Nat.Prime 13997 := by norm_num

theorem sp14303 : Nat.Prime 14303 := by norm_num

theorem sp14699 : Nat.Prime 14699 := by norm_num

theorem sp15287 : Nat.Prime 15287 := by norm_num

theorem sp17333 : Nat.Prime 17333 := by norm_num

theorem sp19433 : Nat.Prime 19433 := by norm_num

theorem sp22817 : Nat.Prime 22817 := by norm_num

theorem sp24469 : Nat.Prime 24469 := by norm_num

theorem sp25579 : Nat.Prime 25579 := by norm_num

theorem sp26729 : Nat.Prime 26729 := by norm_num

theorem sp27847 : Nat.Prime 27847 := by norm_num

theorem sp29339 : Nat.Prime 29339 := by norm_num

theorem sp31151 : Nat.Prime 31151 := by norm_num

theorem sp32233 : Nat.Prime 32233 := by norm_num

theorem sp32411 : Nat.Prime 32411 := by norm_num

theorem sp34369 : Nat.Prime 34369 := by norm_num

theorem sp34763 : Nat.Prime 34763 := by norm_num

theorem sp36299 : Nat.Prime 36299 := by norm_num

theorem sp36497 : Nat.Prime 36497 := by norm_num

theorem sp38201 : Nat.Prime 38201 := by norm_num

theorem sp40543 : Nat.Prime 40543 := by norm_num

theorem sp40597 : Nat.Prime 40597 := by norm_num

theorem sp42751 : Nat.Prime 42751 := by norm_num

theorem sp44699 : Nat.Prime 44699 := by norm_num

theorem sp46147 : Nat.Prime 46147 := by norm_num

theorem sp49463 : Nat.Prime 49463 := by norm_num

theorem pr50077 : Nat.Prime 50077 :=
  prime_of_lucasOK 50077 2 [(2, 2), (3, 2), (13, 1), (107, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp13 (fs_cons sp107 fs_nil))))

theorem pr52391 : Nat.Prime 52391 :=
  prime_of_lucasOK 52391 11 [(2, 1), (5, 1), (13, 2), (31, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp13 (fs_cons sp31 fs_nil))))

theorem pr52901 : Nat.Prime 52901 :=
  prime_of_lucasOK 52901 3 [(2, 2), (5, 2), (23, 2)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp23 fs_nil)))

theorem pr57947 : Nat.Prime 57947 :=
  prime_of_lucasOK 57947 5 [(2, 1), (7, 1), (4139, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp4139 fs_nil)))

theorem pr58679 : Nat.Prime 58679 :=
  prime_of_lucasOK 58679 11 [(2, 1), (29339, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp29339 fs_nil))

theorem pr59167 : Nat.Prime 59167 :=
  prime_of_lucasOK 59167 3 [(2, 1), (3, 2), (19, 1), (173, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp19 (fs_cons sp173 fs_nil))))

theorem pr64333 : Nat.Prime 64333 :=
  prime_of_lucasOK 64333 2 [(2, 2), (3, 2), (1787, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp1787 fs_nil)))

theorem pr66749 : Nat.Prime 66749 :=
  prime_of_lucasOK 66749 3 [(2, 2), (11, 1), (37, 1), (41, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp11 (fs_cons sp37 (fs_cons sp41 fs_nil))))

theorem pr70117 : Nat.Prime 70117 :=
  prime_of_lucasOK 70117 2 [(2, 2), (3, 1), (5843, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5843 fs_nil)))

theorem pr74857 : Nat.Prime 74857 :=
  prime_of_lucasOK 74857 5 [(2, 3), (3, 1), (3119, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp3119 fs_nil)))

theorem pr76403 : Nat.Prime 76403 :=
  prime_of_lucasOK 76403 2 [(2, 1), (38201, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp38201 fs_nil))

theorem pr81727 : Nat.Prime 81727 :=
  prime_of_lucasOK 81727 3 [(2, 1), (3, 1), (53, 1), (257, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp53 (fs_cons sp257 fs_nil))))

theorem pr98927 : Nat.Prime 98927 :=
  prime_of_lucasOK 98927 5 [(2, 1), (49463, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp49463 fs_nil))

theorem pr102317 : Nat.Prime 102317 :=
  prime_of_lucasOK 102317 2 [(2, 2), (25579, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp25579 fs_nil))

theorem pr103841 : Nat.Prime 103841 :=
  prime_of_lucasOK 103841 3 [(2, 5), (5, 1), (11, 1), (59, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp11 (fs_cons sp59 fs_nil))))

theorem pr128971 : Nat.Prime 128971 :=
  prime_of_lucasOK 128971 2 [(2, 1), (3, 2), (5, 1), (1433, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp1433 fs_nil))))

theorem pr131543 : Nat.Prime 131543 :=
  prime_of_lucasOK 131543 5 [(2, 1), (89, 1), (739, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp89 (fs_cons sp739 fs_nil)))

theorem pr143261 : Nat.Prime 143261 :=
  prime_of_lucasOK 143261 7 [(2, 2), (5, 1), (13, 1), (19, 1), (29, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp13 (fs_cons sp19 (fs_cons sp29 fs_nil)))))

theorem pr153817 : Nat.Prime 153817 :=
  prime_of_lucasOK 153817 5 [(2, 3), (3, 1), (13, 1), (17, 1), (29, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp13 (fs_cons sp17 (fs_cons sp29 fs_nil)))))

theorem pr157049 : Nat.Prime 157049 :=
  prime_of_lucasOK 157049 3 [(2, 3), (67, 1), (293, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp67 (fs_cons sp293 fs_nil)))

theorem pr163871 : Nat.Prime 163871 :=
  prime_of_lucasOK 163871 7 [(2, 1), (5, 1), (7, 1), (2341, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp7 (fs_cons sp2341 fs_nil))))

theorem pr179407 : Nat.Prime 179407 :=
  prime_of_lucasOK 179407 3 [(2, 1), (3, 2), (9967, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp9967 fs_nil)))

theorem pr180419 : Nat.Prime 180419 :=
  prime_of_lucasOK 180419 2 [(2, 1), (7, 3), (263, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp263 fs_nil)))

theorem pr184607 : Nat.Prime 184607 :=
  prime_of_lucasOK 184607 5 [(2, 1), (241, 1), (383, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp241 (fs_cons sp383 fs_nil)))

theorem pr209089 : Nat.Prime 209089 :=
  prime_of_lucasOK 209089 7 [(2, 6), (3, 3), (11, 2)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp11 fs_nil)))

theorem pr224209 : Nat.Prime 224209 :=
  prime_of_lucasOK 224209 7 [(2, 4), (3, 4), (173, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp173 fs_nil)))

theorem pr245963 : Nat.Prime 245963 :=
  prime_of_lucasOK 245963 2 [(2, 1), (23, 1), (5347, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp23 (fs_cons sp5347 fs_nil)))

theorem pr257993 : Nat.Prime 257993 :=
  prime_of_lucasOK 257993 3 [(2, 3), (7, 1), (17, 1), (271, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp17 (fs_cons sp271 fs_nil))))

theorem pr277883 : Nat.Prime 277883 :=
  prime_of_lucasOK 277883 2 [(2, 1), (11, 1), (17, 1), (743, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp11 (fs_cons sp17 (fs_cons sp743 fs_nil))))

theorem pr319201 : Nat.Prime 319201 :=
  prime_of_lucasOK 319201 23 [(2, 5), (3, 1), (5, 2), (7, 1), (19, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp7 (fs_cons sp19 fs_nil)))))

theorem pr532439 : Nat.Prime 532439 :=
  prime_of_lucasOK 532439 13 [(2, 1), (53, 1), (5023, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp53 (fs_cons sp5023 fs_nil)))

theorem pr555767 : Nat.Prime 555767 :=
  prime_of_lucasOK 555767 5 [(2, 1), (277883, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr277883 fs_nil))

theorem pr821507 : Nat.Prime 821507 :=
  prime_of_lucasOK 821507 2 [(2, 1), (7, 1), (58679, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons pr58679 fs_nil)))

theorem pr830729 : Nat.Prime 830729 :=
  prime_of_lucasOK 830729 3 [(2, 3), (103841, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr103841 fs_nil))

theorem pr896837 : Nat.Prime 896837 :=
  prime_of_lucasOK 896837 2 [(2, 2), (224209, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr224209 fs_nil))

theorem pr949477 : Nat.Prime 949477 :=
  prime_of_lucasOK 949477 6 [(2, 2), (3, 1), (11, 1), (7193, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp11 (fs_cons sp7193 fs_nil))))

theorem pr1090021 : Nat.Prime 1090021 :=
  prime_of_lucasOK 1090021 2 [(2, 2), (3, 1), (5, 1), (37, 1), (491, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp37 (fs_cons sp491 fs_nil)))))

theorem pr1126561 : Nat.Prime 1126561 :=
  prime_of_lucasOK 1126561 11 [(2, 5), (3, 1), (5, 1), (2347, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp2347 fs_nil))))

theorem pr1142507 : Nat.Prime 1142507 :=
  prime_of_lucasOK 1142507 2 [(2, 1), (41, 1), (13933, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp41 (fs_cons sp13933 fs_nil)))

theorem pr1458907 : Nat.Prime 1458907 :=
  prime_of_lucasOK 1458907 2 [(2, 1), (3, 1), (17, 1), (14303, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp17 (fs_cons sp14303 fs_nil))))

theorem pr1528697 : Nat.Prime 1528697 :=
  prime_of_lucasOK 1528697 3 [(2, 3), (13, 1), (14699, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp13 (fs_cons sp14699 fs_nil)))

theorem pr1556767 : Nat.Prime 1556767 :=
  prime_of_lucasOK 1556767 3 [(2, 1), (3, 3), (127, 1), (227, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp127 (fs_cons sp227 fs_nil))))

theorem pr2082599 : Nat.Prime 2082599 :=
  prime_of_lucasOK 2082599 7 [(2, 1), (7, 2), (79, 1), (269, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp79 (fs_cons sp269 fs_nil))))

theorem pr2095997 : Nat.Prime 2095997 :=
  prime_of_lucasOK 2095997 2 [(2, 2), (7, 1), (74857, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons pr74857 fs_nil)))

theorem pr2150513 : Nat.Prime 2150513 :=
  prime_of_lucasOK 2150513 5 [(2, 4), (7, 2), (13, 1), (211, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp13 (fs_cons sp211 fs_nil))))

theorem pr2165029 : Nat.Prime 2165029 :=
  prime_of_lucasOK 2165029 2 [(2, 2), (3, 1), (180419, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons pr180419 fs_nil)))

theorem pr2166877 : Nat.Prime 2166877 :=
  prime_of_lucasOK 2166877 2 [(2, 2), (3, 2), (23, 1), (2617, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp23 (fs_cons sp2617 fs_nil))))

theorem pr2630861 : Nat.Prime 2630861 :=
  prime_of_lucasOK 2630861 2 [(2, 2), (5, 1), (131543, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons pr131543 fs_nil)))

theorem pr3078073 : Nat.Prime 3078073 :=
  prime_of_lucasOK 3078073 5 [(2, 3), (3, 2), (42751, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp42751 fs_nil)))

theorem pr3141673 : Nat.Prime 3141673 :=
  prime_of_lucasOK 3141673 5 [(2, 3), (3, 1), (79, 1), (1657, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp79 (fs_cons sp1657 fs_nil))))

theorem pr4162493 : Nat.Prime 4162493 :=
  prime_of_lucasOK 4162493 2 [(2, 2), (109, 1), (9547, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp109 (fs_cons sp9547 fs_nil)))

theorem pr4202389 : Nat.Prime 4202389 :=
  prime_of_lucasOK 4202389 6 [(2, 2), (3, 3), (167, 1), (233, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp167 (fs_cons sp233 fs_nil))))

theorem pr5680789 : Nat.Prime 5680789 :=
  prime_of_lucasOK 5680789 6 [(2, 2), (3, 1), (17, 1), (27847, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp17 (fs_cons sp27847 fs_nil))))

theorem pr6969817 : Nat.Prime 6969817 :=
  prime_of_lucasOK 6969817 5 [(2, 3), (3, 2), (7, 1), (13829, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons sp13829 fs_nil))))

theorem pr7325693 : Nat.Prime 7325693 :=
  prime_of_lucasOK 7325693 2 [(2, 2), (11, 1), (331, 1), (503, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp11 (fs_cons sp331 (fs_cons sp503 fs_nil))))

theorem pr8493967 : Nat.Prime 8493967 :=
  prime_of_lucasOK 8493967 3 [(2, 1), (3, 2), (13, 1), (36299, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp13 (fs_cons sp36299 fs_nil))))

theorem pr10034663 : Nat.Prime 10034663 :=
  prime_of_lucasOK 10034663 5 [(2, 1), (11, 1), (439, 1), (1039, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp11 (fs_cons sp439 (fs_cons sp1039 fs_nil))))

theorem pr13406443 : Nat.Prime 13406443 :=
  prime_of_lucasOK 13406443 2 [(2, 1), (3, 1), (7, 1), (319201, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons pr319201 fs_nil))))

theorem pr15043757 : Nat.Prime 15043757 :=
  prime_of_lucasOK 15043757 2 [(2, 2), (7, 1), (13, 1), (37, 1), (1117, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp13 (fs_cons sp37 (fs_cons sp1117 fs_nil)))))

theorem pr15791977 : Nat.Prime 15791977 :=
  prime_of_lucasOK 15791977 5 [(2, 3), (3, 3), (113, 1), (647, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp113 (fs_cons sp647 fs_nil))))

theorem pr16779361 : Nat.Prime 16779361 :=
  prime_of_lucasOK 16779361 23 [(2, 5), (3, 1), (5, 1), (13, 1), (2689, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp13 (fs_cons sp2689 fs_nil)))))

theorem pr17595679 : Nat.Prime 17595679 :=
  prime_of_lucasOK 17595679 3 [(2, 1), (3, 1), (227, 1), (12919, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp227 (fs_cons sp12919 fs_nil))))

theorem pr20058301 : Nat.Prime 20058301 :=
  prime_of_lucasOK 20058301 2 [(2, 2), (3, 3), (5, 2), (17, 1), (19, 1), (23, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp17 (fs_cons sp19 (fs_cons sp23 fs_nil))))))

theorem pr33975869 : Nat.Prime 33975869 :=
  prime_of_lucasOK 33975869 2 [(2, 2), (8493967, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons pr8493967 fs_nil))

theorem pr35875417 : Nat.Prime 35875417 :=
  prime_of_lucasOK 35875417 5 [(2, 3), (3, 1), (43, 1), (34763, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp43 (fs_cons sp34763 fs_nil))))

theorem pr36040139 : Nat.Prime 36040139 :=
  prime_of_lucasOK 36040139 2 [(2, 1), (257, 1), (70117, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp257 (fs_cons pr70117 fs_nil)))

theorem pr51960697 : Nat.Prime 51960697 :=
  prime_of_lucasOK 51960697 5 [(2, 3), (3, 1), (2165029, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons pr2165029 fs_nil)))

theorem pr76301471 : Nat.Prime 76301471 :=
  prime_of_lucasOK 76301471 7 [(2, 1), (5, 1), (7, 1), (1090021, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp5 (fs_cons sp7 (fs_cons pr1090021 fs_nil))))

theorem pr195154877 : Nat.Prime 195154877 :=
  prime_of_lucasOK 195154877 2 [(2, 2), (7, 1), (6969817, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons pr6969817 fs_nil)))

theorem pr201081233 : Nat.Prime 201081233 :=
  prime_of_lucasOK 201081233 3 [(2, 4), (11, 1), (1142507, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp11 (fs_cons pr1142507 fs_nil)))

theorem pr350608831 : Nat.Prime 350608831 :=
  prime_of_lucasOK 350608831 6 [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (81727, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp11 (fs_cons sp13 (fs_cons pr81727 fs_nil))))))

theorem pr613366199 : Nat.Prime 613366199 :=
  prime_of_lucasOK 613366199 17 [(2, 1), (197, 1), (1556767, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp197 (fs_cons pr1556767 fs_nil)))

theorem pr1075228309 : Nat.Prime 1075228309 :=
  prime_of_lucasOK 1075228309 6 [(2, 2), (3, 2), (7, 1), (11, 1), (17, 1), (22817, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp7 (fs_cons sp11 (fs_cons sp17 (fs_cons sp22817 fs_nil))))))

theorem pr1540754119 : Nat.Prime 1540754119 :=
  prime_of_lucasOK 1540754119 3 [(2, 1), (3, 2), (19, 1), (139, 1), (32411, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp19 (fs_cons sp139 (fs_cons sp32411 fs_nil)))))

theorem pr2147708873 : Nat.Prime 2147708873 :=
  prime_of_lucasOK 2147708873 3 [(2, 3), (17, 1), (15791977, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp17 (fs_cons pr15791977 fs_nil)))

theorem pr2188892873 : Nat.Prime 2188892873 :=
  prime_of_lucasOK 2188892873 3 [(2, 3), (19, 1), (419, 1), (34369, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp19 (fs_cons sp419 (fs_cons sp34369 fs_nil))))

theorem pr2863331789 : Nat.Prime 2863331789 :=
  prime_of_lucasOK 2863331789 2 [(2, 2), (193, 1), (1051, 1), (3529, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp193 (fs_cons sp1051 (fs_cons sp3529 fs_nil))))

theorem pr6652366933 : Nat.Prime 6652366933 :=
  prime_of_lucasOK 6652366933 6 [(2, 2), (3, 1), (41, 1), (293, 1), (46147, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp41 (fs_cons sp293 (fs_cons sp46147 fs_nil)))))

theorem pr8587126787 : Nat.Prime 8587126787 :=
  prime_of_lucasOK 8587126787 2 [(2, 1), (7, 1), (613366199, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons pr613366199 fs_nil)))

theorem pr70368746205781 : Nat.Prime 70368746205781 :=
  prime_of_lucasOK 70368746205781 10 [(2, 2), (3, 2), (5, 1), (11, 1), (66749, 1), (532439, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp3 (fs_cons sp5 (fs_cons sp11 (fs_cons pr66749 (fs_cons pr532439 fs_nil))))))

theorem pr9007199269784717 : Nat.Prime 9007199269784717 :=
  prime_of_lucasOK 9007199269784717 5 [(2, 2), (7, 1), (11, 1), (13, 1), (11527, 1), (195154877, 1)] (by decide +kernel)
    (fs_cons sp2 (fs_cons sp7 (fs_cons sp11 (fs_cons sp13 (fs_cons sp11527 (fs_cons pr195154877 fs_nil))))))

/-! ### The 135 non-zero mixed pairs (a, j) -/

lemma case_1_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 1)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 1 + 1) % 2)
    (hso : so2_b1 q 1 1 = true ∨ so2_b2 q 1 1 = true) :
    (q = 17 ∧ 1 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 3, 3] : List ℕ).prod = Dn2 1 1 := by decide +kernel
  have hall : ([2, 2, 3, 3] : List ℕ).all (okp2 1 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 2)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 2 + 1) % 2)
    (hso : so2_b1 q 1 2 = true ∨ so2_b2 q 1 2 = true) :
    (q = 17 ∧ 1 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 5, 5, 5] : List ℕ).prod = Dn2 1 2 := by decide +kernel
  have hall : ([2, 2, 5, 5, 5] : List ℕ).all (okp2 1 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 5, 5, 5] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons sp5 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 3)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 3 + 1) % 2)
    (hso : so2_b1 q 1 3 = true ∨ so2_b2 q 1 3 = true) :
    (q = 17 ∧ 1 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 3, 7, 7, 7] : List ℕ).prod = Dn2 1 3 := by decide +kernel
  have hall : ([2, 2, 2, 3, 7, 7, 7] : List ℕ).all (okp2 1 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 7, 7, 7] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp7 (np_cons sp7 (np_cons sp7 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 4)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 4 + 1) % 2)
    (hso : so2_b1 q 1 4 = true ∨ so2_b2 q 1 4 = true) :
    (q = 17 ∧ 1 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 3, 3, 3637] : List ℕ).prod = Dn2 1 4 := by decide +kernel
  have hall : ([2, 2, 3, 3, 3637] : List ℕ).all (okp2 1 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 3637] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp3637 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 5)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 5 + 1) % 2)
    (hso : so2_b1 q 1 5 = true ∨ so2_b2 q 1 5 = true) :
    (q = 17 ∧ 1 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 11, 11, 11, 197] : List ℕ).prod = Dn2 1 5 := by decide +kernel
  have hall : ([2, 2, 2, 11, 11, 11, 197] : List ℕ).all (okp2 1 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 11, 11, 11, 197] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp11 (np_cons sp11 (np_cons sp11 (np_cons sp197 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 6)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 6 + 1) % 2)
    (hso : so2_b1 q 1 6 = true ∨ so2_b2 q 1 6 = true) :
    (q = 17 ∧ 1 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 13, 13, 13, 23, 83] : List ℕ).prod = Dn2 1 6 := by decide +kernel
  have hall : ([2, 2, 2, 13, 13, 13, 23, 83] : List ℕ).all (okp2 1 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 13, 13, 13, 23, 83] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp13 (np_cons sp13 (np_cons sp13 (np_cons sp23 (np_cons sp83 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 7)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 7 + 1) % 2)
    (hso : so2_b1 q 1 7 = true ∨ so2_b2 q 1 7 = true) :
    (q = 17 ∧ 1 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 23, 1458907] : List ℕ).prod = Dn2 1 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 23, 1458907] : List ℕ).all (okp2 1 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 23, 1458907] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp23 (np_cons pr1458907 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 8)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 8 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 8 + 1) % 2)
    (hso : so2_b1 q 1 8 = true ∨ so2_b2 q 1 8 = true) :
    (q = 17 ∧ 1 = 8 ∧ 8 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 8 = 7) := by
  have hprod : ([2, 2, 7, 17, 17, 17, 41, 1523] : List ℕ).prod = Dn2 1 8 := by decide +kernel
  have hall : ([2, 2, 7, 17, 17, 17, 41, 1523] : List ℕ).all (okp2 1 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 7, 17, 17, 17, 41, 1523] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp17 (np_cons sp17 (np_cons sp17 (np_cons sp41 (np_cons sp1523 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 9)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 9 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 9 + 1) % 2)
    (hso : so2_b1 q 1 9 = true ∨ so2_b2 q 1 9 = true) :
    (q = 17 ∧ 1 = 8 ∧ 9 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 9 = 7) := by
  have hprod : ([2, 2, 2, 3, 19, 19, 19, 61, 13687] : List ℕ).prod = Dn2 1 9 := by decide +kernel
  have hall : ([2, 2, 2, 3, 19, 19, 19, 61, 13687] : List ℕ).all (okp2 1 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 19, 19, 19, 61, 13687] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp19 (np_cons sp19 (np_cons sp19 (np_cons sp61 (np_cons sp13687 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 10)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 10 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 10 + 1) % 2)
    (hso : so2_b1 q 1 10 = true ∨ so2_b2 q 1 10 = true) :
    (q = 17 ∧ 1 = 8 ∧ 10 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 10 = 7) := by
  have hprod : ([2, 2, 2, 3, 5, 443, 643, 64333] : List ℕ).prod = Dn2 1 10 := by decide +kernel
  have hall : ([2, 2, 2, 3, 5, 443, 643, 64333] : List ℕ).all (okp2 1 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 5, 443, 643, 64333] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp5 (np_cons sp443 (np_cons sp643 (np_cons pr64333 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 11)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 11 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 11 + 1) % 2)
    (hso : so2_b1 q 1 11 = true ∨ so2_b2 q 1 11 = true) :
    (q = 17 ∧ 1 = 8 ∧ 11 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 11 = 7) := by
  have hprod : ([2, 2, 2, 2, 23, 23, 23, 3119, 57947] : List ℕ).prod = Dn2 1 11 := by decide +kernel
  have hall : ([2, 2, 2, 2, 23, 23, 23, 3119, 57947] : List ℕ).all (okp2 1 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 23, 23, 23, 3119, 57947] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp23 (np_cons sp23 (np_cons sp23 (np_cons sp3119 (np_cons pr57947 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_12 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 12)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 12 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 12 + 1) % 2)
    (hso : so2_b1 q 1 12 = true ∨ so2_b2 q 1 12 = true) :
    (q = 17 ∧ 1 = 8 ∧ 12 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 12 = 7) := by
  have hprod : ([2, 2, 2, 3, 5, 5, 5, 13997, 13406443] : List ℕ).prod = Dn2 1 12 := by decide +kernel
  have hall : ([2, 2, 2, 3, 5, 5, 5, 13997, 13406443] : List ℕ).all (okp2 1 12) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 5, 5, 5, 13997, 13406443] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp5 (np_cons sp5 (np_cons sp5 (np_cons sp13997 (np_cons pr13406443 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_13 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 13)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 13 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 13 + 1) % 2)
    (hso : so2_b1 q 1 13 = true ∨ so2_b2 q 1 13 = true) :
    (q = 17 ∧ 1 = 8 ∧ 13 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 13 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 3, 40597, 1540754119] : List ℕ).prod = Dn2 1 13 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 3, 40597, 1540754119] : List ℕ).all (okp2 1 13) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 3, 40597, 1540754119] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp40597 (np_cons pr1540754119 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_14 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 14)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 14 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 14 + 1) % 2)
    (hso : so2_b1 q 1 14 = true ∨ so2_b2 q 1 14 = true) :
    (q = 17 ∧ 1 = 8 ∧ 14 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 14 = 7) := by
  have hprod : ([2, 2, 2, 2, 29, 29, 29, 223, 12841, 128971] : List ℕ).prod = Dn2 1 14 := by decide +kernel
  have hall : ([2, 2, 2, 2, 29, 29, 29, 223, 12841, 128971] : List ℕ).all (okp2 1 14) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 29, 29, 29, 223, 12841, 128971] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp29 (np_cons sp29 (np_cons sp29 (np_cons sp223 (np_cons sp12841 (np_cons pr128971 np_nil)))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_1_15 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 1 15)
    (ha : 2 * 1 + 1 ≤ q) (hj : 2 * 15 + 3 ≤ q) (hpar : (q / 2) % 2 = (1 + 15 + 1) % 2)
    (hso : so2_b1 q 1 15 = true ∨ so2_b2 q 1 15 = true) :
    (q = 17 ∧ 1 = 8 ∧ 15 = 7) ∨ (q = 113 ∧ 1 = 4 ∧ 15 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 13, 31, 31, 31, 44699, 4162493] : List ℕ).prod = Dn2 1 15 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 13, 31, 31, 31, 44699, 4162493] : List ℕ).all (okp2 1 15) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 13, 31, 31, 31, 44699, 4162493] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp13 (np_cons sp31 (np_cons sp31 (np_cons sp31 (np_cons sp44699 (np_cons pr4162493 np_nil))))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 0)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 0 + 1) % 2)
    (hso : so2_b1 q 2 0 = true ∨ so2_b2 q 2 0 = true) :
    (q = 17 ∧ 2 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 2, 2] : List ℕ).prod = Dn2 2 0 := by decide +kernel
  have hall : ([2, 2, 2] : List ℕ).all (okp2 2 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 1)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 1 + 1) % 2)
    (hso : so2_b1 q 2 1 = true ∨ so2_b2 q 2 1 = true) :
    (q = 17 ∧ 2 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 5] : List ℕ).prod = Dn2 2 1 := by decide +kernel
  have hall : ([2, 2, 5] : List ℕ).all (okp2 2 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 5] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp5 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 2)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 2 + 1) % 2)
    (hso : so2_b1 q 2 2 = true ∨ so2_b2 q 2 2 = true) :
    (q = 17 ∧ 2 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 137] : List ℕ).prod = Dn2 2 2 := by decide +kernel
  have hall : ([2, 2, 137] : List ℕ).all (okp2 2 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 137] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp137 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 3)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 3 + 1) % 2)
    (hso : so2_b1 q 2 3 = true ∨ so2_b2 q 2 3 = true) :
    (q = 17 ∧ 2 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 1009] : List ℕ).prod = Dn2 2 3 := by decide +kernel
  have hall : ([2, 2, 2, 1009] : List ℕ).all (okp2 2 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 1009] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp1009 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 4)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 4 + 1) % 2)
    (hso : so2_b1 q 2 4 = true ∨ so2_b2 q 2 4 = true) :
    (q = 17 ∧ 2 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 71, 463] : List ℕ).prod = Dn2 2 4 := by decide +kernel
  have hall : ([2, 2, 71, 463] : List ℕ).all (okp2 2 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 71, 463] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp71 (np_cons sp463 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 5)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 5 + 1) % 2)
    (hso : so2_b1 q 2 5 = true ∨ so2_b2 q 2 5 = true) :
    (q = 17 ∧ 2 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 5, 52391] : List ℕ).prod = Dn2 2 5 := by decide +kernel
  have hall : ([2, 2, 2, 5, 52391] : List ℕ).all (okp2 2 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 5, 52391] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons pr52391 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 6)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 6 + 1) % 2)
    (hso : so2_b1 q 2 6 = true ∨ so2_b2 q 2 6 = true) :
    (q = 17 ∧ 2 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 41, 102317] : List ℕ).prod = Dn2 2 6 := by decide +kernel
  have hall : ([2, 2, 2, 41, 102317] : List ℕ).all (okp2 2 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 41, 102317] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp41 (np_cons pr102317 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 7)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 7 + 1) % 2)
    (hso : so2_b1 q 2 7 = true ∨ so2_b2 q 2 7 = true) :
    (q = 17 ∧ 2 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 5, 19, 19, 29, 641] : List ℕ).prod = Dn2 2 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 19, 19, 29, 641] : List ℕ).all (okp2 2 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 19, 19, 29, 641] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp19 (np_cons sp19 (np_cons sp29 (np_cons sp641 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 8)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 8 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 8 + 1) % 2)
    (hso : so2_b1 q 2 8 = true ∨ so2_b2 q 2 8 = true) :
    (q = 17 ∧ 2 = 8 ∧ 8 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 8 = 7) := by
  have hprod : ([2, 2, 8731, 245963] : List ℕ).prod = Dn2 2 8 := by decide +kernel
  have hall : ([2, 2, 8731, 245963] : List ℕ).all (okp2 2 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 8731, 245963] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp8731 (np_cons pr245963 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 9)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 9 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 9 + 1) % 2)
    (hso : so2_b1 q 2 9 = true ∨ so2_b2 q 2 9 = true) :
    (q = 17 ∧ 2 = 8 ∧ 9 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 9 = 7) := by
  have hprod : ([2, 2, 2, 7, 7, 350608831] : List ℕ).prod = Dn2 2 9 := by decide +kernel
  have hall : ([2, 2, 2, 7, 7, 350608831] : List ℕ).all (okp2 2 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 7, 7, 350608831] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp7 (np_cons pr350608831 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 10)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 10 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 10 + 1) % 2)
    (hso : so2_b1 q 2 10 = true ∨ so2_b2 q 2 10 = true) :
    (q = 17 ∧ 2 = 8 ∧ 10 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 10 = 7) := by
  have hprod : ([2, 2, 2, 1367, 201081233] : List ℕ).prod = Dn2 2 10 := by decide +kernel
  have hall : ([2, 2, 2, 1367, 201081233] : List ℕ).all (okp2 2 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 1367, 201081233] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp1367 (np_cons pr201081233 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 11)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 11 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 11 + 1) % 2)
    (hso : so2_b1 q 2 11 = true ∨ so2_b2 q 2 11 = true) :
    (q = 17 ∧ 2 = 8 ∧ 11 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 11 = 7) := by
  have hprod : ([2, 2, 2, 2, 5, 173, 1663, 1528697] : List ℕ).prod = Dn2 2 11 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 173, 1663, 1528697] : List ℕ).all (okp2 2 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 173, 1663, 1528697] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp173 (np_cons sp1663 (np_cons pr1528697 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_12 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 12)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 12 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 12 + 1) % 2)
    (hso : so2_b1 q 2 12 = true ∨ so2_b2 q 2 12 = true) :
    (q = 17 ∧ 2 = 8 ∧ 12 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 12 = 7) := by
  have hprod : ([2, 2, 2, 70368746205781] : List ℕ).prod = Dn2 2 12 := by decide +kernel
  have hall : ([2, 2, 2, 70368746205781] : List ℕ).all (okp2 2 12) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 70368746205781] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr70368746205781 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_13 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 13)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 13 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 13 + 1) % 2)
    (hso : so2_b1 q 2 13 = true ∨ so2_b2 q 2 13 = true) :
    (q = 17 ∧ 2 = 8 ∧ 13 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 13 = 7) := by
  have hprod : ([2, 2, 2, 2, 61, 61, 661, 8563, 26729] : List ℕ).prod = Dn2 2 13 := by decide +kernel
  have hall : ([2, 2, 2, 2, 61, 61, 661, 8563, 26729] : List ℕ).all (okp2 2 13) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 61, 61, 661, 8563, 26729] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp61 (np_cons sp61 (np_cons sp661 (np_cons sp8563 (np_cons sp26729 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_2_14 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 2 14)
    (ha : 2 * 2 + 1 ≤ q) (hj : 2 * 14 + 3 ≤ q) (hpar : (q / 2) % 2 = (2 + 14 + 1) % 2)
    (hso : so2_b1 q 2 14 = true ∨ so2_b2 q 2 14 = true) :
    (q = 17 ∧ 2 = 8 ∧ 14 = 7) ∨ (q = 113 ∧ 2 = 4 ∧ 14 = 7) := by
  have hprod : ([2, 2, 2, 2, 9007199269784717] : List ℕ).prod = Dn2 2 14 := by decide +kernel
  have hall : ([2, 2, 2, 2, 9007199269784717] : List ℕ).all (okp2 2 14) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 9007199269784717] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr9007199269784717 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 0)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 0 + 1) % 2)
    (hso : so2_b1 q 3 0 = true ∨ so2_b2 q 3 0 = true) :
    (q = 17 ∧ 3 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 3, 3] : List ℕ).prod = Dn2 3 0 := by decide +kernel
  have hall : ([2, 3, 3] : List ℕ).all (okp2 3 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 3, 3] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp3 (np_cons sp3 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 1)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 1 + 1) % 2)
    (hso : so2_b1 q 3 1 = true ∨ so2_b2 q 3 1 = true) :
    (q = 17 ∧ 3 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 3, 3] : List ℕ).prod = Dn2 3 1 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3] : List ℕ).all (okp2 3 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 2)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 2 + 1) % 2)
    (hso : so2_b1 q 3 2 = true ∨ so2_b2 q 3 2 = true) :
    (q = 17 ∧ 3 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 7, 7] : List ℕ).prod = Dn2 3 2 := by decide +kernel
  have hall : ([2, 2, 2, 7, 7] : List ℕ).all (okp2 3 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 7, 7] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp7 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 3)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 3 + 1) % 2)
    (hso : so2_b1 q 3 3 = true ∨ so2_b2 q 3 3 = true) :
    (q = 17 ∧ 3 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 179] : List ℕ).prod = Dn2 3 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 179] : List ℕ).all (okp2 3 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 179] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp179 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 4)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 4 + 1) % 2)
    (hso : so2_b1 q 3 4 = true ∨ so2_b2 q 3 4 = true) :
    (q = 17 ∧ 3 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 2, 3, 3, 1801] : List ℕ).prod = Dn2 3 4 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 1801] : List ℕ).all (okp2 3 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 1801] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp1801 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 5)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 5 + 1) % 2)
    (hso : so2_b1 q 3 5 = true ∨ so2_b2 q 3 5 = true) :
    (q = 17 ∧ 3 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 2, 37, 53, 67] : List ℕ).prod = Dn2 3 5 := by decide +kernel
  have hall : ([2, 2, 2, 2, 37, 53, 67] : List ℕ).all (okp2 3 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 37, 53, 67] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp37 (np_cons sp53 (np_cons sp67 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 6)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 6 + 1) % 2)
    (hso : so2_b1 q 3 6 = true ∨ so2_b2 q 3 6 = true) :
    (q = 17 ∧ 3 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 2, 2095997] : List ℕ).prod = Dn2 3 6 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2095997] : List ℕ).all (okp2 3 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2095997] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr2095997 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 7)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 7 + 1) % 2)
    (hso : so2_b1 q 3 7 = true ∨ so2_b2 q 3 7 = true) :
    (q = 17 ∧ 3 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 16779361] : List ℕ).prod = Dn2 3 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 16779361] : List ℕ).all (okp2 3 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 16779361] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr16779361 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 8)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 8 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 8 + 1) % 2)
    (hso : so2_b1 q 3 8 = true ∨ so2_b2 q 3 8 = true) :
    (q = 17 ∧ 3 = 8 ∧ 8 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 8 = 7) := by
  have hprod : ([2, 2, 2, 1307, 821507] : List ℕ).prod = Dn2 3 8 := by decide +kernel
  have hall : ([2, 2, 2, 1307, 821507] : List ℕ).all (okp2 3 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 1307, 821507] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp1307 (np_cons pr821507 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 9)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 9 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 9 + 1) % 2)
    (hso : so2_b1 q 3 9 = true ∨ so2_b2 q 3 9 = true) :
    (q = 17 ∧ 3 = 8 ∧ 9 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 9 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 2863331789] : List ℕ).prod = Dn2 3 9 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 2863331789] : List ℕ).all (okp2 3 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 2863331789] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons pr2863331789 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 10)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 10 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 10 + 1) % 2)
    (hso : so2_b1 q 3 10 = true ∨ so2_b2 q 3 10 = true) :
    (q = 17 ∧ 3 = 8 ∧ 10 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 10 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 1277, 35875417] : List ℕ).prod = Dn2 3 10 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 1277, 35875417] : List ℕ).all (okp2 3 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 1277, 35875417] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp1277 (np_cons pr35875417 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 11)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 11 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 11 + 1) % 2)
    (hso : so2_b1 q 3 11 = true ∨ so2_b2 q 3 11 = true) :
    (q = 17 ∧ 3 = 8 ∧ 11 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 11 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 61, 863, 1801, 11597] : List ℕ).prod = Dn2 3 11 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 61, 863, 1801, 11597] : List ℕ).all (okp2 3 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 61, 863, 1801, 11597] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp61 (np_cons sp863 (np_cons sp1801 (np_cons sp11597 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_12 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 12)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 12 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 12 + 1) % 2)
    (hso : so2_b1 q 3 12 = true ∨ so2_b2 q 3 12 = true) :
    (q = 17 ∧ 3 = 8 ∧ 12 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 12 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 41, 43, 6652366933] : List ℕ).prod = Dn2 3 12 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 41, 43, 6652366933] : List ℕ).all (okp2 3 12) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 41, 43, 6652366933] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp41 (np_cons sp43 (np_cons pr6652366933 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_3_13 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 3 13)
    (ha : 2 * 3 + 1 ≤ q) (hj : 2 * 13 + 3 ≤ q) (hpar : (q / 2) % 2 = (3 + 13 + 1) % 2)
    (hso : so2_b1 q 3 13 = true ∨ so2_b2 q 3 13 = true) :
    (q = 17 ∧ 3 = 8 ∧ 13 = 7) ∨ (q = 113 ∧ 3 = 4 ∧ 13 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 3, 3, 43, 857, 5179, 163871] : List ℕ).prod = Dn2 3 13 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 3, 3, 43, 857, 5179, 163871] : List ℕ).all (okp2 3 13) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 3, 3, 43, 857, 5179, 163871] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp43 (np_cons sp857 (np_cons sp5179 (np_cons pr163871 np_nil))))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 0)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 0 + 1) % 2)
    (hso : so2_b1 q 4 0 = true ∨ so2_b2 q 4 0 = true) :
    (q = 17 ∧ 4 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 2, 2, 3, 3] : List ℕ).prod = Dn2 4 0 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3] : List ℕ).all (okp2 4 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 1)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 1 + 1) % 2)
    (hso : so2_b1 q 4 1 = true ∨ so2_b2 q 4 1 = true) :
    (q = 17 ∧ 4 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 3, 3, 3] : List ℕ).prod = Dn2 4 1 := by decide +kernel
  have hall : ([2, 2, 3, 3, 3] : List ℕ).all (okp2 4 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 3] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp3 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 2)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 2 + 1) % 2)
    (hso : so2_b1 q 4 2 = true ∨ so2_b2 q 4 2 = true) :
    (q = 17 ∧ 4 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 233] : List ℕ).prod = Dn2 4 2 := by decide +kernel
  have hall : ([2, 2, 233] : List ℕ).all (okp2 4 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 233] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp233 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 3)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 3 + 1) % 2)
    (hso : so2_b1 q 4 3 = true ∨ so2_b2 q 4 3 = true) :
    (q = 17 ∧ 4 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 3, 283] : List ℕ).prod = Dn2 4 3 := by decide +kernel
  have hall : ([2, 2, 2, 3, 283] : List ℕ).all (okp2 4 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 283] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp283 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 4)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 4 + 1) % 2)
    (hso : so2_b1 q 4 4 = true ∨ so2_b2 q 4 4 = true) :
    (q = 17 ∧ 4 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 3, 3, 3, 1259] : List ℕ).prod = Dn2 4 4 := by decide +kernel
  have hall : ([2, 2, 3, 3, 3, 1259] : List ℕ).all (okp2 4 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 3, 3, 3, 1259] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp3 (np_cons sp1259 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 5)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 5 + 1) % 2)
    (hso : so2_b1 q 4 5 = true ∨ so2_b2 q 4 5 = true) :
    (q = 17 ∧ 4 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 19, 13681] : List ℕ).prod = Dn2 4 5 := by decide +kernel
  have hall : ([2, 2, 2, 19, 13681] : List ℕ).all (okp2 4 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 19, 13681] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp19 (np_cons sp13681 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 6)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 6 + 1) % 2)
    (hso : so2_b1 q 4 6 = true ∨ so2_b2 q 4 6 = true) :
    (q = 17 ∧ 4 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 4202389] : List ℕ).prod = Dn2 4 6 := by decide +kernel
  have hall : ([2, 2, 2, 4202389] : List ℕ).all (okp2 4 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 4202389] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr4202389 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 7)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 7 + 1) % 2)
    (hso : so2_b1 q 4 7 = true ∨ so2_b2 q 4 7 = true) :
    (q = 17 ∧ 4 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 113, 293, 1013] : List ℕ).prod = Dn2 4 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 113, 293, 1013] : List ℕ).all (okp2 4 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 113, 293, 1013] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp113 (np_cons sp293 (np_cons sp1013 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 8)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 8 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 8 + 1) % 2)
    (hso : so2_b1 q 4 8 = true ∨ so2_b2 q 4 8 = true) :
    (q = 17 ∧ 4 = 8 ∧ 8 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 8 = 7) := by
  have hprod : ([2, 2, 2147708873] : List ℕ).prod = Dn2 4 8 := by decide +kernel
  have hall : ([2, 2, 2147708873] : List ℕ).all (okp2 4 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2147708873] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons pr2147708873 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 9)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 9 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 9 + 1) % 2)
    (hso : so2_b1 q 4 9 = true ∨ so2_b2 q 4 9 = true) :
    (q = 17 ∧ 4 = 8 ∧ 9 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 9 = 7) := by
  have hprod : ([2, 2, 2, 3, 241, 311, 76403] : List ℕ).prod = Dn2 4 9 := by decide +kernel
  have hall : ([2, 2, 2, 3, 241, 311, 76403] : List ℕ).all (okp2 4 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 241, 311, 76403] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp241 (np_cons sp311 (np_cons pr76403 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 10)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 10 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 10 + 1) % 2)
    (hso : so2_b1 q 4 10 = true ∨ so2_b2 q 4 10 = true) :
    (q = 17 ∧ 4 = 8 ∧ 10 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 10 = 7) := by
  have hprod : ([2, 2, 2, 3, 23, 397, 10034663] : List ℕ).prod = Dn2 4 10 := by decide +kernel
  have hall : ([2, 2, 2, 3, 23, 397, 10034663] : List ℕ).all (okp2 4 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 23, 397, 10034663] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp23 (np_cons sp397 (np_cons pr10034663 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 11)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 11 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 11 + 1) % 2)
    (hso : so2_b1 q 4 11 = true ∨ so2_b2 q 4 11 = true) :
    (q = 17 ∧ 4 = 8 ∧ 11 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 11 = 7) := by
  have hprod : ([2, 2, 2, 2, 59, 1097, 33975869] : List ℕ).prod = Dn2 4 11 := by decide +kernel
  have hall : ([2, 2, 2, 2, 59, 1097, 33975869] : List ℕ).all (okp2 4 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 59, 1097, 33975869] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp59 (np_cons sp1097 (np_cons pr33975869 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_4_12 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 4 12)
    (ha : 2 * 4 + 1 ≤ q) (hj : 2 * 12 + 3 ≤ q) (hpar : (q / 2) % 2 = (4 + 12 + 1) % 2)
    (hso : so2_b1 q 4 12 = true ∨ so2_b2 q 4 12 = true) :
    (q = 17 ∧ 4 = 8 ∧ 12 = 7) ∨ (q = 113 ∧ 4 = 4 ∧ 12 = 7) := by
  have hprod : ([2, 2, 2, 3, 11, 59167, 36040139] : List ℕ).prod = Dn2 4 12 := by decide +kernel
  have hall : ([2, 2, 2, 3, 11, 59167, 36040139] : List ℕ).all (okp2 4 12) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 11, 59167, 36040139] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp11 (np_cons pr59167 (np_cons pr36040139 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 0)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 0 + 1) % 2)
    (hso : so2_b1 q 5 0 = true ∨ so2_b2 q 5 0 = true) :
    (q = 17 ∧ 5 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 5, 5, 5] : List ℕ).prod = Dn2 5 0 := by decide +kernel
  have hall : ([2, 5, 5, 5] : List ℕ).all (okp2 5 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 5, 5, 5] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons sp5 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 1)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 1 + 1) % 2)
    (hso : so2_b1 q 5 1 = true ∨ so2_b2 q 5 1 = true) :
    (q = 17 ∧ 5 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 67] : List ℕ).prod = Dn2 5 1 := by decide +kernel
  have hall : ([2, 2, 2, 67] : List ℕ).all (okp2 5 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 67] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp67 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 2)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 2 + 1) % 2)
    (hso : so2_b1 q 5 2 = true ∨ so2_b2 q 5 2 = true) :
    (q = 17 ∧ 5 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 5, 5, 5] : List ℕ).prod = Dn2 5 2 := by decide +kernel
  have hall : ([2, 2, 2, 5, 5, 5] : List ℕ).all (okp2 5 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 5, 5, 5] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp5 (np_cons sp5 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 3)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 3 + 1) % 2)
    (hso : so2_b1 q 5 3 = true ∨ so2_b2 q 5 3 = true) :
    (q = 17 ∧ 5 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 827] : List ℕ).prod = Dn2 5 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 827] : List ℕ).all (okp2 5 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 827] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp827 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 4)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 4 + 1) % 2)
    (hso : so2_b1 q 5 4 = true ∨ so2_b2 q 5 4 = true) :
    (q = 17 ∧ 5 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 2, 11, 1289] : List ℕ).prod = Dn2 5 4 := by decide +kernel
  have hall : ([2, 2, 2, 11, 1289] : List ℕ).all (okp2 5 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 11, 1289] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp11 (np_cons sp1289 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 5)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 5 + 1) % 2)
    (hso : so2_b1 q 5 5 = true ∨ so2_b2 q 5 5 = true) :
    (q = 17 ∧ 5 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 2, 83, 1627] : List ℕ).prod = Dn2 5 5 := by decide +kernel
  have hall : ([2, 2, 2, 2, 83, 1627] : List ℕ).all (okp2 5 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 83, 1627] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp83 (np_cons sp1627 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 6)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 6 + 1) % 2)
    (hso : so2_b1 q 5 6 = true ∨ so2_b2 q 5 6 = true) :
    (q = 17 ∧ 5 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 2, 2082599] : List ℕ).prod = Dn2 5 6 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2082599] : List ℕ).all (okp2 5 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2082599] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr2082599 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 7)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 7 + 1) % 2)
    (hso : so2_b1 q 5 7 = true ∨ so2_b2 q 5 7 = true) :
    (q = 17 ∧ 5 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 107, 157049] : List ℕ).prod = Dn2 5 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 107, 157049] : List ℕ).all (okp2 5 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 107, 157049] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp107 (np_cons pr157049 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 8)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 8 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 8 + 1) % 2)
    (hso : so2_b1 q 5 8 = true ∨ so2_b2 q 5 8 = true) :
    (q = 17 ∧ 5 = 8 ∧ 8 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 8 = 7) := by
  have hprod : ([2, 2, 2, 61, 17595679] : List ℕ).prod = Dn2 5 8 := by decide +kernel
  have hall : ([2, 2, 2, 61, 17595679] : List ℕ).all (okp2 5 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 61, 17595679] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp61 (np_cons pr17595679 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 9)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 9 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 9 + 1) % 2)
    (hso : so2_b1 q 5 9 = true ∨ so2_b2 q 5 9 = true) :
    (q = 17 ∧ 5 = 8 ∧ 9 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 9 = 7) := by
  have hprod : ([2, 2, 2, 2, 41, 5741, 36497] : List ℕ).prod = Dn2 5 9 := by decide +kernel
  have hall : ([2, 2, 2, 2, 41, 5741, 36497] : List ℕ).all (okp2 5 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 41, 5741, 36497] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp41 (np_cons sp5741 (np_cons sp36497 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 10)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 10 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 10 + 1) % 2)
    (hso : so2_b1 q 5 10 = true ∨ so2_b2 q 5 10 = true) :
    (q = 17 ∧ 5 = 8 ∧ 10 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 10 = 7) := by
  have hprod : ([2, 2, 2, 2, 5, 23, 23, 51960697] : List ℕ).prod = Dn2 5 10 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 23, 23, 51960697] : List ℕ).all (okp2 5 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 23, 23, 51960697] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp23 (np_cons sp23 (np_cons pr51960697 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_5_11 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 5 11)
    (ha : 2 * 5 + 1 ≤ q) (hj : 2 * 11 + 3 ≤ q) (hpar : (q / 2) % 2 = (5 + 11 + 1) % 2)
    (hso : so2_b1 q 5 11 = true ∨ so2_b2 q 5 11 = true) :
    (q = 17 ∧ 5 = 8 ∧ 11 = 7) ∨ (q = 113 ∧ 5 = 4 ∧ 11 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 137, 9661, 830729] : List ℕ).prod = Dn2 5 11 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 137, 9661, 830729] : List ℕ).all (okp2 5 11) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 137, 9661, 830729] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp137 (np_cons sp9661 (np_cons pr830729 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 0)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 0 + 1) % 2)
    (hso : so2_b1 q 6 0 = true ∨ so2_b2 q 6 0 = true) :
    (q = 17 ∧ 6 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 463] : List ℕ).prod = Dn2 6 0 := by decide +kernel
  have hall : ([2, 463] : List ℕ).all (okp2 6 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 463] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp463 np_nil)) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 1)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 1 + 1) % 2)
    (hso : so2_b1 q 6 1 = true ∨ so2_b2 q 6 1 = true) :
    (q = 17 ∧ 6 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 227] : List ℕ).prod = Dn2 6 1 := by decide +kernel
  have hall : ([2, 2, 2, 227] : List ℕ).all (okp2 6 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 227] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp227 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 2)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 2 + 1) % 2)
    (hso : so2_b1 q 6 2 = true ∨ so2_b2 q 6 2 = true) :
    (q = 17 ∧ 6 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 757] : List ℕ).prod = Dn2 6 2 := by decide +kernel
  have hall : ([2, 2, 2, 757] : List ℕ).all (okp2 6 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 757] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp757 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 3)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 3 + 1) % 2)
    (hso : so2_b1 q 6 3 = true ∨ so2_b2 q 6 3 = true) :
    (q = 17 ∧ 6 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 643] : List ℕ).prod = Dn2 6 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 643] : List ℕ).all (okp2 6 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 643] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp643 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 4)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 4 + 1) % 2)
    (hso : so2_b1 q 6 4 = true ∨ so2_b2 q 6 4 = true) :
    (q = 17 ∧ 6 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 2, 24469] : List ℕ).prod = Dn2 6 4 := by decide +kernel
  have hall : ([2, 2, 2, 24469] : List ℕ).all (okp2 6 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 24469] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp24469 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 5)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 5 + 1) % 2)
    (hso : so2_b1 q 6 5 = true ∨ so2_b2 q 6 5 = true) :
    (q = 17 ∧ 6 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 2, 13, 8963] : List ℕ).prod = Dn2 6 5 := by decide +kernel
  have hall : ([2, 2, 2, 2, 13, 8963] : List ℕ).all (okp2 6 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 13, 8963] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp13 (np_cons sp8963 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 6)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 6 + 1) % 2)
    (hso : so2_b1 q 6 6 = true ∨ so2_b2 q 6 6 = true) :
    (q = 17 ∧ 6 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 2, 2150513] : List ℕ).prod = Dn2 6 6 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2150513] : List ℕ).all (okp2 6 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2150513] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr2150513 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 7)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 7 + 1) % 2)
    (hso : so2_b1 q 6 7 = true ∨ so2_b2 q 6 7 = true) :
    (q = 17 ∧ 6 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 1091, 15287] : List ℕ).prod = Dn2 6 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 1091, 15287] : List ℕ).all (okp2 6 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 1091, 15287] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp1091 (np_cons sp15287 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 8)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 8 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 8 + 1) % 2)
    (hso : so2_b1 q 6 8 = true ∨ so2_b2 q 6 8 = true) :
    (q = 17 ∧ 6 = 8 ∧ 8 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 8 = 7) := by
  have hprod : ([2, 2, 2, 1075228309] : List ℕ).prod = Dn2 6 8 := by decide +kernel
  have hall : ([2, 2, 2, 1075228309] : List ℕ).all (okp2 6 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 1075228309] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr1075228309 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 9)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 9 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 9 + 1) % 2)
    (hso : so2_b1 q 6 9 = true ∨ so2_b2 q 6 9 = true) :
    (q = 17 ∧ 6 = 8 ∧ 9 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 9 = 7) := by
  have hprod : ([2, 2, 2, 2, 8587126787] : List ℕ).prod = Dn2 6 9 := by decide +kernel
  have hall : ([2, 2, 2, 2, 8587126787] : List ℕ).all (okp2 6 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 8587126787] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr8587126787 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_6_10 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 6 10)
    (ha : 2 * 6 + 1 ≤ q) (hj : 2 * 10 + 3 ≤ q) (hpar : (q / 2) % 2 = (6 + 10 + 1) % 2)
    (hso : so2_b1 q 6 10 = true ∨ so2_b2 q 6 10 = true) :
    (q = 17 ∧ 6 = 8 ∧ 10 = 7) ∨ (q = 113 ∧ 6 = 4 ∧ 10 = 7) := by
  have hprod : ([2, 2, 2, 2, 197, 3889, 179407] : List ℕ).prod = Dn2 6 10 := by decide +kernel
  have hall : ([2, 2, 2, 2, 197, 3889, 179407] : List ℕ).all (okp2 6 10) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 197, 3889, 179407] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp197 (np_cons sp3889 (np_cons pr179407 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 0)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 0 + 1) % 2)
    (hso : so2_b1 q 7 0 = true ∨ so2_b2 q 7 0 = true) :
    (q = 17 ∧ 7 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 5, 7, 7, 7] : List ℕ).prod = Dn2 7 0 := by decide +kernel
  have hall : ([2, 5, 7, 7, 7] : List ℕ).all (okp2 7 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 5, 7, 7, 7] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp5 (np_cons sp7 (np_cons sp7 (np_cons sp7 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 1)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 1 + 1) % 2)
    (hso : so2_b1 q 7 1 = true ∨ so2_b2 q 7 1 = true) :
    (q = 17 ∧ 7 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 2, 431] : List ℕ).prod = Dn2 7 1 := by decide +kernel
  have hall : ([2, 2, 2, 2, 431] : List ℕ).all (okp2 7 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 431] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp431 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 2)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 2 + 1) % 2)
    (hso : so2_b1 q 7 2 = true ∨ so2_b2 q 7 2 = true) :
    (q = 17 ∧ 7 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 2, 5, 251] : List ℕ).prod = Dn2 7 2 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 251] : List ℕ).all (okp2 7 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 251] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons sp251 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 3)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 3 + 1) % 2)
    (hso : so2_b1 q 7 3 = true ∨ so2_b2 q 7 3 = true) :
    (q = 17 ∧ 7 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 7, 7, 7, 7] : List ℕ).prod = Dn2 7 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 7, 7, 7, 7] : List ℕ).all (okp2 7 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 7, 7, 7, 7] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp7 (np_cons sp7 (np_cons sp7 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 4)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 4 + 1) % 2)
    (hso : so2_b1 q 7 4 = true ∨ so2_b2 q 7 4 = true) :
    (q = 17 ∧ 7 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 2, 2, 6823] : List ℕ).prod = Dn2 7 4 := by decide +kernel
  have hall : ([2, 2, 2, 2, 6823] : List ℕ).all (okp2 7 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 6823] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp6823 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 5)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 5 + 1) % 2)
    (hso : so2_b1 q 7 5 = true ∨ so2_b2 q 7 5 = true) :
    (q = 17 ∧ 7 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 151, 613] : List ℕ).prod = Dn2 7 5 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 151, 613] : List ℕ).all (okp2 7 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 151, 613] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp151 (np_cons sp613 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 6)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 6 + 1) % 2)
    (hso : so2_b1 q 7 6 = true ∨ so2_b2 q 7 6 = true) :
    (q = 17 ∧ 7 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 949477] : List ℕ).prod = Dn2 7 6 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 949477] : List ℕ).all (okp2 7 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 949477] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr949477 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 7)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 7 + 1) % 2)
    (hso : so2_b1 q 7 7 = true ∨ so2_b2 q 7 7 = true) :
    (q = 17 ∧ 7 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 2, 41, 209089] : List ℕ).prod = Dn2 7 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 2, 41, 209089] : List ℕ).all (okp2 7 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 2, 41, 209089] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp41 (np_cons pr209089 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 8)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 8 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 8 + 1) % 2)
    (hso : so2_b1 q 7 8 = true ∨ so2_b2 q 7 8 = true) :
    (q = 17 ∧ 7 = 8 ∧ 8 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 8 = 7) := by
  have hprod : ([2, 2, 2, 2, 7, 76301471] : List ℕ).prod = Dn2 7 8 := by decide +kernel
  have hall : ([2, 2, 2, 2, 7, 76301471] : List ℕ).all (okp2 7 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 7, 76301471] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons pr76301471 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_7_9 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 7 9)
    (ha : 2 * 7 + 1 ≤ q) (hj : 2 * 9 + 3 ≤ q) (hpar : (q / 2) % 2 = (7 + 9 + 1) % 2)
    (hso : so2_b1 q 7 9 = true ∨ so2_b2 q 7 9 = true) :
    (q = 17 ∧ 7 = 8 ∧ 9 = 7) ∨ (q = 113 ∧ 7 = 4 ∧ 9 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 587, 7325693] : List ℕ).prod = Dn2 7 9 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 587, 7325693] : List ℕ).all (okp2 7 9) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 587, 7325693] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp587 (np_cons pr7325693 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 0)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 0 + 1) % 2)
    (hso : so2_b1 q 8 0 = true ∨ so2_b2 q 8 0 = true) :
    (q = 17 ∧ 8 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 2, 2, 1609] : List ℕ).prod = Dn2 8 0 := by decide +kernel
  have hall : ([2, 2, 2, 1609] : List ℕ).all (okp2 8 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 1609] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp1609 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 1)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 1 + 1) % 2)
    (hso : so2_b1 q 8 1 = true ∨ so2_b2 q 8 1 = true) :
    (q = 17 ∧ 8 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 6427] : List ℕ).prod = Dn2 8 1 := by decide +kernel
  have hall : ([2, 2, 6427] : List ℕ).all (okp2 8 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 6427] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp6427 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 2)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 2 + 1) % 2)
    (hso : so2_b1 q 8 2 = true ∨ so2_b2 q 8 2 = true) :
    (q = 17 ∧ 8 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 19433] : List ℕ).prod = Dn2 8 2 := by decide +kernel
  have hall : ([2, 2, 19433] : List ℕ).all (okp2 8 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 19433] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp19433 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 3)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 3 + 1) % 2)
    (hso : so2_b1 q 8 3 = true ∨ so2_b2 q 8 3 = true) :
    (q = 17 ∧ 8 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 31151] : List ℕ).prod = Dn2 8 3 := by decide +kernel
  have hall : ([2, 2, 2, 31151] : List ℕ).all (okp2 8 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 31151] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp31151 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 4)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 4 + 1) % 2)
    (hso : so2_b1 q 8 4 = true ∨ so2_b2 q 8 4 = true) :
    (q = 17 ∧ 8 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 257993] : List ℕ).prod = Dn2 8 4 := by decide +kernel
  have hall : ([2, 2, 257993] : List ℕ).all (okp2 8 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 257993] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons pr257993 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 5)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 5 + 1) % 2)
    (hso : so2_b1 q 8 5 = true ∨ so2_b2 q 8 5 = true) :
    (q = 17 ∧ 8 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 143261] : List ℕ).prod = Dn2 8 5 := by decide +kernel
  have hall : ([2, 2, 2, 143261] : List ℕ).all (okp2 8 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 143261] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr143261 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 6)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 6 + 1) % 2)
    (hso : so2_b1 q 8 6 = true ∨ so2_b2 q 8 6 = true) :
    (q = 17 ∧ 8 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 5680789] : List ℕ).prod = Dn2 8 6 := by decide +kernel
  have hall : ([2, 2, 2, 5680789] : List ℕ).all (okp2 8 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 5680789] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr5680789 np_nil)))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 7)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 7 + 1) % 2)
    (hso : so2_b1 q 8 7 = true ∨ so2_b2 q 8 7 = true) :
    (q = 17 ∧ 8 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 17, 17, 127, 839] : List ℕ).prod = Dn2 8 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 17, 17, 127, 839] : List ℕ).all (okp2 8 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 17, 17, 127, 839] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp17 (np_cons sp17 (np_cons sp127 (np_cons sp839 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_8_8 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 8 8)
    (ha : 2 * 8 + 1 ≤ q) (hj : 2 * 8 + 3 ≤ q) (hpar : (q / 2) % 2 = (8 + 8 + 1) % 2)
    (hso : so2_b1 q 8 8 = true ∨ so2_b2 q 8 8 = true) :
    (q = 17 ∧ 8 = 8 ∧ 8 = 7) ∨ (q = 113 ∧ 8 = 4 ∧ 8 = 7) := by
  have hprod : ([2, 2, 2188892873] : List ℕ).prod = Dn2 8 8 := by decide +kernel
  have hall : ([2, 2, 2188892873] : List ℕ).all (okp2 8 8) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2188892873] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons pr2188892873 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_9_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 9 0)
    (ha : 2 * 9 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (9 + 0 + 1) % 2)
    (hso : so2_b1 q 9 0 = true ∨ so2_b2 q 9 0 = true) :
    (q = 17 ∧ 9 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 9 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 3, 3, 37, 73] : List ℕ).prod = Dn2 9 0 := by decide +kernel
  have hall : ([2, 3, 3, 37, 73] : List ℕ).all (okp2 9 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 3, 3, 37, 73] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp37 (np_cons sp73 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_9_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 9 1)
    (ha : 2 * 9 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (9 + 1 + 1) % 2)
    (hso : so2_b1 q 9 1 = true ∨ so2_b2 q 9 1 = true) :
    (q = 17 ∧ 9 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 9 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 3, 3, 7, 193] : List ℕ).prod = Dn2 9 1 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 7, 193] : List ℕ).all (okp2 9 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 7, 193] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp7 (np_cons sp193 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_9_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 9 2)
    (ha : 2 * 9 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (9 + 2 + 1) % 2)
    (hso : so2_b1 q 9 2 = true ∨ so2_b2 q 9 2 = true) :
    (q = 17 ∧ 9 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 9 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 89, 409] : List ℕ).prod = Dn2 9 2 := by decide +kernel
  have hall : ([2, 2, 2, 89, 409] : List ℕ).all (okp2 9 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 89, 409] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp89 (np_cons sp409 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_9_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 9 3)
    (ha : 2 * 9 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (9 + 3 + 1) % 2)
    (hso : so2_b1 q 9 3 = true ∨ so2_b2 q 9 3 = true) :
    (q = 17 ∧ 9 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 9 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 31, 659] : List ℕ).prod = Dn2 9 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 31, 659] : List ℕ).all (okp2 9 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 31, 659] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp31 (np_cons sp659 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_9_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 9 4)
    (ha : 2 * 9 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (9 + 4 + 1) % 2)
    (hso : so2_b1 q 9 4 = true ∨ so2_b2 q 9 4 = true) :
    (q = 17 ∧ 9 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 9 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 2, 3, 3, 47, 967] : List ℕ).prod = Dn2 9 4 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 47, 967] : List ℕ).all (okp2 9 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 47, 967] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp47 (np_cons sp967 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_9_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 9 5)
    (ha : 2 * 9 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (9 + 5 + 1) % 2)
    (hso : so2_b1 q 9 5 = true ∨ so2_b2 q 9 5 = true) :
    (q = 17 ∧ 9 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 9 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 2, 896837] : List ℕ).prod = Dn2 9 5 := by decide +kernel
  have hall : ([2, 2, 2, 2, 896837] : List ℕ).all (okp2 9 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 896837] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr896837 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_9_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 9 6)
    (ha : 2 * 9 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (9 + 6 + 1) % 2)
    (hso : so2_b1 q 9 6 = true ∨ so2_b2 q 9 6 = true) :
    (q = 17 ∧ 9 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 9 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 2, 41, 17333] : List ℕ).prod = Dn2 9 6 := by decide +kernel
  have hall : ([2, 2, 2, 2, 41, 17333] : List ℕ).all (okp2 9 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 41, 17333] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp41 (np_cons sp17333 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_9_7 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 9 7)
    (ha : 2 * 9 + 1 ≤ q) (hj : 2 * 7 + 3 ≤ q) (hpar : (q / 2) % 2 = (9 + 7 + 1) % 2)
    (hso : so2_b1 q 9 7 = true ∨ so2_b2 q 9 7 = true) :
    (q = 17 ∧ 9 = 8 ∧ 7 = 7) ∨ (q = 113 ∧ 9 = 4 ∧ 7 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 7, 3141673] : List ℕ).prod = Dn2 9 7 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 7, 3141673] : List ℕ).all (okp2 9 7) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 7, 3141673] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons pr3141673 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_10_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 10 0)
    (ha : 2 * 10 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (10 + 0 + 1) % 2)
    (hso : so2_b1 q 10 0 = true ∨ so2_b2 q 10 0 = true) :
    (q = 17 ∧ 10 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 10 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 3, 7, 53, 83] : List ℕ).prod = Dn2 10 0 := by decide +kernel
  have hall : ([2, 3, 7, 53, 83] : List ℕ).all (okp2 10 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 3, 7, 53, 83] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp3 (np_cons sp7 (np_cons sp53 (np_cons sp83 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_10_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 10 1)
    (ha : 2 * 10 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (10 + 1 + 1) % 2)
    (hso : so2_b1 q 10 1 = true ∨ so2_b2 q 10 1 = true) :
    (q = 17 ∧ 10 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 10 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 3, 5, 3079] : List ℕ).prod = Dn2 10 1 := by decide +kernel
  have hall : ([2, 2, 2, 3, 5, 3079] : List ℕ).all (okp2 10 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 5, 3079] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp5 (np_cons sp3079 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_10_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 10 2)
    (ha : 2 * 10 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (10 + 2 + 1) % 2)
    (hso : so2_b1 q 10 2 = true ∨ so2_b2 q 10 2 = true) :
    (q = 17 ∧ 10 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 10 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 157, 883] : List ℕ).prod = Dn2 10 2 := by decide +kernel
  have hall : ([2, 2, 2, 157, 883] : List ℕ).all (okp2 10 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 157, 883] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp157 (np_cons sp883 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_10_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 10 3)
    (ha : 2 * 10 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (10 + 3 + 1) % 2)
    (hso : so2_b1 q 10 3 = true ∨ so2_b2 q 10 3 = true) :
    (q = 17 ∧ 10 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 10 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 7, 10973] : List ℕ).prod = Dn2 10 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 7, 10973] : List ℕ).all (okp2 10 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 7, 10973] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp7 (np_cons sp10973 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_10_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 10 4)
    (ha : 2 * 10 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (10 + 4 + 1) % 2)
    (hso : so2_b1 q 10 4 = true ∨ so2_b2 q 10 4 = true) :
    (q = 17 ∧ 10 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 10 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 2, 3, 229, 2377] : List ℕ).prod = Dn2 10 4 := by decide +kernel
  have hall : ([2, 2, 2, 3, 229, 2377] : List ℕ).all (okp2 10 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 229, 2377] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp229 (np_cons sp2377 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_10_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 10 5)
    (ha : 2 * 10 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (10 + 5 + 1) % 2)
    (hso : so2_b1 q 10 5 = true ∨ so2_b2 q 10 5 = true) :
    (q = 17 ∧ 10 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 10 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 2, 5, 555767] : List ℕ).prod = Dn2 10 5 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 555767] : List ℕ).all (okp2 10 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 555767] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons pr555767 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_10_6 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 10 6)
    (ha : 2 * 10 + 1 ≤ q) (hj : 2 * 6 + 3 ≤ q) (hpar : (q / 2) % 2 = (10 + 6 + 1) % 2)
    (hso : so2_b1 q 10 6 = true ∨ so2_b2 q 10 6 = true) :
    (q = 17 ∧ 10 = 8 ∧ 6 = 7) ∨ (q = 113 ∧ 10 = 4 ∧ 6 = 7) := by
  have hprod : ([2, 2, 2, 2, 83, 153817] : List ℕ).prod = Dn2 10 6 := by decide +kernel
  have hall : ([2, 2, 2, 2, 83, 153817] : List ℕ).all (okp2 10 6) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 83, 153817] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp83 (np_cons pr153817 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_11_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 11 0)
    (ha : 2 * 11 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (11 + 0 + 1) % 2)
    (hso : so2_b1 q 11 0 = true ∨ so2_b2 q 11 0 = true) :
    (q = 17 ∧ 11 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 11 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 5, 11, 11, 11, 53] : List ℕ).prod = Dn2 11 0 := by decide +kernel
  have hall : ([2, 5, 11, 11, 11, 53] : List ℕ).all (okp2 11 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 5, 11, 11, 11, 53] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp5 (np_cons sp11 (np_cons sp11 (np_cons sp11 (np_cons sp53 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_11_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 11 1)
    (ha : 2 * 11 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (11 + 1 + 1) % 2)
    (hso : so2_b1 q 11 1 = true ∨ so2_b2 q 11 1 = true) :
    (q = 17 ∧ 11 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 11 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 2, 109, 809] : List ℕ).prod = Dn2 11 1 := by decide +kernel
  have hall : ([2, 2, 2, 2, 109, 809] : List ℕ).all (okp2 11 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 109, 809] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp109 (np_cons sp809 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_11_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 11 2)
    (ha : 2 * 11 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (11 + 2 + 1) % 2)
    (hso : so2_b1 q 11 2 = true ∨ so2_b2 q 11 2 = true) :
    (q = 17 ∧ 11 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 11 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 2, 5, 52901] : List ℕ).prod = Dn2 11 2 := by decide +kernel
  have hall : ([2, 2, 2, 2, 5, 52901] : List ℕ).all (okp2 11 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 5, 52901] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp5 (np_cons pr52901 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_11_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 11 3)
    (ha : 2 * 11 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (11 + 3 + 1) % 2)
    (hso : so2_b1 q 11 3 = true ∨ so2_b2 q 11 3 = true) :
    (q = 17 ∧ 11 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 11 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 37, 11923] : List ℕ).prod = Dn2 11 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 37, 11923] : List ℕ).all (okp2 11 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 37, 11923] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp37 (np_cons sp11923 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_11_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 11 4)
    (ha : 2 * 11 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (11 + 4 + 1) % 2)
    (hso : so2_b1 q 11 4 = true ∨ so2_b2 q 11 4 = true) :
    (q = 17 ∧ 11 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 11 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 2, 2, 3078073] : List ℕ).prod = Dn2 11 4 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3078073] : List ℕ).all (okp2 11 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3078073] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr3078073 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_11_5 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 11 5)
    (ha : 2 * 11 + 1 ≤ q) (hj : 2 * 5 + 3 ≤ q) (hpar : (q / 2) % 2 = (11 + 5 + 1) % 2)
    (hso : so2_b1 q 11 5 = true ∨ so2_b2 q 11 5 = true) :
    (q = 17 ∧ 11 = 8 ∧ 5 = 7) ∨ (q = 113 ∧ 11 = 4 ∧ 5 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 11, 11, 11, 41, 103] : List ℕ).prod = Dn2 11 5 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 11, 11, 11, 41, 103] : List ℕ).all (okp2 11 5) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 11, 11, 11, 41, 103] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp11 (np_cons sp11 (np_cons sp11 (np_cons sp41 (np_cons sp103 np_nil)))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_12_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 12 0)
    (ha : 2 * 12 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (12 + 0 + 1) % 2)
    (hso : so2_b1 q 12 0 = true ∨ so2_b2 q 12 0 = true) :
    (q = 17 ∧ 12 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 12 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 3, 3, 3, 50077] : List ℕ).prod = Dn2 12 0 := by decide +kernel
  have hall : ([2, 3, 3, 3, 50077] : List ℕ).all (okp2 12 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 3, 3, 3, 50077] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp3 (np_cons pr50077 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_12_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 12 1)
    (ha : 2 * 12 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (12 + 1 + 1) % 2)
    (hso : so2_b1 q 12 1 = true ∨ so2_b2 q 12 1 = true) :
    (q = 17 ∧ 12 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 12 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 3, 3, 5, 83, 181] : List ℕ).prod = Dn2 12 1 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 5, 83, 181] : List ℕ).all (okp2 12 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 5, 83, 181] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp5 (np_cons sp83 (np_cons sp181 np_nil)))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_12_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 12 2)
    (ha : 2 * 12 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (12 + 2 + 1) % 2)
    (hso : so2_b1 q 12 2 = true ∨ so2_b2 q 12 2 = true) :
    (q = 17 ∧ 12 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 12 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 43, 101, 467] : List ℕ).prod = Dn2 12 2 := by decide +kernel
  have hall : ([2, 2, 2, 43, 101, 467] : List ℕ).all (okp2 12 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 43, 101, 467] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp43 (np_cons sp101 (np_cons sp467 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_12_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 12 3)
    (ha : 2 * 12 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (12 + 3 + 1) % 2)
    (hso : so2_b1 q 12 3 = true ∨ so2_b2 q 12 3 = true) :
    (q = 17 ∧ 12 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 12 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 1126561] : List ℕ).prod = Dn2 12 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 1126561] : List ℕ).all (okp2 12 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 1126561] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons pr1126561 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_12_4 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 12 4)
    (ha : 2 * 12 + 1 ≤ q) (hj : 2 * 4 + 3 ≤ q) (hpar : (q / 2) % 2 = (12 + 4 + 1) % 2)
    (hso : so2_b1 q 12 4 = true ∨ so2_b2 q 12 4 = true) :
    (q = 17 ∧ 12 = 8 ∧ 4 = 7) ∨ (q = 113 ∧ 12 = 4 ∧ 4 = 7) := by
  have hprod : ([2, 2, 2, 3, 3, 2630861] : List ℕ).prod = Dn2 12 4 := by decide +kernel
  have hall : ([2, 2, 2, 3, 3, 2630861] : List ℕ).all (okp2 12 4) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 3, 3, 2630861] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons pr2630861 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_13_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 13 0)
    (ha : 2 * 13 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (13 + 0 + 1) % 2)
    (hso : so2_b1 q 13 0 = true ∨ so2_b2 q 13 0 = true) :
    (q = 17 ∧ 13 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 13 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 3, 3, 13, 13, 13, 263] : List ℕ).prod = Dn2 13 0 := by decide +kernel
  have hall : ([2, 3, 3, 13, 13, 13, 263] : List ℕ).all (okp2 13 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 3, 3, 13, 13, 13, 263] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp13 (np_cons sp13 (np_cons sp13 (np_cons sp263 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_13_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 13 1)
    (ha : 2 * 13 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (13 + 1 + 1) % 2)
    (hso : so2_b1 q 13 1 = true ∨ so2_b2 q 13 1 = true) :
    (q = 17 ∧ 13 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 13 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 2, 3, 3, 3, 179, 269] : List ℕ).prod = Dn2 13 1 := by decide +kernel
  have hall : ([2, 2, 2, 2, 3, 3, 3, 179, 269] : List ℕ).all (okp2 13 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 3, 3, 3, 179, 269] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons sp3 (np_cons sp3 (np_cons sp179 (np_cons sp269 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_13_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 13 2)
    (ha : 2 * 13 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (13 + 2 + 1) % 2)
    (hso : so2_b1 q 13 2 = true ∨ so2_b2 q 13 2 = true) :
    (q = 17 ∧ 13 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 13 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 2, 11, 11, 32233] : List ℕ).prod = Dn2 13 2 := by decide +kernel
  have hall : ([2, 2, 2, 2, 11, 11, 32233] : List ℕ).all (okp2 13 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 11, 11, 32233] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp11 (np_cons sp11 (np_cons sp32233 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_13_3 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 13 3)
    (ha : 2 * 13 + 1 ≤ q) (hj : 2 * 3 + 3 ≤ q) (hpar : (q / 2) % 2 = (13 + 3 + 1) % 2)
    (hso : so2_b1 q 13 3 = true ∨ so2_b2 q 13 3 = true) :
    (q = 17 ∧ 13 = 8 ∧ 3 = 7) ∨ (q = 113 ∧ 13 = 4 ∧ 3 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 3, 2166877] : List ℕ).prod = Dn2 13 3 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 3, 2166877] : List ℕ).all (okp2 13 3) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 3, 2166877] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp3 (np_cons pr2166877 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_14_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 14 0)
    (ha : 2 * 14 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (14 + 0 + 1) % 2)
    (hso : so2_b1 q 14 0 = true ∨ so2_b2 q 14 0 = true) :
    (q = 17 ∧ 14 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 14 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 20058301] : List ℕ).prod = Dn2 14 0 := by decide +kernel
  have hall : ([2, 20058301] : List ℕ).all (okp2 14 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 20058301] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons pr20058301 np_nil)) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_14_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 14 1)
    (ha : 2 * 14 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (14 + 1 + 1) % 2)
    (hso : so2_b1 q 14 1 = true ∨ so2_b2 q 14 1 = true) :
    (q = 17 ∧ 14 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 14 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 2, 37, 313, 433] : List ℕ).prod = Dn2 14 1 := by decide +kernel
  have hall : ([2, 2, 2, 2, 37, 313, 433] : List ℕ).all (okp2 14 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 37, 313, 433] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp37 (np_cons sp313 (np_cons sp433 np_nil))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_14_2 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 14 2)
    (ha : 2 * 14 + 1 ≤ q) (hj : 2 * 2 + 3 ≤ q) (hpar : (q / 2) % 2 = (14 + 2 + 1) % 2)
    (hso : so2_b1 q 14 2 = true ∨ so2_b2 q 14 2 = true) :
    (q = 17 ∧ 14 = 8 ∧ 2 = 7) ∨ (q = 113 ∧ 14 = 4 ∧ 2 = 7) := by
  have hprod : ([2, 2, 2, 2, 15043757] : List ℕ).prod = Dn2 14 2 := by decide +kernel
  have hall : ([2, 2, 2, 2, 15043757] : List ℕ).all (okp2 14 2) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 15043757] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons pr15043757 np_nil))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_15_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 15 0)
    (ha : 2 * 15 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (15 + 0 + 1) % 2)
    (hso : so2_b1 q 15 0 = true ∨ so2_b2 q 15 0 = true) :
    (q = 17 ∧ 15 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 15 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 1913, 40543] : List ℕ).prod = Dn2 15 0 := by decide +kernel
  have hall : ([2, 1913, 40543] : List ℕ).all (okp2 15 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 1913, 40543] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp1913 (np_cons sp40543 np_nil))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_15_1 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 15 1)
    (ha : 2 * 15 + 1 ≤ q) (hj : 2 * 1 + 3 ≤ q) (hpar : (q / 2) % 2 = (15 + 1 + 1) % 2)
    (hso : so2_b1 q 15 1 = true ∨ so2_b2 q 15 1 = true) :
    (q = 17 ∧ 15 = 8 ∧ 1 = 7) ∨ (q = 113 ∧ 15 = 4 ∧ 1 = 7) := by
  have hprod : ([2, 2, 2, 2, 2, 2, 7, 7, 98927] : List ℕ).prod = Dn2 15 1 := by decide +kernel
  have hall : ([2, 2, 2, 2, 2, 2, 7, 7, 98927] : List ℕ).all (okp2 15 1) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 2, 2, 2, 7, 7, 98927] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp7 (np_cons sp7 (np_cons pr98927 np_nil))))))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma case_16_0 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ Dn2 16 0)
    (ha : 2 * 16 + 1 ≤ q) (hj : 2 * 0 + 3 ≤ q) (hpar : (q / 2) % 2 = (16 + 0 + 1) % 2)
    (hso : so2_b1 q 16 0 = true ∨ so2_b2 q 16 0 = true) :
    (q = 17 ∧ 16 = 8 ∧ 0 = 7) ∨ (q = 113 ∧ 16 = 4 ∧ 0 = 7) := by
  have hprod : ([2, 2, 2, 11, 37, 184607] : List ℕ).prod = Dn2 16 0 := by decide +kernel
  have hall : ([2, 2, 2, 11, 37, 184607] : List ℕ).all (okp2 16 0) = true := by decide +kernel
  have hmem : q ∈ ([2, 2, 2, 11, 37, 184607] : List ℕ) :=
    mem_of_dvd hq (np_cons sp2 (np_cons sp2 (np_cons sp2 (np_cons sp11 (np_cons sp37 (np_cons pr184607 np_nil)))))) (by rw [hprod]; exact hd)
  exact okp2_elim hq5 ha hj hpar hso (List.all_eq_true.mp hall q hmem)

lemma dispatch (a j q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (ha1 : 1 ≤ a) (hsum : a + j ≤ 16) (hne : ¬ (a = 1 ∧ j = 0))
    (hd : q ∣ Dn2 a j) (ha : 2 * a + 1 ≤ q) (hj : 2 * j + 3 ≤ q)
    (hpar : (q / 2) % 2 = (a + j + 1) % 2)
    (hso : so2_b1 q a j = true ∨ so2_b2 q a j = true) :
    (q = 17 ∧ a = 8 ∧ j = 7) ∨ (q = 113 ∧ a = 4 ∧ j = 7) := by
  have ha16 : a ≤ 16 := by omega
  interval_cases a
  · have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_1_1 q hq hq5 hd ha hj hpar hso
    · exact case_1_2 q hq hq5 hd ha hj hpar hso
    · exact case_1_3 q hq hq5 hd ha hj hpar hso
    · exact case_1_4 q hq hq5 hd ha hj hpar hso
    · exact case_1_5 q hq hq5 hd ha hj hpar hso
    · exact case_1_6 q hq hq5 hd ha hj hpar hso
    · exact case_1_7 q hq hq5 hd ha hj hpar hso
    · exact case_1_8 q hq hq5 hd ha hj hpar hso
    · exact case_1_9 q hq hq5 hd ha hj hpar hso
    · exact case_1_10 q hq hq5 hd ha hj hpar hso
    · exact case_1_11 q hq hq5 hd ha hj hpar hso
    · exact case_1_12 q hq hq5 hd ha hj hpar hso
    · exact case_1_13 q hq hq5 hd ha hj hpar hso
    · exact case_1_14 q hq hq5 hd ha hj hpar hso
    · exact case_1_15 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_2_0 q hq hq5 hd ha hj hpar hso
    · exact case_2_1 q hq hq5 hd ha hj hpar hso
    · exact case_2_2 q hq hq5 hd ha hj hpar hso
    · exact case_2_3 q hq hq5 hd ha hj hpar hso
    · exact case_2_4 q hq hq5 hd ha hj hpar hso
    · exact case_2_5 q hq hq5 hd ha hj hpar hso
    · exact case_2_6 q hq hq5 hd ha hj hpar hso
    · exact case_2_7 q hq hq5 hd ha hj hpar hso
    · exact case_2_8 q hq hq5 hd ha hj hpar hso
    · exact case_2_9 q hq hq5 hd ha hj hpar hso
    · exact case_2_10 q hq hq5 hd ha hj hpar hso
    · exact case_2_11 q hq hq5 hd ha hj hpar hso
    · exact case_2_12 q hq hq5 hd ha hj hpar hso
    · exact case_2_13 q hq hq5 hd ha hj hpar hso
    · exact case_2_14 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_3_0 q hq hq5 hd ha hj hpar hso
    · exact case_3_1 q hq hq5 hd ha hj hpar hso
    · exact case_3_2 q hq hq5 hd ha hj hpar hso
    · exact case_3_3 q hq hq5 hd ha hj hpar hso
    · exact case_3_4 q hq hq5 hd ha hj hpar hso
    · exact case_3_5 q hq hq5 hd ha hj hpar hso
    · exact case_3_6 q hq hq5 hd ha hj hpar hso
    · exact case_3_7 q hq hq5 hd ha hj hpar hso
    · exact case_3_8 q hq hq5 hd ha hj hpar hso
    · exact case_3_9 q hq hq5 hd ha hj hpar hso
    · exact case_3_10 q hq hq5 hd ha hj hpar hso
    · exact case_3_11 q hq hq5 hd ha hj hpar hso
    · exact case_3_12 q hq hq5 hd ha hj hpar hso
    · exact case_3_13 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_4_0 q hq hq5 hd ha hj hpar hso
    · exact case_4_1 q hq hq5 hd ha hj hpar hso
    · exact case_4_2 q hq hq5 hd ha hj hpar hso
    · exact case_4_3 q hq hq5 hd ha hj hpar hso
    · exact case_4_4 q hq hq5 hd ha hj hpar hso
    · exact case_4_5 q hq hq5 hd ha hj hpar hso
    · exact case_4_6 q hq hq5 hd ha hj hpar hso
    · exact case_4_7 q hq hq5 hd ha hj hpar hso
    · exact case_4_8 q hq hq5 hd ha hj hpar hso
    · exact case_4_9 q hq hq5 hd ha hj hpar hso
    · exact case_4_10 q hq hq5 hd ha hj hpar hso
    · exact case_4_11 q hq hq5 hd ha hj hpar hso
    · exact case_4_12 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_5_0 q hq hq5 hd ha hj hpar hso
    · exact case_5_1 q hq hq5 hd ha hj hpar hso
    · exact case_5_2 q hq hq5 hd ha hj hpar hso
    · exact case_5_3 q hq hq5 hd ha hj hpar hso
    · exact case_5_4 q hq hq5 hd ha hj hpar hso
    · exact case_5_5 q hq hq5 hd ha hj hpar hso
    · exact case_5_6 q hq hq5 hd ha hj hpar hso
    · exact case_5_7 q hq hq5 hd ha hj hpar hso
    · exact case_5_8 q hq hq5 hd ha hj hpar hso
    · exact case_5_9 q hq hq5 hd ha hj hpar hso
    · exact case_5_10 q hq hq5 hd ha hj hpar hso
    · exact case_5_11 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_6_0 q hq hq5 hd ha hj hpar hso
    · exact case_6_1 q hq hq5 hd ha hj hpar hso
    · exact case_6_2 q hq hq5 hd ha hj hpar hso
    · exact case_6_3 q hq hq5 hd ha hj hpar hso
    · exact case_6_4 q hq hq5 hd ha hj hpar hso
    · exact case_6_5 q hq hq5 hd ha hj hpar hso
    · exact case_6_6 q hq hq5 hd ha hj hpar hso
    · exact case_6_7 q hq hq5 hd ha hj hpar hso
    · exact case_6_8 q hq hq5 hd ha hj hpar hso
    · exact case_6_9 q hq hq5 hd ha hj hpar hso
    · exact case_6_10 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_7_0 q hq hq5 hd ha hj hpar hso
    · exact case_7_1 q hq hq5 hd ha hj hpar hso
    · exact case_7_2 q hq hq5 hd ha hj hpar hso
    · exact case_7_3 q hq hq5 hd ha hj hpar hso
    · exact case_7_4 q hq hq5 hd ha hj hpar hso
    · exact case_7_5 q hq hq5 hd ha hj hpar hso
    · exact case_7_6 q hq hq5 hd ha hj hpar hso
    · exact case_7_7 q hq hq5 hd ha hj hpar hso
    · exact case_7_8 q hq hq5 hd ha hj hpar hso
    · exact case_7_9 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_8_0 q hq hq5 hd ha hj hpar hso
    · exact case_8_1 q hq hq5 hd ha hj hpar hso
    · exact case_8_2 q hq hq5 hd ha hj hpar hso
    · exact case_8_3 q hq hq5 hd ha hj hpar hso
    · exact case_8_4 q hq hq5 hd ha hj hpar hso
    · exact case_8_5 q hq hq5 hd ha hj hpar hso
    · exact case_8_6 q hq hq5 hd ha hj hpar hso
    · exact case_8_7 q hq hq5 hd ha hj hpar hso
    · exact case_8_8 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_9_0 q hq hq5 hd ha hj hpar hso
    · exact case_9_1 q hq hq5 hd ha hj hpar hso
    · exact case_9_2 q hq hq5 hd ha hj hpar hso
    · exact case_9_3 q hq hq5 hd ha hj hpar hso
    · exact case_9_4 q hq hq5 hd ha hj hpar hso
    · exact case_9_5 q hq hq5 hd ha hj hpar hso
    · exact case_9_6 q hq hq5 hd ha hj hpar hso
    · exact case_9_7 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_10_0 q hq hq5 hd ha hj hpar hso
    · exact case_10_1 q hq hq5 hd ha hj hpar hso
    · exact case_10_2 q hq hq5 hd ha hj hpar hso
    · exact case_10_3 q hq hq5 hd ha hj hpar hso
    · exact case_10_4 q hq hq5 hd ha hj hpar hso
    · exact case_10_5 q hq hq5 hd ha hj hpar hso
    · exact case_10_6 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact case_11_0 q hq hq5 hd ha hj hpar hso
    · exact case_11_1 q hq hq5 hd ha hj hpar hso
    · exact case_11_2 q hq hq5 hd ha hj hpar hso
    · exact case_11_3 q hq hq5 hd ha hj hpar hso
    · exact case_11_4 q hq hq5 hd ha hj hpar hso
    · exact case_11_5 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl
    · exact case_12_0 q hq hq5 hd ha hj hpar hso
    · exact case_12_1 q hq hq5 hd ha hj hpar hso
    · exact case_12_2 q hq hq5 hd ha hj hpar hso
    · exact case_12_3 q hq hq5 hd ha hj hpar hso
    · exact case_12_4 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl
    · exact case_13_0 q hq hq5 hd ha hj hpar hso
    · exact case_13_1 q hq hq5 hd ha hj hpar hso
    · exact case_13_2 q hq hq5 hd ha hj hpar hso
    · exact case_13_3 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact case_14_0 q hq hq5 hd ha hj hpar hso
    · exact case_14_1 q hq hq5 hd ha hj hpar hso
    · exact case_14_2 q hq hq5 hd ha hj hpar hso
  · have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · exact case_15_0 q hq hq5 hd ha hj hpar hso
    · exact case_15_1 q hq hq5 hd ha hj hpar hso
  · have hj0 : j = 0 := by omega
    subst hj0
    exact case_16_0 q hq hq5 hd ha hj hpar hso

theorem family (q c : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hodd : Odd c) (hndvd : ¬ q ∣ c)
    (hgt : q < c) (hlt : c < q ^ 2) (hd1 : 2 * (c / q) < q) (hd0 : 2 * (c % q) < q)
    (hmix : (c / q + (q / 2 - c % q) ≤ 16 ∧ (q % 4 = 3 ∨ c ≠ q + q / 2)) ∨
      (c % q + (q / 2 - c / q) ≤ 16 ∧ (q % 4 = 3 ∨ c ≠ q / 2 * q + 1))) :
    ¬ Nat.centralBinom c ≡ 2 [MOD q ^ 3] := by
  intro hm
  have hq2 : q ≠ 2 := by omega
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  obtain ⟨h, rfl⟩ : ∃ h, q = 2 * h + 1 := ⟨q / 2, by omega⟩
  have hh : (2 * h + 1) / 2 = h := by omega
  set a1 := c / (2 * h + 1) with ha1def
  set a0 := c % (2 * h + 1) with ha0def
  have hc_decomp : c = a1 * (2 * h + 1) + a0 := by
    have := Nat.div_add_mod c (2 * h + 1)
    rw [← ha1def, ← ha0def] at this
    linarith
  have ha1_pos : 1 ≤ a1 := Nat.div_pos (by omega) (by omega)
  have ha0_pos : 1 ≤ a0 := by
    by_contra h0
    have : a0 = 0 := by omega
    exact hndvd (Nat.dvd_of_mod_eq_zero this)
  have ha1_le : a1 ≤ h := by omega
  have ha0_le : a0 ≤ h := by omega
  have hpar_digits : (a1 + a0) % 2 = 1 := by
    obtain ⟨kc, hkc⟩ := hodd
    have e : 2 * (a1 * h) + (a1 + a0) = 2 * kc + 1 := by linarith
    omega
  have hm2 : Nat.centralBinom c ≡ 2 [MOD (2 * h + 1) ^ 2] :=
    hm.of_dvd (pow_dvd_pow (2 * h + 1) (by decide : 2 ≤ 3))
  have hm1 : Nat.centralBinom c ≡ 2 [MOD (2 * h + 1)] :=
    hm.of_dvd (dvd_pow_self (2 * h + 1) (by decide))
  have hluc := cb_two_digit_mod_q (2 * h + 1) a1 a0 hq (by omega)
  rw [← hc_decomp] at hluc
  have hprod1 : Nat.centralBinom a1 * Nat.centralBinom a0 ≡ 2 [MOD 2 * h + 1] := hluc.symm.trans hm1
  rcases hmix with ⟨hsum, hexcl⟩ | ⟨hsum, hexcl⟩
  · -- Branch 1: a = a1, j = h - a0
    set j := h - a0 with hjdef
    have hj_lt : j < h := by omega
    have ha0_eq : h - j = a0 := by omega
    have hsum' : a1 + j ≤ 16 := by rw [hh] at hsum; exact hsum
    have hpar_h : h % 2 = (a1 + j + 1) % 2 := by omega
    have hne : ¬ (a1 = 1 ∧ j = 0) := by
      rintro ⟨h1, h0⟩
      rcases hexcl with hmod4 | hcne
      · omega
      · apply hcne
        rw [hc_decomp, hh, h1, ← ha0_eq, h0]
        omega
    have hprod' : Nat.centralBinom a1 * Nat.centralBinom (h - j) ≡ 2 [MOD 2 * h + 1] := by
      rwa [ha0_eq]
    have hd := first_order_h2 h a1 j hq hj_lt hpar_h hprod'
    have hm2' : Nat.centralBinom (a1 * (2 * h + 1) + (h - j)) ≡ 2 [MOD (2 * h + 1) ^ 2] := by
      rwa [ha0_eq, ← hc_decomp]
    have hso := so2_b1_spec h a1 j hq ha1_le hj_lt hm2'
    have hres := dispatch a1 j (2 * h + 1) hq hq5 ha1_pos hsum' hne hd (by omega) (by omega)
      (by rw [hh]; exact hpar_h) (Or.inl hso)
    rcases hres with ⟨hq17, ha8, hj7⟩ | ⟨hq113, ha4, hj7⟩
    · have hh8 : h = 8 := by omega
      have hc137 : c = 137 := by rw [hc_decomp, hq17, ha8, ← ha0_eq, hh8, hj7]
      rw [hq17, hc137] at hm
      exact exc_17_137 hm
    · rw [hq113, ha4, hj7] at hso
      exact absurd hso (by decide)
  · -- Branch 2: a = a0, j = h - a1
    set j := h - a1 with hjdef
    have hj_lt : j < h := by omega
    have ha1_eq : h - j = a1 := by omega
    have hsum' : a0 + j ≤ 16 := by rw [hh] at hsum; exact hsum
    have hpar_h : h % 2 = (a0 + j + 1) % 2 := by omega
    have hne : ¬ (a0 = 1 ∧ j = 0) := by
      rintro ⟨h1, h0⟩
      rcases hexcl with hmod4 | hcne
      · omega
      · apply hcne
        rw [hc_decomp, hh, h1, ← ha1_eq, h0, Nat.sub_zero]
    have hprod' : Nat.centralBinom a0 * Nat.centralBinom (h - j) ≡ 2 [MOD 2 * h + 1] := by
      rw [ha1_eq, mul_comm (Nat.centralBinom a0) (Nat.centralBinom a1)]; exact hprod1
    have hd := first_order_h2 h a0 j hq hj_lt hpar_h hprod'
    have hm2' : Nat.centralBinom ((h - j) * (2 * h + 1) + a0) ≡ 2 [MOD (2 * h + 1) ^ 2] := by
      rwa [ha1_eq, ← hc_decomp]
    have hso := so2_b2_spec h a0 j hq hj_lt hm2'
    have hres := dispatch a0 j (2 * h + 1) hq hq5 ha0_pos hsum' hne hd (by omega) (by omega)
      (by rw [hh]; exact hpar_h) (Or.inr hso)
    rcases hres with ⟨hq17, ha8, hj7⟩ | ⟨hq113, ha4, hj7⟩
    · rw [hq17, ha8, hj7] at hso
      exact absurd hso (by decide)
    · have hh56 : h = 56 := by omega
      have hc5541 : c = 5541 := by rw [hc_decomp, hq113, ha4, ← ha1_eq, hh56, hj7]
      rw [hq113, hc5541] at hm
      exact exc_113_5541 hm

end TwoDigitMixed

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro q c hq hq5 hodd hndvd hgt hlt hd1 hd0 hmix
  exact TwoDigitMixed.family q c hq hq5 hodd hndvd hgt hlt hd1 hd0 hmix

