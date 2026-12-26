import OMAReductions.R_oeis_a003001_R1_H2_R1

-- Credit: @kumagi
-- Source: https://oeis.org/A003001
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373583 (our suffix congruence lemma)

/-!
A multiple of five with an even digit collapses to zero within two
steps. Otherwise its last digit is five, and we can track the odd
cofactor u by the rule u ↦ p10 (u / 2) while u > 1.

We certify every multiple of five below 10^25 in five steps by
enumerating the possible first products. A digit 9 costs two powers of 3,
whereas each 5 or 7 consumes a full digit. At high 5-adic valuation
there is only one possible all-odd suffix at each depth.
-/

namespace OMA.R_oeis_a003001_R1_H2_R1_H2_R2

open OMA.S_oeis_a003001 Finset

/-- The valuation covers every digit. Only one candidate per length remains. -/
def H1 : Prop :=
  let suffix : ℕ → ℕ := Nat.rec 0 (fun j s =>
    s + 10^j * (∑ z ∈ range 10 with z%2 = 1 ∧ 5^(j+1) ∣ s + 10^j*z, z))
  let T (v : ℕ) := (Nat.digits 10 (v/2)).prod
  ∀ j ≥ 26, (∃ b c d : ℕ, suffix j = 3^b * 5^(c+1) * 7^d) →
    ∃ i ≤ 5, 5 * T^[i] (suffix j / 5) < 10^25 ∨ T^[i] (suffix j / 5) % 4 ≠ 3

/-- With a nonempty prefix, the odd cofactor lies in just one class modulo 2^k. -/
def H2 : Prop :=
  let suffix : ℕ → ℕ := Nat.rec 0 (fun j s =>
    s + 10^j * (∑ z ∈ range 10 with z%2 = 1 ∧ 5^(j+1) ∣ s + 10^j*z, z))
  let T (v : ℕ) := (Nat.digits 10 (v/2)).prod
  ∀ b c d : ℕ,
    let k := c+1
    let z := 3^b * 7^d
    2^k ≤ z → z % 2^k = suffix k / 5^k →
    ∃ i ≤ 5, 5 * T^[i] (5^c*z) < 10^25 ∨ T^[i] (5^c*z) % 4 ≠ 3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem simplex :
    ∀ c ∈ range 25, ∀ d ∈ range (25-c), ∀ b ∈ range (2*(25-c-d)-1),
    p10^[4] (5 * (3^b * 5^c * 7^d)) < 10 := by
  decide +kernel

theorem single_factor {m : ℕ} (lt : m < 10) (h : Odd m) :
    ∃ b c d : ℕ, m = 3^b * 5^c * 7^d ∧ b+2*c+2*d ≤ 2 := by
  have : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 := by
    rw [Nat.odd_iff] at h
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,0,0,rfl,by decide⟩
  · exact ⟨1,0,0,rfl,by decide⟩
  · exact ⟨0,1,0,rfl,by decide⟩
  · exact ⟨0,0,1,rfl,by decide⟩
  · exact ⟨2,0,0,rfl,by decide⟩

theorem budget (k n : ℕ) (lt : n < 10^k)
    (h : Odd (Nat.digits 10 n).prod) :
    ∃ b c d : ℕ, (Nat.digits 10 n).prod = 3^b * 5^c * 7^d ∧ b+2*c+2*d ≤ 2*k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at lt; omega
    subst n
    exact ⟨0,0,0,by simp,by omega⟩
  | succ k ih =>
    by_cases z : n = 0
    · subst n
      exact ⟨0,0,0,by simp,by omega⟩
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero z),
      List.prod_cons, Nat.odd_mul] at h
    obtain ⟨a,b,c,he,bd⟩ := single_factor (Nat.mod_lt n (by decide : 0 < 10)) h.1
    have div : n / 10 < 10^k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at lt)
    obtain ⟨u,v,w,he',bd'⟩ := ih _ div h.2
    refine ⟨a+u,b+v,c+w,?_,by omega⟩
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero z), List.prod_cons, he, he']
    simp only [pow_add]
    ac_rfl

theorem ten_multiple (u : ℕ) : p10 (10*u) = 0 := by
  by_cases hu : u = 0
  · simp [hu, p10]
  rw [p10, if_neg (by positivity), Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hu)]
  simp

theorem collapse {u : ℕ} (e : Even u) (k : ℕ) : p10^[k+1] (5*u) = 0 := by
  obtain ⟨t, rfl⟩ := e
  rw [show 5*(t+t) = 10*t by ring, Function.iterate_succ_apply, ten_multiple]
  exact Function.iterate_fixed (show p10 0 = 0 by rfl) k

theorem five_step {u : ℕ} (hu : Odd u) :
    p10 (5*u) = 5 * (Nat.digits 10 (u/2)).prod := by
  rw [Nat.odd_iff] at hu
  rw [p10, if_neg (by omega), Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < 5*u),
    List.prod_cons, show 5*u%10 = 5 by omega, show 5*u/10 = u/2 by omega]

theorem short_tail {u : ℕ} (lt : 5*u < 10^25) : p10^[5] (5*u) < 10 := by
  rcases Nat.even_or_odd u with he | ho
  · rw [collapse he 4]; decide
  rw [Function.iterate_succ_apply, five_step ho]
  rcases Nat.even_or_odd (Nat.digits 10 (u/2)).prod with he | ho
  · rw [collapse he 3]; decide
  obtain ⟨b,c,d,eq,bd⟩ := budget 24 (u/2) (by omega) ho
  rw [eq]
  exact simplex c (mem_range.mpr (by omega)) d (mem_range.mpr (by omega))
    b (mem_range.mpr (by omega))

theorem survives {u k : ℕ} (bad : 10 ≤ p10^[k+5] (5*u)) :
    10^25 ≤ 5*u ∧ Odd u ∧ Odd (Nat.digits 10 (5*u)).prod := by
  have large : 10^25 ≤ 5*u := by
    by_contra! lt
    have small := short_tail lt
    have fix : p10 (p10^[5] (5*u)) = p10^[5] (5*u) := by
      generalize p10^[5] (5*u) = z at small ⊢
      interval_cases z <;> rfl
    rw [Function.iterate_add_apply, Function.iterate_fixed fix] at bad
    omega
  have odd : Odd u := by
    rcases Nat.even_or_odd u with e | o
    · rw [collapse e (k+4)] at bad
      omega
    exact o
  refine ⟨large, odd, ?_⟩
  rw [show (Nat.digits 10 (5*u)).prod = p10 (5*u) by rw [p10, if_neg (by omega)],
    five_step odd, Nat.odd_mul]
  refine ⟨by decide, ?_⟩
  rcases Nat.even_or_odd (Nat.digits 10 (u/2)).prod with e | o
  · rw [Function.iterate_succ_apply, five_step odd, collapse e (k+3)] at bad
    omega
  exact o

theorem odd_at {x : ℕ} (ho : Odd (Nat.digits 10 x).prod)
    (j : ℕ) (le : 10^j ≤ x) : Odd (x / 10^j % 10) := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero] at le
    rw [Nat.digits_def' (by decide) le, List.prod_cons, Nat.odd_mul] at ho
    simpa using ho.1
  | succ j ih =>
    have hx : 0 < x := lt_of_lt_of_le (by positivity) le
    rw [Nat.digits_def' (by decide) hx, List.prod_cons, Nat.odd_mul] at ho
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih ho.2 ((Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [pow_succ] at le))

theorem bad_path {u k : ℕ} (bad : 10 ≤ p10^[k+5] (5*u)) :
    let T (v : ℕ) := (Nat.digits 10 (v/2)).prod
    ∀ i ≤ k, 10^25 ≤ 5*T^[i] u ∧ T^[i] u % 4 = 3 := by
  intro T i hi
  induction i generalizing u k with
  | zero =>
    obtain ⟨big, o, dig⟩ := survives bad
    have second := odd_at dig 1 (by omega)
    rw [Nat.odd_iff] at second o
    exact ⟨big, by rw [Function.iterate_zero_apply]; omega⟩
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have o := (survives bad).2.1
      rw [Function.iterate_succ_apply, five_step o] at bad
      rw [Function.iterate_succ_apply]
      exact ih bad (by omega)

theorem lift_residue {D C j x y : ℕ} (hd : 0 < D) (cop : Nat.Coprime D C)
    (hx : D^(j+1) ∣ x) (hy : D^(j+1) ∣ y)
    (eq : x % (D*C)^j = y % (D*C)^j) :
    x / (D*C)^j ≡ y / (D*C)^j [MOD D] := by
  have h : x ≡ y [MOD D^(j+1)] := (Nat.modEq_zero_iff_dvd.mpr hx).trans
    (Nat.modEq_zero_iff_dvd.mpr hy).symm
  let b := (D*C)^j
  have hs : b * (x/b) ≡ b * (y/b) [MOD D^(j+1)] := by
    apply Nat.ModEq.add_left_cancel' (x % b)
    calc
      _ = x := Nat.mod_add_div _ _
      _ ≡ y [MOD D^(j+1)] := h
      _ = _ := by rw [show x % b = y % b from eq, Nat.mod_add_div]
  have eb : b = D^j*C^j := mul_pow _ _ _
  rw [pow_succ, show b * (x/b) = D^j * (C^j * (x/b)) by rw [← mul_assoc, ← eb],
    show b * (y/b) = D^j * (C^j * (y/b)) by rw [← mul_assoc, ← eb]] at hs
  exact Nat.ModEq.cancel_left_of_coprime (cop.pow_right j)
    (Nat.ModEq.mul_left_cancel' (pow_ne_zero j hd.ne') hs)

theorem digit_lift {x j : ℕ} (div : 5^(j+1) ∣ x)
    (odd : Odd (x / 10^j % 10)) :
    let s := x % 10^j
    s + 10^j * (∑ z ∈ range 10 with z%2 = 1 ∧ 5^(j+1) ∣ s + 10^j*z, z)
      = x % 10^(j+1) := by
  intro s
  let v := x / 10^j % 10
  have low : s < 10^j := Nat.mod_lt _ (by positivity)
  have vd : v < 10 := Nat.mod_lt _ (by decide)
  have eq : s + 10^j*v = x % 10^(j+1) := by
    rw [pow_succ]
    apply Nat.ext_div_mod (n := 10^j)
    · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt low, zero_add,
        Nat.mod_mul_right_div_self]
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low,
        Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  have dv : 5^(j+1) ∣ s + 10^j*v := by
    rw [eq]
    exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)).mpr div
  have vo : v % 2 = 1 := Nat.odd_iff.mp odd
  rw [sum_eq_single_of_mem v (mem_filter.mpr ⟨mem_range.mpr vd, vo, dv⟩) ?_]
  · exact eq
  intro z hz ne
  obtain ⟨hz, zo, dz⟩ := mem_filter.mp hz
  have zd := mem_range.mp hz
  have m : (s + 10^j*z) / 10^j ≡ (s + 10^j*v) / 10^j [MOD 5] := by
    apply lift_residue (D := 5) (C := 2) (j := j) (by decide) (by decide) dz dv
    change (s + 10^j*z) % 10^j = (s + 10^j*v) % 10^j
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt low, zero_add, zero_add] at m
  change z%5 = v%5 at m
  omega

theorem forced_suffix {x : ℕ} (ho : Odd (Nat.digits 10 x).prod) :
    let suffix : ℕ → ℕ := Nat.rec 0 (fun j s =>
    s + 10^j * (∑ z ∈ range 10 with z%2 = 1 ∧ 5^(j+1) ∣ s + 10^j*z, z))
    ∀ k : ℕ, 5^k ∣ x → (∀ i < k, 10^i ≤ x) → x % 10^k = suffix k := by
  intro suffix k
  induction k with
  | zero => intro _ _; exact Nat.mod_one x
  | succ k ih =>
    intro div len
    have eq := ih ((pow_dvd_pow 5 (Nat.le_succ k)).trans div)
      (fun i h => len i (by omega))
    have next := digit_lift div (odd_at ho k (len k (by omega)))
    dsimp only at next
    rw [eq] at next
    exact next.symm

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1_H2_R1.H2 := by
  intro h₁ h₂ b c d
  let z := 3^b * 7^d
  let u := 5^c*z
  let x := 5*u
  let k := c+1
  have ex : x = 5^k*z := by simp [x, u, k, pow_succ', mul_assoc]
  have eq : 3^b * 5^(c+1) * 7^d = x := by
    rw [ex]
    dsimp [z,k]
    ac_rfl
  rw [eq]
  by_contra! bad
  obtain ⟨large, _, odd⟩ := survives (k := 5) (u := u) bad
  have path := bad_path (u := u) (k := 5) bad
  have power : 5^k ∣ x := ⟨z, ex⟩
  have pos : 0 < x := by change 10^25 ≤ x at large; omega
  rcases lt_or_ge x (10^k) with small | big
  · let j := Nat.log 10 x + 1
    have jk : j ≤ k := Nat.log_lt_of_lt_pow pos.ne' small
    have len : ∀ i < j, 10^i ≤ x := by
      intro i lt
      exact (Nat.pow_le_pow_right (by decide : 0 < 10)
        (show i ≤ Nat.log 10 x from Nat.le_of_lt_succ lt)).trans (Nat.pow_log_le_self _ pos.ne')
    have jl : 26 ≤ j := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 10) large)
    have suf := forced_suffix (x := x) odd j ((pow_dvd_pow 5 jk).trans power) len
    rw [Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 10) x)] at suf
    obtain ⟨i, hi, exit⟩ := h₁ j jl ⟨b,c,d,suf.symm.trans eq.symm⟩
    have half : x/5 = u := by unfold x; omega
    rw [← suf, half] at exit
    exact exit.elim (not_lt.mpr (path i hi).1) (fun h => h (path i hi).2)
  · have suf := forced_suffix (x := x) odd k power (fun i hi =>
      (Nat.pow_le_pow_right (by decide) hi.le).trans big)
    have prod : (10 : ℕ)^k = 5^k*2^k := mul_pow 5 2 k
    rw [ex, prod, Nat.mul_mod_mul_left] at suf
    rw [ex, prod] at big
    have lo := Nat.le_of_mul_le_mul_left big (by positivity : 0 < (5 : ℕ)^k)
    have r := congrArg (fun y : ℕ => y / 5^k) suf
    dsimp only at r
    rw [Nat.mul_div_cancel_left _ (by positivity)] at r
    obtain ⟨i, hi, exit⟩ := h₂ b c d lo r
    exact exit.elim (not_lt.mpr (path i hi).1) (fun h => h (path i hi).2)

end OMA.R_oeis_a003001_R1_H2_R1_H2_R2
