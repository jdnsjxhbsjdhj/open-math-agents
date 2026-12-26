import OMAReductions.R_oeis_a234429_R1_H2_R1_H2_R1_H2_R1

/- The interval from https://lefttosolve.com/r/131955 asks for a term between
m and m+18. Each permitted m has an explicit witness for m+9, independent of
the two endpoint assumptions. All witnesses p satisfy p-1 = q·2^(e+1) for a
small prime q. The Lucas certificate therefore needs only two prime checks.
For the use of Lucas certificates in this collection see
https://github.com/lefttosolve2/open-math-agents/pull/304803. -/

open OMA.S_oeis_a234429

private def squares (p x : ℕ) : ℕ → ℕ
  | 0 => x % p
  | e + 1 => (squares p x e) ^ 2 % p

private theorem squares_cast (p x e : ℕ) :
    (squares p x e : ZMod p) = (x : ZMod p) ^ (2 ^ e) := by
  induction e with
  | zero => simp [squares, ZMod.natCast_mod]
  | succ e ih =>
    rw [squares, ZMod.natCast_mod, Nat.cast_pow, ih, pow_succ (2 : ℕ), pow_mul]

private theorem squares_ne_one (p x e : ℕ) (hp : 1 < p)
    (h : squares p x e ≠ 1) : (x : ZMod p) ^ (2 ^ e) ≠ 1 := by
  have hs : squares p x e < p := by
    cases e <;> rw [squares] <;> exact Nat.mod_lt _ (by omega)
  intro he
  rw [← squares_cast] at he
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hp] at hv
  exact h hv

private theorem prime_witness (p q e a : ℕ) (hp : 1 < p) (hq : q.Prime)
    (hprod : p - 1 = q * 2 ^ (e + 1))
    (hfull : squares p (a ^ q) (e + 1) = 1)
    (h2 : squares p (a ^ q) e ≠ 1)
    (hodd : squares p a (e + 1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [hprod, pow_mul, ← Nat.cast_pow, ← squares_cast, hfull, Nat.cast_one]
  · intro r hr hd
    rw [hprod] at hd ⊢
    rcases hr.dvd_mul.mp hd with h | h
    · have : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
      rw [this, Nat.mul_div_cancel_left _ hq.pos]
      exact squares_ne_one p a (e + 1) hp hodd
    · have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      rw [this, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2),
        pow_mul, ← Nat.cast_pow]
      exact squares_ne_one p (a ^ q) e hp h2

private def decimalSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 10 + decimalSum k (n / 10)

private theorem decimalSum_eq (k n : ℕ) (h : n < 10 ^ k) :
    digitSum n = decimalSum k n := by
  unfold digitSum
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, decimalSum]
  | succ k ih =>
    have hd : n / 10 < 10 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      rwa [pow_succ] at h
    rw [decimalSum, ← ih _ hd]
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn), List.sum_cons]

private theorem term (s p q e a : ℕ) (hp : 1 < p) (hq : q.Prime)
    (hprod : p - 1 = q * 2 ^ (e + 1))
    (hfull : squares p (a ^ q) (e + 1) = 1)
    (h2 : squares p (a ^ q) e ≠ 1)
    (hodd : squares p a (e + 1) ≠ 1)
    (hb : p ^ 2 < 10 ^ 100) (hs : decimalSum 100 (p ^ 2) = s) : IsTerm s :=
  ⟨p, prime_witness p q e a hp hq hprod hfull h2 hodd, (decimalSum_eq _ _ hb).trans hs⟩

private theorem term121 : IsTerm 121 := by
  apply term 121 6597069766657 3 40 5 <;> decide +kernel

private theorem term130 : IsTerm 130 := by
  apply term 130 7881299347898369 7 49 11 <;> decide +kernel

private theorem term139 : IsTerm 139 := by
  apply term 139 98406290685953 179 38 3 <;> decide +kernel

private theorem term148 : IsTerm 148 := by
  apply term 148 180143985094819841 5 54 11 <;> decide +kernel

private theorem term157 : IsTerm 157 := by
  apply term 157 12947848928690177 23 48 3 <;> decide +kernel

private theorem term166 : IsTerm 166 := by
  apply term 166 2936346957045563393 163 53 3 <;> decide +kernel

private theorem term175 : IsTerm 175 := by
  apply term 175 110104003689953886209 191 58 3 <;> decide +kernel

private theorem term184 : IsTerm 184 := by
  apply term 184 2287828610704211969 127 53 3 <;> decide +kernel

private theorem term193 : IsTerm 193 := by
  apply term 193 193428131138340667952988161 5 84 3 <;> decide +kernel

private theorem term202 : IsTerm 202 := by
  apply term 202 217228858212003679830017 23 72 3 <;> decide +kernel

private theorem term211 : IsTerm 211 := by
  apply term 211 4382356096103030758309889 29 76 3 <;> decide +kernel

private theorem term220 : IsTerm 220 := by
  apply term 220 62864142619960717084721153 13 81 3 <;> decide +kernel

private theorem term229 : IsTerm 229 := by
  apply term 229 715684085211860471426056193 37 83 3 <;> decide +kernel

private theorem term238 : IsTerm 238 := by
  apply term 238 227854182798460381560833 193 69 3 <;> decide +kernel

private theorem term247 : IsTerm 247 := by
  apply term 247 524886576657001236557228670977 53 92 3 <;> decide +kernel

private theorem term256 : IsTerm 256 := by
  apply term 256 34662321099990647697175478273 7 91 3 <;> decide +kernel

private theorem term265 : IsTerm 265 := by
  apply term 265 2149935417987077064938408636317697 53 104 3 <;> decide +kernel

private theorem term274 : IsTerm 274 := by
  apply term 274 20757778578737256449508514988033 131 96 3 <;> decide +kernel

private theorem term283 : IsTerm 283 := by
  apply term 283 4001022206970349048473969491969 101 94 3 <;> decide +kernel

private theorem term292 : IsTerm 292 := by
  apply term 292 872143612957021828229731805298689 43 103 3 <;> decide +kernel

private theorem term301 : IsTerm 301 := by
  apply term 301 244656565844048274488863718637569 193 99 3 <;> decide +kernel

private theorem term310 : IsTerm 310 := by
  apply term 310 13627243952453466066089559457793 43 97 3 <;> decide +kernel

private theorem term319 : IsTerm 319 := by
  apply term 319 5301335092564059008729636752133718017 1021 111 3 <;> decide +kernel

private theorem term328 : IsTerm 328 := by
  apply term 328 24881486546098893995918138409622700033 599 114 3 <;> decide +kernel

private theorem term337 : IsTerm 337 := by
  apply term 337 467888254516290387262140085218681290753 11 124 3 <;> decide +kernel

private theorem term346 : IsTerm 346 := by
  apply term 346 464710568838867072753479421465198593 179 110 3 <;> decide +kernel

private theorem term355 : IsTerm 355 := by
  apply term 355 850705917302346158658436518579420528641 5 126 17 <;> decide +kernel

private theorem term364 : IsTerm 364 := by
  apply term 364 2637686804135692435293492135243808769 127 113 3 <;> decide +kernel

private theorem term373 : IsTerm 373 := by
  apply term 373 13866506452028242386132515252844554616833 163 125 3 <;> decide +kernel

private theorem term382 : IsTerm 382 := by
  apply term 382 323360805378694035552267914953401241836716033 29 142 3 <;> decide +kernel

private theorem term391 : IsTerm 391 := by
  apply term 391 3635021467360491572070322078441682925474807809 163 143 3 <;> decide +kernel

private theorem term400 : IsTerm 400 := by
  apply term 400 3032901347000164747248857685080177164813336577 17 146 3 <;> decide +kernel

private theorem term409 : IsTerm 409 := by
  apply term 409 175415560147743777915369610131076513005569 1031 126 3 <;> decide +kernel

private theorem term418 : IsTerm 418 := by
  apply term 418 6000149300135855339969034215565677553353066807297 1051 151 3 <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a234429_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi residue _ _
  refine ⟨m + 9, by omega, by omega, by omega, ?_⟩
  have cover : m + 9 ∈
      ([121, 130, 139, 148, 157, 166, 175, 184, 193, 202, 211, 220, 229, 238, 247, 256, 265,
        274, 283, 292, 301, 310, 319, 328, 337, 346, 355, 364, 373, 382, 391, 400, 409, 418] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  generalize m + 9 = s at cover ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cover
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact term121
  · exact term130
  · exact term139
  · exact term148
  · exact term157
  · exact term166
  · exact term175
  · exact term184
  · exact term193
  · exact term202
  · exact term211
  · exact term220
  · exact term229
  · exact term238
  · exact term247
  · exact term256
  · exact term265
  · exact term274
  · exact term283
  · exact term292
  · exact term301
  · exact term310
  · exact term319
  · exact term328
  · exact term337
  · exact term346
  · exact term355
  · exact term364
  · exact term373
  · exact term382
  · exact term391
  · exact term400
  · exact term409
  · exact term418
