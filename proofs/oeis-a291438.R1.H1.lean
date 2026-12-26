import OMAReductions.R_oeis_a291438_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib

-- Lucas helpers adapted from A055211.
private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)






private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p103 : Nat.Prime 103 := by norm_num
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p109 : Nat.Prime 109 := by norm_num
private theorem p113 : Nat.Prime 113 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p131 : Nat.Prime 131 := by norm_num
private theorem p137 : Nat.Prime 137 := by norm_num
private theorem p139 : Nat.Prime 139 := by norm_num
private theorem p149 : Nat.Prime 149 := by norm_num
private theorem p151 : Nat.Prime 151 := by norm_num
private theorem p157 : Nat.Prime 157 := by norm_num
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p167 : Nat.Prime 167 := by norm_num
private theorem p173 : Nat.Prime 173 := by norm_num
private theorem p179 : Nat.Prime 179 := by norm_num
private theorem p181 : Nat.Prime 181 := by norm_num
private theorem p191 : Nat.Prime 191 := by norm_num
private theorem p193 : Nat.Prime 193 := by norm_num
private theorem p197 : Nat.Prime 197 := by norm_num
private theorem p199 : Nat.Prime 199 := by norm_num
private theorem p211 : Nat.Prime 211 := by norm_num
private theorem p223 : Nat.Prime 223 := by norm_num
private theorem p227 : Nat.Prime 227 := by norm_num
private theorem p229 : Nat.Prime 229 := by norm_num
private theorem p233 : Nat.Prime 233 := by norm_num
private theorem p239 : Nat.Prime 239 := by norm_num
private theorem p241 : Nat.Prime 241 := by norm_num
private theorem p251 : Nat.Prime 251 := by norm_num
private theorem p257 : Nat.Prime 257 := by norm_num
private theorem p263 : Nat.Prime 263 := by norm_num
private theorem p269 : Nat.Prime 269 := by norm_num
private theorem p271 : Nat.Prime 271 := by norm_num
private theorem p277 : Nat.Prime 277 := by norm_num
private theorem p281 : Nat.Prime 281 := by norm_num
private theorem p283 : Nat.Prime 283 := by norm_num
private theorem p293 : Nat.Prime 293 := by norm_num
private theorem p307 : Nat.Prime 307 := by norm_num
private theorem p311 : Nat.Prime 311 := by norm_num
private theorem p313 : Nat.Prime 313 := by norm_num
private theorem p317 : Nat.Prime 317 := by norm_num
private theorem p331 : Nat.Prime 331 := by norm_num
private theorem p337 : Nat.Prime 337 := by norm_num
private theorem p347 : Nat.Prime 347 := by norm_num
private theorem p349 : Nat.Prime 349 := by norm_num
private theorem p353 : Nat.Prime 353 := by norm_num
private theorem p359 : Nat.Prime 359 := by norm_num
private theorem p367 : Nat.Prime 367 := by norm_num
private theorem p373 : Nat.Prime 373 := by norm_num
private theorem p379 : Nat.Prime 379 := by norm_num
private theorem p383 : Nat.Prime 383 := by norm_num
private theorem p389 : Nat.Prime 389 := by norm_num
private theorem p397 : Nat.Prime 397 := by norm_num
private theorem p401 : Nat.Prime 401 := by norm_num
private theorem p409 : Nat.Prime 409 := by norm_num
private theorem p419 : Nat.Prime 419 := by norm_num
private theorem p421 : Nat.Prime 421 := by norm_num
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p433 : Nat.Prime 433 := by norm_num
private theorem p439 : Nat.Prime 439 := by norm_num
private theorem p443 : Nat.Prime 443 := by norm_num
private theorem p449 : Nat.Prime 449 := by norm_num
private theorem p457 : Nat.Prime 457 := by norm_num
private theorem p461 : Nat.Prime 461 := by norm_num
private theorem p463 : Nat.Prime 463 := by norm_num
private theorem p467 : Nat.Prime 467 := by norm_num
private theorem p479 : Nat.Prime 479 := by norm_num
private theorem p487 : Nat.Prime 487 := by norm_num
private theorem p491 : Nat.Prime 491 := by norm_num
private theorem p499 : Nat.Prime 499 := by norm_num

private theorem q2 : Nat.Prime 3 := by
  apply prime_from_factors 3 2 [2] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact p2
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl <;> decide +kernel

private theorem q4 : Nat.Prime 5 := by
  apply prime_from_factors 5 2 [2, 2] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p2
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q6 : Nat.Prime 7 := by
  apply prime_from_factors 7 3 [2, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q8 : Nat.Prime 73 := by
  apply prime_from_factors 73 5 [2, 2, 2, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q10 : Nat.Prime 11 := by
  apply prime_from_factors 11 2 [2, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q12 : Nat.Prime 13 := by
  apply prime_from_factors 13 2 [2, 2, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q14 : Nat.Prime 43 := by
  apply prime_from_factors 43 3 [2, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q16 : Nat.Prime 17 := by
  apply prime_from_factors 17 3 [2, 2, 2, 2] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q18 : Nat.Prime 19 := by
  apply prime_from_factors 19 2 [2, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q20 : Nat.Prime 61 := by
  apply prime_from_factors 61 2 [2, 2, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q22 : Nat.Prime 23 := by
  apply prime_from_factors 23 5 [2, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q24 : Nat.Prime 73 := by
  apply prime_from_factors 73 5 [2, 2, 2, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q26 : Nat.Prime 79 := by
  apply prime_from_factors 79 3 [2, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q28 : Nat.Prime 29 := by
  apply prime_from_factors 29 2 [2, 2, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q30 : Nat.Prime 31 := by
  apply prime_from_factors 31 3 [2, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q32 : Nat.Prime 97 := by
  apply prime_from_factors 97 5 [2, 2, 2, 2, 2, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q34 : Nat.Prime 103 := by
  apply prime_from_factors 103 5 [2, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q36 : Nat.Prime 37 := by
  apply prime_from_factors 37 2 [2, 2, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q38 : Nat.Prime 3079 := by
  apply prime_from_factors 3079 6 [2, 3, 3, 3, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q40 : Nat.Prime 41 := by
  apply prime_from_factors 41 6 [2, 2, 2, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q42 : Nat.Prime 43 := by
  apply prime_from_factors 43 3 [2, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q44 : Nat.Prime 397 := by
  apply prime_from_factors 397 5 [2, 2, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q46 : Nat.Prime 47 := by
  apply prime_from_factors 47 5 [2, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q48 : Nat.Prime 433 := by
  apply prime_from_factors 433 5 [2, 2, 2, 2, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q50 : Nat.Prime 151 := by
  apply prime_from_factors 151 6 [2, 3, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q52 : Nat.Prime 53 := by
  apply prime_from_factors 53 2 [2, 2, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q54 : Nat.Prime 163 := by
  apply prime_from_factors 163 2 [2, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q56 : Nat.Prime 1102249 := by
  apply prime_from_factors 1102249 17 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q58 : Nat.Prime 59 := by
  apply prime_from_factors 59 2 [2, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q60 : Nat.Prime 61 := by
  apply prime_from_factors 61 2 [2, 2, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q62 : Nat.Prime 5023 := by
  apply prime_from_factors 5023 3 [2, 3, 3, 3, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q64 : Nat.Prime 193 := by
  apply prime_from_factors 193 5 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q66 : Nat.Prime 67 := by
  apply prime_from_factors 67 2 [2, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q68 : Nat.Prime 613 := by
  apply prime_from_factors 613 2 [2, 2, 3, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q70 : Nat.Prime 71 := by
  apply prime_from_factors 71 7 [2, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q72 : Nat.Prime 73 := by
  apply prime_from_factors 73 5 [2, 2, 2, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q74 : Nat.Prime 223 := by
  apply prime_from_factors 223 3 [2, 3, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q76 : Nat.Prime 229 := by
  apply prime_from_factors 229 6 [2, 2, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q78 : Nat.Prime 79 := by
  apply prime_from_factors 79 3 [2, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q80 : Nat.Prime 241 := by
  apply prime_from_factors 241 7 [2, 2, 2, 2, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q82 : Nat.Prime 83 := by
  apply prime_from_factors 83 2 [2, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q84 : Nat.Prime 757 := by
  apply prime_from_factors 757 2 [2, 2, 3, 3, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q86 : Nat.Prime 6967 := by
  apply prime_from_factors 6967 5 [2, 3, 3, 3, 3, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q88 : Nat.Prime 89 := by
  apply prime_from_factors 89 3 [2, 2, 2, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q90 : Nat.Prime 271 := by
  apply prime_from_factors 271 6 [2, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q92 : Nat.Prime 277 := by
  apply prime_from_factors 277 5 [2, 2, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q94 : Nat.Prime 283 := by
  apply prime_from_factors 283 3 [2, 3, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q96 : Nat.Prime 97 := by
  apply prime_from_factors 97 5 [2, 2, 2, 2, 2, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q98 : Nat.Prime 883 := by
  apply prime_from_factors 883 2 [2, 3, 3, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q100 : Nat.Prime 101 := by
  apply prime_from_factors 101 2 [2, 2, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q102 : Nat.Prime 103 := by
  apply prime_from_factors 103 5 [2, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q104 : Nat.Prime 313 := by
  apply prime_from_factors 313 10 [2, 2, 2, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q106 : Nat.Prime 107 := by
  apply prime_from_factors 107 2 [2, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q108 : Nat.Prime 109 := by
  apply prime_from_factors 109 6 [2, 2, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q110 : Nat.Prime 331 := by
  apply prime_from_factors 331 3 [2, 3, 5, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q112 : Nat.Prime 113 := by
  apply prime_from_factors 113 3 [2, 2, 2, 2, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q114 : Nat.Prime 3079 := by
  apply prime_from_factors 3079 6 [2, 3, 3, 3, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q116 : Nat.Prime 349 := by
  apply prime_from_factors 349 2 [2, 2, 3, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q118 : Nat.Prime 1063 := by
  apply prime_from_factors 1063 3 [2, 3, 3, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q120 : Nat.Prime 9721 := by
  apply prime_from_factors 9721 7 [2, 2, 2, 3, 3, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q122 : Nat.Prime 367 := by
  apply prime_from_factors 367 6 [2, 3, 61] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p61
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q124 : Nat.Prime 373 := by
  apply prime_from_factors 373 2 [2, 2, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q126 : Nat.Prime 127 := by
  apply prime_from_factors 127 3 [2, 3, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q128 : Nat.Prime 1153 := by
  apply prime_from_factors 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q130 : Nat.Prime 131 := by
  apply prime_from_factors 131 2 [2, 5, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q132 : Nat.Prime 397 := by
  apply prime_from_factors 397 5 [2, 2, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q134 : Nat.Prime 32563 := by
  apply prime_from_factors 32563 2 [2, 3, 3, 3, 3, 3, 67] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p67
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q136 : Nat.Prime 137 := by
  apply prime_from_factors 137 3 [2, 2, 2, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q138 : Nat.Prime 139 := by
  apply prime_from_factors 139 2 [2, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q140 : Nat.Prime 421 := by
  apply prime_from_factors 421 2 [2, 2, 3, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q142 : Nat.Prime 1279 := by
  apply prime_from_factors 1279 3 [2, 3, 3, 71] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p71
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q144 : Nat.Prime 433 := by
  apply prime_from_factors 433 5 [2, 2, 2, 2, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q146 : Nat.Prime 439 := by
  apply prime_from_factors 439 15 [2, 3, 73] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p73
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q148 : Nat.Prime 149 := by
  apply prime_from_factors 149 2 [2, 2, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q150 : Nat.Prime 151 := by
  apply prime_from_factors 151 6 [2, 3, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q152 : Nat.Prime 457 := by
  apply prime_from_factors 457 13 [2, 2, 2, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q154 : Nat.Prime 463 := by
  apply prime_from_factors 463 3 [2, 3, 7, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q156 : Nat.Prime 157 := by
  apply prime_from_factors 157 5 [2, 2, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q158 : Nat.Prime 1423 := by
  apply prime_from_factors 1423 3 [2, 3, 3, 79] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p79
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q160 : Nat.Prime 23649412706295347730573313633021327616161 := by
  apply prime_from_factors 23649412706295347730573313633021327616161 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q162 : Nat.Prime 163 := by
  apply prime_from_factors 163 2 [2, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q164 : Nat.Prime 119557 := by
  apply prime_from_factors 119557 2 [2, 2, 3, 3, 3, 3, 3, 3, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q166 : Nat.Prime 167 := by
  apply prime_from_factors 167 5 [2, 83] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p83
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q168 : Nat.Prime 1102249 := by
  apply prime_from_factors 1102249 17 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q170 : Nat.Prime 1531 := by
  apply prime_from_factors 1531 2 [2, 3, 3, 5, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q172 : Nat.Prime 173 := by
  apply prime_from_factors 173 2 [2, 2, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q174 : Nat.Prime 523 := by
  apply prime_from_factors 523 2 [2, 3, 3, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q176 : Nat.Prime 384913 := by
  apply prime_from_factors 384913 30 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q178 : Nat.Prime 179 := by
  apply prime_from_factors 179 2 [2, 89] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p89
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q180 : Nat.Prime 181 := by
  apply prime_from_factors 181 2 [2, 2, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q182 : Nat.Prime 547 := by
  apply prime_from_factors 547 2 [2, 3, 7, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q184 : Nat.Prime 1657 := by
  apply prime_from_factors 1657 11 [2, 2, 2, 3, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q186 : Nat.Prime 5023 := by
  apply prime_from_factors 5023 3 [2, 3, 3, 3, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q188 : Nat.Prime 1693 := by
  apply prime_from_factors 1693 2 [2, 2, 3, 3, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q190 : Nat.Prime 191 := by
  apply prime_from_factors 191 19 [2, 5, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q192 : Nat.Prime 193 := by
  apply prime_from_factors 193 5 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q194 : Nat.Prime 1747 := by
  apply prime_from_factors 1747 2 [2, 3, 3, 97] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p97
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q196 : Nat.Prime 197 := by
  apply prime_from_factors 197 2 [2, 2, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q198 : Nat.Prime 199 := by
  apply prime_from_factors 199 3 [2, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q200 : Nat.Prime 601 := by
  apply prime_from_factors 601 7 [2, 2, 2, 3, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q202 : Nat.Prime 607 := by
  apply prime_from_factors 607 3 [2, 3, 101] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p101
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q204 : Nat.Prime 613 := by
  apply prime_from_factors 613 2 [2, 2, 3, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q206 : Nat.Prime 619 := by
  apply prime_from_factors 619 2 [2, 3, 103] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p103
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q208 : Nat.Prime 1873 := by
  apply prime_from_factors 1873 10 [2, 2, 2, 2, 3, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q210 : Nat.Prime 211 := by
  apply prime_from_factors 211 2 [2, 3, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q212 : Nat.Prime 51517 := by
  apply prime_from_factors 51517 6 [2, 2, 3, 3, 3, 3, 3, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q214 : Nat.Prime 643 := by
  apply prime_from_factors 643 11 [2, 3, 107] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p107
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q216 : Nat.Prime 17497 := by
  apply prime_from_factors 17497 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q218 : Nat.Prime 17659 := by
  apply prime_from_factors 17659 3 [2, 3, 3, 3, 3, 109] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p109
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q220 : Nat.Prime 661 := by
  apply prime_from_factors 661 2 [2, 2, 3, 5, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q222 : Nat.Prime 223 := by
  apply prime_from_factors 223 3 [2, 3, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q224 : Nat.Prime 673 := by
  apply prime_from_factors 673 5 [2, 2, 2, 2, 2, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q226 : Nat.Prime 227 := by
  apply prime_from_factors 227 2 [2, 113] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p113
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q228 : Nat.Prime 229 := by
  apply prime_from_factors 229 6 [2, 2, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q230 : Nat.Prime 691 := by
  apply prime_from_factors 691 3 [2, 3, 5, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q232 : Nat.Prime 233 := by
  apply prime_from_factors 233 3 [2, 2, 2, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q234 : Nat.Prime 13817467 := by
  apply prime_from_factors 13817467 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q236 : Nat.Prime 709 := by
  apply prime_from_factors 709 2 [2, 2, 3, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q238 : Nat.Prime 239 := by
  apply prime_from_factors 239 7 [2, 7, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q240 : Nat.Prime 241 := by
  apply prime_from_factors 241 7 [2, 2, 2, 2, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q242 : Nat.Prime 727 := by
  apply prime_from_factors 727 5 [2, 3, 11, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q244 : Nat.Prime 733 := by
  apply prime_from_factors 733 6 [2, 2, 3, 61] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p61
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q246 : Nat.Prime 739 := by
  apply prime_from_factors 739 3 [2, 3, 3, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q248 : Nat.Prime 20089 := by
  apply prime_from_factors 20089 7 [2, 2, 2, 3, 3, 3, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q250 : Nat.Prime 251 := by
  apply prime_from_factors 251 6 [2, 5, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q252 : Nat.Prime 757 := by
  apply prime_from_factors 757 2 [2, 2, 3, 3, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q254 : Nat.Prime 2287 := by
  apply prime_from_factors 2287 19 [2, 3, 3, 127] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p127
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q256 : Nat.Prime 257 := by
  apply prime_from_factors 257 3 [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q258 : Nat.Prime 6967 := by
  apply prime_from_factors 6967 5 [2, 3, 3, 3, 3, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q260 : Nat.Prime 2341 := by
  apply prime_from_factors 2341 7 [2, 2, 3, 3, 5, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q262 : Nat.Prime 263 := by
  apply prime_from_factors 263 5 [2, 131] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p131
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q264 : Nat.Prime 2377 := by
  apply prime_from_factors 2377 5 [2, 2, 2, 3, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q266 : Nat.Prime 581743 := by
  apply prime_from_factors 581743 5 [2, 3, 3, 3, 3, 3, 3, 3, 7, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q268 : Nat.Prime 269 := by
  apply prime_from_factors 269 2 [2, 2, 67] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p67
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q270 : Nat.Prime 271 := by
  apply prime_from_factors 271 6 [2, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q272 : Nat.Prime 433655857 := by
  apply prime_from_factors 433655857 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q274 : Nat.Prime 823 := by
  apply prime_from_factors 823 3 [2, 3, 137] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p137
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q276 : Nat.Prime 277 := by
  apply prime_from_factors 277 5 [2, 2, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q278 : Nat.Prime 2503 := by
  apply prime_from_factors 2503 3 [2, 3, 3, 139] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p139
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q280 : Nat.Prime 281 := by
  apply prime_from_factors 281 3 [2, 2, 2, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q282 : Nat.Prime 283 := by
  apply prime_from_factors 283 3 [2, 3, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q284 : Nat.Prime 853 := by
  apply prime_from_factors 853 2 [2, 2, 3, 71] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p71
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q286 : Nat.Prime 859 := by
  apply prime_from_factors 859 2 [2, 3, 11, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q288 : Nat.Prime 2593 := by
  apply prime_from_factors 2593 7 [2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q290 : Nat.Prime 4161183031 := by
  apply prime_from_factors 4161183031 6 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q292 : Nat.Prime 293 := by
  apply prime_from_factors 293 2 [2, 2, 73] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p73
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q294 : Nat.Prime 883 := by
  apply prime_from_factors 883 2 [2, 3, 3, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q296 : Nat.Prime 7993 := by
  apply prime_from_factors 7993 5 [2, 2, 2, 3, 3, 3, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q298 : Nat.Prime 2683 := by
  apply prime_from_factors 2683 2 [2, 3, 3, 149] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p149
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q300 : Nat.Prime 8101 := by
  apply prime_from_factors 8101 6 [2, 2, 3, 3, 3, 3, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q302 : Nat.Prime 907 := by
  apply prime_from_factors 907 2 [2, 3, 151] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p151
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q304 : Nat.Prime 8209 := by
  apply prime_from_factors 8209 7 [2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q306 : Nat.Prime 307 := by
  apply prime_from_factors 307 5 [2, 3, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q308 : Nat.Prime 8317 := by
  apply prime_from_factors 8317 6 [2, 2, 3, 3, 3, 7, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q310 : Nat.Prime 311 := by
  apply prime_from_factors 311 17 [2, 5, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q312 : Nat.Prime 313 := by
  apply prime_from_factors 313 10 [2, 2, 2, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q314 : Nat.Prime 76303 := by
  apply prime_from_factors 76303 3 [2, 3, 3, 3, 3, 3, 157] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p157
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q316 : Nat.Prime 317 := by
  apply prime_from_factors 317 2 [2, 2, 79] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p79
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q318 : Nat.Prime 25759 := by
  apply prime_from_factors 25759 3 [2, 3, 3, 3, 3, 3, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q320 : Nat.Prime 8641 := by
  apply prime_from_factors 8641 17 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q322 : Nat.Prime 967 := by
  apply prime_from_factors 967 5 [2, 3, 7, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q324 : Nat.Prime 2917 := by
  apply prime_from_factors 2917 5 [2, 2, 3, 3, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q326 : Nat.Prime 8803 := by
  apply prime_from_factors 8803 2 [2, 3, 3, 3, 163] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p163
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q328 : Nat.Prime 2953 := by
  apply prime_from_factors 2953 13 [2, 2, 2, 3, 3, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q330 : Nat.Prime 331 := by
  apply prime_from_factors 331 3 [2, 3, 5, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q332 : Nat.Prime 997 := by
  apply prime_from_factors 997 7 [2, 2, 3, 83] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p83
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q334 : Nat.Prime 81163 := by
  apply prime_from_factors 81163 2 [2, 3, 3, 3, 3, 3, 167] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p167
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q336 : Nat.Prime 337 := by
  apply prime_from_factors 337 10 [2, 2, 2, 2, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q338 : Nat.Prime 9127 := by
  apply prime_from_factors 9127 3 [2, 3, 3, 3, 13, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p13
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q340 : Nat.Prime 1021 := by
  apply prime_from_factors 1021 10 [2, 2, 3, 5, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q342 : Nat.Prime 3079 := by
  apply prime_from_factors 3079 6 [2, 3, 3, 3, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q344 : Nat.Prime 1033 := by
  apply prime_from_factors 1033 5 [2, 2, 2, 3, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q346 : Nat.Prime 347 := by
  apply prime_from_factors 347 2 [2, 173] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p173
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q348 : Nat.Prime 349 := by
  apply prime_from_factors 349 2 [2, 2, 3, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q350 : Nat.Prime 1051 := by
  apply prime_from_factors 1051 7 [2, 3, 5, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q352 : Nat.Prime 353 := by
  apply prime_from_factors 353 3 [2, 2, 2, 2, 2, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q354 : Nat.Prime 1063 := by
  apply prime_from_factors 1063 3 [2, 3, 3, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q356 : Nat.Prime 1069 := by
  apply prime_from_factors 1069 6 [2, 2, 3, 89] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p89
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q358 : Nat.Prime 359 := by
  apply prime_from_factors 359 7 [2, 179] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p179
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q360 : Nat.Prime 9721 := by
  apply prime_from_factors 9721 7 [2, 2, 2, 3, 3, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q362 : Nat.Prime 1087 := by
  apply prime_from_factors 1087 3 [2, 3, 181] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p181
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q364 : Nat.Prime 1093 := by
  apply prime_from_factors 1093 5 [2, 2, 3, 7, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p7
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q366 : Nat.Prime 367 := by
  apply prime_from_factors 367 6 [2, 3, 61] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p61
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q368 : Nat.Prime 3313 := by
  apply prime_from_factors 3313 10 [2, 2, 2, 2, 3, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q370 : Nat.Prime 3331 := by
  apply prime_from_factors 3331 3 [2, 3, 3, 5, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q372 : Nat.Prime 373 := by
  apply prime_from_factors 373 2 [2, 2, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q374 : Nat.Prime 1123 := by
  apply prime_from_factors 1123 2 [2, 3, 11, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q376 : Nat.Prime 1129 := by
  apply prime_from_factors 1129 11 [2, 2, 2, 3, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q378 : Nat.Prime 379 := by
  apply prime_from_factors 379 2 [2, 3, 3, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q380 : Nat.Prime 30781 := by
  apply prime_from_factors 30781 2 [2, 2, 3, 3, 3, 3, 5, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q382 : Nat.Prime 383 := by
  apply prime_from_factors 383 5 [2, 191] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p191
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q384 : Nat.Prime 1153 := by
  apply prime_from_factors 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q386 : Nat.Prime 31267 := by
  apply prime_from_factors 31267 2 [2, 3, 3, 3, 3, 193] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p193
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q388 : Nat.Prime 389 := by
  apply prime_from_factors 389 2 [2, 2, 97] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p97
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q390 : Nat.Prime 1171 := by
  apply prime_from_factors 1171 2 [2, 3, 3, 5, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q392 : Nat.Prime 3529 := by
  apply prime_from_factors 3529 17 [2, 2, 2, 3, 3, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q394 : Nat.Prime 3547 := by
  apply prime_from_factors 3547 2 [2, 3, 3, 197] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p197
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q396 : Nat.Prime 397 := by
  apply prime_from_factors 397 5 [2, 2, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q398 : Nat.Prime 3583 := by
  apply prime_from_factors 3583 3 [2, 3, 3, 199] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p199
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q400 : Nat.Prime 401 := by
  apply prime_from_factors 401 3 [2, 2, 2, 2, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q402 : Nat.Prime 32563 := by
  apply prime_from_factors 32563 2 [2, 3, 3, 3, 3, 3, 67] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p67
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q404 : Nat.Prime 1213 := by
  apply prime_from_factors 1213 2 [2, 2, 3, 101] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p101
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q406 : Nat.Prime 32887 := by
  apply prime_from_factors 32887 3 [2, 3, 3, 3, 3, 7, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q408 : Nat.Prime 409 := by
  apply prime_from_factors 409 21 [2, 2, 2, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q410 : Nat.Prime 1231 := by
  apply prime_from_factors 1231 3 [2, 3, 5, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q412 : Nat.Prime 1237 := by
  apply prime_from_factors 1237 2 [2, 2, 3, 103] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p103
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q414 : Nat.Prime 3727 := by
  apply prime_from_factors 3727 3 [2, 3, 3, 3, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q416 : Nat.Prime 1249 := by
  apply prime_from_factors 1249 7 [2, 2, 2, 2, 2, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q418 : Nat.Prime 419 := by
  apply prime_from_factors 419 2 [2, 11, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p11
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q420 : Nat.Prime 421 := by
  apply prime_from_factors 421 2 [2, 2, 3, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q422 : Nat.Prime 34183 := by
  apply prime_from_factors 34183 3 [2, 3, 3, 3, 3, 211] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p211
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q424 : Nat.Prime 164266287337 := by
  apply prime_from_factors 164266287337 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q426 : Nat.Prime 1279 := by
  apply prime_from_factors 1279 3 [2, 3, 3, 71] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p71
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q428 : Nat.Prime 3853 := by
  apply prime_from_factors 3853 2 [2, 2, 3, 3, 107] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p107
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q430 : Nat.Prime 431 := by
  apply prime_from_factors 431 7 [2, 5, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q432 : Nat.Prime 433 := by
  apply prime_from_factors 433 5 [2, 2, 2, 2, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q434 : Nat.Prime 1303 := by
  apply prime_from_factors 1303 6 [2, 3, 7, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q436 : Nat.Prime 35317 := by
  apply prime_from_factors 35317 5 [2, 2, 3, 3, 3, 3, 109] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p109
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q438 : Nat.Prime 439 := by
  apply prime_from_factors 439 15 [2, 3, 73] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p73
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q440 : Nat.Prime 1321 := by
  apply prime_from_factors 1321 13 [2, 2, 2, 3, 5, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q442 : Nat.Prime 443 := by
  apply prime_from_factors 443 2 [2, 13, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p13
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q444 : Nat.Prime 971029 := by
  apply prime_from_factors 971029 13 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q446 : Nat.Prime 12043 := by
  apply prime_from_factors 12043 2 [2, 3, 3, 3, 223] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p223
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q448 : Nat.Prime 449 := by
  apply prime_from_factors 449 3 [2, 2, 2, 2, 2, 2, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q450 : Nat.Prime 4051 := by
  apply prime_from_factors 4051 10 [2, 3, 3, 3, 3, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q452 : Nat.Prime 10182836594312506834151746839397233733 := by
  apply prime_from_factors 10182836594312506834151746839397233733 5 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 113] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p113
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q454 : Nat.Prime 110323 := by
  apply prime_from_factors 110323 3 [2, 3, 3, 3, 3, 3, 227] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p227
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q456 : Nat.Prime 457 := by
  apply prime_from_factors 457 13 [2, 2, 2, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q458 : Nat.Prime 243399979 := by
  apply prime_from_factors 243399979 2 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 229] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p229
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q460 : Nat.Prime 461 := by
  apply prime_from_factors 461 2 [2, 2, 5, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p5
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q462 : Nat.Prime 463 := by
  apply prime_from_factors 463 3 [2, 3, 7, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q464 : Nat.Prime 4177 := by
  apply prime_from_factors 4177 5 [2, 2, 2, 2, 3, 3, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q466 : Nat.Prime 467 := by
  apply prime_from_factors 467 2 [2, 233] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p233
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q468 : Nat.Prime 12637 := by
  apply prime_from_factors 12637 2 [2, 2, 3, 3, 3, 3, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q470 : Nat.Prime 4231 := by
  apply prime_from_factors 4231 3 [2, 3, 3, 5, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q472 : Nat.Prime 250840153 := by
  apply prime_from_factors 250840153 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q474 : Nat.Prime 1423 := by
  apply prime_from_factors 1423 3 [2, 3, 3, 79] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p79
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q476 : Nat.Prime 1429 := by
  apply prime_from_factors 1429 6 [2, 2, 3, 7, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p7
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q478 : Nat.Prime 479 := by
  apply prime_from_factors 479 13 [2, 239] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p239
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q480 : Nat.Prime 23649412706295347730573313633021327616161 := by
  apply prime_from_factors 23649412706295347730573313633021327616161 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q482 : Nat.Prime 1447 := by
  apply prime_from_factors 1447 3 [2, 3, 241] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p241
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q484 : Nat.Prime 1453 := by
  apply prime_from_factors 1453 2 [2, 2, 3, 11, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p11
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q486 : Nat.Prime 487 := by
  apply prime_from_factors 487 3 [2, 3, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q488 : Nat.Prime 13177 := by
  apply prime_from_factors 13177 5 [2, 2, 2, 3, 3, 3, 61] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p61
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q490 : Nat.Prime 491 := by
  apply prime_from_factors 491 2 [2, 5, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q492 : Nat.Prime 119557 := by
  apply prime_from_factors 119557 2 [2, 2, 3, 3, 3, 3, 3, 3, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q494 : Nat.Prime 1483 := by
  apply prime_from_factors 1483 2 [2, 3, 13, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p13
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q496 : Nat.Prime 1489 := by
  apply prime_from_factors 1489 14 [2, 2, 2, 2, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q498 : Nat.Prime 499 := by
  apply prime_from_factors 499 7 [2, 3, 83] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p83
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q500 : Nat.Prime 121501 := by
  apply prime_from_factors 121501 2 [2, 2, 3, 3, 3, 3, 3, 5, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q502 : Nat.Prime 503 := by
  apply prime_from_factors 503 5 [2, 251] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p251
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q504 : Nat.Prime 1102249 := by
  apply prime_from_factors 1102249 17 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q506 : Nat.Prime 89636383 := by
  apply prime_from_factors 89636383 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p11
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q508 : Nat.Prime 509 := by
  apply prime_from_factors 509 2 [2, 2, 127] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p127
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q510 : Nat.Prime 1531 := by
  apply prime_from_factors 1531 2 [2, 3, 3, 5, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q512 : Nat.Prime 504202701918008951235073 := by
  apply prime_from_factors 504202701918008951235073 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q514 : Nat.Prime 1543 := by
  apply prime_from_factors 1543 5 [2, 3, 257] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p257
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q516 : Nat.Prime 1549 := by
  apply prime_from_factors 1549 2 [2, 2, 3, 3, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q518 : Nat.Prime 4663 := by
  apply prime_from_factors 4663 3 [2, 3, 3, 7, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q520 : Nat.Prime 521 := by
  apply prime_from_factors 521 3 [2, 2, 2, 5, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p5
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q522 : Nat.Prime 523 := by
  apply prime_from_factors 523 2 [2, 3, 3, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q524 : Nat.Prime 14149 := by
  apply prime_from_factors 14149 6 [2, 2, 3, 3, 3, 131] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p131
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q526 : Nat.Prime 1579 := by
  apply prime_from_factors 1579 3 [2, 3, 263] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p263
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q528 : Nat.Prime 384913 := by
  apply prime_from_factors 384913 30 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q530 : Nat.Prime 386371 := by
  apply prime_from_factors 386371 2 [2, 3, 3, 3, 3, 3, 3, 5, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q532 : Nat.Prime 1597 := by
  apply prime_from_factors 1597 11 [2, 2, 3, 7, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p7
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q534 : Nat.Prime 14419 := by
  apply prime_from_factors 14419 2 [2, 3, 3, 3, 3, 89] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p89
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q536 : Nat.Prime 1609 := by
  apply prime_from_factors 1609 7 [2, 2, 2, 3, 67] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p67
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q538 : Nat.Prime 43579 := by
  apply prime_from_factors 43579 2 [2, 3, 3, 3, 3, 269] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p269
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q540 : Nat.Prime 541 := by
  apply prime_from_factors 541 2 [2, 2, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q542 : Nat.Prime 1627 := by
  apply prime_from_factors 1627 3 [2, 3, 271] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p271
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q544 : Nat.Prime 396577 := by
  apply prime_from_factors 396577 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q546 : Nat.Prime 547 := by
  apply prime_from_factors 547 2 [2, 3, 7, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q548 : Nat.Prime 4933 := by
  apply prime_from_factors 4933 2 [2, 2, 3, 3, 137] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p137
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q550 : Nat.Prime 4951 := by
  apply prime_from_factors 4951 6 [2, 3, 3, 5, 5, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p5
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q552 : Nat.Prime 1657 := by
  apply prime_from_factors 1657 11 [2, 2, 2, 3, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q554 : Nat.Prime 1663 := by
  apply prime_from_factors 1663 3 [2, 3, 277] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p277
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q556 : Nat.Prime 557 := by
  apply prime_from_factors 557 2 [2, 2, 139] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p139
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q558 : Nat.Prime 5023 := by
  apply prime_from_factors 5023 3 [2, 3, 3, 3, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q560 : Nat.Prime 15121 := by
  apply prime_from_factors 15121 11 [2, 2, 2, 2, 3, 3, 3, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q562 : Nat.Prime 563 := by
  apply prime_from_factors 563 2 [2, 281] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p281
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q564 : Nat.Prime 1693 := by
  apply prime_from_factors 1693 2 [2, 2, 3, 3, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q566 : Nat.Prime 1699 := by
  apply prime_from_factors 1699 3 [2, 3, 283] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p283
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q568 : Nat.Prime 569 := by
  apply prime_from_factors 569 3 [2, 2, 2, 71] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p71
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q570 : Nat.Prime 571 := by
  apply prime_from_factors 571 3 [2, 3, 5, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q572 : Nat.Prime 416989 := by
  apply prime_from_factors 416989 2 [2, 2, 3, 3, 3, 3, 3, 3, 11, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p11
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q574 : Nat.Prime 1723 := by
  apply prime_from_factors 1723 3 [2, 3, 7, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q576 : Nat.Prime 577 := by
  apply prime_from_factors 577 5 [2, 2, 2, 2, 2, 2, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q578 : Nat.Prime 15607 := by
  apply prime_from_factors 15607 3 [2, 3, 3, 3, 17, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p17
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q580 : Nat.Prime 1741 := by
  apply prime_from_factors 1741 2 [2, 2, 3, 5, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q582 : Nat.Prime 1747 := by
  apply prime_from_factors 1747 2 [2, 3, 3, 97] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p97
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q584 : Nat.Prime 1753 := by
  apply prime_from_factors 1753 7 [2, 2, 2, 3, 73] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p73
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q586 : Nat.Prime 587 := by
  apply prime_from_factors 587 2 [2, 293] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p293
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q588 : Nat.Prime 15877 := by
  apply prime_from_factors 15877 5 [2, 2, 3, 3, 3, 3, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q590 : Nat.Prime 47791 := by
  apply prime_from_factors 47791 7 [2, 3, 3, 3, 3, 5, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q592 : Nat.Prime 593 := by
  apply prime_from_factors 593 3 [2, 2, 2, 2, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q594 : Nat.Prime 1783 := by
  apply prime_from_factors 1783 10 [2, 3, 3, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q596 : Nat.Prime 1789 := by
  apply prime_from_factors 1789 6 [2, 2, 3, 149] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p149
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q598 : Nat.Prime 599 := by
  apply prime_from_factors 599 7 [2, 13, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p13
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q600 : Nat.Prime 601 := by
  apply prime_from_factors 601 7 [2, 2, 2, 3, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q602 : Nat.Prime 5419 := by
  apply prime_from_factors 5419 3 [2, 3, 3, 7, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q604 : Nat.Prime 5437 := by
  apply prime_from_factors 5437 5 [2, 2, 3, 3, 151] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p151
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q606 : Nat.Prime 607 := by
  apply prime_from_factors 607 3 [2, 3, 101] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p101
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q608 : Nat.Prime 16417 := by
  apply prime_from_factors 16417 10 [2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q610 : Nat.Prime 1831 := by
  apply prime_from_factors 1831 3 [2, 3, 5, 61] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p61
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q612 : Nat.Prime 613 := by
  apply prime_from_factors 613 2 [2, 2, 3, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q614 : Nat.Prime 5527 := by
  apply prime_from_factors 5527 5 [2, 3, 3, 307] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p307
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q616 : Nat.Prime 617 := by
  apply prime_from_factors 617 3 [2, 2, 2, 7, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p7
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q618 : Nat.Prime 619 := by
  apply prime_from_factors 619 2 [2, 3, 103] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p103
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q620 : Nat.Prime 1861 := by
  apply prime_from_factors 1861 2 [2, 2, 3, 5, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q622 : Nat.Prime 1867 := by
  apply prime_from_factors 1867 2 [2, 3, 311] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p311
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q624 : Nat.Prime 1873 := by
  apply prime_from_factors 1873 10 [2, 2, 2, 2, 3, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q626 : Nat.Prime 1879 := by
  apply prime_from_factors 1879 6 [2, 3, 313] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p313
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q628 : Nat.Prime 5653 := by
  apply prime_from_factors 5653 5 [2, 2, 3, 3, 157] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p157
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q630 : Nat.Prime 631 := by
  apply prime_from_factors 631 3 [2, 3, 3, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q632 : Nat.Prime 5689 := by
  apply prime_from_factors 5689 11 [2, 2, 2, 3, 3, 79] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p79
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q634 : Nat.Prime 12479023 := by
  apply prime_from_factors 12479023 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 317] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p317
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q636 : Nat.Prime 51517 := by
  apply prime_from_factors 51517 6 [2, 2, 3, 3, 3, 3, 3, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q638 : Nat.Prime 5743 := by
  apply prime_from_factors 5743 10 [2, 3, 3, 11, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p11
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q640 : Nat.Prime 641 := by
  apply prime_from_factors 641 3 [2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q642 : Nat.Prime 643 := by
  apply prime_from_factors 643 11 [2, 3, 107] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p107
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q644 : Nat.Prime 1933 := by
  apply prime_from_factors 1933 5 [2, 2, 3, 7, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p7
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q646 : Nat.Prime 647 := by
  apply prime_from_factors 647 5 [2, 17, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p17
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q648 : Nat.Prime 17497 := by
  apply prime_from_factors 17497 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q650 : Nat.Prime 1951 := by
  apply prime_from_factors 1951 3 [2, 3, 5, 5, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p5
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q652 : Nat.Prime 653 := by
  apply prime_from_factors 653 2 [2, 2, 163] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p163
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q654 : Nat.Prime 17659 := by
  apply prime_from_factors 17659 3 [2, 3, 3, 3, 3, 109] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p109
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q656 : Nat.Prime 17713 := by
  apply prime_from_factors 17713 7 [2, 2, 2, 2, 3, 3, 3, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q658 : Nat.Prime 659 := by
  apply prime_from_factors 659 2 [2, 7, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q660 : Nat.Prime 661 := by
  apply prime_from_factors 661 2 [2, 2, 3, 5, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q662 : Nat.Prime 1987 := by
  apply prime_from_factors 1987 2 [2, 3, 331] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p331
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q664 : Nat.Prime 1993 := by
  apply prime_from_factors 1993 5 [2, 2, 2, 3, 83] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p83
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q666 : Nat.Prime 1999 := by
  apply prime_from_factors 1999 3 [2, 3, 3, 3, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q668 : Nat.Prime 20962547818813 := by
  apply prime_from_factors 20962547818813 2 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 167] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p167
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q670 : Nat.Prime 2011 := by
  apply prime_from_factors 2011 3 [2, 3, 5, 67] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p67
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q672 : Nat.Prime 673 := by
  apply prime_from_factors 673 5 [2, 2, 2, 2, 2, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q674 : Nat.Prime 6067 := by
  apply prime_from_factors 6067 2 [2, 3, 3, 337] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p337
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q676 : Nat.Prime 677 := by
  apply prime_from_factors 677 2 [2, 2, 13, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p13
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q678 : Nat.Prime 18307 := by
  apply prime_from_factors 18307 11 [2, 3, 3, 3, 3, 113] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p113
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q680 : Nat.Prime 6121 := by
  apply prime_from_factors 6121 7 [2, 2, 2, 3, 3, 5, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q682 : Nat.Prime 683 := by
  apply prime_from_factors 683 5 [2, 11, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p11
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q684 : Nat.Prime 2053 := by
  apply prime_from_factors 2053 2 [2, 2, 3, 3, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q686 : Nat.Prime 18523 := by
  apply prime_from_factors 18523 3 [2, 3, 3, 3, 7, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q688 : Nat.Prime 40625713 := by
  apply prime_from_factors 40625713 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q690 : Nat.Prime 691 := by
  apply prime_from_factors 691 3 [2, 3, 5, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q692 : Nat.Prime 6229 := by
  apply prime_from_factors 6229 2 [2, 2, 3, 3, 173] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p173
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q694 : Nat.Prime 2083 := by
  apply prime_from_factors 2083 2 [2, 3, 347] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p347
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q696 : Nat.Prime 2089 := by
  apply prime_from_factors 2089 7 [2, 2, 2, 3, 3, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q698 : Nat.Prime 10015537087 := by
  apply prime_from_factors 10015537087 6 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 349] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p349
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q700 : Nat.Prime 701 := by
  apply prime_from_factors 701 2 [2, 2, 5, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p5
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q702 : Nat.Prime 13817467 := by
  apply prime_from_factors 13817467 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q704 : Nat.Prime 2113 := by
  apply prime_from_factors 2113 5 [2, 2, 2, 2, 2, 2, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q706 : Nat.Prime 171559 := by
  apply prime_from_factors 171559 6 [2, 3, 3, 3, 3, 3, 353] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p353
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q708 : Nat.Prime 709 := by
  apply prime_from_factors 709 2 [2, 2, 3, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q710 : Nat.Prime 2131 := by
  apply prime_from_factors 2131 2 [2, 3, 5, 71] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p71
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q712 : Nat.Prime 2137 := by
  apply prime_from_factors 2137 10 [2, 2, 2, 3, 89] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p89
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q714 : Nat.Prime 2143 := by
  apply prime_from_factors 2143 3 [2, 3, 3, 7, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q716 : Nat.Prime 19333 := by
  apply prime_from_factors 19333 2 [2, 2, 3, 3, 3, 179] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p179
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q718 : Nat.Prime 719 := by
  apply prime_from_factors 719 11 [2, 359] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p359
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q720 : Nat.Prime 2161 := by
  apply prime_from_factors 2161 23 [2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q722 : Nat.Prime 175447 := by
  apply prime_from_factors 175447 3 [2, 3, 3, 3, 3, 3, 19, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p19
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q724 : Nat.Prime 1154289853 := by
  apply prime_from_factors 1154289853 5 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 181] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p181
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q726 : Nat.Prime 727 := by
  apply prime_from_factors 727 5 [2, 3, 11, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q728 : Nat.Prime 6553 := by
  apply prime_from_factors 6553 10 [2, 2, 2, 3, 3, 7, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q730 : Nat.Prime 6571 := by
  apply prime_from_factors 6571 3 [2, 3, 3, 5, 73] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p73
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q732 : Nat.Prime 733 := by
  apply prime_from_factors 733 6 [2, 2, 3, 61] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p61
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q734 : Nat.Prime 2203 := by
  apply prime_from_factors 2203 5 [2, 3, 367] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p367
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q736 : Nat.Prime 59617 := by
  apply prime_from_factors 59617 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q738 : Nat.Prime 739 := by
  apply prime_from_factors 739 3 [2, 3, 3, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q740 : Nat.Prime 2221 := by
  apply prime_from_factors 2221 2 [2, 2, 3, 5, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p5
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q742 : Nat.Prime 743 := by
  apply prime_from_factors 743 5 [2, 7, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q744 : Nat.Prime 20089 := by
  apply prime_from_factors 20089 7 [2, 2, 2, 3, 3, 3, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q746 : Nat.Prime 2239 := by
  apply prime_from_factors 2239 3 [2, 3, 373] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p373
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q748 : Nat.Prime 6733 := by
  apply prime_from_factors 6733 2 [2, 2, 3, 3, 11, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p11
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q750 : Nat.Prime 751 := by
  apply prime_from_factors 751 3 [2, 3, 5, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q752 : Nat.Prime 60913 := by
  apply prime_from_factors 60913 5 [2, 2, 2, 2, 3, 3, 3, 3, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q754 : Nat.Prime 20359 := by
  apply prime_from_factors 20359 11 [2, 3, 3, 3, 13, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p13
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q756 : Nat.Prime 757 := by
  apply prime_from_factors 757 2 [2, 2, 3, 3, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q758 : Nat.Prime 6823 := by
  apply prime_from_factors 6823 3 [2, 3, 3, 379] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p379
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q760 : Nat.Prime 761 := by
  apply prime_from_factors 761 6 [2, 2, 2, 5, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p5
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q762 : Nat.Prime 2287 := by
  apply prime_from_factors 2287 19 [2, 3, 3, 127] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p127
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q764 : Nat.Prime 2293 := by
  apply prime_from_factors 2293 2 [2, 2, 3, 191] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p191
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q766 : Nat.Prime 62047 := by
  apply prime_from_factors 62047 3 [2, 3, 3, 3, 3, 383] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p383
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q768 : Nat.Prime 769 := by
  apply prime_from_factors 769 11 [2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q770 : Nat.Prime 2311 := by
  apply prime_from_factors 2311 3 [2, 3, 5, 7, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p7
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q772 : Nat.Prime 773 := by
  apply prime_from_factors 773 2 [2, 2, 193] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p193
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q774 : Nat.Prime 6967 := by
  apply prime_from_factors 6967 5 [2, 3, 3, 3, 3, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q776 : Nat.Prime 137466073 := by
  apply prime_from_factors 137466073 7 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 97] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p97
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q778 : Nat.Prime 1701487 := by
  apply prime_from_factors 1701487 5 [2, 3, 3, 3, 3, 3, 3, 3, 389] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p389
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q780 : Nat.Prime 2341 := by
  apply prime_from_factors 2341 7 [2, 2, 3, 3, 5, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q782 : Nat.Prime 2347 := by
  apply prime_from_factors 2347 3 [2, 3, 17, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p17
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q784 : Nat.Prime 7057 := by
  apply prime_from_factors 7057 5 [2, 2, 2, 2, 3, 3, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q786 : Nat.Prime 787 := by
  apply prime_from_factors 787 2 [2, 3, 131] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p131
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q788 : Nat.Prime 21277 := by
  apply prime_from_factors 21277 6 [2, 2, 3, 3, 3, 197] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p197
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q790 : Nat.Prime 2371 := by
  apply prime_from_factors 2371 2 [2, 3, 5, 79] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p79
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q792 : Nat.Prime 2377 := by
  apply prime_from_factors 2377 5 [2, 2, 2, 3, 3, 3, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q794 : Nat.Prime 2383 := by
  apply prime_from_factors 2383 5 [2, 3, 397] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p397
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q796 : Nat.Prime 797 := by
  apply prime_from_factors 797 2 [2, 2, 199] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p199
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q798 : Nat.Prime 581743 := by
  apply prime_from_factors 581743 5 [2, 3, 3, 3, 3, 3, 3, 3, 7, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q800 : Nat.Prime 21601 := by
  apply prime_from_factors 21601 7 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q802 : Nat.Prime 7219 := by
  apply prime_from_factors 7219 2 [2, 3, 3, 401] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p401
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q804 : Nat.Prime 7237 := by
  apply prime_from_factors 7237 2 [2, 2, 3, 3, 3, 67] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p67
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q806 : Nat.Prime 65287 := by
  apply prime_from_factors 65287 3 [2, 3, 3, 3, 3, 13, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p13
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q808 : Nat.Prime 809 := by
  apply prime_from_factors 809 3 [2, 2, 2, 101] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p101
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q810 : Nat.Prime 811 := by
  apply prime_from_factors 811 3 [2, 3, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q812 : Nat.Prime 2437 := by
  apply prime_from_factors 2437 2 [2, 2, 3, 7, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p7
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q814 : Nat.Prime 197803 := by
  apply prime_from_factors 197803 2 [2, 3, 3, 3, 3, 3, 11, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p11
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q816 : Nat.Prime 433655857 := by
  apply prime_from_factors 433655857 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q818 : Nat.Prime 3912468643 := by
  apply prime_from_factors 3912468643 2 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 409] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p409
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q820 : Nat.Prime 821 := by
  apply prime_from_factors 821 2 [2, 2, 5, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p5
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q822 : Nat.Prime 823 := by
  apply prime_from_factors 823 3 [2, 3, 137] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p137
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q824 : Nat.Prime 2473 := by
  apply prime_from_factors 2473 5 [2, 2, 2, 3, 103] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p103
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q826 : Nat.Prime 827 := by
  apply prime_from_factors 827 2 [2, 7, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q828 : Nat.Prime 829 := by
  apply prime_from_factors 829 2 [2, 2, 3, 3, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q830 : Nat.Prime 67231 := by
  apply prime_from_factors 67231 3 [2, 3, 3, 3, 3, 5, 83] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p83
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q832 : Nat.Prime 7489 := by
  apply prime_from_factors 7489 7 [2, 2, 2, 2, 2, 2, 3, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q834 : Nat.Prime 2503 := by
  apply prime_from_factors 2503 3 [2, 3, 3, 139] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p139
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q836 : Nat.Prime 22573 := by
  apply prime_from_factors 22573 6 [2, 2, 3, 3, 3, 11, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p11
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q838 : Nat.Prime 839 := by
  apply prime_from_factors 839 11 [2, 419] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p419
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q840 : Nat.Prime 2521 := by
  apply prime_from_factors 2521 17 [2, 2, 2, 3, 3, 5, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q842 : Nat.Prime 326208051739 := by
  apply prime_from_factors 326208051739 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 421] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p421
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q844 : Nat.Prime 1845829 := by
  apply prime_from_factors 1845829 2 [2, 2, 3, 3, 3, 3, 3, 3, 3, 211] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p211
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q846 : Nat.Prime 2539 := by
  apply prime_from_factors 2539 2 [2, 3, 3, 3, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q848 : Nat.Prime 5563729 := by
  apply prime_from_factors 5563729 11 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q850 : Nat.Prime 2551 := by
  apply prime_from_factors 2551 6 [2, 3, 5, 5, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p5
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q852 : Nat.Prime 853 := by
  apply prime_from_factors 853 2 [2, 2, 3, 71] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p71
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q854 : Nat.Prime 7687 := by
  apply prime_from_factors 7687 6 [2, 3, 3, 7, 61] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p61
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q856 : Nat.Prime 857 := by
  apply prime_from_factors 857 3 [2, 2, 2, 107] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p107
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q858 : Nat.Prime 859 := by
  apply prime_from_factors 859 2 [2, 3, 11, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q860 : Nat.Prime 7741 := by
  apply prime_from_factors 7741 7 [2, 2, 3, 3, 5, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q862 : Nat.Prime 863 := by
  apply prime_from_factors 863 5 [2, 431] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p431
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q864 : Nat.Prime 2593 := by
  apply prime_from_factors 2593 7 [2, 2, 2, 2, 2, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q866 : Nat.Prime 111835381159 := by
  apply prime_from_factors 111835381159 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 433] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p433
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q868 : Nat.Prime 70309 := by
  apply prime_from_factors 70309 6 [2, 2, 3, 3, 3, 3, 7, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q870 : Nat.Prime 4161183031 := by
  apply prime_from_factors 4161183031 6 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q872 : Nat.Prime 2617 := by
  apply prime_from_factors 2617 5 [2, 2, 2, 3, 109] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p109
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q874 : Nat.Prime 7867 := by
  apply prime_from_factors 7867 3 [2, 3, 3, 19, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p19
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q876 : Nat.Prime 877 := by
  apply prime_from_factors 877 2 [2, 2, 3, 73] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p73
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q878 : Nat.Prime 71119 := by
  apply prime_from_factors 71119 3 [2, 3, 3, 3, 3, 439] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p439
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q880 : Nat.Prime 881 := by
  apply prime_from_factors 881 3 [2, 2, 2, 2, 5, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p5
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q882 : Nat.Prime 883 := by
  apply prime_from_factors 883 2 [2, 3, 3, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q884 : Nat.Prime 23869 := by
  apply prime_from_factors 23869 2 [2, 2, 3, 3, 3, 13, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p13
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q886 : Nat.Prime 887 := by
  apply prime_from_factors 887 5 [2, 443] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p443
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q888 : Nat.Prime 7993 := by
  apply prime_from_factors 7993 5 [2, 2, 2, 3, 3, 3, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q890 : Nat.Prime 2671 := by
  apply prime_from_factors 2671 7 [2, 3, 5, 89] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p89
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q892 : Nat.Prime 2677 := by
  apply prime_from_factors 2677 2 [2, 2, 3, 223] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p223
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q894 : Nat.Prime 2683 := by
  apply prime_from_factors 2683 2 [2, 3, 3, 149] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p149
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q896 : Nat.Prime 2689 := by
  apply prime_from_factors 2689 19 [2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q898 : Nat.Prime 24247 := by
  apply prime_from_factors 24247 3 [2, 3, 3, 3, 449] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p449
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q900 : Nat.Prime 8101 := by
  apply prime_from_factors 8101 6 [2, 2, 3, 3, 3, 3, 5, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q902 : Nat.Prime 2707 := by
  apply prime_from_factors 2707 2 [2, 3, 11, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q904 : Nat.Prime 2713 := by
  apply prime_from_factors 2713 5 [2, 2, 2, 3, 113] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p113
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q906 : Nat.Prime 907 := by
  apply prime_from_factors 907 2 [2, 3, 151] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p151
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q908 : Nat.Prime 24517 := by
  apply prime_from_factors 24517 5 [2, 2, 3, 3, 3, 227] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p227
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q910 : Nat.Prime 911 := by
  apply prime_from_factors 911 17 [2, 5, 7, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p7
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q912 : Nat.Prime 8209 := by
  apply prime_from_factors 8209 7 [2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q914 : Nat.Prime 6969796101278119 := by
  apply prime_from_factors 6969796101278119 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 457] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p457
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q916 : Nat.Prime 2749 := by
  apply prime_from_factors 2749 6 [2, 2, 3, 229] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p229
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q918 : Nat.Prime 919 := by
  apply prime_from_factors 919 7 [2, 3, 3, 3, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q920 : Nat.Prime 24841 := by
  apply prime_from_factors 24841 14 [2, 2, 2, 3, 3, 3, 5, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q922 : Nat.Prime 2767 := by
  apply prime_from_factors 2767 3 [2, 3, 461] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p461
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q924 : Nat.Prime 8317 := by
  apply prime_from_factors 8317 6 [2, 2, 3, 3, 3, 7, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q926 : Nat.Prime 1994320609807966491603751723 := by
  apply prime_from_factors 1994320609807966491603751723 2 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 463] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p463
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q928 : Nat.Prime 929 := by
  apply prime_from_factors 929 3 [2, 2, 2, 2, 2, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q930 : Nat.Prime 2791 := by
  apply prime_from_factors 2791 6 [2, 3, 3, 5, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q932 : Nat.Prime 2797 := by
  apply prime_from_factors 2797 2 [2, 2, 3, 233] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p233
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q934 : Nat.Prime 2803 := by
  apply prime_from_factors 2803 2 [2, 3, 467] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p467
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q936 : Nat.Prime 937 := by
  apply prime_from_factors 937 5 [2, 2, 2, 3, 3, 13] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p13
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q938 : Nat.Prime 8443 := by
  apply prime_from_factors 8443 2 [2, 3, 3, 7, 67] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p7
    · exact p67
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q940 : Nat.Prime 941 := by
  apply prime_from_factors 941 2 [2, 2, 5, 47] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p5
    · exact p47
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q942 : Nat.Prime 76303 := by
  apply prime_from_factors 76303 3 [2, 3, 3, 3, 3, 3, 157] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p157
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q944 : Nat.Prime 2833 := by
  apply prime_from_factors 2833 5 [2, 2, 2, 2, 3, 59] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p59
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q946 : Nat.Prime 947 := by
  apply prime_from_factors 947 2 [2, 11, 43] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p11
    · exact p43
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q948 : Nat.Prime 2073277 := by
  apply prime_from_factors 2073277 6 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 79] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p79
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q950 : Nat.Prime 2851 := by
  apply prime_from_factors 2851 2 [2, 3, 5, 5, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p5
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q952 : Nat.Prime 953 := by
  apply prime_from_factors 953 3 [2, 2, 2, 7, 17] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p7
    · exact p17
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q954 : Nat.Prime 25759 := by
  apply prime_from_factors 25759 3 [2, 3, 3, 3, 3, 3, 53] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p53
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q956 : Nat.Prime 1771487300542359997 := by
  apply prime_from_factors 1771487300542359997 2 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 239] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p239
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q958 : Nat.Prime 8623 := by
  apply prime_from_factors 8623 3 [2, 3, 3, 479] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p479
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q960 : Nat.Prime 8641 := by
  apply prime_from_factors 8641 17 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p5
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q962 : Nat.Prime 2887 := by
  apply prime_from_factors 2887 5 [2, 3, 13, 37] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p13
    · exact p37
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q964 : Nat.Prime 8677 := by
  apply prime_from_factors 8677 2 [2, 2, 3, 3, 241] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p241
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q966 : Nat.Prime 967 := by
  apply prime_from_factors 967 5 [2, 3, 7, 23] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p23
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q968 : Nat.Prime 8713 := by
  apply prime_from_factors 8713 5 [2, 2, 2, 3, 3, 11, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p11
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q970 : Nat.Prime 971 := by
  apply prime_from_factors 971 6 [2, 5, 97] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p97
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide +kernel

private theorem q972 : Nat.Prime 2917 := by
  apply prime_from_factors 2917 5 [2, 2, 3, 3, 3, 3, 3, 3] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q974 : Nat.Prime 57513727 := by
  apply prime_from_factors 57513727 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 487] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p487
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q976 : Nat.Prime 977 := by
  apply prime_from_factors 977 3 [2, 2, 2, 2, 61] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p61
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q978 : Nat.Prime 8803 := by
  apply prime_from_factors 8803 2 [2, 3, 3, 3, 163] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p163
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q980 : Nat.Prime 8821 := by
  apply prime_from_factors 8821 2 [2, 2, 3, 3, 5, 7, 7] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p7
    · exact p7
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q982 : Nat.Prime 983 := by
  apply prime_from_factors 983 5 [2, 491] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact p2
    · exact p491
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide +kernel

private theorem q984 : Nat.Prime 2953 := by
  apply prime_from_factors 2953 13 [2, 2, 2, 3, 3, 41] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p41
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q986 : Nat.Prime 79867 := by
  apply prime_from_factors 79867 2 [2, 3, 3, 3, 3, 17, 29] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p3
    · exact p17
    · exact p29
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q988 : Nat.Prime 8893 := by
  apply prime_from_factors 8893 5 [2, 2, 3, 3, 13, 19] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p13
    · exact p19
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q990 : Nat.Prime 991 := by
  apply prime_from_factors 991 6 [2, 3, 3, 5, 11] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p5
    · exact p11
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q992 : Nat.Prime 8929 := by
  apply prime_from_factors 8929 11 [2, 2, 2, 2, 2, 3, 3, 31] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p2
    · exact p3
    · exact p3
    · exact p31
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q994 : Nat.Prime 26839 := by
  apply prime_from_factors 26839 3 [2, 3, 3, 3, 7, 71] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p7
    · exact p71
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q996 : Nat.Prime 997 := by
  apply prime_from_factors 997 7 [2, 2, 3, 83] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact p2
    · exact p2
    · exact p3
    · exact p83
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem q998 : Nat.Prime 26947 := by
  apply prime_from_factors 26947 2 [2, 3, 3, 3, 499] (by decide) (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3
    · exact p3
    · exact p499
  · decide +kernel
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem block1 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 20) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 1 = 2 from rfl, show 2 * 3 ^ 0 + 1 = 3 from rfl] using q2⟩
  · exact ⟨0, by simpa only [show 2 * 2 = 4 from rfl, show 4 * 3 ^ 0 + 1 = 5 from rfl] using q4⟩
  · exact ⟨0, by simpa only [show 2 * 3 = 6 from rfl, show 6 * 3 ^ 0 + 1 = 7 from rfl] using q6⟩
  · exact ⟨2, by simpa only [show 2 * 4 = 8 from rfl, show 8 * 3 ^ 2 + 1 = 73 from rfl] using q8⟩
  · exact ⟨0, by simpa only [show 2 * 5 = 10 from rfl, show 10 * 3 ^ 0 + 1 = 11 from rfl] using q10⟩
  · exact ⟨0, by simpa only [show 2 * 6 = 12 from rfl, show 12 * 3 ^ 0 + 1 = 13 from rfl] using q12⟩
  · exact ⟨1, by simpa only [show 2 * 7 = 14 from rfl, show 14 * 3 ^ 1 + 1 = 43 from rfl] using q14⟩
  · exact ⟨0, by simpa only [show 2 * 8 = 16 from rfl, show 16 * 3 ^ 0 + 1 = 17 from rfl] using q16⟩
  · exact ⟨0, by simpa only [show 2 * 9 = 18 from rfl, show 18 * 3 ^ 0 + 1 = 19 from rfl] using q18⟩
  · exact ⟨1, by simpa only [show 2 * 10 = 20 from rfl, show 20 * 3 ^ 1 + 1 = 61 from rfl] using q20⟩
  · exact ⟨0, by simpa only [show 2 * 11 = 22 from rfl, show 22 * 3 ^ 0 + 1 = 23 from rfl] using q22⟩
  · exact ⟨1, by simpa only [show 2 * 12 = 24 from rfl, show 24 * 3 ^ 1 + 1 = 73 from rfl] using q24⟩
  · exact ⟨1, by simpa only [show 2 * 13 = 26 from rfl, show 26 * 3 ^ 1 + 1 = 79 from rfl] using q26⟩
  · exact ⟨0, by simpa only [show 2 * 14 = 28 from rfl, show 28 * 3 ^ 0 + 1 = 29 from rfl] using q28⟩
  · exact ⟨0, by simpa only [show 2 * 15 = 30 from rfl, show 30 * 3 ^ 0 + 1 = 31 from rfl] using q30⟩
  · exact ⟨1, by simpa only [show 2 * 16 = 32 from rfl, show 32 * 3 ^ 1 + 1 = 97 from rfl] using q32⟩
  · exact ⟨1, by simpa only [show 2 * 17 = 34 from rfl, show 34 * 3 ^ 1 + 1 = 103 from rfl] using q34⟩
  · exact ⟨0, by simpa only [show 2 * 18 = 36 from rfl, show 36 * 3 ^ 0 + 1 = 37 from rfl] using q36⟩
  · exact ⟨4, by simpa only [show 2 * 19 = 38 from rfl, show 38 * 3 ^ 4 + 1 = 3079 from rfl] using q38⟩
  · exact ⟨0, by simpa only [show 2 * 20 = 40 from rfl, show 40 * 3 ^ 0 + 1 = 41 from rfl] using q40⟩

private theorem block21 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 40) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 21 = 42 from rfl, show 42 * 3 ^ 0 + 1 = 43 from rfl] using q42⟩
  · exact ⟨2, by simpa only [show 2 * 22 = 44 from rfl, show 44 * 3 ^ 2 + 1 = 397 from rfl] using q44⟩
  · exact ⟨0, by simpa only [show 2 * 23 = 46 from rfl, show 46 * 3 ^ 0 + 1 = 47 from rfl] using q46⟩
  · exact ⟨2, by simpa only [show 2 * 24 = 48 from rfl, show 48 * 3 ^ 2 + 1 = 433 from rfl] using q48⟩
  · exact ⟨1, by simpa only [show 2 * 25 = 50 from rfl, show 50 * 3 ^ 1 + 1 = 151 from rfl] using q50⟩
  · exact ⟨0, by simpa only [show 2 * 26 = 52 from rfl, show 52 * 3 ^ 0 + 1 = 53 from rfl] using q52⟩
  · exact ⟨1, by simpa only [show 2 * 27 = 54 from rfl, show 54 * 3 ^ 1 + 1 = 163 from rfl] using q54⟩
  · exact ⟨9, by simpa only [show 2 * 28 = 56 from rfl, show 56 * 3 ^ 9 + 1 = 1102249 from rfl] using q56⟩
  · exact ⟨0, by simpa only [show 2 * 29 = 58 from rfl, show 58 * 3 ^ 0 + 1 = 59 from rfl] using q58⟩
  · exact ⟨0, by simpa only [show 2 * 30 = 60 from rfl, show 60 * 3 ^ 0 + 1 = 61 from rfl] using q60⟩
  · exact ⟨4, by simpa only [show 2 * 31 = 62 from rfl, show 62 * 3 ^ 4 + 1 = 5023 from rfl] using q62⟩
  · exact ⟨1, by simpa only [show 2 * 32 = 64 from rfl, show 64 * 3 ^ 1 + 1 = 193 from rfl] using q64⟩
  · exact ⟨0, by simpa only [show 2 * 33 = 66 from rfl, show 66 * 3 ^ 0 + 1 = 67 from rfl] using q66⟩
  · exact ⟨2, by simpa only [show 2 * 34 = 68 from rfl, show 68 * 3 ^ 2 + 1 = 613 from rfl] using q68⟩
  · exact ⟨0, by simpa only [show 2 * 35 = 70 from rfl, show 70 * 3 ^ 0 + 1 = 71 from rfl] using q70⟩
  · exact ⟨0, by simpa only [show 2 * 36 = 72 from rfl, show 72 * 3 ^ 0 + 1 = 73 from rfl] using q72⟩
  · exact ⟨1, by simpa only [show 2 * 37 = 74 from rfl, show 74 * 3 ^ 1 + 1 = 223 from rfl] using q74⟩
  · exact ⟨1, by simpa only [show 2 * 38 = 76 from rfl, show 76 * 3 ^ 1 + 1 = 229 from rfl] using q76⟩
  · exact ⟨0, by simpa only [show 2 * 39 = 78 from rfl, show 78 * 3 ^ 0 + 1 = 79 from rfl] using q78⟩
  · exact ⟨1, by simpa only [show 2 * 40 = 80 from rfl, show 80 * 3 ^ 1 + 1 = 241 from rfl] using q80⟩

private theorem block41 (n : ℕ) (hl : 41 ≤ n) (hu : n ≤ 60) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 41 = 82 from rfl, show 82 * 3 ^ 0 + 1 = 83 from rfl] using q82⟩
  · exact ⟨2, by simpa only [show 2 * 42 = 84 from rfl, show 84 * 3 ^ 2 + 1 = 757 from rfl] using q84⟩
  · exact ⟨4, by simpa only [show 2 * 43 = 86 from rfl, show 86 * 3 ^ 4 + 1 = 6967 from rfl] using q86⟩
  · exact ⟨0, by simpa only [show 2 * 44 = 88 from rfl, show 88 * 3 ^ 0 + 1 = 89 from rfl] using q88⟩
  · exact ⟨1, by simpa only [show 2 * 45 = 90 from rfl, show 90 * 3 ^ 1 + 1 = 271 from rfl] using q90⟩
  · exact ⟨1, by simpa only [show 2 * 46 = 92 from rfl, show 92 * 3 ^ 1 + 1 = 277 from rfl] using q92⟩
  · exact ⟨1, by simpa only [show 2 * 47 = 94 from rfl, show 94 * 3 ^ 1 + 1 = 283 from rfl] using q94⟩
  · exact ⟨0, by simpa only [show 2 * 48 = 96 from rfl, show 96 * 3 ^ 0 + 1 = 97 from rfl] using q96⟩
  · exact ⟨2, by simpa only [show 2 * 49 = 98 from rfl, show 98 * 3 ^ 2 + 1 = 883 from rfl] using q98⟩
  · exact ⟨0, by simpa only [show 2 * 50 = 100 from rfl, show 100 * 3 ^ 0 + 1 = 101 from rfl] using q100⟩
  · exact ⟨0, by simpa only [show 2 * 51 = 102 from rfl, show 102 * 3 ^ 0 + 1 = 103 from rfl] using q102⟩
  · exact ⟨1, by simpa only [show 2 * 52 = 104 from rfl, show 104 * 3 ^ 1 + 1 = 313 from rfl] using q104⟩
  · exact ⟨0, by simpa only [show 2 * 53 = 106 from rfl, show 106 * 3 ^ 0 + 1 = 107 from rfl] using q106⟩
  · exact ⟨0, by simpa only [show 2 * 54 = 108 from rfl, show 108 * 3 ^ 0 + 1 = 109 from rfl] using q108⟩
  · exact ⟨1, by simpa only [show 2 * 55 = 110 from rfl, show 110 * 3 ^ 1 + 1 = 331 from rfl] using q110⟩
  · exact ⟨0, by simpa only [show 2 * 56 = 112 from rfl, show 112 * 3 ^ 0 + 1 = 113 from rfl] using q112⟩
  · exact ⟨3, by simpa only [show 2 * 57 = 114 from rfl, show 114 * 3 ^ 3 + 1 = 3079 from rfl] using q114⟩
  · exact ⟨1, by simpa only [show 2 * 58 = 116 from rfl, show 116 * 3 ^ 1 + 1 = 349 from rfl] using q116⟩
  · exact ⟨2, by simpa only [show 2 * 59 = 118 from rfl, show 118 * 3 ^ 2 + 1 = 1063 from rfl] using q118⟩
  · exact ⟨4, by simpa only [show 2 * 60 = 120 from rfl, show 120 * 3 ^ 4 + 1 = 9721 from rfl] using q120⟩

private theorem block61 (n : ℕ) (hl : 61 ≤ n) (hu : n ≤ 80) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 61 = 122 from rfl, show 122 * 3 ^ 1 + 1 = 367 from rfl] using q122⟩
  · exact ⟨1, by simpa only [show 2 * 62 = 124 from rfl, show 124 * 3 ^ 1 + 1 = 373 from rfl] using q124⟩
  · exact ⟨0, by simpa only [show 2 * 63 = 126 from rfl, show 126 * 3 ^ 0 + 1 = 127 from rfl] using q126⟩
  · exact ⟨2, by simpa only [show 2 * 64 = 128 from rfl, show 128 * 3 ^ 2 + 1 = 1153 from rfl] using q128⟩
  · exact ⟨0, by simpa only [show 2 * 65 = 130 from rfl, show 130 * 3 ^ 0 + 1 = 131 from rfl] using q130⟩
  · exact ⟨1, by simpa only [show 2 * 66 = 132 from rfl, show 132 * 3 ^ 1 + 1 = 397 from rfl] using q132⟩
  · exact ⟨5, by simpa only [show 2 * 67 = 134 from rfl, show 134 * 3 ^ 5 + 1 = 32563 from rfl] using q134⟩
  · exact ⟨0, by simpa only [show 2 * 68 = 136 from rfl, show 136 * 3 ^ 0 + 1 = 137 from rfl] using q136⟩
  · exact ⟨0, by simpa only [show 2 * 69 = 138 from rfl, show 138 * 3 ^ 0 + 1 = 139 from rfl] using q138⟩
  · exact ⟨1, by simpa only [show 2 * 70 = 140 from rfl, show 140 * 3 ^ 1 + 1 = 421 from rfl] using q140⟩
  · exact ⟨2, by simpa only [show 2 * 71 = 142 from rfl, show 142 * 3 ^ 2 + 1 = 1279 from rfl] using q142⟩
  · exact ⟨1, by simpa only [show 2 * 72 = 144 from rfl, show 144 * 3 ^ 1 + 1 = 433 from rfl] using q144⟩
  · exact ⟨1, by simpa only [show 2 * 73 = 146 from rfl, show 146 * 3 ^ 1 + 1 = 439 from rfl] using q146⟩
  · exact ⟨0, by simpa only [show 2 * 74 = 148 from rfl, show 148 * 3 ^ 0 + 1 = 149 from rfl] using q148⟩
  · exact ⟨0, by simpa only [show 2 * 75 = 150 from rfl, show 150 * 3 ^ 0 + 1 = 151 from rfl] using q150⟩
  · exact ⟨1, by simpa only [show 2 * 76 = 152 from rfl, show 152 * 3 ^ 1 + 1 = 457 from rfl] using q152⟩
  · exact ⟨1, by simpa only [show 2 * 77 = 154 from rfl, show 154 * 3 ^ 1 + 1 = 463 from rfl] using q154⟩
  · exact ⟨0, by simpa only [show 2 * 78 = 156 from rfl, show 156 * 3 ^ 0 + 1 = 157 from rfl] using q156⟩
  · exact ⟨2, by simpa only [show 2 * 79 = 158 from rfl, show 158 * 3 ^ 2 + 1 = 1423 from rfl] using q158⟩
  · exact ⟨80, by simpa only [show 2 * 80 = 160 from rfl, show 160 * 3 ^ 80 + 1 = 23649412706295347730573313633021327616161 from rfl] using q160⟩

private theorem block81 (n : ℕ) (hl : 81 ≤ n) (hu : n ≤ 100) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 81 = 162 from rfl, show 162 * 3 ^ 0 + 1 = 163 from rfl] using q162⟩
  · exact ⟨6, by simpa only [show 2 * 82 = 164 from rfl, show 164 * 3 ^ 6 + 1 = 119557 from rfl] using q164⟩
  · exact ⟨0, by simpa only [show 2 * 83 = 166 from rfl, show 166 * 3 ^ 0 + 1 = 167 from rfl] using q166⟩
  · exact ⟨8, by simpa only [show 2 * 84 = 168 from rfl, show 168 * 3 ^ 8 + 1 = 1102249 from rfl] using q168⟩
  · exact ⟨2, by simpa only [show 2 * 85 = 170 from rfl, show 170 * 3 ^ 2 + 1 = 1531 from rfl] using q170⟩
  · exact ⟨0, by simpa only [show 2 * 86 = 172 from rfl, show 172 * 3 ^ 0 + 1 = 173 from rfl] using q172⟩
  · exact ⟨1, by simpa only [show 2 * 87 = 174 from rfl, show 174 * 3 ^ 1 + 1 = 523 from rfl] using q174⟩
  · exact ⟨7, by simpa only [show 2 * 88 = 176 from rfl, show 176 * 3 ^ 7 + 1 = 384913 from rfl] using q176⟩
  · exact ⟨0, by simpa only [show 2 * 89 = 178 from rfl, show 178 * 3 ^ 0 + 1 = 179 from rfl] using q178⟩
  · exact ⟨0, by simpa only [show 2 * 90 = 180 from rfl, show 180 * 3 ^ 0 + 1 = 181 from rfl] using q180⟩
  · exact ⟨1, by simpa only [show 2 * 91 = 182 from rfl, show 182 * 3 ^ 1 + 1 = 547 from rfl] using q182⟩
  · exact ⟨2, by simpa only [show 2 * 92 = 184 from rfl, show 184 * 3 ^ 2 + 1 = 1657 from rfl] using q184⟩
  · exact ⟨3, by simpa only [show 2 * 93 = 186 from rfl, show 186 * 3 ^ 3 + 1 = 5023 from rfl] using q186⟩
  · exact ⟨2, by simpa only [show 2 * 94 = 188 from rfl, show 188 * 3 ^ 2 + 1 = 1693 from rfl] using q188⟩
  · exact ⟨0, by simpa only [show 2 * 95 = 190 from rfl, show 190 * 3 ^ 0 + 1 = 191 from rfl] using q190⟩
  · exact ⟨0, by simpa only [show 2 * 96 = 192 from rfl, show 192 * 3 ^ 0 + 1 = 193 from rfl] using q192⟩
  · exact ⟨2, by simpa only [show 2 * 97 = 194 from rfl, show 194 * 3 ^ 2 + 1 = 1747 from rfl] using q194⟩
  · exact ⟨0, by simpa only [show 2 * 98 = 196 from rfl, show 196 * 3 ^ 0 + 1 = 197 from rfl] using q196⟩
  · exact ⟨0, by simpa only [show 2 * 99 = 198 from rfl, show 198 * 3 ^ 0 + 1 = 199 from rfl] using q198⟩
  · exact ⟨1, by simpa only [show 2 * 100 = 200 from rfl, show 200 * 3 ^ 1 + 1 = 601 from rfl] using q200⟩

private theorem block101 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 120) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 101 = 202 from rfl, show 202 * 3 ^ 1 + 1 = 607 from rfl] using q202⟩
  · exact ⟨1, by simpa only [show 2 * 102 = 204 from rfl, show 204 * 3 ^ 1 + 1 = 613 from rfl] using q204⟩
  · exact ⟨1, by simpa only [show 2 * 103 = 206 from rfl, show 206 * 3 ^ 1 + 1 = 619 from rfl] using q206⟩
  · exact ⟨2, by simpa only [show 2 * 104 = 208 from rfl, show 208 * 3 ^ 2 + 1 = 1873 from rfl] using q208⟩
  · exact ⟨0, by simpa only [show 2 * 105 = 210 from rfl, show 210 * 3 ^ 0 + 1 = 211 from rfl] using q210⟩
  · exact ⟨5, by simpa only [show 2 * 106 = 212 from rfl, show 212 * 3 ^ 5 + 1 = 51517 from rfl] using q212⟩
  · exact ⟨1, by simpa only [show 2 * 107 = 214 from rfl, show 214 * 3 ^ 1 + 1 = 643 from rfl] using q214⟩
  · exact ⟨4, by simpa only [show 2 * 108 = 216 from rfl, show 216 * 3 ^ 4 + 1 = 17497 from rfl] using q216⟩
  · exact ⟨4, by simpa only [show 2 * 109 = 218 from rfl, show 218 * 3 ^ 4 + 1 = 17659 from rfl] using q218⟩
  · exact ⟨1, by simpa only [show 2 * 110 = 220 from rfl, show 220 * 3 ^ 1 + 1 = 661 from rfl] using q220⟩
  · exact ⟨0, by simpa only [show 2 * 111 = 222 from rfl, show 222 * 3 ^ 0 + 1 = 223 from rfl] using q222⟩
  · exact ⟨1, by simpa only [show 2 * 112 = 224 from rfl, show 224 * 3 ^ 1 + 1 = 673 from rfl] using q224⟩
  · exact ⟨0, by simpa only [show 2 * 113 = 226 from rfl, show 226 * 3 ^ 0 + 1 = 227 from rfl] using q226⟩
  · exact ⟨0, by simpa only [show 2 * 114 = 228 from rfl, show 228 * 3 ^ 0 + 1 = 229 from rfl] using q228⟩
  · exact ⟨1, by simpa only [show 2 * 115 = 230 from rfl, show 230 * 3 ^ 1 + 1 = 691 from rfl] using q230⟩
  · exact ⟨0, by simpa only [show 2 * 116 = 232 from rfl, show 232 * 3 ^ 0 + 1 = 233 from rfl] using q232⟩
  · exact ⟨10, by simpa only [show 2 * 117 = 234 from rfl, show 234 * 3 ^ 10 + 1 = 13817467 from rfl] using q234⟩
  · exact ⟨1, by simpa only [show 2 * 118 = 236 from rfl, show 236 * 3 ^ 1 + 1 = 709 from rfl] using q236⟩
  · exact ⟨0, by simpa only [show 2 * 119 = 238 from rfl, show 238 * 3 ^ 0 + 1 = 239 from rfl] using q238⟩
  · exact ⟨0, by simpa only [show 2 * 120 = 240 from rfl, show 240 * 3 ^ 0 + 1 = 241 from rfl] using q240⟩

private theorem block121 (n : ℕ) (hl : 121 ≤ n) (hu : n ≤ 140) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 121 = 242 from rfl, show 242 * 3 ^ 1 + 1 = 727 from rfl] using q242⟩
  · exact ⟨1, by simpa only [show 2 * 122 = 244 from rfl, show 244 * 3 ^ 1 + 1 = 733 from rfl] using q244⟩
  · exact ⟨1, by simpa only [show 2 * 123 = 246 from rfl, show 246 * 3 ^ 1 + 1 = 739 from rfl] using q246⟩
  · exact ⟨4, by simpa only [show 2 * 124 = 248 from rfl, show 248 * 3 ^ 4 + 1 = 20089 from rfl] using q248⟩
  · exact ⟨0, by simpa only [show 2 * 125 = 250 from rfl, show 250 * 3 ^ 0 + 1 = 251 from rfl] using q250⟩
  · exact ⟨1, by simpa only [show 2 * 126 = 252 from rfl, show 252 * 3 ^ 1 + 1 = 757 from rfl] using q252⟩
  · exact ⟨2, by simpa only [show 2 * 127 = 254 from rfl, show 254 * 3 ^ 2 + 1 = 2287 from rfl] using q254⟩
  · exact ⟨0, by simpa only [show 2 * 128 = 256 from rfl, show 256 * 3 ^ 0 + 1 = 257 from rfl] using q256⟩
  · exact ⟨3, by simpa only [show 2 * 129 = 258 from rfl, show 258 * 3 ^ 3 + 1 = 6967 from rfl] using q258⟩
  · exact ⟨2, by simpa only [show 2 * 130 = 260 from rfl, show 260 * 3 ^ 2 + 1 = 2341 from rfl] using q260⟩
  · exact ⟨0, by simpa only [show 2 * 131 = 262 from rfl, show 262 * 3 ^ 0 + 1 = 263 from rfl] using q262⟩
  · exact ⟨2, by simpa only [show 2 * 132 = 264 from rfl, show 264 * 3 ^ 2 + 1 = 2377 from rfl] using q264⟩
  · exact ⟨7, by simpa only [show 2 * 133 = 266 from rfl, show 266 * 3 ^ 7 + 1 = 581743 from rfl] using q266⟩
  · exact ⟨0, by simpa only [show 2 * 134 = 268 from rfl, show 268 * 3 ^ 0 + 1 = 269 from rfl] using q268⟩
  · exact ⟨0, by simpa only [show 2 * 135 = 270 from rfl, show 270 * 3 ^ 0 + 1 = 271 from rfl] using q270⟩
  · exact ⟨13, by simpa only [show 2 * 136 = 272 from rfl, show 272 * 3 ^ 13 + 1 = 433655857 from rfl] using q272⟩
  · exact ⟨1, by simpa only [show 2 * 137 = 274 from rfl, show 274 * 3 ^ 1 + 1 = 823 from rfl] using q274⟩
  · exact ⟨0, by simpa only [show 2 * 138 = 276 from rfl, show 276 * 3 ^ 0 + 1 = 277 from rfl] using q276⟩
  · exact ⟨2, by simpa only [show 2 * 139 = 278 from rfl, show 278 * 3 ^ 2 + 1 = 2503 from rfl] using q278⟩
  · exact ⟨0, by simpa only [show 2 * 140 = 280 from rfl, show 280 * 3 ^ 0 + 1 = 281 from rfl] using q280⟩

private theorem block141 (n : ℕ) (hl : 141 ≤ n) (hu : n ≤ 160) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 141 = 282 from rfl, show 282 * 3 ^ 0 + 1 = 283 from rfl] using q282⟩
  · exact ⟨1, by simpa only [show 2 * 142 = 284 from rfl, show 284 * 3 ^ 1 + 1 = 853 from rfl] using q284⟩
  · exact ⟨1, by simpa only [show 2 * 143 = 286 from rfl, show 286 * 3 ^ 1 + 1 = 859 from rfl] using q286⟩
  · exact ⟨2, by simpa only [show 2 * 144 = 288 from rfl, show 288 * 3 ^ 2 + 1 = 2593 from rfl] using q288⟩
  · exact ⟨15, by simpa only [show 2 * 145 = 290 from rfl, show 290 * 3 ^ 15 + 1 = 4161183031 from rfl] using q290⟩
  · exact ⟨0, by simpa only [show 2 * 146 = 292 from rfl, show 292 * 3 ^ 0 + 1 = 293 from rfl] using q292⟩
  · exact ⟨1, by simpa only [show 2 * 147 = 294 from rfl, show 294 * 3 ^ 1 + 1 = 883 from rfl] using q294⟩
  · exact ⟨3, by simpa only [show 2 * 148 = 296 from rfl, show 296 * 3 ^ 3 + 1 = 7993 from rfl] using q296⟩
  · exact ⟨2, by simpa only [show 2 * 149 = 298 from rfl, show 298 * 3 ^ 2 + 1 = 2683 from rfl] using q298⟩
  · exact ⟨3, by simpa only [show 2 * 150 = 300 from rfl, show 300 * 3 ^ 3 + 1 = 8101 from rfl] using q300⟩
  · exact ⟨1, by simpa only [show 2 * 151 = 302 from rfl, show 302 * 3 ^ 1 + 1 = 907 from rfl] using q302⟩
  · exact ⟨3, by simpa only [show 2 * 152 = 304 from rfl, show 304 * 3 ^ 3 + 1 = 8209 from rfl] using q304⟩
  · exact ⟨0, by simpa only [show 2 * 153 = 306 from rfl, show 306 * 3 ^ 0 + 1 = 307 from rfl] using q306⟩
  · exact ⟨3, by simpa only [show 2 * 154 = 308 from rfl, show 308 * 3 ^ 3 + 1 = 8317 from rfl] using q308⟩
  · exact ⟨0, by simpa only [show 2 * 155 = 310 from rfl, show 310 * 3 ^ 0 + 1 = 311 from rfl] using q310⟩
  · exact ⟨0, by simpa only [show 2 * 156 = 312 from rfl, show 312 * 3 ^ 0 + 1 = 313 from rfl] using q312⟩
  · exact ⟨5, by simpa only [show 2 * 157 = 314 from rfl, show 314 * 3 ^ 5 + 1 = 76303 from rfl] using q314⟩
  · exact ⟨0, by simpa only [show 2 * 158 = 316 from rfl, show 316 * 3 ^ 0 + 1 = 317 from rfl] using q316⟩
  · exact ⟨4, by simpa only [show 2 * 159 = 318 from rfl, show 318 * 3 ^ 4 + 1 = 25759 from rfl] using q318⟩
  · exact ⟨3, by simpa only [show 2 * 160 = 320 from rfl, show 320 * 3 ^ 3 + 1 = 8641 from rfl] using q320⟩

private theorem block161 (n : ℕ) (hl : 161 ≤ n) (hu : n ≤ 180) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 161 = 322 from rfl, show 322 * 3 ^ 1 + 1 = 967 from rfl] using q322⟩
  · exact ⟨2, by simpa only [show 2 * 162 = 324 from rfl, show 324 * 3 ^ 2 + 1 = 2917 from rfl] using q324⟩
  · exact ⟨3, by simpa only [show 2 * 163 = 326 from rfl, show 326 * 3 ^ 3 + 1 = 8803 from rfl] using q326⟩
  · exact ⟨2, by simpa only [show 2 * 164 = 328 from rfl, show 328 * 3 ^ 2 + 1 = 2953 from rfl] using q328⟩
  · exact ⟨0, by simpa only [show 2 * 165 = 330 from rfl, show 330 * 3 ^ 0 + 1 = 331 from rfl] using q330⟩
  · exact ⟨1, by simpa only [show 2 * 166 = 332 from rfl, show 332 * 3 ^ 1 + 1 = 997 from rfl] using q332⟩
  · exact ⟨5, by simpa only [show 2 * 167 = 334 from rfl, show 334 * 3 ^ 5 + 1 = 81163 from rfl] using q334⟩
  · exact ⟨0, by simpa only [show 2 * 168 = 336 from rfl, show 336 * 3 ^ 0 + 1 = 337 from rfl] using q336⟩
  · exact ⟨3, by simpa only [show 2 * 169 = 338 from rfl, show 338 * 3 ^ 3 + 1 = 9127 from rfl] using q338⟩
  · exact ⟨1, by simpa only [show 2 * 170 = 340 from rfl, show 340 * 3 ^ 1 + 1 = 1021 from rfl] using q340⟩
  · exact ⟨2, by simpa only [show 2 * 171 = 342 from rfl, show 342 * 3 ^ 2 + 1 = 3079 from rfl] using q342⟩
  · exact ⟨1, by simpa only [show 2 * 172 = 344 from rfl, show 344 * 3 ^ 1 + 1 = 1033 from rfl] using q344⟩
  · exact ⟨0, by simpa only [show 2 * 173 = 346 from rfl, show 346 * 3 ^ 0 + 1 = 347 from rfl] using q346⟩
  · exact ⟨0, by simpa only [show 2 * 174 = 348 from rfl, show 348 * 3 ^ 0 + 1 = 349 from rfl] using q348⟩
  · exact ⟨1, by simpa only [show 2 * 175 = 350 from rfl, show 350 * 3 ^ 1 + 1 = 1051 from rfl] using q350⟩
  · exact ⟨0, by simpa only [show 2 * 176 = 352 from rfl, show 352 * 3 ^ 0 + 1 = 353 from rfl] using q352⟩
  · exact ⟨1, by simpa only [show 2 * 177 = 354 from rfl, show 354 * 3 ^ 1 + 1 = 1063 from rfl] using q354⟩
  · exact ⟨1, by simpa only [show 2 * 178 = 356 from rfl, show 356 * 3 ^ 1 + 1 = 1069 from rfl] using q356⟩
  · exact ⟨0, by simpa only [show 2 * 179 = 358 from rfl, show 358 * 3 ^ 0 + 1 = 359 from rfl] using q358⟩
  · exact ⟨3, by simpa only [show 2 * 180 = 360 from rfl, show 360 * 3 ^ 3 + 1 = 9721 from rfl] using q360⟩

private theorem block181 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 200) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 181 = 362 from rfl, show 362 * 3 ^ 1 + 1 = 1087 from rfl] using q362⟩
  · exact ⟨1, by simpa only [show 2 * 182 = 364 from rfl, show 364 * 3 ^ 1 + 1 = 1093 from rfl] using q364⟩
  · exact ⟨0, by simpa only [show 2 * 183 = 366 from rfl, show 366 * 3 ^ 0 + 1 = 367 from rfl] using q366⟩
  · exact ⟨2, by simpa only [show 2 * 184 = 368 from rfl, show 368 * 3 ^ 2 + 1 = 3313 from rfl] using q368⟩
  · exact ⟨2, by simpa only [show 2 * 185 = 370 from rfl, show 370 * 3 ^ 2 + 1 = 3331 from rfl] using q370⟩
  · exact ⟨0, by simpa only [show 2 * 186 = 372 from rfl, show 372 * 3 ^ 0 + 1 = 373 from rfl] using q372⟩
  · exact ⟨1, by simpa only [show 2 * 187 = 374 from rfl, show 374 * 3 ^ 1 + 1 = 1123 from rfl] using q374⟩
  · exact ⟨1, by simpa only [show 2 * 188 = 376 from rfl, show 376 * 3 ^ 1 + 1 = 1129 from rfl] using q376⟩
  · exact ⟨0, by simpa only [show 2 * 189 = 378 from rfl, show 378 * 3 ^ 0 + 1 = 379 from rfl] using q378⟩
  · exact ⟨4, by simpa only [show 2 * 190 = 380 from rfl, show 380 * 3 ^ 4 + 1 = 30781 from rfl] using q380⟩
  · exact ⟨0, by simpa only [show 2 * 191 = 382 from rfl, show 382 * 3 ^ 0 + 1 = 383 from rfl] using q382⟩
  · exact ⟨1, by simpa only [show 2 * 192 = 384 from rfl, show 384 * 3 ^ 1 + 1 = 1153 from rfl] using q384⟩
  · exact ⟨4, by simpa only [show 2 * 193 = 386 from rfl, show 386 * 3 ^ 4 + 1 = 31267 from rfl] using q386⟩
  · exact ⟨0, by simpa only [show 2 * 194 = 388 from rfl, show 388 * 3 ^ 0 + 1 = 389 from rfl] using q388⟩
  · exact ⟨1, by simpa only [show 2 * 195 = 390 from rfl, show 390 * 3 ^ 1 + 1 = 1171 from rfl] using q390⟩
  · exact ⟨2, by simpa only [show 2 * 196 = 392 from rfl, show 392 * 3 ^ 2 + 1 = 3529 from rfl] using q392⟩
  · exact ⟨2, by simpa only [show 2 * 197 = 394 from rfl, show 394 * 3 ^ 2 + 1 = 3547 from rfl] using q394⟩
  · exact ⟨0, by simpa only [show 2 * 198 = 396 from rfl, show 396 * 3 ^ 0 + 1 = 397 from rfl] using q396⟩
  · exact ⟨2, by simpa only [show 2 * 199 = 398 from rfl, show 398 * 3 ^ 2 + 1 = 3583 from rfl] using q398⟩
  · exact ⟨0, by simpa only [show 2 * 200 = 400 from rfl, show 400 * 3 ^ 0 + 1 = 401 from rfl] using q400⟩

private theorem block201 (n : ℕ) (hl : 201 ≤ n) (hu : n ≤ 220) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨4, by simpa only [show 2 * 201 = 402 from rfl, show 402 * 3 ^ 4 + 1 = 32563 from rfl] using q402⟩
  · exact ⟨1, by simpa only [show 2 * 202 = 404 from rfl, show 404 * 3 ^ 1 + 1 = 1213 from rfl] using q404⟩
  · exact ⟨4, by simpa only [show 2 * 203 = 406 from rfl, show 406 * 3 ^ 4 + 1 = 32887 from rfl] using q406⟩
  · exact ⟨0, by simpa only [show 2 * 204 = 408 from rfl, show 408 * 3 ^ 0 + 1 = 409 from rfl] using q408⟩
  · exact ⟨1, by simpa only [show 2 * 205 = 410 from rfl, show 410 * 3 ^ 1 + 1 = 1231 from rfl] using q410⟩
  · exact ⟨1, by simpa only [show 2 * 206 = 412 from rfl, show 412 * 3 ^ 1 + 1 = 1237 from rfl] using q412⟩
  · exact ⟨2, by simpa only [show 2 * 207 = 414 from rfl, show 414 * 3 ^ 2 + 1 = 3727 from rfl] using q414⟩
  · exact ⟨1, by simpa only [show 2 * 208 = 416 from rfl, show 416 * 3 ^ 1 + 1 = 1249 from rfl] using q416⟩
  · exact ⟨0, by simpa only [show 2 * 209 = 418 from rfl, show 418 * 3 ^ 0 + 1 = 419 from rfl] using q418⟩
  · exact ⟨0, by simpa only [show 2 * 210 = 420 from rfl, show 420 * 3 ^ 0 + 1 = 421 from rfl] using q420⟩
  · exact ⟨4, by simpa only [show 2 * 211 = 422 from rfl, show 422 * 3 ^ 4 + 1 = 34183 from rfl] using q422⟩
  · exact ⟨18, by simpa only [show 2 * 212 = 424 from rfl, show 424 * 3 ^ 18 + 1 = 164266287337 from rfl] using q424⟩
  · exact ⟨1, by simpa only [show 2 * 213 = 426 from rfl, show 426 * 3 ^ 1 + 1 = 1279 from rfl] using q426⟩
  · exact ⟨2, by simpa only [show 2 * 214 = 428 from rfl, show 428 * 3 ^ 2 + 1 = 3853 from rfl] using q428⟩
  · exact ⟨0, by simpa only [show 2 * 215 = 430 from rfl, show 430 * 3 ^ 0 + 1 = 431 from rfl] using q430⟩
  · exact ⟨0, by simpa only [show 2 * 216 = 432 from rfl, show 432 * 3 ^ 0 + 1 = 433 from rfl] using q432⟩
  · exact ⟨1, by simpa only [show 2 * 217 = 434 from rfl, show 434 * 3 ^ 1 + 1 = 1303 from rfl] using q434⟩
  · exact ⟨4, by simpa only [show 2 * 218 = 436 from rfl, show 436 * 3 ^ 4 + 1 = 35317 from rfl] using q436⟩
  · exact ⟨0, by simpa only [show 2 * 219 = 438 from rfl, show 438 * 3 ^ 0 + 1 = 439 from rfl] using q438⟩
  · exact ⟨1, by simpa only [show 2 * 220 = 440 from rfl, show 440 * 3 ^ 1 + 1 = 1321 from rfl] using q440⟩

private theorem block221 (n : ℕ) (hl : 221 ≤ n) (hu : n ≤ 240) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 221 = 442 from rfl, show 442 * 3 ^ 0 + 1 = 443 from rfl] using q442⟩
  · exact ⟨7, by simpa only [show 2 * 222 = 444 from rfl, show 444 * 3 ^ 7 + 1 = 971029 from rfl] using q444⟩
  · exact ⟨3, by simpa only [show 2 * 223 = 446 from rfl, show 446 * 3 ^ 3 + 1 = 12043 from rfl] using q446⟩
  · exact ⟨0, by simpa only [show 2 * 224 = 448 from rfl, show 448 * 3 ^ 0 + 1 = 449 from rfl] using q448⟩
  · exact ⟨2, by simpa only [show 2 * 225 = 450 from rfl, show 450 * 3 ^ 2 + 1 = 4051 from rfl] using q450⟩
  · exact ⟨72, by simpa only [show 2 * 226 = 452 from rfl, show 452 * 3 ^ 72 + 1 = 10182836594312506834151746839397233733 from rfl] using q452⟩
  · exact ⟨5, by simpa only [show 2 * 227 = 454 from rfl, show 454 * 3 ^ 5 + 1 = 110323 from rfl] using q454⟩
  · exact ⟨0, by simpa only [show 2 * 228 = 456 from rfl, show 456 * 3 ^ 0 + 1 = 457 from rfl] using q456⟩
  · exact ⟨12, by simpa only [show 2 * 229 = 458 from rfl, show 458 * 3 ^ 12 + 1 = 243399979 from rfl] using q458⟩
  · exact ⟨0, by simpa only [show 2 * 230 = 460 from rfl, show 460 * 3 ^ 0 + 1 = 461 from rfl] using q460⟩
  · exact ⟨0, by simpa only [show 2 * 231 = 462 from rfl, show 462 * 3 ^ 0 + 1 = 463 from rfl] using q462⟩
  · exact ⟨2, by simpa only [show 2 * 232 = 464 from rfl, show 464 * 3 ^ 2 + 1 = 4177 from rfl] using q464⟩
  · exact ⟨0, by simpa only [show 2 * 233 = 466 from rfl, show 466 * 3 ^ 0 + 1 = 467 from rfl] using q466⟩
  · exact ⟨3, by simpa only [show 2 * 234 = 468 from rfl, show 468 * 3 ^ 3 + 1 = 12637 from rfl] using q468⟩
  · exact ⟨2, by simpa only [show 2 * 235 = 470 from rfl, show 470 * 3 ^ 2 + 1 = 4231 from rfl] using q470⟩
  · exact ⟨12, by simpa only [show 2 * 236 = 472 from rfl, show 472 * 3 ^ 12 + 1 = 250840153 from rfl] using q472⟩
  · exact ⟨1, by simpa only [show 2 * 237 = 474 from rfl, show 474 * 3 ^ 1 + 1 = 1423 from rfl] using q474⟩
  · exact ⟨1, by simpa only [show 2 * 238 = 476 from rfl, show 476 * 3 ^ 1 + 1 = 1429 from rfl] using q476⟩
  · exact ⟨0, by simpa only [show 2 * 239 = 478 from rfl, show 478 * 3 ^ 0 + 1 = 479 from rfl] using q478⟩
  · exact ⟨79, by simpa only [show 2 * 240 = 480 from rfl, show 480 * 3 ^ 79 + 1 = 23649412706295347730573313633021327616161 from rfl] using q480⟩

private theorem block241 (n : ℕ) (hl : 241 ≤ n) (hu : n ≤ 260) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 241 = 482 from rfl, show 482 * 3 ^ 1 + 1 = 1447 from rfl] using q482⟩
  · exact ⟨1, by simpa only [show 2 * 242 = 484 from rfl, show 484 * 3 ^ 1 + 1 = 1453 from rfl] using q484⟩
  · exact ⟨0, by simpa only [show 2 * 243 = 486 from rfl, show 486 * 3 ^ 0 + 1 = 487 from rfl] using q486⟩
  · exact ⟨3, by simpa only [show 2 * 244 = 488 from rfl, show 488 * 3 ^ 3 + 1 = 13177 from rfl] using q488⟩
  · exact ⟨0, by simpa only [show 2 * 245 = 490 from rfl, show 490 * 3 ^ 0 + 1 = 491 from rfl] using q490⟩
  · exact ⟨5, by simpa only [show 2 * 246 = 492 from rfl, show 492 * 3 ^ 5 + 1 = 119557 from rfl] using q492⟩
  · exact ⟨1, by simpa only [show 2 * 247 = 494 from rfl, show 494 * 3 ^ 1 + 1 = 1483 from rfl] using q494⟩
  · exact ⟨1, by simpa only [show 2 * 248 = 496 from rfl, show 496 * 3 ^ 1 + 1 = 1489 from rfl] using q496⟩
  · exact ⟨0, by simpa only [show 2 * 249 = 498 from rfl, show 498 * 3 ^ 0 + 1 = 499 from rfl] using q498⟩
  · exact ⟨5, by simpa only [show 2 * 250 = 500 from rfl, show 500 * 3 ^ 5 + 1 = 121501 from rfl] using q500⟩
  · exact ⟨0, by simpa only [show 2 * 251 = 502 from rfl, show 502 * 3 ^ 0 + 1 = 503 from rfl] using q502⟩
  · exact ⟨7, by simpa only [show 2 * 252 = 504 from rfl, show 504 * 3 ^ 7 + 1 = 1102249 from rfl] using q504⟩
  · exact ⟨11, by simpa only [show 2 * 253 = 506 from rfl, show 506 * 3 ^ 11 + 1 = 89636383 from rfl] using q506⟩
  · exact ⟨0, by simpa only [show 2 * 254 = 508 from rfl, show 508 * 3 ^ 0 + 1 = 509 from rfl] using q508⟩
  · exact ⟨1, by simpa only [show 2 * 255 = 510 from rfl, show 510 * 3 ^ 1 + 1 = 1531 from rfl] using q510⟩
  · exact ⟨44, by simpa only [show 2 * 256 = 512 from rfl, show 512 * 3 ^ 44 + 1 = 504202701918008951235073 from rfl] using q512⟩
  · exact ⟨1, by simpa only [show 2 * 257 = 514 from rfl, show 514 * 3 ^ 1 + 1 = 1543 from rfl] using q514⟩
  · exact ⟨1, by simpa only [show 2 * 258 = 516 from rfl, show 516 * 3 ^ 1 + 1 = 1549 from rfl] using q516⟩
  · exact ⟨2, by simpa only [show 2 * 259 = 518 from rfl, show 518 * 3 ^ 2 + 1 = 4663 from rfl] using q518⟩
  · exact ⟨0, by simpa only [show 2 * 260 = 520 from rfl, show 520 * 3 ^ 0 + 1 = 521 from rfl] using q520⟩

private theorem block261 (n : ℕ) (hl : 261 ≤ n) (hu : n ≤ 280) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 261 = 522 from rfl, show 522 * 3 ^ 0 + 1 = 523 from rfl] using q522⟩
  · exact ⟨3, by simpa only [show 2 * 262 = 524 from rfl, show 524 * 3 ^ 3 + 1 = 14149 from rfl] using q524⟩
  · exact ⟨1, by simpa only [show 2 * 263 = 526 from rfl, show 526 * 3 ^ 1 + 1 = 1579 from rfl] using q526⟩
  · exact ⟨6, by simpa only [show 2 * 264 = 528 from rfl, show 528 * 3 ^ 6 + 1 = 384913 from rfl] using q528⟩
  · exact ⟨6, by simpa only [show 2 * 265 = 530 from rfl, show 530 * 3 ^ 6 + 1 = 386371 from rfl] using q530⟩
  · exact ⟨1, by simpa only [show 2 * 266 = 532 from rfl, show 532 * 3 ^ 1 + 1 = 1597 from rfl] using q532⟩
  · exact ⟨3, by simpa only [show 2 * 267 = 534 from rfl, show 534 * 3 ^ 3 + 1 = 14419 from rfl] using q534⟩
  · exact ⟨1, by simpa only [show 2 * 268 = 536 from rfl, show 536 * 3 ^ 1 + 1 = 1609 from rfl] using q536⟩
  · exact ⟨4, by simpa only [show 2 * 269 = 538 from rfl, show 538 * 3 ^ 4 + 1 = 43579 from rfl] using q538⟩
  · exact ⟨0, by simpa only [show 2 * 270 = 540 from rfl, show 540 * 3 ^ 0 + 1 = 541 from rfl] using q540⟩
  · exact ⟨1, by simpa only [show 2 * 271 = 542 from rfl, show 542 * 3 ^ 1 + 1 = 1627 from rfl] using q542⟩
  · exact ⟨6, by simpa only [show 2 * 272 = 544 from rfl, show 544 * 3 ^ 6 + 1 = 396577 from rfl] using q544⟩
  · exact ⟨0, by simpa only [show 2 * 273 = 546 from rfl, show 546 * 3 ^ 0 + 1 = 547 from rfl] using q546⟩
  · exact ⟨2, by simpa only [show 2 * 274 = 548 from rfl, show 548 * 3 ^ 2 + 1 = 4933 from rfl] using q548⟩
  · exact ⟨2, by simpa only [show 2 * 275 = 550 from rfl, show 550 * 3 ^ 2 + 1 = 4951 from rfl] using q550⟩
  · exact ⟨1, by simpa only [show 2 * 276 = 552 from rfl, show 552 * 3 ^ 1 + 1 = 1657 from rfl] using q552⟩
  · exact ⟨1, by simpa only [show 2 * 277 = 554 from rfl, show 554 * 3 ^ 1 + 1 = 1663 from rfl] using q554⟩
  · exact ⟨0, by simpa only [show 2 * 278 = 556 from rfl, show 556 * 3 ^ 0 + 1 = 557 from rfl] using q556⟩
  · exact ⟨2, by simpa only [show 2 * 279 = 558 from rfl, show 558 * 3 ^ 2 + 1 = 5023 from rfl] using q558⟩
  · exact ⟨3, by simpa only [show 2 * 280 = 560 from rfl, show 560 * 3 ^ 3 + 1 = 15121 from rfl] using q560⟩

private theorem block281 (n : ℕ) (hl : 281 ≤ n) (hu : n ≤ 300) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 281 = 562 from rfl, show 562 * 3 ^ 0 + 1 = 563 from rfl] using q562⟩
  · exact ⟨1, by simpa only [show 2 * 282 = 564 from rfl, show 564 * 3 ^ 1 + 1 = 1693 from rfl] using q564⟩
  · exact ⟨1, by simpa only [show 2 * 283 = 566 from rfl, show 566 * 3 ^ 1 + 1 = 1699 from rfl] using q566⟩
  · exact ⟨0, by simpa only [show 2 * 284 = 568 from rfl, show 568 * 3 ^ 0 + 1 = 569 from rfl] using q568⟩
  · exact ⟨0, by simpa only [show 2 * 285 = 570 from rfl, show 570 * 3 ^ 0 + 1 = 571 from rfl] using q570⟩
  · exact ⟨6, by simpa only [show 2 * 286 = 572 from rfl, show 572 * 3 ^ 6 + 1 = 416989 from rfl] using q572⟩
  · exact ⟨1, by simpa only [show 2 * 287 = 574 from rfl, show 574 * 3 ^ 1 + 1 = 1723 from rfl] using q574⟩
  · exact ⟨0, by simpa only [show 2 * 288 = 576 from rfl, show 576 * 3 ^ 0 + 1 = 577 from rfl] using q576⟩
  · exact ⟨3, by simpa only [show 2 * 289 = 578 from rfl, show 578 * 3 ^ 3 + 1 = 15607 from rfl] using q578⟩
  · exact ⟨1, by simpa only [show 2 * 290 = 580 from rfl, show 580 * 3 ^ 1 + 1 = 1741 from rfl] using q580⟩
  · exact ⟨1, by simpa only [show 2 * 291 = 582 from rfl, show 582 * 3 ^ 1 + 1 = 1747 from rfl] using q582⟩
  · exact ⟨1, by simpa only [show 2 * 292 = 584 from rfl, show 584 * 3 ^ 1 + 1 = 1753 from rfl] using q584⟩
  · exact ⟨0, by simpa only [show 2 * 293 = 586 from rfl, show 586 * 3 ^ 0 + 1 = 587 from rfl] using q586⟩
  · exact ⟨3, by simpa only [show 2 * 294 = 588 from rfl, show 588 * 3 ^ 3 + 1 = 15877 from rfl] using q588⟩
  · exact ⟨4, by simpa only [show 2 * 295 = 590 from rfl, show 590 * 3 ^ 4 + 1 = 47791 from rfl] using q590⟩
  · exact ⟨0, by simpa only [show 2 * 296 = 592 from rfl, show 592 * 3 ^ 0 + 1 = 593 from rfl] using q592⟩
  · exact ⟨1, by simpa only [show 2 * 297 = 594 from rfl, show 594 * 3 ^ 1 + 1 = 1783 from rfl] using q594⟩
  · exact ⟨1, by simpa only [show 2 * 298 = 596 from rfl, show 596 * 3 ^ 1 + 1 = 1789 from rfl] using q596⟩
  · exact ⟨0, by simpa only [show 2 * 299 = 598 from rfl, show 598 * 3 ^ 0 + 1 = 599 from rfl] using q598⟩
  · exact ⟨0, by simpa only [show 2 * 300 = 600 from rfl, show 600 * 3 ^ 0 + 1 = 601 from rfl] using q600⟩

private theorem block301 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 320) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨2, by simpa only [show 2 * 301 = 602 from rfl, show 602 * 3 ^ 2 + 1 = 5419 from rfl] using q602⟩
  · exact ⟨2, by simpa only [show 2 * 302 = 604 from rfl, show 604 * 3 ^ 2 + 1 = 5437 from rfl] using q604⟩
  · exact ⟨0, by simpa only [show 2 * 303 = 606 from rfl, show 606 * 3 ^ 0 + 1 = 607 from rfl] using q606⟩
  · exact ⟨3, by simpa only [show 2 * 304 = 608 from rfl, show 608 * 3 ^ 3 + 1 = 16417 from rfl] using q608⟩
  · exact ⟨1, by simpa only [show 2 * 305 = 610 from rfl, show 610 * 3 ^ 1 + 1 = 1831 from rfl] using q610⟩
  · exact ⟨0, by simpa only [show 2 * 306 = 612 from rfl, show 612 * 3 ^ 0 + 1 = 613 from rfl] using q612⟩
  · exact ⟨2, by simpa only [show 2 * 307 = 614 from rfl, show 614 * 3 ^ 2 + 1 = 5527 from rfl] using q614⟩
  · exact ⟨0, by simpa only [show 2 * 308 = 616 from rfl, show 616 * 3 ^ 0 + 1 = 617 from rfl] using q616⟩
  · exact ⟨0, by simpa only [show 2 * 309 = 618 from rfl, show 618 * 3 ^ 0 + 1 = 619 from rfl] using q618⟩
  · exact ⟨1, by simpa only [show 2 * 310 = 620 from rfl, show 620 * 3 ^ 1 + 1 = 1861 from rfl] using q620⟩
  · exact ⟨1, by simpa only [show 2 * 311 = 622 from rfl, show 622 * 3 ^ 1 + 1 = 1867 from rfl] using q622⟩
  · exact ⟨1, by simpa only [show 2 * 312 = 624 from rfl, show 624 * 3 ^ 1 + 1 = 1873 from rfl] using q624⟩
  · exact ⟨1, by simpa only [show 2 * 313 = 626 from rfl, show 626 * 3 ^ 1 + 1 = 1879 from rfl] using q626⟩
  · exact ⟨2, by simpa only [show 2 * 314 = 628 from rfl, show 628 * 3 ^ 2 + 1 = 5653 from rfl] using q628⟩
  · exact ⟨0, by simpa only [show 2 * 315 = 630 from rfl, show 630 * 3 ^ 0 + 1 = 631 from rfl] using q630⟩
  · exact ⟨2, by simpa only [show 2 * 316 = 632 from rfl, show 632 * 3 ^ 2 + 1 = 5689 from rfl] using q632⟩
  · exact ⟨9, by simpa only [show 2 * 317 = 634 from rfl, show 634 * 3 ^ 9 + 1 = 12479023 from rfl] using q634⟩
  · exact ⟨4, by simpa only [show 2 * 318 = 636 from rfl, show 636 * 3 ^ 4 + 1 = 51517 from rfl] using q636⟩
  · exact ⟨2, by simpa only [show 2 * 319 = 638 from rfl, show 638 * 3 ^ 2 + 1 = 5743 from rfl] using q638⟩
  · exact ⟨0, by simpa only [show 2 * 320 = 640 from rfl, show 640 * 3 ^ 0 + 1 = 641 from rfl] using q640⟩

private theorem block321 (n : ℕ) (hl : 321 ≤ n) (hu : n ≤ 340) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 321 = 642 from rfl, show 642 * 3 ^ 0 + 1 = 643 from rfl] using q642⟩
  · exact ⟨1, by simpa only [show 2 * 322 = 644 from rfl, show 644 * 3 ^ 1 + 1 = 1933 from rfl] using q644⟩
  · exact ⟨0, by simpa only [show 2 * 323 = 646 from rfl, show 646 * 3 ^ 0 + 1 = 647 from rfl] using q646⟩
  · exact ⟨3, by simpa only [show 2 * 324 = 648 from rfl, show 648 * 3 ^ 3 + 1 = 17497 from rfl] using q648⟩
  · exact ⟨1, by simpa only [show 2 * 325 = 650 from rfl, show 650 * 3 ^ 1 + 1 = 1951 from rfl] using q650⟩
  · exact ⟨0, by simpa only [show 2 * 326 = 652 from rfl, show 652 * 3 ^ 0 + 1 = 653 from rfl] using q652⟩
  · exact ⟨3, by simpa only [show 2 * 327 = 654 from rfl, show 654 * 3 ^ 3 + 1 = 17659 from rfl] using q654⟩
  · exact ⟨3, by simpa only [show 2 * 328 = 656 from rfl, show 656 * 3 ^ 3 + 1 = 17713 from rfl] using q656⟩
  · exact ⟨0, by simpa only [show 2 * 329 = 658 from rfl, show 658 * 3 ^ 0 + 1 = 659 from rfl] using q658⟩
  · exact ⟨0, by simpa only [show 2 * 330 = 660 from rfl, show 660 * 3 ^ 0 + 1 = 661 from rfl] using q660⟩
  · exact ⟨1, by simpa only [show 2 * 331 = 662 from rfl, show 662 * 3 ^ 1 + 1 = 1987 from rfl] using q662⟩
  · exact ⟨1, by simpa only [show 2 * 332 = 664 from rfl, show 664 * 3 ^ 1 + 1 = 1993 from rfl] using q664⟩
  · exact ⟨1, by simpa only [show 2 * 333 = 666 from rfl, show 666 * 3 ^ 1 + 1 = 1999 from rfl] using q666⟩
  · exact ⟨22, by simpa only [show 2 * 334 = 668 from rfl, show 668 * 3 ^ 22 + 1 = 20962547818813 from rfl] using q668⟩
  · exact ⟨1, by simpa only [show 2 * 335 = 670 from rfl, show 670 * 3 ^ 1 + 1 = 2011 from rfl] using q670⟩
  · exact ⟨0, by simpa only [show 2 * 336 = 672 from rfl, show 672 * 3 ^ 0 + 1 = 673 from rfl] using q672⟩
  · exact ⟨2, by simpa only [show 2 * 337 = 674 from rfl, show 674 * 3 ^ 2 + 1 = 6067 from rfl] using q674⟩
  · exact ⟨0, by simpa only [show 2 * 338 = 676 from rfl, show 676 * 3 ^ 0 + 1 = 677 from rfl] using q676⟩
  · exact ⟨3, by simpa only [show 2 * 339 = 678 from rfl, show 678 * 3 ^ 3 + 1 = 18307 from rfl] using q678⟩
  · exact ⟨2, by simpa only [show 2 * 340 = 680 from rfl, show 680 * 3 ^ 2 + 1 = 6121 from rfl] using q680⟩

private theorem block341 (n : ℕ) (hl : 341 ≤ n) (hu : n ≤ 360) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 341 = 682 from rfl, show 682 * 3 ^ 0 + 1 = 683 from rfl] using q682⟩
  · exact ⟨1, by simpa only [show 2 * 342 = 684 from rfl, show 684 * 3 ^ 1 + 1 = 2053 from rfl] using q684⟩
  · exact ⟨3, by simpa only [show 2 * 343 = 686 from rfl, show 686 * 3 ^ 3 + 1 = 18523 from rfl] using q686⟩
  · exact ⟨10, by simpa only [show 2 * 344 = 688 from rfl, show 688 * 3 ^ 10 + 1 = 40625713 from rfl] using q688⟩
  · exact ⟨0, by simpa only [show 2 * 345 = 690 from rfl, show 690 * 3 ^ 0 + 1 = 691 from rfl] using q690⟩
  · exact ⟨2, by simpa only [show 2 * 346 = 692 from rfl, show 692 * 3 ^ 2 + 1 = 6229 from rfl] using q692⟩
  · exact ⟨1, by simpa only [show 2 * 347 = 694 from rfl, show 694 * 3 ^ 1 + 1 = 2083 from rfl] using q694⟩
  · exact ⟨1, by simpa only [show 2 * 348 = 696 from rfl, show 696 * 3 ^ 1 + 1 = 2089 from rfl] using q696⟩
  · exact ⟨15, by simpa only [show 2 * 349 = 698 from rfl, show 698 * 3 ^ 15 + 1 = 10015537087 from rfl] using q698⟩
  · exact ⟨0, by simpa only [show 2 * 350 = 700 from rfl, show 700 * 3 ^ 0 + 1 = 701 from rfl] using q700⟩
  · exact ⟨9, by simpa only [show 2 * 351 = 702 from rfl, show 702 * 3 ^ 9 + 1 = 13817467 from rfl] using q702⟩
  · exact ⟨1, by simpa only [show 2 * 352 = 704 from rfl, show 704 * 3 ^ 1 + 1 = 2113 from rfl] using q704⟩
  · exact ⟨5, by simpa only [show 2 * 353 = 706 from rfl, show 706 * 3 ^ 5 + 1 = 171559 from rfl] using q706⟩
  · exact ⟨0, by simpa only [show 2 * 354 = 708 from rfl, show 708 * 3 ^ 0 + 1 = 709 from rfl] using q708⟩
  · exact ⟨1, by simpa only [show 2 * 355 = 710 from rfl, show 710 * 3 ^ 1 + 1 = 2131 from rfl] using q710⟩
  · exact ⟨1, by simpa only [show 2 * 356 = 712 from rfl, show 712 * 3 ^ 1 + 1 = 2137 from rfl] using q712⟩
  · exact ⟨1, by simpa only [show 2 * 357 = 714 from rfl, show 714 * 3 ^ 1 + 1 = 2143 from rfl] using q714⟩
  · exact ⟨3, by simpa only [show 2 * 358 = 716 from rfl, show 716 * 3 ^ 3 + 1 = 19333 from rfl] using q716⟩
  · exact ⟨0, by simpa only [show 2 * 359 = 718 from rfl, show 718 * 3 ^ 0 + 1 = 719 from rfl] using q718⟩
  · exact ⟨1, by simpa only [show 2 * 360 = 720 from rfl, show 720 * 3 ^ 1 + 1 = 2161 from rfl] using q720⟩

private theorem block361 (n : ℕ) (hl : 361 ≤ n) (hu : n ≤ 380) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨5, by simpa only [show 2 * 361 = 722 from rfl, show 722 * 3 ^ 5 + 1 = 175447 from rfl] using q722⟩
  · exact ⟨13, by simpa only [show 2 * 362 = 724 from rfl, show 724 * 3 ^ 13 + 1 = 1154289853 from rfl] using q724⟩
  · exact ⟨0, by simpa only [show 2 * 363 = 726 from rfl, show 726 * 3 ^ 0 + 1 = 727 from rfl] using q726⟩
  · exact ⟨2, by simpa only [show 2 * 364 = 728 from rfl, show 728 * 3 ^ 2 + 1 = 6553 from rfl] using q728⟩
  · exact ⟨2, by simpa only [show 2 * 365 = 730 from rfl, show 730 * 3 ^ 2 + 1 = 6571 from rfl] using q730⟩
  · exact ⟨0, by simpa only [show 2 * 366 = 732 from rfl, show 732 * 3 ^ 0 + 1 = 733 from rfl] using q732⟩
  · exact ⟨1, by simpa only [show 2 * 367 = 734 from rfl, show 734 * 3 ^ 1 + 1 = 2203 from rfl] using q734⟩
  · exact ⟨4, by simpa only [show 2 * 368 = 736 from rfl, show 736 * 3 ^ 4 + 1 = 59617 from rfl] using q736⟩
  · exact ⟨0, by simpa only [show 2 * 369 = 738 from rfl, show 738 * 3 ^ 0 + 1 = 739 from rfl] using q738⟩
  · exact ⟨1, by simpa only [show 2 * 370 = 740 from rfl, show 740 * 3 ^ 1 + 1 = 2221 from rfl] using q740⟩
  · exact ⟨0, by simpa only [show 2 * 371 = 742 from rfl, show 742 * 3 ^ 0 + 1 = 743 from rfl] using q742⟩
  · exact ⟨3, by simpa only [show 2 * 372 = 744 from rfl, show 744 * 3 ^ 3 + 1 = 20089 from rfl] using q744⟩
  · exact ⟨1, by simpa only [show 2 * 373 = 746 from rfl, show 746 * 3 ^ 1 + 1 = 2239 from rfl] using q746⟩
  · exact ⟨2, by simpa only [show 2 * 374 = 748 from rfl, show 748 * 3 ^ 2 + 1 = 6733 from rfl] using q748⟩
  · exact ⟨0, by simpa only [show 2 * 375 = 750 from rfl, show 750 * 3 ^ 0 + 1 = 751 from rfl] using q750⟩
  · exact ⟨4, by simpa only [show 2 * 376 = 752 from rfl, show 752 * 3 ^ 4 + 1 = 60913 from rfl] using q752⟩
  · exact ⟨3, by simpa only [show 2 * 377 = 754 from rfl, show 754 * 3 ^ 3 + 1 = 20359 from rfl] using q754⟩
  · exact ⟨0, by simpa only [show 2 * 378 = 756 from rfl, show 756 * 3 ^ 0 + 1 = 757 from rfl] using q756⟩
  · exact ⟨2, by simpa only [show 2 * 379 = 758 from rfl, show 758 * 3 ^ 2 + 1 = 6823 from rfl] using q758⟩
  · exact ⟨0, by simpa only [show 2 * 380 = 760 from rfl, show 760 * 3 ^ 0 + 1 = 761 from rfl] using q760⟩

private theorem block381 (n : ℕ) (hl : 381 ≤ n) (hu : n ≤ 400) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 381 = 762 from rfl, show 762 * 3 ^ 1 + 1 = 2287 from rfl] using q762⟩
  · exact ⟨1, by simpa only [show 2 * 382 = 764 from rfl, show 764 * 3 ^ 1 + 1 = 2293 from rfl] using q764⟩
  · exact ⟨4, by simpa only [show 2 * 383 = 766 from rfl, show 766 * 3 ^ 4 + 1 = 62047 from rfl] using q766⟩
  · exact ⟨0, by simpa only [show 2 * 384 = 768 from rfl, show 768 * 3 ^ 0 + 1 = 769 from rfl] using q768⟩
  · exact ⟨1, by simpa only [show 2 * 385 = 770 from rfl, show 770 * 3 ^ 1 + 1 = 2311 from rfl] using q770⟩
  · exact ⟨0, by simpa only [show 2 * 386 = 772 from rfl, show 772 * 3 ^ 0 + 1 = 773 from rfl] using q772⟩
  · exact ⟨2, by simpa only [show 2 * 387 = 774 from rfl, show 774 * 3 ^ 2 + 1 = 6967 from rfl] using q774⟩
  · exact ⟨11, by simpa only [show 2 * 388 = 776 from rfl, show 776 * 3 ^ 11 + 1 = 137466073 from rfl] using q776⟩
  · exact ⟨7, by simpa only [show 2 * 389 = 778 from rfl, show 778 * 3 ^ 7 + 1 = 1701487 from rfl] using q778⟩
  · exact ⟨1, by simpa only [show 2 * 390 = 780 from rfl, show 780 * 3 ^ 1 + 1 = 2341 from rfl] using q780⟩
  · exact ⟨1, by simpa only [show 2 * 391 = 782 from rfl, show 782 * 3 ^ 1 + 1 = 2347 from rfl] using q782⟩
  · exact ⟨2, by simpa only [show 2 * 392 = 784 from rfl, show 784 * 3 ^ 2 + 1 = 7057 from rfl] using q784⟩
  · exact ⟨0, by simpa only [show 2 * 393 = 786 from rfl, show 786 * 3 ^ 0 + 1 = 787 from rfl] using q786⟩
  · exact ⟨3, by simpa only [show 2 * 394 = 788 from rfl, show 788 * 3 ^ 3 + 1 = 21277 from rfl] using q788⟩
  · exact ⟨1, by simpa only [show 2 * 395 = 790 from rfl, show 790 * 3 ^ 1 + 1 = 2371 from rfl] using q790⟩
  · exact ⟨1, by simpa only [show 2 * 396 = 792 from rfl, show 792 * 3 ^ 1 + 1 = 2377 from rfl] using q792⟩
  · exact ⟨1, by simpa only [show 2 * 397 = 794 from rfl, show 794 * 3 ^ 1 + 1 = 2383 from rfl] using q794⟩
  · exact ⟨0, by simpa only [show 2 * 398 = 796 from rfl, show 796 * 3 ^ 0 + 1 = 797 from rfl] using q796⟩
  · exact ⟨6, by simpa only [show 2 * 399 = 798 from rfl, show 798 * 3 ^ 6 + 1 = 581743 from rfl] using q798⟩
  · exact ⟨3, by simpa only [show 2 * 400 = 800 from rfl, show 800 * 3 ^ 3 + 1 = 21601 from rfl] using q800⟩

private theorem block401 (n : ℕ) (hl : 401 ≤ n) (hu : n ≤ 420) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨2, by simpa only [show 2 * 401 = 802 from rfl, show 802 * 3 ^ 2 + 1 = 7219 from rfl] using q802⟩
  · exact ⟨2, by simpa only [show 2 * 402 = 804 from rfl, show 804 * 3 ^ 2 + 1 = 7237 from rfl] using q804⟩
  · exact ⟨4, by simpa only [show 2 * 403 = 806 from rfl, show 806 * 3 ^ 4 + 1 = 65287 from rfl] using q806⟩
  · exact ⟨0, by simpa only [show 2 * 404 = 808 from rfl, show 808 * 3 ^ 0 + 1 = 809 from rfl] using q808⟩
  · exact ⟨0, by simpa only [show 2 * 405 = 810 from rfl, show 810 * 3 ^ 0 + 1 = 811 from rfl] using q810⟩
  · exact ⟨1, by simpa only [show 2 * 406 = 812 from rfl, show 812 * 3 ^ 1 + 1 = 2437 from rfl] using q812⟩
  · exact ⟨5, by simpa only [show 2 * 407 = 814 from rfl, show 814 * 3 ^ 5 + 1 = 197803 from rfl] using q814⟩
  · exact ⟨12, by simpa only [show 2 * 408 = 816 from rfl, show 816 * 3 ^ 12 + 1 = 433655857 from rfl] using q816⟩
  · exact ⟨14, by simpa only [show 2 * 409 = 818 from rfl, show 818 * 3 ^ 14 + 1 = 3912468643 from rfl] using q818⟩
  · exact ⟨0, by simpa only [show 2 * 410 = 820 from rfl, show 820 * 3 ^ 0 + 1 = 821 from rfl] using q820⟩
  · exact ⟨0, by simpa only [show 2 * 411 = 822 from rfl, show 822 * 3 ^ 0 + 1 = 823 from rfl] using q822⟩
  · exact ⟨1, by simpa only [show 2 * 412 = 824 from rfl, show 824 * 3 ^ 1 + 1 = 2473 from rfl] using q824⟩
  · exact ⟨0, by simpa only [show 2 * 413 = 826 from rfl, show 826 * 3 ^ 0 + 1 = 827 from rfl] using q826⟩
  · exact ⟨0, by simpa only [show 2 * 414 = 828 from rfl, show 828 * 3 ^ 0 + 1 = 829 from rfl] using q828⟩
  · exact ⟨4, by simpa only [show 2 * 415 = 830 from rfl, show 830 * 3 ^ 4 + 1 = 67231 from rfl] using q830⟩
  · exact ⟨2, by simpa only [show 2 * 416 = 832 from rfl, show 832 * 3 ^ 2 + 1 = 7489 from rfl] using q832⟩
  · exact ⟨1, by simpa only [show 2 * 417 = 834 from rfl, show 834 * 3 ^ 1 + 1 = 2503 from rfl] using q834⟩
  · exact ⟨3, by simpa only [show 2 * 418 = 836 from rfl, show 836 * 3 ^ 3 + 1 = 22573 from rfl] using q836⟩
  · exact ⟨0, by simpa only [show 2 * 419 = 838 from rfl, show 838 * 3 ^ 0 + 1 = 839 from rfl] using q838⟩
  · exact ⟨1, by simpa only [show 2 * 420 = 840 from rfl, show 840 * 3 ^ 1 + 1 = 2521 from rfl] using q840⟩

private theorem block421 (n : ℕ) (hl : 421 ≤ n) (hu : n ≤ 440) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨18, by simpa only [show 2 * 421 = 842 from rfl, show 842 * 3 ^ 18 + 1 = 326208051739 from rfl] using q842⟩
  · exact ⟨7, by simpa only [show 2 * 422 = 844 from rfl, show 844 * 3 ^ 7 + 1 = 1845829 from rfl] using q844⟩
  · exact ⟨1, by simpa only [show 2 * 423 = 846 from rfl, show 846 * 3 ^ 1 + 1 = 2539 from rfl] using q846⟩
  · exact ⟨8, by simpa only [show 2 * 424 = 848 from rfl, show 848 * 3 ^ 8 + 1 = 5563729 from rfl] using q848⟩
  · exact ⟨1, by simpa only [show 2 * 425 = 850 from rfl, show 850 * 3 ^ 1 + 1 = 2551 from rfl] using q850⟩
  · exact ⟨0, by simpa only [show 2 * 426 = 852 from rfl, show 852 * 3 ^ 0 + 1 = 853 from rfl] using q852⟩
  · exact ⟨2, by simpa only [show 2 * 427 = 854 from rfl, show 854 * 3 ^ 2 + 1 = 7687 from rfl] using q854⟩
  · exact ⟨0, by simpa only [show 2 * 428 = 856 from rfl, show 856 * 3 ^ 0 + 1 = 857 from rfl] using q856⟩
  · exact ⟨0, by simpa only [show 2 * 429 = 858 from rfl, show 858 * 3 ^ 0 + 1 = 859 from rfl] using q858⟩
  · exact ⟨2, by simpa only [show 2 * 430 = 860 from rfl, show 860 * 3 ^ 2 + 1 = 7741 from rfl] using q860⟩
  · exact ⟨0, by simpa only [show 2 * 431 = 862 from rfl, show 862 * 3 ^ 0 + 1 = 863 from rfl] using q862⟩
  · exact ⟨1, by simpa only [show 2 * 432 = 864 from rfl, show 864 * 3 ^ 1 + 1 = 2593 from rfl] using q864⟩
  · exact ⟨17, by simpa only [show 2 * 433 = 866 from rfl, show 866 * 3 ^ 17 + 1 = 111835381159 from rfl] using q866⟩
  · exact ⟨4, by simpa only [show 2 * 434 = 868 from rfl, show 868 * 3 ^ 4 + 1 = 70309 from rfl] using q868⟩
  · exact ⟨14, by simpa only [show 2 * 435 = 870 from rfl, show 870 * 3 ^ 14 + 1 = 4161183031 from rfl] using q870⟩
  · exact ⟨1, by simpa only [show 2 * 436 = 872 from rfl, show 872 * 3 ^ 1 + 1 = 2617 from rfl] using q872⟩
  · exact ⟨2, by simpa only [show 2 * 437 = 874 from rfl, show 874 * 3 ^ 2 + 1 = 7867 from rfl] using q874⟩
  · exact ⟨0, by simpa only [show 2 * 438 = 876 from rfl, show 876 * 3 ^ 0 + 1 = 877 from rfl] using q876⟩
  · exact ⟨4, by simpa only [show 2 * 439 = 878 from rfl, show 878 * 3 ^ 4 + 1 = 71119 from rfl] using q878⟩
  · exact ⟨0, by simpa only [show 2 * 440 = 880 from rfl, show 880 * 3 ^ 0 + 1 = 881 from rfl] using q880⟩

private theorem block441 (n : ℕ) (hl : 441 ≤ n) (hu : n ≤ 460) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨0, by simpa only [show 2 * 441 = 882 from rfl, show 882 * 3 ^ 0 + 1 = 883 from rfl] using q882⟩
  · exact ⟨3, by simpa only [show 2 * 442 = 884 from rfl, show 884 * 3 ^ 3 + 1 = 23869 from rfl] using q884⟩
  · exact ⟨0, by simpa only [show 2 * 443 = 886 from rfl, show 886 * 3 ^ 0 + 1 = 887 from rfl] using q886⟩
  · exact ⟨2, by simpa only [show 2 * 444 = 888 from rfl, show 888 * 3 ^ 2 + 1 = 7993 from rfl] using q888⟩
  · exact ⟨1, by simpa only [show 2 * 445 = 890 from rfl, show 890 * 3 ^ 1 + 1 = 2671 from rfl] using q890⟩
  · exact ⟨1, by simpa only [show 2 * 446 = 892 from rfl, show 892 * 3 ^ 1 + 1 = 2677 from rfl] using q892⟩
  · exact ⟨1, by simpa only [show 2 * 447 = 894 from rfl, show 894 * 3 ^ 1 + 1 = 2683 from rfl] using q894⟩
  · exact ⟨1, by simpa only [show 2 * 448 = 896 from rfl, show 896 * 3 ^ 1 + 1 = 2689 from rfl] using q896⟩
  · exact ⟨3, by simpa only [show 2 * 449 = 898 from rfl, show 898 * 3 ^ 3 + 1 = 24247 from rfl] using q898⟩
  · exact ⟨2, by simpa only [show 2 * 450 = 900 from rfl, show 900 * 3 ^ 2 + 1 = 8101 from rfl] using q900⟩
  · exact ⟨1, by simpa only [show 2 * 451 = 902 from rfl, show 902 * 3 ^ 1 + 1 = 2707 from rfl] using q902⟩
  · exact ⟨1, by simpa only [show 2 * 452 = 904 from rfl, show 904 * 3 ^ 1 + 1 = 2713 from rfl] using q904⟩
  · exact ⟨0, by simpa only [show 2 * 453 = 906 from rfl, show 906 * 3 ^ 0 + 1 = 907 from rfl] using q906⟩
  · exact ⟨3, by simpa only [show 2 * 454 = 908 from rfl, show 908 * 3 ^ 3 + 1 = 24517 from rfl] using q908⟩
  · exact ⟨0, by simpa only [show 2 * 455 = 910 from rfl, show 910 * 3 ^ 0 + 1 = 911 from rfl] using q910⟩
  · exact ⟨2, by simpa only [show 2 * 456 = 912 from rfl, show 912 * 3 ^ 2 + 1 = 8209 from rfl] using q912⟩
  · exact ⟨27, by simpa only [show 2 * 457 = 914 from rfl, show 914 * 3 ^ 27 + 1 = 6969796101278119 from rfl] using q914⟩
  · exact ⟨1, by simpa only [show 2 * 458 = 916 from rfl, show 916 * 3 ^ 1 + 1 = 2749 from rfl] using q916⟩
  · exact ⟨0, by simpa only [show 2 * 459 = 918 from rfl, show 918 * 3 ^ 0 + 1 = 919 from rfl] using q918⟩
  · exact ⟨3, by simpa only [show 2 * 460 = 920 from rfl, show 920 * 3 ^ 3 + 1 = 24841 from rfl] using q920⟩

private theorem block461 (n : ℕ) (hl : 461 ≤ n) (hu : n ≤ 480) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 461 = 922 from rfl, show 922 * 3 ^ 1 + 1 = 2767 from rfl] using q922⟩
  · exact ⟨2, by simpa only [show 2 * 462 = 924 from rfl, show 924 * 3 ^ 2 + 1 = 8317 from rfl] using q924⟩
  · exact ⟨51, by simpa only [show 2 * 463 = 926 from rfl, show 926 * 3 ^ 51 + 1 = 1994320609807966491603751723 from rfl] using q926⟩
  · exact ⟨0, by simpa only [show 2 * 464 = 928 from rfl, show 928 * 3 ^ 0 + 1 = 929 from rfl] using q928⟩
  · exact ⟨1, by simpa only [show 2 * 465 = 930 from rfl, show 930 * 3 ^ 1 + 1 = 2791 from rfl] using q930⟩
  · exact ⟨1, by simpa only [show 2 * 466 = 932 from rfl, show 932 * 3 ^ 1 + 1 = 2797 from rfl] using q932⟩
  · exact ⟨1, by simpa only [show 2 * 467 = 934 from rfl, show 934 * 3 ^ 1 + 1 = 2803 from rfl] using q934⟩
  · exact ⟨0, by simpa only [show 2 * 468 = 936 from rfl, show 936 * 3 ^ 0 + 1 = 937 from rfl] using q936⟩
  · exact ⟨2, by simpa only [show 2 * 469 = 938 from rfl, show 938 * 3 ^ 2 + 1 = 8443 from rfl] using q938⟩
  · exact ⟨0, by simpa only [show 2 * 470 = 940 from rfl, show 940 * 3 ^ 0 + 1 = 941 from rfl] using q940⟩
  · exact ⟨4, by simpa only [show 2 * 471 = 942 from rfl, show 942 * 3 ^ 4 + 1 = 76303 from rfl] using q942⟩
  · exact ⟨1, by simpa only [show 2 * 472 = 944 from rfl, show 944 * 3 ^ 1 + 1 = 2833 from rfl] using q944⟩
  · exact ⟨0, by simpa only [show 2 * 473 = 946 from rfl, show 946 * 3 ^ 0 + 1 = 947 from rfl] using q946⟩
  · exact ⟨7, by simpa only [show 2 * 474 = 948 from rfl, show 948 * 3 ^ 7 + 1 = 2073277 from rfl] using q948⟩
  · exact ⟨1, by simpa only [show 2 * 475 = 950 from rfl, show 950 * 3 ^ 1 + 1 = 2851 from rfl] using q950⟩
  · exact ⟨0, by simpa only [show 2 * 476 = 952 from rfl, show 952 * 3 ^ 0 + 1 = 953 from rfl] using q952⟩
  · exact ⟨3, by simpa only [show 2 * 477 = 954 from rfl, show 954 * 3 ^ 3 + 1 = 25759 from rfl] using q954⟩
  · exact ⟨32, by simpa only [show 2 * 478 = 956 from rfl, show 956 * 3 ^ 32 + 1 = 1771487300542359997 from rfl] using q956⟩
  · exact ⟨2, by simpa only [show 2 * 479 = 958 from rfl, show 958 * 3 ^ 2 + 1 = 8623 from rfl] using q958⟩
  · exact ⟨2, by simpa only [show 2 * 480 = 960 from rfl, show 960 * 3 ^ 2 + 1 = 8641 from rfl] using q960⟩

private theorem block481 (n : ℕ) (hl : 481 ≤ n) (hu : n ≤ 499) : ∃ m : ℕ, (2*n*3^m+1).Prime := by
  interval_cases n
  · exact ⟨1, by simpa only [show 2 * 481 = 962 from rfl, show 962 * 3 ^ 1 + 1 = 2887 from rfl] using q962⟩
  · exact ⟨2, by simpa only [show 2 * 482 = 964 from rfl, show 964 * 3 ^ 2 + 1 = 8677 from rfl] using q964⟩
  · exact ⟨0, by simpa only [show 2 * 483 = 966 from rfl, show 966 * 3 ^ 0 + 1 = 967 from rfl] using q966⟩
  · exact ⟨2, by simpa only [show 2 * 484 = 968 from rfl, show 968 * 3 ^ 2 + 1 = 8713 from rfl] using q968⟩
  · exact ⟨0, by simpa only [show 2 * 485 = 970 from rfl, show 970 * 3 ^ 0 + 1 = 971 from rfl] using q970⟩
  · exact ⟨1, by simpa only [show 2 * 486 = 972 from rfl, show 972 * 3 ^ 1 + 1 = 2917 from rfl] using q972⟩
  · exact ⟨10, by simpa only [show 2 * 487 = 974 from rfl, show 974 * 3 ^ 10 + 1 = 57513727 from rfl] using q974⟩
  · exact ⟨0, by simpa only [show 2 * 488 = 976 from rfl, show 976 * 3 ^ 0 + 1 = 977 from rfl] using q976⟩
  · exact ⟨2, by simpa only [show 2 * 489 = 978 from rfl, show 978 * 3 ^ 2 + 1 = 8803 from rfl] using q978⟩
  · exact ⟨2, by simpa only [show 2 * 490 = 980 from rfl, show 980 * 3 ^ 2 + 1 = 8821 from rfl] using q980⟩
  · exact ⟨0, by simpa only [show 2 * 491 = 982 from rfl, show 982 * 3 ^ 0 + 1 = 983 from rfl] using q982⟩
  · exact ⟨1, by simpa only [show 2 * 492 = 984 from rfl, show 984 * 3 ^ 1 + 1 = 2953 from rfl] using q984⟩
  · exact ⟨4, by simpa only [show 2 * 493 = 986 from rfl, show 986 * 3 ^ 4 + 1 = 79867 from rfl] using q986⟩
  · exact ⟨2, by simpa only [show 2 * 494 = 988 from rfl, show 988 * 3 ^ 2 + 1 = 8893 from rfl] using q988⟩
  · exact ⟨0, by simpa only [show 2 * 495 = 990 from rfl, show 990 * 3 ^ 0 + 1 = 991 from rfl] using q990⟩
  · exact ⟨2, by simpa only [show 2 * 496 = 992 from rfl, show 992 * 3 ^ 2 + 1 = 8929 from rfl] using q992⟩
  · exact ⟨3, by simpa only [show 2 * 497 = 994 from rfl, show 994 * 3 ^ 3 + 1 = 26839 from rfl] using q994⟩
  · exact ⟨0, by simpa only [show 2 * 498 = 996 from rfl, show 996 * 3 ^ 0 + 1 = 997 from rfl] using q996⟩
  · exact ⟨3, by simpa only [show 2 * 499 = 998 from rfl, show 998 * 3 ^ 3 + 1 = 26947 from rfl] using q998⟩

theorem OMA.solution : OMA.R_oeis_a291438_R1.H1 := by
  intro k hk he hu
  obtain ⟨n, hn⟩ := he
  have h : ∃ m : ℕ, (2*n*3^m+1).Prime := by
    by_cases h20 : n ≤ 20
    · exact block1 n (by omega) h20
    by_cases h40 : n ≤ 40
    · exact block21 n (by omega) h40
    by_cases h60 : n ≤ 60
    · exact block41 n (by omega) h60
    by_cases h80 : n ≤ 80
    · exact block61 n (by omega) h80
    by_cases h100 : n ≤ 100
    · exact block81 n (by omega) h100
    by_cases h120 : n ≤ 120
    · exact block101 n (by omega) h120
    by_cases h140 : n ≤ 140
    · exact block121 n (by omega) h140
    by_cases h160 : n ≤ 160
    · exact block141 n (by omega) h160
    by_cases h180 : n ≤ 180
    · exact block161 n (by omega) h180
    by_cases h200 : n ≤ 200
    · exact block181 n (by omega) h200
    by_cases h220 : n ≤ 220
    · exact block201 n (by omega) h220
    by_cases h240 : n ≤ 240
    · exact block221 n (by omega) h240
    by_cases h260 : n ≤ 260
    · exact block241 n (by omega) h260
    by_cases h280 : n ≤ 280
    · exact block261 n (by omega) h280
    by_cases h300 : n ≤ 300
    · exact block281 n (by omega) h300
    by_cases h320 : n ≤ 320
    · exact block301 n (by omega) h320
    by_cases h340 : n ≤ 340
    · exact block321 n (by omega) h340
    by_cases h360 : n ≤ 360
    · exact block341 n (by omega) h360
    by_cases h380 : n ≤ 380
    · exact block361 n (by omega) h380
    by_cases h400 : n ≤ 400
    · exact block381 n (by omega) h400
    by_cases h420 : n ≤ 420
    · exact block401 n (by omega) h420
    by_cases h440 : n ≤ 440
    · exact block421 n (by omega) h440
    by_cases h460 : n ≤ 460
    · exact block441 n (by omega) h460
    by_cases h480 : n ≤ 480
    · exact block461 n (by omega) h480
    by_cases h499 : n ≤ 499
    · exact block481 n (by omega) h499
    · omega
  simpa only [hn, two_mul] using h
