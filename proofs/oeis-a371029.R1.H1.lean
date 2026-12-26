import OMAReductions.R_oeis_a371029_R1

-- Proof of oeis-a371029.R1.H1: for every M in [6, 49], the single witness m = 81
-- gives k = 14349150 and twin primes 14349149, 14349151 via Lucas/Pratt.
private lemma binaryPower (p f a e : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b ^ j % p)
      (fun _ recur b j =>
        if j = 0 then 1 % p
        else if j % 2 = 0 then recur (b * b % p) (j / 2)
        else b * recur (b * b % p) (j / 2) % p) f a e = a ^ e % p := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    dsimp only
    split_ifs with zero even
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

private lemma listPrimeFactor {q : ℕ} (prime : q.Prime) (fs : List (ℕ × ℕ))
    (known : ∀ x ∈ fs, x.1.Prime)
    (divides : q ∣ (fs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left | right
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq prime
        (known z (by simp))).mp (prime.dvd_of_dvd_pow left)⟩
    · obtain ⟨w, hw, he⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) right
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

private theorem pratt (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (prod : (fs.map fun x => x.1 ^ x.2).prod = p - 1)
    (known : ∀ x ∈ fs, x.1.Prime)
    (checked :
      let power := fun e : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b ^ j % p)
          (fun _ recur b j => if j = 0 then 1 % p
            else if j % 2 = 0 then recur (b * b % p) (j / 2)
            else b * recur (b * b % p) (j / 2) % p) (e.log2 + 1) a e
      power (p - 1) = 1 ∧ fs.all (fun x => decide (power ((p - 1) / x.1) ≠ 1)) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have one : a ^ (p - 1) % p = 1 := (binaryPower p ((p - 1).log2 + 1) a (p - 1)).symm.trans checked.1
    have castOne : ((a ^ (p - 1) : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, one, Nat.cast_one]
    simpa only [Nat.cast_pow] using castOne
  · intro q hq hd
    obtain ⟨x, hx, rfl⟩ := listPrimeFactor hq fs known (prod.symm ▸ hd)
    intro bad
    have one : a ^ ((p - 1) / x.1) % p = 1 % p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa only [Nat.cast_pow, Nat.cast_one] using bad
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at one
    exact (of_decide_eq_true (List.all_eq_true.mp checked.2 x hx))
      ((binaryPower p (((p - 1) / x.1).log2 + 1) a ((p - 1) / x.1)).trans one)

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_1289 : Nat.Prime 1289 := by norm_num

set_option maxRecDepth 16384 in
private theorem prime_14349149 : Nat.Prime 14349149 :=
  pratt 14349149 3 [(2, 2), (11, 2), (23, 1), (1289, 1)] (by norm_num) (by norm_num) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_23
    · exact prime_1289) (by decide +kernel)

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_1181 : Nat.Prime 1181 := by norm_num

set_option maxRecDepth 16384 in
private theorem prime_14349151 : Nat.Prime 14349151 :=
  pratt 14349151 3 [(2, 1), (3, 5), (5, 2), (1181, 1)] (by norm_num) (by norm_num) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1181) (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a371029_R1.H1 := by
  intro M _ hM
  refine ⟨81, by omega, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [show 27 * 81 ^ 3 + 3 * 81 - 1 = 14349149 by norm_num]; exact prime_14349149
  · rw [show 27 * 81 ^ 3 + 3 * 81 + 1 = 14349151 by norm_num]; exact prime_14349151
