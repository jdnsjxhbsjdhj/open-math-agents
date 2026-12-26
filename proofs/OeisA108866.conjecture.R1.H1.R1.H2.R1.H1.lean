import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1_H2_R1

-- Credit: @TurtlesMaster1

/-!
The hypothesis 3 ≤ v_p(H_{p-1}) is false for every prime 17 < p ≤ 300, so the implication holds.
H_{n} = (f n).1 / (f n).2 with (f n).2 = n!, and p does not divide (p-1)!, so the valuation is that
of the numerator. A finite check by decide shows that p^3 does not divide it.
-/

namespace OMA.Sol_OeisA108866_wolstenholme

def f : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => ((f n).1 * (n + 1) + (f n).2, (f n).2 * (n + 1))

/-- Forces the kernel to evaluate the argument before going on. -/
def force (x : Nat) (k : Nat → Nat) : Nat :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

lemma force_eq (x : Nat) (k : Nat → Nat) : force x k = k x := by
  cases x <;> rfl

def loop (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, a, _ => a
  | k + 1, i, a, b =>
      force ((a * i + b) % m) fun a' => force ((b * i) % m) fun b' => loop m k (i + 1) a' b'

lemma loop_eq (m : Nat) : ∀ k n : Nat,
    loop m k (n + 1) ((f n).1 % m) ((f n).2 % m) = (f (n + k)).1 % m := by
  intro k
  induction k with
  | zero =>
    intro n
    rfl
  | succ k ih =>
    intro n
    have h1 : ((f n).1 % m * (n + 1) + (f n).2 % m) % m = (f (n + 1)).1 % m :=
      ((Nat.mod_modEq (f n).1 m).mul_right (n + 1)).add (Nat.mod_modEq (f n).2 m)
    have h2 : ((f n).2 % m * (n + 1)) % m = (f (n + 1)).2 % m :=
      (Nat.mod_modEq (f n).2 m).mul_right (n + 1)
    have h3 : n + 1 + k = n + (k + 1) := by omega
    rw [loop, force_eq, force_eq, h1, h2, ih (n + 1), h3]

lemma den (n : Nat) : (f n).2 = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (f n).2 * (n + 1) = (n + 1).factorial
    rw [ih, Nat.factorial_succ, Nat.mul_comm]

lemma sum_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, 1 / ((i + 1 : ℕ) : ℚ)) = ((f n).1 : ℚ) / ((f n).2 : ℚ) := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    have h2 : ((f n).2 : ℚ) ≠ 0 := by
      rw [den]
      exact_mod_cast n.factorial_ne_zero
    have h3 : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ih]
    simp only [f]
    push_cast
    rw [div_add_div _ _ h2 h3, mul_one]

def smallFactor (p : Nat) : Bool :=
  [2, 3, 5, 7, 11, 13, 17].any (fun q => p % q == 0 && p != q)

def check (p : Nat) : Bool :=
  decide (p ≤ 17) || smallFactor p || (loop (p ^ 3) (p - 1) (0 + 1) (0 % p ^ 3) (1 % p ^ 3) != 0)

set_option maxRecDepth 20000 in
lemma all_check : (List.range 301).all check = true := by decide

end OMA.Sol_OeisA108866_wolstenholme

open OMA.Sol_OeisA108866_wolstenholme in
theorem OMA.solution : OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro p hp hpp h17 hv
  exfalso
  haveI : Fact p.Prime := ⟨hpp⟩
  have hc : check p = true :=
    List.all_eq_true.1 all_check p (List.mem_range.2 (by omega))
  have hsf : smallFactor p = false := by
    unfold smallFactor
    rw [List.any_eq_false]
    intro q hq
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_and]
    intro h hne
    rcases (Nat.dvd_prime hpp).1 (Nat.dvd_of_mod_eq_zero h) with h1 | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · exact hne h1.symm
  have h17' : decide (p ≤ 17) = false := decide_eq_false (by omega)
  unfold check at hc
  rw [hsf, h17', Bool.false_or, Bool.false_or, bne_iff_ne] at hc
  have hl : loop (p ^ 3) (p - 1) (0 + 1) (0 % p ^ 3) (1 % p ^ 3)
      = (f (0 + (p - 1))).1 % p ^ 3 := loop_eq (p ^ 3) (p - 1) 0
  rw [hl, Nat.zero_add] at hc
  have hA : (f (p - 1)).1 ≠ 0 := by
    intro h
    exact hc (by rw [h, Nat.zero_mod])
  have hB : (f (p - 1)).2 ≠ 0 := by
    rw [den]
    exact (p - 1).factorial_ne_zero
  have hBv : padicValNat p (f (p - 1)).2 = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    rw [den, hpp.dvd_factorial]
    omega
  have hAq : ((f (p - 1)).1 : ℚ) ≠ 0 := by exact_mod_cast hA
  have hBq : ((f (p - 1)).2 : ℚ) ≠ 0 := by exact_mod_cast hB
  rw [sum_eq, padicValRat.div hAq hBq, padicValRat.of_nat, padicValRat.of_nat, hBv] at hv
  have h3 : 3 ≤ padicValNat p (f (p - 1)).1 := by omega
  exact hc (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p h3).trans pow_padicValNat_dvd))
