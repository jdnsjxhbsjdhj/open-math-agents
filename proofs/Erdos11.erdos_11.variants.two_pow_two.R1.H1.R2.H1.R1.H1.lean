import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H1_R1

-- Step Erdos11.erdos_11.variants.two_pow_two.R1.H1.R2.H1.R1.H1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/r/136215 and https://arxiv.org/abs/2411.01964

/-!
Christian Hercher (arXiv:2411.01964) reports numerical verification of
the unrestricted one-power representation through 2^50. Here we give a
Lean certificate for the specific shifts 8, 16, 32 in the interval of
@walterreade's split (receipt 136215), immediately above the finite
range in @git-xuan's reduction. The two extra sieve assumptions are
unnecessary. With exponents starting at 3 the upper bound 5 is sharp.

For x < (B+1)^3 we only have to inspect B possible small square divisors
and B possible small cofactors. In x = p*p*c either p or c is small.
-/

namespace ThreeShifts

def scan (f : ℕ → Prop) [DecidablePred f] : ℕ → Bool :=
  Nat.rec true (fun i r => decide (f i) && r)

theorem scan_spec {f : ℕ → Prop} [DecidablePred f] {B i : ℕ}
    (h : scan f B = true) (hi : i < B) : f i := by
  induction B with
  | zero => omega
  | succ n ih =>
    change (decide (f n) && scan f n) = true at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : i = n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

def check (B x : ℕ) : Bool :=
  scan (fun i => ¬ (i + 2) * (i + 2) ∣ x) B &&
  scan (fun i => i + 1 ∣ x →
    let q := x / (i + 1)
    q.sqrt * q.sqrt ≠ q) B

theorem sound {B x : ℕ} (pos : 0 < x) (lt : x < (B + 1)^3)
    (h : check B x = true) : Squarefree x := by
  rw [Nat.squarefree_iff_prime_squarefree]
  unfold check at h
  rw [Bool.and_eq_true] at h
  intro p hp hd
  by_cases small : p ≤ B + 1
  · have two := hp.two_le
    apply scan_spec h.1 (show p - 2 < B by omega)
    simpa only [Nat.sub_add_cancel two] using hd
  obtain ⟨c, eq⟩ := hd
  have hc : 0 < c := by
    by_contra! hzero
    have : c = 0 := by omega
    simp [this] at eq
    omega
  have bound : c ≤ B := by
    by_contra! large
    have le : B + 1 ≤ p := by omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul le le) (show B + 1 ≤ c by omega)
    rw [eq, pow_succ, pow_two] at lt
    exact (not_lt_of_ge hmul) lt
  have hc' := scan_spec h.2 (show c - 1 < B by omega)
  simp only [Nat.sub_add_cancel hc] at hc'
  apply hc' ⟨p * p, eq.trans (Nat.mul_comm _ _)⟩
  rw [eq, Nat.mul_div_cancel _ hc, Nat.sqrt_eq]

theorem sharp : IsLeast {B : ℕ | ∀ n : ℕ, 1073741824 ≤ n → n ≤ 1073742824 →
    n % 8 = 1 → ∃ e : ℕ, 3 ≤ e ∧ e ≤ B ∧ Squarefree (n - 2^e)} 5 := by
  constructor
  · have table : ∀ a : Fin 25, ∀ i : Fin 5, let n := 1073741825 + 40 * a.val + 8 * i.val
        check 1024 (n - 8) ∨ check 1024 (n - 16) ∨ check 1024 (n - 32) := by
      intro a
      fin_cases a <;> decide +kernel
    intro n lo hi h
    have t := table ⟨(n - 1073741825) / 40, by omega⟩
      ⟨(n - 1073741825) % 40 / 8, by omega⟩
    dsimp only at t
    rw [show 1073741825 + 40 * ((n - 1073741825) / 40) +
        8 * ((n - 1073741825) % 40 / 8) = n by omega] at t
    rcases t with t | t | t
    · exact ⟨3, by decide, by decide, sound (by omega) (by omega) t⟩
    · exact ⟨4, by decide, by decide, sound (by omega) (by omega) t⟩
    · exact ⟨5, by decide, by decide, sound (by omega) (by omega) t⟩
  · intro b hb
    obtain ⟨e, he, eb, sf⟩ := hb 1073742433 (by decide) (by decide) (by decide)
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    by_contra! h
    rcases show e = 3 ∨ e = 4 by omega with rfl | rfl
    · exact sf 5 (by decide) (by decide)
    · exact sf 3 (by decide) (by decide)

end ThreeShifts

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R2_H1_R1.H1 := by
  intro n lo hi h _ _
  obtain ⟨e, he, eb, sf⟩ := ThreeShifts.sharp.1 n lo hi h
  refine ⟨n - 2^e, e, sf, (Nat.sub_add_cancel ?_).symm⟩
  interval_cases e <;> norm_num <;> omega
