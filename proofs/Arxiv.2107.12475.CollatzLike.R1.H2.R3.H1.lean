import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3

-- Step Arxiv.2107.12475.CollatzLike.R1.H2.R3.H1: hypothesis H1 of reduction Arxiv.2107.12475.CollatzLike.R1.H2.R3
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 8 < n → n ≤ 100000 →     n % 162 ∈ ({0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) →     2 ∈ Nat.digits 3 (2 ^ n)

namespace OMA.Leaf_CollatzLike_R1_H2_R3_H1

/-- Some ternary digit among the lowest 28 of `2 ^ n` equals 2. -/
def ok (n : ℕ) : Bool :=
  (List.range 28).any (fun i => 2 ^ n % 3 ^ 28 / 3 ^ i % 3 == 2)

/-- The sixteen residues modulo 162. -/
def res : List ℕ := [0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150]

/-- `loop N` checks every `n = 162 * q + r` with `q < N`, `r ∈ res` and `8 < n`. -/
def loop : ℕ → Bool
  | 0 => true
  | q + 1 => (res.all fun r => decide (162 * q + r ≤ 8) || ok (162 * q + r)) && loop q

theorem loop_spec : ∀ N : ℕ, loop N = true → ∀ q < N, ∀ r ∈ res, 8 < 162 * q + r →
    ok (162 * q + r) = true := by
  intro N
  induction N with
  | zero => intro _ q hq; omega
  | succ N ih =>
    intro h q hq r hr h8
    simp only [loop, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
    · exact ih h.2 q hq r hr h8
    · subst hq
      rcases h.1 r hr with h1 | h1
      · omega
      · exact h1

theorem loop_618 : loop 618 = true := by decide +kernel

end OMA.Leaf_CollatzLike_R1_H2_R3_H1

open OMA.Leaf_CollatzLike_R1_H2_R3_H1 in
theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3.H1 := by
  intro n h8 hn hr
  have hres : n % 162 ∈ res := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [res, List.mem_cons, List.mem_nil_iff, or_false]
    exact hr
  have hq : n / 162 < 618 := by omega
  have hn' : n = 162 * (n / 162) + n % 162 := (Nat.div_add_mod n 162).symm
  have hok := loop_spec 618 loop_618 (n / 162) hq (n % 162) hres (by omega)
  rw [← hn'] at hok
  simp only [ok, List.any_eq_true, List.mem_range, beq_iff_eq] at hok
  obtain ⟨i, hi, hd⟩ := hok
  apply OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3.digitTwo (i := i)
  rw [OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3.digitModPow _ 28 i hi]
  exact hd
