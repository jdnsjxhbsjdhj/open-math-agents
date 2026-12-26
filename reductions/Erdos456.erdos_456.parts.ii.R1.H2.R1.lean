import OMAReductions.R_Erdos456_erdos_456_parts_ii_R1

namespace OMA.R_Erdos456_erdos_456_parts_ii_R1_H2_R1

open scoped Classical

private theorem cover (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ n : ℕ, P n → Q n ∨ R n) (N : ℕ) :
    Nat.count P N ≤ Nat.count Q N + Nat.count R N := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ]
    specialize h n
    split_ifs <;> first | omega | tauto

/-- Finite union bound for a family of predicates, by induction on B. -/
def H1 : Prop :=
  ∀ (P : ℕ → ℕ → Prop) [dec : ∀ j : ℕ, DecidablePred (P j)] (B N : ℕ),
    Nat.count (fun n => ∃ j < B, P j n) N ≤
      ∑ j ∈ Finset.range B, Nat.count (P j) N

/-- Averaged upper sieve estimate for the linear forms j*n+1.
The j=0 term vanishes. A bound of order B*N/log N suffices. -/
def H2 : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ C : ℕ, 1 ≤ C ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    D * (∑ j ∈ Finset.range (Nat.log 2 N / C),
      Nat.count (fun n => Nat.Prime (n * j + 1)) N) ≤ N

/-- Almost all n admit a totient multiple with input o(n log N).
This is the remaining small-witness problem, independent of the least prime. -/
def H3 : Prop :=
  ∀ C D : ℕ, 1 ≤ C → 1 ≤ D → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    D * Nat.count (fun n => ¬ ∃ a : ℕ, 0 < a ∧ n ∣ Nat.totient a ∧
      a ≤ n * (Nat.log 2 N / C)) N ≤ N

theorem main : H1 → H2 → H3 → OMA.R_Erdos456_erdos_456_parts_ii_R1.H2 := by
  intro union sieve small K D hK hD
  obtain ⟨C, hC, M, hM⟩ := sieve (2 * D) (by omega)
  obtain ⟨L, hL⟩ := small (K * C) (2 * D) (by exact Nat.mul_pos hK hC) (by omega)
  refine ⟨max M L, fun N hN => ?_⟩
  specialize hM N (le_of_max_le_left hN)
  specialize hL N (le_of_max_le_right hN)
  let B := Nat.log 2 N / C
  let P := fun j n : ℕ => Nat.Prime (n * j + 1)
  let R := fun n : ℕ => ¬ ∃ a : ℕ, 0 < a ∧ n ∣ Nat.totient a ∧
    a ≤ n * (Nat.log 2 N / (K * C))
  have bound : K * (Nat.log 2 N / (K * C)) ≤ B := by
    apply (Nat.le_div_iff_mul_le hC).mpr
    rw [mul_comm K, mul_assoc]
    exact Nat.div_mul_le_self _ _
  have incl : ∀ n : ℕ, Erdos456.p n < K * Erdos456.m n →
      (∃ j < B, P j n) ∨ R n := by
    intro n hn
    by_cases hr : R n
    · exact Or.inr hr
    left
    obtain ⟨a, ha, hd, hab⟩ := not_not.mp hr
    have hm : Erdos456.m n ≤ a := Nat.sInf_le ⟨ha, hd⟩
    have hp : Erdos456.p n < n * B := calc
      _ < K * Erdos456.m n := hn
      _ ≤ K * (n * (Nat.log 2 N / (K * C))) := Nat.mul_le_mul_left K (hm.trans hab)
      _ ≤ n * B := by rw [mul_left_comm]; exact Nat.mul_le_mul_left n bound
    have nz : n ≠ 0 := by intro e; simp [e] at hp
    obtain ⟨q, _, hq, he⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 0 nz (Nat.coprime_one_left n)
    obtain ⟨pr, eq⟩ : (Erdos456.p n).Prime ∧ Erdos456.p n ≡ 1 [MOD n] :=
      Nat.sInf_mem (s := {k : ℕ | k.Prime ∧ k ≡ 1 [MOD n]}) ⟨q, hq, he⟩
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pr.pos).mp eq.symm
    have e : n * j + 1 = Erdos456.p n := by have := pr.one_lt; omega
    refine ⟨j, Nat.lt_of_mul_lt_mul_left (a := n) ?_, ?_⟩
    · omega
    · unfold P
      rwa [e]
  have hc := cover _ _ _ incl N
  have hu := union (fun j n => Nat.Prime (n * j + 1)) B N
  have hu' := (Nat.mul_le_mul_left (2 * D) hu).trans hM
  have ht := Nat.mul_le_mul_left (2 * D) hc
  rw [Nat.mul_add] at ht
  have total := ht.trans (Nat.add_le_add hu' hL)
  rw [Nat.mul_assoc] at total
  omega

end OMA.R_Erdos456_erdos_456_parts_ii_R1_H2_R1
