import OMAReductions.R_Erdos406_erdos_406_R1

namespace OMA.R_Erdos406_erdos_406_R1_H2_R1


def H1 : Prop := ∀ n : ℕ, Nat.digits 3 n ⊆ [0,1] →
  (Nat.digits 3 (2*n)).sum = 2 * (Nat.digits 3 n).sum

/- The expected scale for either digit sum is m log₃ 4.
The two one-sided estimates allow different exceptional initial segments. -/
def H2 : Prop := ∃ a : ℕ, ∀ m : ℕ, a ≤ m → 5*m < 6 * (Nat.digits 3 (4^m)).sum

def H3 : Prop := ∃ b : ℕ, ∀ m : ℕ, b ≤ m → 3 * (Nat.digits 3 (2*4^m)).sum ≤ 5*m

lemma carry_free : H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hg
    by_cases hn : n = 0
    · simp [hn]
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    rw [Nat.digits_def' (by decide : 1 < 3) hp] at hg
    have hd : n % 3 ∈ [0,1] := hg List.mem_cons_self
    simp at hd
    have ht : Nat.digits 3 (n/3) ⊆ [0,1] :=
      fun _ hx => hg (List.mem_cons_of_mem _ hx)
    have recEq := ih (n/3) (Nat.div_lt_self hp (by decide)) ht
    have eq : 2*n/3 = 2*(n/3) := by omega
    have rem : 2*n%3 = 2*(n%3) := by omega
    rw [Nat.digits_def' (by decide : 1 < 3) (show 0 < 2*n by omega),
        Nat.digits_def' (by decide : 1 < 3) hp, List.sum_cons, List.sum_cons,
        eq, rem, recEq, Nat.mul_add]

theorem main : H1 → H2 → H3 → OMA.R_Erdos406_erdos_406_R1.H2 := by
  rintro double ⟨a, lower⟩ ⟨b, upper⟩
  apply (Set.finite_Iic (a+b)).subset
  rintro m ⟨_, hg⟩
  change m ≤ a+b
  by_contra! h
  have lo := lower m (by omega)
  have hi := upper m (by omega)
  rw [double (4^m) hg] at hi
  omega

end OMA.R_Erdos406_erdos_406_R1_H2_R1
