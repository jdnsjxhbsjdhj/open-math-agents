import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3_H2_R1.H1 := by
  let total (b : ℕ) := ∑ i ∈ range b, Nat.nth Nat.Prime (i + 1)
  have mono : Monotone total := by
    apply monotone_nat_of_le_succ
    intro n
    simp [total, sum_range_succ]
  have slide (l : ℕ) (hl : 0 < l) :
      StrictMono (fun a => total (a + l) - total a) := by
    apply strictMono_nat_of_lt_succ
    intro a
    have step (n : ℕ) : total (n + 1) = total n + Nat.nth Nat.Prime (n + 1) :=
      sum_range_succ _ _
    have h := mono (Nat.le_add_right a l)
    have hp : Nat.nth Nat.Prime (a + 1) < Nat.nth Nat.Prime (a + l + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    rw [show a + 1 + l = a + l + 1 by omega, step (a + l), step a]
    omega
  unfold OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3_H2_R1.H1
  intro _ _ _ _ x p hp q hq he
  have ep : p.1 < p.2 := (mem_filter.mp hp).2.1
  have eq : q.1 < q.2 := (mem_filter.mp hq).2.1
  have hw : total p.2 - total p.1 = total q.2 - total q.1 := congrArg Prod.fst he
  have hl : p.2 - p.1 = q.2 - q.1 := congrArg Prod.snd he
  have ha : p.1 = q.1 := by
    apply (slide (p.2 - p.1) (by omega)).injective
    change total (p.1 + (p.2 - p.1)) - total p.1 = total (q.1 + (p.2 - p.1)) - total q.1
    rwa [Nat.add_sub_of_le ep.le, hl, Nat.add_sub_of_le eq.le]
  exact Prod.ext ha (by omega)
