import OMAReductions.R_Erdos891_erdos_891_R1
import Mathlib

open Nat Filter Finset
open scoped ArithmeticFunction.omega

theorem OMA.solution : OMA.R_Erdos891_erdos_891_R1.H1 := by
  intro hcore k hk
  have hmono : StrictMono (fun i : ℕ => i.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime
  have hset_eq : (Finset.Icc 1 ((k - 1).nth Nat.Prime)).filter Nat.Prime =
      (Finset.range k).image (fun i => i.nth Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpP⟩, hp⟩
      have hnth := Nat.nth_count hp
      have := hmono.le_iff_le.1 (hnth ▸ hpP : (Nat.count Nat.Prime p).nth Nat.Prime ≤ _)
      exact ⟨_, by omega, hnth⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨(Nat.prime_nth_prime i).one_le, hmono.monotone (by omega)⟩, Nat.prime_nth_prime i⟩
  obtain ⟨N, hN⟩ := hcore k _ hk (Nat.prime_nth_prime _)
    (by rw [hset_eq, Finset.card_image_of_injective _ hmono.injective, Finset.card_range])
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨j, hj, hcard_pf⟩ := hN n hn
  rw [hset_eq, Finset.prod_image (fun a _ b _ hab => hmono.injective hab)] at hj
  refine ⟨n + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right n j, Nat.add_lt_add_left hj n⟩, ?_⟩
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  exact hcard_pf
