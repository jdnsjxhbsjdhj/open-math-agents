import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

namespace OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1_H2_R1

open Finset Filter

/-- Each step pays B either through its length or through a short-gap count. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → ∀ n B : ℕ,
    B * n ≤ a n + B * ∑ d ∈ range B, (∑ i ∈ range n, if a (i + 1) - a i = d then 1 else 0)

/-- Each fixed gap has vanishing relative frequency along dyadic prefixes. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a → ∀ d C : ℕ,
    ∀ᶠ k : ℕ in atTop, C * (∑ i ∈ range (2 ^ k), if a (i + 1) - a i = d then 1 else 0) ≤ 2 ^ k

lemma counting : H1 := by
  intro a ha n B
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, mul_add, mul_one]
    have hn : a n < a (n + 1) := ha (Nat.lt_succ_self n)
    by_cases h : a (n + 1) - a n < B
    · rw [sum_ite_eq_of_mem _ _ (fun _ => (1 : ℕ)) (mem_range.mpr h), mul_one]
      omega
    · omega

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H2 := by
  intro hcount hgap a ha M
  let B := 2 * M
  have hall : ∀ᶠ k : ℕ in atTop, ∀ d ∈ range B,
      (2 * B) * (∑ i ∈ range (2 ^ k), if a (i + 1) - a i = d then 1 else 0) ≤ 2 ^ k :=
    (eventually_all_finset (range B)).mpr fun d _ => hgap a ha d (2 * B)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hall
  refine ⟨K, fun k hk => ?_⟩
  have hs : (2 * B) * (∑ d ∈ range B, (∑ i ∈ range (2 ^ k), if a (i + 1) - a i = d then 1 else 0)) ≤ B * 2 ^ k := by
    rw [mul_sum]
    simpa using sum_le_sum (s := range B) (hK k hk)
  have hc := hcount a (OMA.R_Erdos342_erdos_342_parts_iii_R1.ulam_strictMono ha) (2 ^ k) B
  rw [mul_assoc] at hs
  have he : B * 2 ^ k = 2 * (M * 2 ^ k) := mul_assoc 2 M _
  omega

end OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1_H2_R1
