import OMAReductions.R_Erdos935_erdos_935_parts_iii_R2

/-!
For a fixed cutoff, consider triples in which every prime divisor above
the cutoff occurs to at least the second power in the term it divides.
H1 is the remaining Diophantine finiteness problem. H2 is elementary:
a prime larger than the interval length divides at most one term, and
if its exponent there is one, the powerful part omits it.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R2_H2_R1

def H1 : Prop :=
  ∀ K : ℕ, Set.Finite {n : ℕ | ∀ a ∈ Finset.Icc n (n + 2),
    ∀ p : ℕ, Nat.Prime p → K < p → p ∣ a → p ^ 2 ∣ a}

def H2 : Prop :=
  ∀ n ℓ a p : ℕ, 0 < n → a ∈ Finset.Icc n (n + ℓ) →
    Nat.Prime p → ℓ < p → p ∣ a → ¬ p ^ 2 ∣ a →
    p * Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ∣
      ∏ m ∈ Finset.Icc n (n + ℓ), m

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R2.H2 := by
  intro hfin hdiv ℓ hℓ M
  let K := max ℓ (M * 2 ^ (ℓ + 1))
  obtain ⟨b, hb⟩ := (hfin K).bddAbove
  refine ⟨max (b + 1) ℓ, ?_⟩
  intro n hn
  have hnℓ : ℓ ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : 0 < n := by omega
  have hex : ¬ (∀ a ∈ Finset.Icc n (n + 2),
      ∀ p : ℕ, Nat.Prime p → K < p → p ∣ a → p ^ 2 ∣ a) := by
    intro h
    have : n ≤ b := hb (show n ∈ {x : ℕ | ∀ a ∈ Finset.Icc x (x + 2),
      ∀ p : ℕ, Nat.Prime p → K < p → p ∣ a → p ^ 2 ∣ a} from h)
    omega
  push Not at hex
  obtain ⟨a, ha, p, hp, hK, hd, hs⟩ := hex
  have ha' : a ∈ Finset.Icc n (n + ℓ) := by
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  let S := Finset.Icc n (n + ℓ)
  have hpos : 0 < ∏ m ∈ S, m :=
    Finset.prod_pos fun m hm => hn0.trans_le (Finset.mem_Icc.mp hm).1
  have hdvd := hdiv n ℓ a p hn0 ha' hp ((le_max_left _ _).trans_lt hK) hd hs
  have hc : S.card = ℓ + 1 := by
    unfold S
    rw [Nat.card_Icc]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ (ℓ + 1) by positivity)
  calc
    _ = (M * 2 ^ (ℓ + 1)) * Erdos367.B 2 (∏ m ∈ S, m) := by
      unfold S
      ring
    _ ≤ p * Erdos367.B 2 (∏ m ∈ S, m) :=
      Nat.mul_le_mul_right _ ((le_max_right _ _).trans hK.le)
    _ ≤ ∏ m ∈ S, m := Nat.le_of_dvd hpos hdvd
    _ ≤ ∏ _m ∈ S, 2 * n := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro m hm
      have := (Finset.mem_Icc.mp hm).2
      omega
    _ = _ := by rw [Finset.prod_const, hc, mul_pow]

end OMA.R_Erdos935_erdos_935_parts_iii_R2_H2_R1
