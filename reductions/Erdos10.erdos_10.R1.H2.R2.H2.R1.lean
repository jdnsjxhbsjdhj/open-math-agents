import OMAReductions.R_Erdos10_erdos_10_R1_H2_R2

namespace OMA.R_Erdos10_erdos_10_R1_H2_R2_H2_R1

/-- Binary carrying. When e is occupied, erase it and recurse at e + 1
on the smaller set. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ), ∃ T : Finset ℕ, T.card ≤ S.card + 1 ∧
    (∑ i ∈ T, 2 ^ i : ℕ) = (∑ i ∈ S, 2 ^ i) + 2 ^ e

/-- Allow a growing exceptional set in each pair of consecutive dyadic blocks. -/
def H2 : Prop :=
  ∃ D k : ℕ, ∀ d : ℕ, D ≤ d → ∃ E : Finset ℕ, E.card < d ∧
    ∀ m : ℕ, 2 ^ d ≤ m → m < 2 ^ (d + 2) → Odd m → m ∉ E →
      ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ k ∧ m = p + ∑ e ∈ S, 2 ^ e

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_R1_H2_R2.H2 := by
  rintro carry ⟨D, k, bound⟩
  refine ⟨2 ^ (D + 1), k + 1, ?_⟩
  intro n hn _ hodd
  have hl : D + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  let d := Nat.log 2 n - 1
  have hd : d + 1 = Nat.log 2 n := by omega
  have lo : 2 ^ d * 2 ≤ n := by
    rw [← pow_succ, hd]
    exact Nat.pow_log_le_self 2 (by omega)
  have hi : n < 2 ^ (d + 2) := by
    rw [show d + 2 = (Nat.log 2 n).succ by omega]
    exact Nat.lt_pow_succ_log_self (by decide) n
  obtain ⟨E, hE, good⟩ := bound d (by omega)
  let f := fun i : ℕ => n - 2 ^ (i + 1)
  have small (i : ℕ) (hi' : i ∈ Finset.range d) : 2 ^ (i + 1) ≤ 2 ^ d :=
    Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi')
  -- If every translate were exceptional, E would contain d distinct elements.
  obtain ⟨i, hi', out⟩ : ∃ i ∈ Finset.range d, f i ∉ E := by
    by_contra! hall
    have inj : Set.InjOn f (↑(Finset.range d) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := small a ha
      have hb' := small b hb
      dsimp [f] at hab
      have eq : (2 : ℕ) ^ (a + 1) = 2 ^ (b + 1) := by omega
      exact Nat.succ.inj ((pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective eq)
    have hc := Finset.card_le_card_of_injOn (s := Finset.range d) (t := E) f
      (fun i hi' => hall i hi') inj
    rw [Finset.card_range] at hc
    omega
  have hs := small i hi'
  have hm : 2 ^ d ≤ f i := by unfold f; omega
  have heq : n = f i + 2 ^ (i + 1) := by unfold f; omega
  have ho : Odd (f i) := by
    rw [Nat.odd_iff] at hodd ⊢
    rw [pow_succ] at heq
    omega
  obtain ⟨p, hp, S, hS, hrep⟩ := good (f i) hm (lt_of_le_of_lt (Nat.sub_le _ _) hi) ho out
  obtain ⟨T, hT, hsum⟩ := carry S (i + 1)
  refine ⟨p, hp, T, by omega, ?_⟩
  rw [hsum, ← add_assoc, ← hrep, ← heq]

end OMA.R_Erdos10_erdos_10_R1_H2_R2_H2_R1
