import OMAReductions.R_Erdos124_erdos124_ne_zero_R1

namespace OMA.R_Erdos124_erdos124_ne_zero_R1_H2_R1

/-!
Separate modular coverage from growth of the sumset. For modular coverage,
take a common late exponent L at which each power sequence modulo m is
periodic. The values d^L still have gcd one, and each can be used arbitrarily
often modulo m by choosing distinct later exponents. Extra copies in batches
of m allow the size threshold to be met.

The growth question only asks for one translation preserving the tail.
It makes no demands on which residue classes occur there.
-/

/-- Every residue has arbitrarily large representatives, without a weight bound. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → D.gcd id = 1 →
    ∀ m : ℕ, 0 < m → ∀ B r : ℕ, ∃ f : ℕ → Finset ℕ,
      B ≤ ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) ∧
      (∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j)) % m = r % m

/-- Eventual closure under a single positive translation. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ D : Finset ℕ, 2 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ m B : ℕ, 0 < m ∧ ∀ f : ℕ → Finset ℕ,
      B ≤ ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) →
      ∃ g : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ g d, d ^ j) =
        (∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j)) + m

theorem main : H1 → H2 → OMA.R_Erdos124_erdos124_ne_zero_R1.H2 := by
  intro hmod hstep k hk D hc hd hw hg
  obtain ⟨m, B, hm, step⟩ := hstep k hk D hc hd hw hg
  choose F hB hF using hmod k D hd hg m hm B
  let a : ℕ → ℕ := fun r => ∑ d ∈ D, d ^ k * (∑ j ∈ F r d, d ^ j)
  refine ⟨(Finset.range m).sup a, ?_⟩
  intro n hn
  let r := n % m
  have ha : a r ≤ n :=
    le_trans (Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.mod_lt n hm))) hn
  have he : a r % m = n % m := (hF r).trans (Nat.mod_mod n m)
  have hdiv : m ∣ n - a r := by
    apply Nat.dvd_of_mod_eq_zero
    have ht := Nat.mod_add_div n m
    have hu := Nat.mod_add_div (a r) m
    rw [he] at hu
    have eq : n - a r = m * (n / m - a r / m) := by
      rw [Nat.mul_sub]
      omega
    rw [eq, Nat.mul_mod_right]
  obtain ⟨t, ht⟩ := hdiv
  have hn' : n = a r + m * t := by omega
  suffices hall : ∀ i : ℕ, ∃ f : ℕ → Finset ℕ,
      ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = a r + m * i by
    exact (hall t).imp fun _ hf => hf.trans hn'.symm
  intro i
  induction i with
  | zero => exact ⟨F r, by simp [a]⟩
  | succ i ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg'⟩ := step f (by rw [hf]; exact le_trans (hB r) (Nat.le_add_right _ _))
    exact ⟨g, by rw [hg', hf, Nat.mul_succ, Nat.add_assoc]⟩

end OMA.R_Erdos124_erdos124_ne_zero_R1_H2_R1
