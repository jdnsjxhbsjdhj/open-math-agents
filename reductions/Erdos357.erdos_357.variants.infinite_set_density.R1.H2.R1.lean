import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_density_R1

/-!
A bad index k gives a block of n = floor(k/2) increasing gaps in [n,3Mn].
The prefix sums on this block form a strictly convex integer sequence.
H1 is the elementary conversion to a Sidon condition. H2 is the remaining
finite extremal question, using only values at indices 0 through n.
-/

namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1_H2_R1

def H1 : Prop :=
  ∀ (A : ℕ → ℕ), StrictMono A →
    (∀ u v s t : ℕ, u < v → s < t →
      (∑ i ∈ Finset.Ico u v, A i) = (∑ i ∈ Finset.Ico s t, A i) →
      u = s ∧ v = t) →
    ∀ a b c d : ℕ, a < b → b ≤ c → c < d →
      (∑ i ∈ Finset.range a, A i) + (∑ i ∈ Finset.range d, A i) ≠
      (∑ i ∈ Finset.range b, A i) + (∑ i ∈ Finset.range c, A i)

def H2 : Prop :=
  ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : ℕ → ℕ, P 0 = 0 →
    (∀ i : ℕ, i < n → P i + n ≤ P (i+1) ∧ P (i+1) ≤ P i + C*n) →
    (∀ i : ℕ, i+1 < n → 2 * P (i+1) < P i + P (i+2)) →
    ∃ a b c d : ℕ, a < b ∧ b ≤ c ∧ c < d ∧ d ≤ n ∧
      P a + P d = P b + P c

theorem sidon : H1 := by
  intro A _ h a b c d hab hbc hcd he
  have h₁ := Finset.sum_range_add_sum_Ico A hab.le
  have h₂ := Finset.sum_range_add_sum_Ico A hcd.le
  have eq : (∑ i ∈ Finset.Ico a b, A i) = (∑ i ∈ Finset.Ico c d, A i) := by
    omega
  obtain ⟨rfl, rfl⟩ := h a b c d hab hcd eq
  omega

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1.H2 := by
  intro h₁ h₂ A mono _ distinct M
  obtain ⟨N, bound⟩ := h₂ (3*M)
  refine ⟨2*N+2, ?_⟩
  intro k hk
  by_contra! bad
  let n := k / 2
  have hn : N ≤ n := by omega
  have upper : A k ≤ 3*M*n := by
    calc
      A k ≤ M*k := bad.le
      _ ≤ M*(3*n) := Nat.mul_le_mul_left M (by omega)
      _ = _ := by ring
  let S := fun j : ℕ => ∑ i ∈ Finset.range j, A i
  let P := fun j : ℕ => S (n+j) - S n
  have shift (j : ℕ) : P j + S n = S (n+j) := by
    apply Nat.sub_add_cancel
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_right n j))
  have step (j : ℕ) : P (j+1) = P j + A (n+j) := by
    have hs : S (n+(j+1)) = S (n+j) + A (n+j) := Finset.sum_range_succ A (n+j)
    have := shift j
    have := shift (j+1)
    omega
  have gaps (i : ℕ) (hi : i < n) :
      P i + n ≤ P (i+1) ∧ P (i+1) ≤ P i + 3*M*n := by
    rw [step]
    have lo : n+i ≤ A (n+i) := mono.id_le _
    have up : A (n+i) ≤ A k := mono.monotone (by omega)
    omega
  have convex (i : ℕ) (_hi : i+1 < n) : 2 * P (i+1) < P i + P (i+2) := by
    have hlt : A (n+i) < A (n+(i+1)) := mono (by omega)
    rw [show i+2 = i+1+1 by rfl, step (i+1), step i]
    omega
  obtain ⟨a,b,c,d,hab,hbc,hcd,_,he⟩ := bound n hn P (by simp [P]) gaps convex
  apply h₁ A mono distinct (n+a) (n+b) (n+c) (n+d) (by omega) (by omega) (by omega)
  change S (n+a) + S (n+d) = S (n+b) + S (n+c)
  rw [← shift, ← shift, ← shift, ← shift]
  omega

end OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1_H2_R1
