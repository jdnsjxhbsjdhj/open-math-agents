import Mathlib

/-!
# Termination of the Sarkisov program by the Sarkisov degree: which chain conditions are needed

Source: https://mathoverflow.net/questions/321409
Credit: @Kay0k1

The post asks whether the termination of the Sarkisov program with the original invariants (μ, λ, e) of Corti follows from the recent
results on boundedness and chain conditions.  Each link makes the degree smaller for the lexicographic order.  main isolates the
exact numerical statements which are needed, and proves that bounded index and bounded length give the one for μ.

Conventions.  μ is the quasi-effective threshold: K + (1/μ) H is numerically trivial on the fibres.  So if C is a curve in a fibre,
then H·C = μ (-K·C).  λ = 1/c, where c is the canonical threshold of the pair.  e is a natural number.  DCC means that there is no
infinite strictly decreasing sequence, and ACC that there is no infinite strictly increasing one.
1. Suppose that μ takes values in S and that for given μ the invariant λ takes values in Λ(μ).  Then there is no infinite sequence with
   decreasing degree if and only if DCC holds for the set of μ in S with Λ(μ) nonempty, and for Λ(μ) for each μ in S.
2. Let r and N be fixed.  If -K·C and H·C are in (1/r) Z and 0 < -K·C ≤ N, then all values of μ are in (1/M) Z for one integer M.  So
   μ takes only finitely many values below each bound, and DCC holds.
3. The bound for r is needed: for each N ≥ 1 the set of μ for all r together does not satisfy DCC.
4. For a set T of positive numbers, ACC for T is equivalent to DCC for the inverses.
5. So the program terminates if index and length are bounded and the canonical thresholds which occur satisfy ACC.
-/

namespace OMA.S_mo_321409

/-- There is no infinite strictly decreasing sequence in S. -/
def DCC (S : Set ℝ) : Prop := ¬ ∃ f : ℕ → ℝ, StrictAnti f ∧ ∀ n, f n ∈ S

/-- There is no infinite strictly increasing sequence in S. -/
def ACC (S : Set ℝ) : Prop := ¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ S

/-- The Sarkisov degree (μ, λ, e). -/
structure Degree where
  mu : ℝ
  lam : ℝ
  e : ℕ

/-- The lexicographic order on Sarkisov degrees. -/
def Degree.Less (x y : Degree) : Prop :=
  x.mu < y.mu ∨ (x.mu = y.mu ∧ (x.lam < y.lam ∨ (x.lam = y.lam ∧ x.e < y.e)))

/-- An infinite sequence of links with decreasing degree, where μ is in S and λ is in Λ(μ). -/
def InfiniteProgram (S : Set ℝ) (Lam : ℝ → Set ℝ) (x : ℕ → Degree) : Prop :=
  ∀ n, (x n).mu ∈ S ∧ (x n).lam ∈ Lam (x n).mu ∧ (x (n + 1)).Less (x n)

/-- The quasi-effective thresholds for index r and length N: kc is -K·C and hc is H·C. -/
def thresholds (r N : ℕ) : Set ℝ :=
  {μ | ∃ kc hc : ℝ, 0 < kc ∧ kc ≤ N ∧ (∃ a : ℤ, r * kc = a) ∧ (∃ b : ℤ, r * hc = b) ∧ 0 ≤ hc ∧ hc = μ * kc}

theorem main :
    (∀ (S : Set ℝ) (Lam : ℝ → Set ℝ),
      (¬ ∃ x, InfiniteProgram S Lam x) ↔ (DCC {μ | μ ∈ S ∧ (Lam μ).Nonempty} ∧ ∀ μ ∈ S, DCC (Lam μ))) ∧
    (∀ r N : ℕ, 0 < r →
      (∃ M : ℕ, 0 < M ∧ ∀ μ ∈ thresholds r N, ∃ n : ℕ, μ = n / M) ∧
      (∀ b : ℝ, {μ | μ ∈ thresholds r N ∧ μ ≤ b}.Finite) ∧ DCC (thresholds r N)) ∧
    (∀ N : ℕ, 1 ≤ N → ¬ DCC {μ | ∃ r : ℕ, 0 < r ∧ μ ∈ thresholds r N}) ∧
    (∀ T : Set ℝ, (∀ c ∈ T, 0 < c) → (ACC T ↔ DCC {l | ∃ c ∈ T, l = 1 / c})) ∧
    (∀ (r N : ℕ) (T : Set ℝ), 0 < r → (∀ c ∈ T, 0 < c) → ACC T →
      ¬ ∃ x, InfiniteProgram (thresholds r N) (fun _ => {l | ∃ c ∈ T, l = 1 / c}) x) := by
  sorry

end OMA.S_mo_321409
