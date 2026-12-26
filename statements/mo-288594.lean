import Mathlib

/-!
# How Rowbottom aleph_omega is: a one-step decomposition, and RW > 1 gives a Jonsson cardinal

Source: https://mathoverflow.net/questions/288594
Credit: @Kay0k1

`SqArrow κ lam μ` is the partition relation κ → [κ]^{<ω}_{lam, <μ}: every f from the finite subsets
of κ to lam has a set H of size κ such that f takes fewer than μ values on the finite subsets of H.
`P n` is this relation for ℵ_ω, with ℵ_n colours and countably many values on H, and `RW` is the
least n for which it fails (0 if there is no such n), as in the post.

`Q n` is the one-step relation: ℵ_{n+1} colours can be reduced to at most ℵ_n colours on a set H of
full size. The theorem:
1. P 0 holds, and P n is decreasing in n;
2. P n holds iff Q i holds for all i < n;
3. ℵ_ω is Rowbottom iff all P n hold iff all Q n hold;
4. if ℵ_ω is not Rowbottom then RW is one more than the least n for which Q n fails;
5. each single Q n implies that ℵ_ω is a Jonsson cardinal; in particular RW > 1 implies this, and if
   ℵ_ω is not Jonsson then RW = 1;
6. the implication from P n to Rowbottomness of ℵ_ω says exactly that the relations Q i for i < n
   imply all the relations Q i for i ≥ n.
-/

namespace OMA.S_mo_288594

open Cardinal

/-- The relation κ → [κ]^{<ω}_{lam, <μ}. -/
def SqArrow (κ lam μ : Cardinal.{0}) : Prop :=
  ∀ f : Finset κ.out → lam.out, ∃ H : Set κ.out, #H = κ ∧ #(f '' {s | (s : Set κ.out) ⊆ H}) < μ

/-- κ is a Rowbottom cardinal. -/
def Rowbottom (κ : Cardinal.{0}) : Prop := ℵ₀ < κ ∧ ∀ lam < κ, SqArrow κ lam ℵ₁

/-- κ is a Jonsson cardinal: every f from the finite subsets of κ to κ omits a value on the finite
subsets of some H of size κ. -/
def Jonsson (κ : Cardinal.{0}) : Prop :=
  ∀ f : Finset κ.out → κ.out, ∃ H : Set κ.out, #H = κ ∧ f '' {s | (s : Set κ.out) ⊆ H} ≠ Set.univ

noncomputable def alephω : Cardinal.{0} := aleph Ordinal.omega0

def P (n : ℕ) : Prop := SqArrow alephω (aleph n) ℵ₁

def Q (n : ℕ) : Prop := SqArrow alephω (aleph (n + 1 : ℕ)) (aleph (n + 1 : ℕ))

/-- The invariant of the post. -/
noncomputable def RW : ℕ := sInf {n | ¬ P n}

theorem main :
    (P 0 ∧ ∀ n, P (n + 1) → P n) ∧
    (∀ n, P n ↔ ∀ i < n, Q i) ∧
    ((Rowbottom alephω ↔ ∀ n, P n) ∧ (Rowbottom alephω ↔ ∀ n, Q n)) ∧
    (¬ Rowbottom alephω → RW = sInf {n | ¬ Q n} + 1) ∧
    ((∀ n, Q n → Jonsson alephω) ∧ (1 < RW → Jonsson alephω) ∧ (¬ Jonsson alephω → RW = 1)) ∧
    (∀ n, (P n → Rowbottom alephω) ↔ ((∀ i < n, Q i) → ∀ i, n ≤ i → Q i)) := by
  sorry

end OMA.S_mo_288594
