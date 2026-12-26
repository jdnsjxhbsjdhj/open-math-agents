import OMAReductions.R_mo_492388_R1_H2_R1
import Mathlib

/-! Coherent ranks settle all sets below the cardinal aleph omega. The other hypothesis keeps the
large sets that have no coherent ranks and no countable cover by easier sets. -/

-- Credit: @bigdegenenergy
-- The game and the shifted finite union follow Clontz and Dow.

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1

private def WinsOn (S : Set ℝ) : Prop :=
  ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ S) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))

private def CoherentOn (T : Set ℝ) : Prop :=
  ∃ f : Set ℝ → ℝ → ℕ,
    (∀ A : Set ℝ, A.Countable → A ⊆ T → ∀ k : ℕ, {x | x ∈ A ∧ f A x ≤ k}.Finite) ∧
    ∀ A B : Set ℝ, A.Countable → B.Countable → A ⊆ T → B ⊆ T →
      {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite

theorem winsOn_of_coherentOn {T : Set ℝ} (h : CoherentOn T) : WinsOn T := by
  classical
  obtain ⟨f, hs, ha⟩ := h
  let F (n : ℕ) (A B : Set ℝ) : Finset ℝ :=
    if hA : A.Countable ∧ A ⊆ T then
      if hB : B.Countable ∧ B ⊆ T then
        ((hs A hA.1 hA.2 n).union (ha A B hA.1 hB.1 hA.2 hB.2)).toFinset
      else ∅
    else ∅
  refine ⟨F, ?_⟩
  intro A hc hT x hx
  have key (n : ℕ) (h : f (A n) x ≤ n ∨ f (A n) x ≠ f (A (n + 1)) x) :
      x ∈ F n (A n) (A (n + 1)) := by
    simp only [F, dif_pos (And.intro (hc n) (hT n)),
      dif_pos (And.intro (hc (n + 1)) (hT (n + 1))), Finite.mem_toFinset]
    rcases h with h | h
    · exact Or.inl ⟨hx n, h⟩
    · exact Or.inr ⟨hx n, hx (n + 1), h⟩
  by_cases h : ∃ n, f (A n) x ≠ f (A (n + 1)) x
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, key n (Or.inr hn)⟩
  · have he (n : ℕ) : f (A n) x = f (A 0) x := by
      induction n with
      | zero => rfl
      | succ n ih => exact (not_ne_iff.mp fun hh => h ⟨n, hh⟩).symm.trans ih
    exact ⟨f (A 0) x, key _ (Or.inl (he _).le)⟩

theorem winsOn_of_countableCover {T : Set ℝ} (S : ℕ → Set ℝ)
    (hcover : T ⊆ ⋃ i, S i) (hlocal : ∀ i, WinsOn (S i)) : WinsOn T := by
  classical
  choose F hF using hlocal
  refine ⟨fun n A B => (Finset.range (n + 1)).biUnion
    (fun i => F i (n - i) (A ∩ S i) (B ∩ S i)), ?_⟩
  intro A hc hA x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (hA 0 (hx 0)))
  obtain ⟨m, hm⟩ := hF i (fun n => A (n + i) ∩ S i)
    (fun n => (hc (n + i)).mono inter_subset_left)
    (fun _ => inter_subset_right) x (fun n => ⟨hx (n + i), hi⟩)
  refine ⟨m + i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩⟩
  have hsub : m + i - i = m := by omega
  have hadd : m + i + 1 = m + 1 + i := by omega
  simpa only [hsub, hadd] using hm

/-- Every set of reals of size below aleph omega has coherent finite-to-one ranks. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ T : Set ℝ, Cardinal.mk T ≤ Cardinal.aleph n →
    ∃ f : Set ℝ → ℝ → ℕ,
      (∀ A : Set ℝ, A.Countable → A ⊆ T → ∀ k : ℕ, {x | x ∈ A ∧ f A x ≤ k}.Finite) ∧
      ∀ A B : Set ℝ, A.Countable → B.Countable → A ⊆ T → B ⊆ T →
        {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite

/-- The game on a set above aleph omega, of uncountable cofinality, without coherent ranks,
that is not a countable union of sets where the second player wins. -/
def H2 : Prop :=
  let Win (S : Set ℝ) : Prop :=
    ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
      ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ S) →
        ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))
  ∀ T : Set ℝ, Cardinal.aleph Ordinal.omega0 < Cardinal.mk T →
    Cardinal.aleph0 < (Cardinal.mk T).ord.cof →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U) →
    (¬ ∃ f : Set ℝ → ℝ → ℕ,
      (∀ A : Set ℝ, A.Countable → A ⊆ T → ∀ k : ℕ, {x | x ∈ A ∧ f A x ≤ k}.Finite) ∧
      ∀ A B : Set ℝ, A.Countable → B.Countable → A ⊆ T → B ⊆ T →
        {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite) →
    (∀ S : ℕ → Set ℝ, (∀ i, Win (S i)) → ¬ T ⊆ ⋃ i, S i) →
    Win T

theorem wins (h1 : H1) (h2 : H2) (T : Set ℝ)
    (hcof : Cardinal.aleph0 < (Cardinal.mk T).ord.cof)
    (hsm : ∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → WinsOn U) : WinsOn T := by
  by_cases hco : CoherentOn T
  · exact winsOn_of_coherentOn hco
  by_cases hcv : ∃ S : ℕ → Set ℝ, (∀ i, WinsOn (S i)) ∧ T ⊆ ⋃ i, S i
  · obtain ⟨S, hS, hT⟩ := hcv
    exact winsOn_of_countableCover S hT hS
  rcases lt_trichotomy (Cardinal.mk T) (Cardinal.aleph Ordinal.omega0) with hlt | heq | hgt
  · exfalso
    have hex : ∃ n : ℕ, Cardinal.mk T ≤ Cardinal.aleph n := by
      by_contra hn
      push Not at hn
      apply hlt.not_ge
      rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
      apply ciSup_le'
      rintro ⟨a, ha⟩
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
      exact (hn n).le
    obtain ⟨n, hn⟩ := hex
    exact hco (h1 n T hn)
  · exfalso
    rw [heq, Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0,
      Ordinal.cof_omega0] at hcof
    exact lt_irrefl _ hcof
  · exact h2 T hgt hcof hsm hco (fun S hS hT => hcv ⟨S, hS, hT⟩)

theorem main : H1 → H2 → OMA.R_mo_492388_R1_H2_R1.H1 := by
  intro h1 h2 _
  intro Win T hcof hsm hbad
  exact absurd (wins h1 h2 T hcof hsm) hbad

end OMA.R_mo_492388_R1_H2_R1_H1_R1
