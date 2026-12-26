import OMAStatements.S_mo_492771
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_492771 Relation

lemma step_symm {n : ℕ} {h g : HandleVec n} (s : CerfStep h g) : CerfStep g h := by
  cases s with
  | create _ k hk => exact CerfStep.cancel _ k hk
  | cancel _ k hk => exact CerfStep.create _ k hk
  | slide => exact CerfStep.slide _

lemma reach_symm {n : ℕ} {h g : HandleVec n} (s : ReflTransGen CerfStep h g) :
    ReflTransGen CerfStep g h := by
  induction s with
  | refl => exact ReflTransGen.refl
  | tail _ s ih => exact ReflTransGen.head (step_symm s) ih

lemma chi_bump {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) (h : HandleVec n) :
    eulerChar (bumpPair k hk h) = eulerChar h := by
  have key : ∀ i : Fin (n + 1), (-1 : ℤ) ^ i.val * (bumpPair k hk h i : ℤ) =
      (-1 : ℤ) ^ i.val * (h i : ℤ) + ((if i = ⟨k, by omega⟩ then (-1 : ℤ) ^ k else 0) +
        (if i = ⟨k + 1, by omega⟩ then (-1 : ℤ) ^ (k + 1) else 0)) := by
    intro i
    by_cases h1 : i.val = k
    · have h2 : i.val ≠ k + 1 := by omega
      simp [bumpPair, Fin.ext_iff, h1]
      ring
    · by_cases h2 : i.val = k + 1
      · simp [bumpPair, Fin.ext_iff, h2]
        ring
      · simp [bumpPair, Fin.ext_iff, h1, h2]
  unfold eulerChar
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [pow_succ]

lemma chi_reach {n : ℕ} {h g : HandleVec n} (s : ReflTransGen CerfStep h g) :
    eulerChar h = eulerChar g := by
  induction s with
  | refl => rfl
  | tail _ s ih =>
    rw [ih]
    cases s with
    | create _ k hk => exact (chi_bump k hk _).symm
    | cancel _ k hk => exact chi_bump k hk _
    | slide => rfl

lemma raise {n : ℕ} (k : ℕ) (hk : k + 1 ≤ n) (h : HandleVec n) (t : ℕ) :
    ∃ g : HandleVec n, ReflTransGen CerfStep h g ∧
      (∀ i, i.val = k + 1 → g i = h i + t) ∧ (∀ i, k + 1 < i.val → g i = h i) := by
  induction t with
  | zero => exact ⟨h, ReflTransGen.refl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨g, h1, h2, h3⟩ := ih
    refine ⟨bumpPair k hk g, h1.tail (CerfStep.create g k hk), ?_, ?_⟩
    · intro i hi
      simp [bumpPair, hi, h2 i hi, add_assoc]
    · intro i hi
      have a : i.val ≠ k := by omega
      have b : i.val ≠ k + 1 := by omega
      simp [bumpPair, a, b, h3 i hi]

lemma conn {n : ℕ} (m : ℕ) (hm : m ≤ n) : ∀ h g : HandleVec n,
    (∀ i, m < i.val → h i = g i) → eulerChar h = eulerChar g →
    ReflTransGen CerfStep h g := by
  induction m with
  | zero =>
    intro h g H E
    have : h = g := by
      unfold eulerChar at E
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at E
      have e : ∀ i : Fin n, h i.succ = g i.succ := fun i => H _ (by simp)
      simp only [e] at E
      funext i
      refine Fin.cases ?_ e i
      simpa using E
    rw [this]
  | succ m ih =>
    have main : ∀ h g : HandleVec n, (∀ i, m + 1 < i.val → h i = g i) →
        eulerChar h = eulerChar g → h ⟨m + 1, by omega⟩ ≤ g ⟨m + 1, by omega⟩ →
        ReflTransGen CerfStep h g := by
      intro h g H E L
      obtain ⟨h', r, a, b⟩ := raise m hm h (g ⟨m + 1, by omega⟩ - h ⟨m + 1, by omega⟩)
      refine r.trans (ih (by omega) h' g ?_ ((chi_reach r).symm.trans E))
      intro i hi
      by_cases hh : i.val = m + 1
      · have : i = ⟨m + 1, by omega⟩ := Fin.ext hh
        rw [a i hh, this]
        omega
      · rw [b i (by omega), H i (by omega)]
    intro h g H E
    rcases le_total (h ⟨m + 1, by omega⟩) (g ⟨m + 1, by omega⟩) with L | L
    · exact main h g H E L
    · exact reach_symm (main g h (fun i hi => (H i hi).symm) E.symm L)

lemma homology {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (d₁ : A →ₗ[ℤ] B) (d₂ : B →ₗ[ℤ] C) (S : B ≃ₗ[ℤ] B) :
    Nonempty ((LinearMap.ker d₂ ⧸ (LinearMap.range d₁).comap (LinearMap.ker d₂).subtype) ≃ₗ[ℤ]
      (LinearMap.ker (d₂.comp S.symm.toLinearMap) ⧸
        (LinearMap.range (S.toLinearMap.comp d₁)).comap
          (LinearMap.ker (d₂.comp S.symm.toLinearMap)).subtype)) := by
  have hk : (LinearMap.ker d₂).map S.toLinearMap = LinearMap.ker (d₂.comp S.symm.toLinearMap) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨S.symm x, by simpa using hx, by simp⟩
  refine ⟨Submodule.Quotient.equiv _ _ (S.ofSubmodules _ _ hk) ?_⟩
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz⟩, rfl⟩
    refine ⟨z, ?_⟩
    change S (d₁ z) = S y.1
    exact congrArg S hz
  · rintro ⟨z, hz⟩
    change S (d₁ z) = x.1 at hz
    refine ⟨(S.ofSubmodules _ _ hk).symm x, ⟨z, ?_⟩, by simp⟩
    change d₁ z = S.symm x.1
    rw [← hz]
    simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_492771.main := by
  refine ⟨?_, ?_⟩
  · intro n _ h₁ h₂
    exact ⟨OMA_Helpers.chi_reach, fun E => OMA_Helpers.conn n le_rfl h₁ h₂
      (fun i hi => absurd i.isLt (by omega)) E⟩
  · intro a b c d₁ d₂ hcomp i j hij r S d₁' d₂'
    refine ⟨?_, OMA_Helpers.homology d₁ d₂ S⟩
    apply LinearMap.ext
    intro y
    simpa [d₁', d₂'] using LinearMap.congr_fun hcomp y
