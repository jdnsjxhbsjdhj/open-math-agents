import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1
-- Credit: @NotoriousPyro; reduction assembly by Mistral Vibe.
-- H1 is average-case hard-core hardness from the independent R2.H1.R1 branch.
-- H2 isolates the machine constructions. H3 erases the advice argument.
-- Finite length slices make the length-preserving injection surjective, so the
-- two preimages can be defined noncomputably while the hard-core bit stays hard.

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R1

open ComplexityTheory Finset
open scoped BigOperators

private lemma exists_preimage (f : List Bool → List Bool)
    (hlen : ∀ x, (f x).length = x.length) (hinj : Function.Injective f)
    (y : List Bool) : ∃ x, f x = y := by
  let φ : (Fin y.length → Bool) → (Fin y.length → Bool) :=
    fun x j => (f (List.ofFn x)).getD j false
  have hφ : ∀ x, List.ofFn (φ x) = f (List.ofFn x) := by
    intro x
    apply List.ext_getElem
    · simp [hlen]
    · intro j _ h2
      simp [φ, List.getElem?_eq_getElem h2]
  have hinjφ : Function.Injective φ := by
    intro s t hst
    apply List.ofFn_injective
    apply hinj
    rw [← hφ, ← hφ, hst]
  obtain ⟨x, hx⟩ := (Finite.injective_iff_bijective.mp hinjφ).surjective y.get
  refine ⟨List.ofFn x, ?_⟩
  rw [← hφ x, hx, List.ofFn_get]

private lemma worst_case_of_average (f : List Bool → List Bool) (bit : List Bool → Bool)
    (hard : ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (2 * ((n : ℚ) + 1)))
    (ignore : ∀ D : List Bool → Bool, IsPolyTime D →
      IsPolyTime (fun p : List Bool × List Bool => D p.1)) :
    ∀ D : List Bool → Bool, IsPolyTime D → ∃ s, D (f s) ≠ bit s := by
  classical
  intro D hD
  let P : List Bool × List Bool → Bool := fun p => D p.1
  have hP : IsPolyTime P := by
    simpa only [P] using ignore D hD
  obtain ⟨n, hn⟩ := hard P hP
  have hbound := hn [] (by simp)
  by_contra hnone
  have hall : ∀ x : Fin n → Bool, D (f (List.ofFn x)) = bit (List.ofFn x) := by
    intro x
    by_contra hx
    exact hnone ⟨List.ofFn x, hx⟩
  have hfilter : univ.filter (fun x : Fin n → Bool =>
      P (f (List.ofFn x), []) = bit (List.ofFn x)) = univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [P] using hall x
  have hcard : (univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  rw [hfilter, hcard] at hbound
  have hcast : ((2 ^ n : ℕ) : ℚ) = (2 : ℚ) ^ n := by norm_num
  rw [hcast] at hbound
  have hpos : (0 : ℚ) < 2 ^ n := by positivity
  rw [div_self (ne_of_gt hpos)] at hbound
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hden : (2 : ℚ) ≤ 2 * ((n : ℚ) + 1) := by linarith
  have hrec : (1 : ℚ) / (2 * ((n : ℚ) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  have hle : (1 : ℚ) / 2 + 1 / (2 * ((n : ℚ) + 1)) ≤ 1 := by linarith
  exact (not_lt_of_ge hle) hbound

/-- Average-case hard-core hardness with advice from the independent branch. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime (fun x => bit x :: f x) ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (2 * ((n : ℚ) + 1))

/-- Project the source machines and construct the maps used by the target. -/
def H2 : Prop :=
  ∀ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime (fun x => bit x :: f x) →
    IsPolyTime f ∧ IsPolyTime bit ∧
    IsPolyTime (fun z : List Bool =>
      match z with
      | [] => []
      | _ :: x => f x) ∧
    IsPolyTime (fun z : List Bool => z.headD false) ∧
    IsPolyTime (fun _ : List Bool => false) ∧
    IsPolyTime (fun z : List Bool => bit z.tail)

/-- Ignoring the advice argument preserves polynomial time. -/
def H3 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun p : List Bool × List Bool => D p.1)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2.H1 := by
  rintro ⟨f, bit, hcomp, hinj, hlen, hard⟩ hclose ignore
  obtain ⟨hf, hbit, hF, ha, hb, ht⟩ := hclose f bit hcomp
  have hardworst := worst_case_of_average f bit hard ignore
  let pre : List Bool → List Bool := fun y =>
    Classical.choose (exists_preimage f hlen hinj y)
  have hpre : ∀ y, f (pre y) = y := by
    intro y
    exact Classical.choose_spec (exists_preimage f hlen hinj y)
  have hpre_f : ∀ x, pre (f x) = x := by
    intro x
    apply hinj
    rw [hpre]
  let F : List Bool → List Bool := fun z =>
    match z with
    | [] => []
    | _ :: x => f x
  let U : List Bool → List Bool := fun y => false :: pre y
  let V : List Bool → List Bool := fun y => true :: pre y
  let a : List Bool → Bool := fun z => z.headD false
  let b : List Bool → Bool := fun _ => false
  let t : List Bool → Bool := fun z => bit z.tail
  let H : List Bool → Bool := fun y => t (U y) || t (V y)
  have hF' : IsPolyTime F := by simpa only [F] using hF
  have ha' : IsPolyTime a := by simpa only [a] using ha
  have hb' : IsPolyTime b := by simpa only [b] using hb
  have ht' : IsPolyTime t := by simpa only [t] using ht
  refine ⟨F, U, V, a, b, t, hF', ha', hb', ht', ?_, ?_, ?_⟩
  · intro i x
    simp [F, hlen]
  · intro y
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [U]
    · simp [V]
    · simp [F, U, hpre]
    · simp [F, V, hpre]
    · simp [a, b, U, V]
  · intro hH
    have hH' : IsPolyTime H := by simpa only [H] using hH
    obtain ⟨s, hs⟩ := hardworst H hH'
    apply hs
    have hbitpre : H (f s) = bit (pre (f s)) := by
      simp [H, t, U, V]
    rw [hbitpre, hpre_f]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R1
