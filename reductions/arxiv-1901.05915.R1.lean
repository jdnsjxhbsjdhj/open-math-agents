-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_1901_05915

namespace OMA.R_arxiv_1901_05915_R1

/-- Existence of a maximal Tjurina line arrangement of degree `d` with minimal syzygy degree
`r = d - 2` for every `d ≥ 4`. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    ∃ f : OMA.S_arxiv_1901_05915.PlanePolynomial,
      OMA.S_arxiv_1901_05915.IsMaximalTjurina f d (d - 2) ∧
        OMA.S_arxiv_1901_05915.IsLineArrangement f d

/-- Remaining open cases of Dimca-Sticlaru Conjecture 1.2 for all pairs `(d, r)` with
`3 ≤ d`, `d ≤ 2 * r`, `r ≤ d - 1`, and `r ≠ d - 2`. -/
def H2 : Prop :=
  ∀ d r : ℕ, 3 ≤ d → d ≤ 2 * r → r ≤ d - 1 → r ≠ d - 2 →
    ∃ f : OMA.S_arxiv_1901_05915.PlanePolynomial,
      OMA.S_arxiv_1901_05915.IsMaximalTjurina f d r ∧
        (r ≤ d - 2 → OMA.S_arxiv_1901_05915.IsLineArrangement f d)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1901_05915.main := by
  intro h1 h2 d r hd h2r hrd
  by_cases hr : r = d - 2
  · subst hr
    have hd4 : 4 ≤ d := by omega
    obtain ⟨f, hmax, hline⟩ := h1 d hd4
    exact ⟨f, hmax, fun _ => hline⟩
  · exact h2 d r hd h2r hrd hr

end OMA.R_arxiv_1901_05915_R1
