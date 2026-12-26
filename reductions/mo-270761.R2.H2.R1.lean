import OMAReductions.R_mo_270761_R2

-- Reduction mo-270761.R2.H2.R1 of step mo-270761.R2.H2
-- Credit: @Qwert-ly, @bug2k4
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics

/-!
# Engineering Split of `mo-270761.R2.H2`: Exponential Locality vs Moment Control & Nondegeneracy

Splits the complete proof of `OMA.R_mo_270761_R2.H2` cleanly across the 512 KiB file cap:
- `H1`: Exponential finite-box locality of the discrete Bernoulli-clock majority dynamics on the
  `(n + 3) x (n + 3)` torus (comparing the full torus run to a `(2L + 1) x (2L + 1)` box with
  fixed `false` exterior).
- `H2`: Assuming exponential finite-box locality, both `countLaw` and `ratioLaw` have positive
  standard deviation and uniformly bounded standardized third absolute moments.
-/

namespace OMA.R_mo_270761_R2_H2_R1

open MeasureTheory ProbabilityTheory Filter Topology BigOperators
open OMA.S_mo_270761

def H1 : Prop :=
  ∃ C c p₀ T₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < T₀ ∧
    ∀ (n L : ℕ), 4 * L + 4 ≤ n + 3 → ∀ (v : Site n) {p : ℝ}, 0 < p → p ≤ p₀ →
      ∀ (K : ℕ), T₀ ≤ (K : ℝ) * p →
        let m := n + 3
        let emb (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
          (⟨(v.1.1 + u.1.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩,
           ⟨(v.2.1 + u.2.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩)
        let bv (st : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool)
            (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Bool :=
          decide (3 ≤ (st u).toNat +
            (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
            (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
            (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
            (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          (Fintype.card (State n) : ℝ)⁻¹ * (∏ t : Fin K, ∏ w : Site n, if ω t w then p else 1 - p) *
            (if (List.ofFn ω).foldl (fun st r w => if r w then vote st w else st w) s v ≠
                (List.ofFn (fun t u => ω t (emb u))).foldl
                  (fun st r u => if r u then bv st u else st u)
                  (fun u => s (emb u)) (⟨L, by omega⟩, ⟨L, by omega⟩)
             then 1 else 0) ≤ C * Real.exp (-c * (L : ℝ))

def H2 : Prop :=
  (∃ C c p₀ T₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < T₀ ∧
    ∀ (n L : ℕ), 4 * L + 4 ≤ n + 3 → ∀ (v : Site n) {p : ℝ}, 0 < p → p ≤ p₀ →
      ∀ (K : ℕ), T₀ ≤ (K : ℝ) * p →
        let m := n + 3
        let emb (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
          (⟨(v.1.1 + u.1.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩,
           ⟨(v.2.1 + u.2.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩)
        let bv (st : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool)
            (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Bool :=
          decide (3 ≤ (st u).toNat +
            (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
            (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
            (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
            (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          (Fintype.card (State n) : ℝ)⁻¹ * (∏ t : Fin K, ∏ w : Site n, if ω t w then p else 1 - p) *
            (if (List.ofFn ω).foldl (fun st r w => if r w then vote st w else st w) s v ≠
                (List.ofFn (fun t u => ω t (emb u))).foldl
                  (fun st r u => if r u then bv st u else st u)
                  (fun u => s (emb u)) (⟨L, by omega⟩, ⟨L, by omega⟩)
             then 1 else 0) ≤ C * Real.exp (-c * (L : ℝ))) →
  ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := law n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m)^2 ∂μ)
      let ν := μ.map (fun y : ℝ => (y - m) / σ)
      0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
        (∫ y : ℝ, y^2 ∂ν) = 1 ∧ (∫ y : ℝ, |y|^3 ∂ν) ≤ C

theorem main : H1 → H2 → OMA.R_mo_270761_R2.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_mo_270761_R2_H2_R1
