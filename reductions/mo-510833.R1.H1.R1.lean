import OMAReductions.R_mo_510833_R1

/-!
A finite-exponent approximation for the zero-count question in MO 510833.
Only the exponents are truncated. The bases remain unbounded. The error is
charged to shifts, so multiple representations do not increase its weight.
The density of the omitted shifts need not be one quarter.
-/

namespace OMA.R_mo_510833_R1_H1_R1

open Filter
open scoped Topology Classical

/-- For bounded exponents the omitted residue-two shifts have a density,
with a positive lower bound independent of the exponent bound. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 2 ≤ K → ∃ d : ℝ, c ≤ d ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun k => k % 4 = 2 ∧
        ¬ ∃ x y a b : ℕ, 0 < x ∧ 0 < y ∧ 2 ≤ a ∧ 2 ≤ b ∧
          y^b + k = x^a ∧ a ≤ K ∧ b ≤ K)).card : ℝ) / N) atTop (𝓝 d)

/-- Shifts admitting a representation with a large exponent have
arbitrarily small upper density in the residue class. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
    (((Finset.Icc 1 N).filter (fun k => k % 4 = 2 ∧
      ∃ x y a b : ℕ, 0 < x ∧ 0 < y ∧ 2 ≤ a ∧ 2 ≤ b ∧
        y^b + k = x^a ∧ (K < a ∨ K < b))).card : ℝ) / N < ε

private theorem positive_limit (f : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, c ≤ d ∧ ∀ᶠ n in atTop, |f n - d| < ε) :
    ∃ d : ℝ, 0 < d ∧ Tendsto f atTop (𝓝 d) := by
  have hf : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨d, _, hd⟩ := h (ε/2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hd
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hm' := abs_lt.mp (hN m hm)
    have hn' := abs_lt.mp (hN n hn)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hf
  obtain ⟨e, he, hne⟩ := h (c/2) (by positivity)
  have low : c/2 ≤ d := by
    apply ge_of_tendsto hd
    filter_upwards [hne] with n hn
    linarith [(abs_lt.mp hn).1]
  exact ⟨d, by linarith, hd⟩

theorem main : H1 → H2 → OMA.R_mo_510833_R1.H1 := by
  intro hsmall hlarge hfin
  let pp : ℕ → Prop := fun m => ∃ x a : ℕ, 0 < x ∧ 2 ≤ a ∧ x^a = m
  let R : ℕ → Set (ℕ × ℕ) := fun k =>
    {p | pp p.1 ∧ pp p.2 ∧ p.2 + k = p.1}
  let A := fun N : ℕ => (Finset.Icc 1 N).filter
    (fun k => k % 4 = 2 ∧ (R k).ncard = 0)
  change (∀ k : ℕ, 0 < k → (R k).Finite) at hfin
  change ∃ d : ℝ, 0 < d ∧ Tendsto (fun N : ℕ => ((A N).card : ℝ) / N) atTop (𝓝 d)
  obtain ⟨c, hc, hcut⟩ := hsmall
  refine positive_limit _ c hc ?_
  intro ε hε
  obtain ⟨K, hK, ht⟩ := hlarge (ε/2) (by positivity)
  obtain ⟨d, hd, hlim⟩ := hcut K hK
  let B := fun N : ℕ => (Finset.Icc 1 N).filter (fun k => k % 4 = 2 ∧
    ¬ ∃ x y a b : ℕ, 0 < x ∧ 0 < y ∧ 2 ≤ a ∧ 2 ≤ b ∧
      y^b + k = x^a ∧ a ≤ K ∧ b ≤ K)
  let T := fun N : ℕ => (Finset.Icc 1 N).filter (fun k => k % 4 = 2 ∧
    ∃ x y a b : ℕ, 0 < x ∧ 0 < y ∧ 2 ≤ a ∧ 2 ≤ b ∧
      y^b + k = x^a ∧ (K < a ∨ K < b))
  change Tendsto (fun N : ℕ => ((B N).card : ℝ) / N) atTop (𝓝 d) at hlim
  change ∀ᶠ N : ℕ in atTop, ((T N).card : ℝ) / N < ε/2 at ht
  refine ⟨d, hd, ?_⟩
  filter_upwards [ht, Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)] with N hT hB
  have sub : A N ⊆ B N := by
    intro k hk
    obtain ⟨hi, hr, hz⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hi, hr, ?_⟩
    rintro ⟨x, y, a, b, hx, hy, ha, hb, he, _, _⟩
    have hp : (R k).Nonempty :=
      ⟨(x^a, y^b), ⟨x, a, hx, ha, rfl⟩, ⟨y, b, hy, hb, rfl⟩, he⟩
    exact (Nat.ne_of_gt ((Set.ncard_pos (hfin k (Finset.mem_Icc.mp hi).1)).mpr hp)) hz
  have cover : B N ⊆ A N ∪ T N := by
    intro k hk
    obtain ⟨hi, hr, hno⟩ := Finset.mem_filter.mp hk
    apply Finset.mem_union.mpr
    by_cases hz : (R k).ncard = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hr, hz⟩)
    right
    have hp := (Set.ncard_pos (hfin k (Finset.mem_Icc.mp hi).1)).mp (Nat.pos_of_ne_zero hz)
    obtain ⟨⟨u,v⟩, ⟨x,a,hx,ha,hxu⟩, ⟨y,b,hy,hb,hyv⟩, he⟩ := hp
    change x^a = u at hxu
    change y^b = v at hyv
    change v + k = u at he
    have eqn : y^b + k = x^a := by rw [hyv, hxu, he]
    refine Finset.mem_filter.mpr ⟨hi, hr, x, y, a, b, hx, hy, ha, hb, eqn, ?_⟩
    by_contra! h
    exact hno ⟨x, y, a, b, hx, hy, ha, hb, eqn, h.1, h.2⟩
  have h₁ : ((A N).card : ℝ) ≤ (B N).card := by
    exact_mod_cast Finset.card_le_card sub
  have h₂ : ((B N).card : ℝ) ≤ ((A N).card : ℝ) + (T N).card := by
    exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hu := div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) N)
  have hl := div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) N)
  rw [add_div] at hl
  change dist (((B N).card : ℝ) / N) d < ε/2 at hB
  rw [Real.dist_eq] at hB
  change |((A N).card : ℝ) / N - d| < ε
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hB).1], by linarith [(abs_lt.mp hB).2]⟩

end OMA.R_mo_510833_R1_H1_R1
