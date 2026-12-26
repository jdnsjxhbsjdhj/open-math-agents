import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1

-- Credit: @bigdegenenergy

/-!
Separate the purely combinatorial undirected core-packing statement (Allen, Böttcher, Clemens,
Hladký, Piguet and Taraz, arXiv:1906.11558, Lemma 18) from the asymptotic parameter selection
supplying the orientation-sampling slack `t` and arc-reversal budgets `b, M`.
-/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1_H1_R1
open Filter Finset SimpleGraph Real
open scoped Classical

/-- Pure undirected almost-perfect core packing (ABCHPT Lemma 18) with clean discrepancy
and quasirandomness margins, free of orientation-sampling and reversal-budget parameters. -/
def H1 : Prop :=
  ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ ε>(0:ℝ), ∀ d>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
  J ⊆ Icc ((n+3)/4) (n/2) → J.card = n/1000 →
  (∀ k ∈ J, n/1000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
  let S := Set.Icc 2 n
  let V := Fin n
  ∃ (C : (k:S) → Set (Fin k)) (par : (k:S) → {v // v ∉ C k} → C k)
    (f : (k:S) → C k ↪ V) (H : SimpleGraph V) (A : S → Finset V),
  let G (k:S) := ((T k).induce (C k)).map (f k)
  let w (u:V) (k:S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k, w u k
  let m := p*n/2
  (∀ k x y, (T (k:S)).Adj x.val y → y=(par k x).val) ∧
  (∀ k l:S, k.val<l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ k u v, H.Adj u v → ¬(G k).Adj u v) ∧ (∀ k y, f k y ∉ A k) ∧
  H.edgeFinset.card = ∑ u, a u ∧
  (∀ u, |((H.degree u:ℝ)/2)-(a u:ℝ)| ≤ ε*n) ∧
  (∀ x y, x≠y → (1-p)*p^2*n ≤ ((H.neighborFinset x ∩ H.neighborFinset y).card:ℝ)) ∧
  (∀ u, |((H.degree u:ℝ)/2)-m| ≤ p*m/2) ∧
  (∀ u k, (w u k:ℝ) ≤ d*n/Real.log n) ∧
  (∀ u k, 0<w u k → |((H.neighborFinset u ∩ A k).card:ℝ)/2-μ*m| ≤ p*(μ*m)/2) ∧
  (∀ u, ∀ y∈H.neighborFinset u, |(∑ k, if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m)) ∧
  (∀ u k l, k≠l → 0<w u k → 0<w u l →
    |((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ)/2-μ^2*m| ≤ p*(μ^2*m)/2) ∧
  (∀ u v, u≠v → ((H.neighborFinset u ∩ H.neighborFinset v).card:ℝ) ≤ 2*p^2*n) ∧
  (∀ k, (∑ u, (w u k:ℝ)) ≤ p*n/μ) ∧
  (∀ k, ∀ y∈A k, (∑ u, if u∈H.neighborFinset y then (w u k:ℝ) else 0) ≤ 10*p^2*n/μ)

/-- Asymptotic parameter selection supplying the orientation concentration slack `t` and
reversal budgets `b, M` for any `μ ∈ (0, 1]` and `p ∈ (0, 1/2)`. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ p : ℝ, 0 < p → p < 1 / 2 →
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (b M : ℕ) (t : ℝ),
      0 < M ∧ 0 ≤ t ∧
      ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) * 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) < 1 ∧
      ε * (n : ℝ) + t ≤ (b : ℝ) ∧
      ((2 * (b + 2 * M) + n * b / M : ℕ) : ℝ) + t < (1 - p) * p ^ 2 * (n : ℝ) / 4 ∧
      t + ((b + 2 * M : ℕ) : ℝ) ≤ p * (μ ^ 2 * (p * (n : ℝ) / 2)) / 2

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1.H1 := by
  classical
  rintro ⟨μ, hμ, hμ1, pack⟩ params
  refine ⟨μ, hμ, hμ1, ?_⟩
  intro q hq
  obtain ⟨p, ⟨hp0, hpq'⟩, pack⟩ := pack (min q (1 / 2)) (lt_min hq (by norm_num))
  have hpq : p < q := lt_of_lt_of_le hpq' (min_le_left _ _)
  have hp2 : p < 1 / 2 := lt_of_lt_of_le hpq' (min_le_right _ _)
  refine ⟨p, ⟨hp0, hpq⟩, ?_⟩
  obtain ⟨ε, hε, hpar⟩ := params μ hμ hμ1 p hp0 hp2
  intro d hd
  obtain ⟨c, hc, pack⟩ := pack ε hε d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [pack, hpar] with n hn hpn
  intro T J ht hj hjn leaves
  obtain ⟨C, par, f, H, A, hpar', hdis, hfree, hA, hedges, herr, hcodegLo, hdeg,
    hcap, hone, hweight, htwo, hcodegHi, hmass, hin⟩ := hn T J ht hj hjn leaves
  obtain ⟨b, M, t, hM, ht0, hbudget, hb, hpaths, hslack⟩ := hpn
  refine ⟨C, par, f, H, A, b, M, t, hpar', hdis, hfree, hA, hM, hedges, ht0, ?_, ?_, ?_, ?_,
    hcap, ?_, hweight, ?_, hcodegHi, hmass, hin⟩
  · have hScard : Fintype.card (Set.Icc 2 n) ≤ n := by
      have h1 : (Set.Icc 2 n).toFinset = Finset.Icc 2 n := by ext x; simp
      rw [← Set.toFinset_card, h1, Nat.card_Icc]
      omega
    have hsets : Fintype.card (Unit ⊕ (Set.Icc 2 n ⊕ Set.Icc 2 n × Set.Icc 2 n)) ≤ 1 + n + n * n := by
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod]
      have hsq : Fintype.card (Set.Icc 2 n) * Fintype.card (Set.Icc 2 n) ≤ n * n :=
        Nat.mul_le_mul hScard hScard
      omega
    have hnat : n * Fintype.card (Unit ⊕ (Set.Icc 2 n ⊕ Set.Icc 2 n × Set.Icc 2 n)) + n * n ≤
        n * (1 + n + n * n) + n * n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left n hsets) (n * n)
    have hcast : ((n * Fintype.card (Unit ⊕ (Set.Icc 2 n ⊕ Set.Icc 2 n × Set.Icc 2 n)) + n * n : ℕ) : ℝ) ≤
        ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) := by exact_mod_cast hnat
    have hexp : 0 ≤ 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) := by positivity
    calc
      ((n * Fintype.card (Unit ⊕ (Set.Icc 2 n ⊕ Set.Icc 2 n × Set.Icc 2 n)) + n * n : ℕ) : ℝ) *
          2 * exp (-t ^ 2 / ((n : ℝ) / 2))
          = ((n * Fintype.card (Unit ⊕ (Set.Icc 2 n ⊕ Set.Icc 2 n × Set.Icc 2 n)) + n * n : ℕ) : ℝ) *
              (2 * exp (-t ^ 2 / ((n : ℝ) / 2))) := by ring
      _ ≤ ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) *
              (2 * exp (-t ^ 2 / ((n : ℝ) / 2))) := mul_le_mul_of_nonneg_right hcast hexp
      _ < 1 := by linarith
  · intro u
    linarith [herr u, hb]
  · intro x y hxy
    have hlo := hcodegLo x y hxy
    linarith
  · intro u
    have hm : 0 ≤ p * (n : ℝ) / 2 := by positivity
    have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
    have hcmp : p * (μ ^ 2 * (p * (n : ℝ) / 2)) / 2 ≤ p * (p * (n : ℝ) / 2) / 2 := by
      nlinarith
    have hB : ((b + 2 * M : ℕ) : ℝ) = (b : ℝ) + 2 * (M : ℝ) := by push_cast; ring
    linarith [hdeg u, hslack, hcmp, hB]
  · intro u k hpos
    have hm : 0 ≤ p * (n : ℝ) / 2 := by positivity
    have hμ2 : μ ^ 2 ≤ μ := by nlinarith
    have hcmp : p * (μ ^ 2 * (p * (n : ℝ) / 2)) / 2 ≤ p * (μ * (p * (n : ℝ) / 2)) / 2 := by
      nlinarith
    have hB : ((b + 2 * M : ℕ) : ℝ) = (b : ℝ) + 2 * (M : ℝ) := by push_cast; ring
    linarith [hone u k hpos, hslack, hcmp, hB]
  · intro u k l hkl hk hl
    have hB : ((b + 2 * M : ℕ) : ℝ) = (b : ℝ) + 2 * (M : ℝ) := by push_cast; ring
    linarith [htwo u k l hkl hk hl, hslack, hB]

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H1_R1_H1_R1
