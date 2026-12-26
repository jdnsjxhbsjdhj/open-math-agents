import OMAReductions.R_Erdos972_erdos_972_R2

namespace OMA.R_Erdos972_erdos_972_R2_H1_R1

/-- Dirichlet approximation with unbounded reduced denominator. The slope
restriction follows by discarding approximants outside a neighborhood of α. -/
def H1 : Prop :=
  ∀ α : ℝ, 1 < α → Irrational α → ∀ N : ℕ, ∃ r : ℚ,
    N < r.den ∧ 1 < (r : ℝ) ∧ (r : ℝ) < α + 1 ∧
    |α - (r : ℝ)| < 1 / (r.den : ℝ)^2

/-- Finite rational strip problem, uniform over bounded slopes. For reduced
a/b the strip is just b ≤ 4(ap - bq) ≤ 3b. The scale p ≍ b² allows
many periods modulo b while keeping the approximation error small. -/
def H2 : Prop :=
  ∀ A : ℝ, 2 < A → ∃ B : ℕ, ∀ r : ℚ,
    B < r.den → 1 < (r : ℝ) → (r : ℝ) < A →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r.den < p ∧
      4 * (p : ℝ) ≤ (r.den : ℝ)^2 ∧
      (q : ℝ) + 1/4 ≤ (r : ℝ) * p ∧ (r : ℝ) * p ≤ (q : ℝ) + 3/4

theorem main : H1 → H2 → OMA.R_Erdos972_erdos_972_R2.H1 := by
  intro approx strip α ha hi
  obtain ⟨B, hB⟩ := strip (α + 1) (by linarith)
  let S : Set (ℕ × ℕ) := {x | x.1.Prime ∧ x.2.Prime ∧
    (x.2 : ℝ) ≤ α * x.1 ∧ α * x.1 < (x.2 : ℝ) + 1}
  refine ⟨S, ?_, fun _ hx => hx⟩
  intro hfin
  obtain ⟨x, hx⟩ := Set.exists_upper_bound_image S Prod.fst hfin
  obtain ⟨r, hr, hlo, hhi, he⟩ := approx α ha hi (max B x.1)
  obtain ⟨p, q, hp, hq, hlarge, hsize, hl, hu⟩ :=
    hB r (lt_of_le_of_lt (le_max_left _ _) hr) hlo hhi
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have herr := (lt_div_iff₀ (by positivity : (0 : ℝ) < (r.den : ℝ)^2)).mp he
  have hsmall : |α - (r : ℝ)| * (4 * (p : ℝ)) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsize (abs_nonneg _)) herr
  rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (p : ℝ)), ← abs_mul,
    abs_lt] at hsmall
  have hmem : (p, q) ∈ S := by
    refine ⟨hp, hq, ?_, ?_⟩
    · change (q : ℝ) ≤ α * p
      linarith [hsmall.1]
    · change α * p < (q : ℝ) + 1
      linarith [hsmall.2]
  exact (not_le_of_gt (lt_trans (lt_of_le_of_lt (le_max_right B x.1) hr) hlarge))
    (hx (p, q) hmem)

end OMA.R_Erdos972_erdos_972_R2_H1_R1
