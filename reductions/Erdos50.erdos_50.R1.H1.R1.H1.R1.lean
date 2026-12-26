import OMAReductions.R_Erdos50_erdos_50_R1_H1_R1

open Set Filter Topology

namespace OMA.R_Erdos50_erdos_50_R1_H1_R1_H1_R1

-- The gcd retains exactly the prime divisors up to m. Averaging over a
-- complete period makes the truncated distribution a finite calculation.
-- For the lower bound, the mean omitted loss is at most
-- ∑_{p > m} 1/p² ≤ 1/m, so Markov at threshold e costs at most e.
def H1 : Prop :=
  let F := fun (m : ℕ) (c : ℝ) =>
    (((Finset.range m.factorial).filter (fun n =>
      ((n.gcd m.factorial).totient : ℝ) < c * (n.gcd m.factorial))).card : ℝ) /
        m.factorial
  ∀ f : ℝ → ℝ,
    (∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
    ∀ (m : ℕ) (e : ℝ), 0 < e → 1 ≤ (m : ℝ) * e ^ 2 →
      ∀ c ∈ Icc e (1 : ℝ), f (c - e) - e ≤ F m c ∧ F m c ≤ f c

-- Finite counting problem. At arbitrarily small scales either the whole
-- window is sparse or two adjacent equal bins have discrepant counts.
-- The cutoff condition allows smoothing at scale h².
def H2 : Prop :=
  let F := fun (m : ℕ) (c : ℝ) =>
    (((Finset.range m.factorial).filter (fun n =>
      ((n.gcd m.factorial).totient : ℝ) < c * (n.gcd m.factorial))).card : ℝ) /
        m.factorial
  ∀ x ∈ Ioo (0 : ℝ) 1, Irrational x →
    x ∈ closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} →
    ∀ A : ℝ, 0 < A → ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ (h : ℝ) (m : ℕ), 0 < h ∧ h < δ ∧ 1 ≤ (m : ℝ) * (h ^ 2) ^ 2 ∧
        (F m (x + h) - F m (x - h) ≤ A * h ∨
          ∃ a b c : ℝ, x - h ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ x + h ∧ a + c = 2 * b ∧
            ε * h ≤ |F m c - 2 * F m b + F m a|)

lemma uniform_error (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (x y : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : 0 < y)
    (hd : HasDerivWithinAt f y (Icc 0 1) x)
    (hs : ∀ (m : ℕ) (e : ℝ), 0 < e → 1 ≤ (m : ℝ) * e ^ 2 →
      ∀ c ∈ Icc e (1 : ℝ), f (c - e) - e ≤ F m c ∧ F m c ≤ f c)
    (q : ℝ) (hq : 0 < q) :
    ∃ δ > (0 : ℝ), ∀ (h : ℝ) (m : ℕ), 0 < h → h < δ →
      1 ≤ (m : ℝ) * (h ^ 2) ^ 2 →
      ∀ t ∈ Icc (x - h) (x + h), |F m t - f x - (t - x) * y| ≤ 3 * q * h := by
  obtain ⟨d, hd0, hl⟩ := Metric.mem_nhdsWithin_iff.mp (hd.isLittleO.def hq)
  refine ⟨min (min (d / 2) (x / 2)) (min (1 - x) (min 1 (q / (y + 1)))),
    by have := hx.1; have := hx.2; positivity, ?_⟩
  intro h m hh hδ hm t ht
  simp only [lt_min_iff] at hδ
  obtain ⟨⟨hdh, hxh⟩, ht1, hh1, hq1⟩ := hδ
  have hsq : h ^ 2 ≤ h := by nlinarith
  have hcost := mul_le_mul_of_nonneg_right
    ((lt_div_iff₀ (by positivity : 0 < y + 1)).mp hq1).le hh.le
  have err (z : ℝ) (hz : |z - x| ≤ 2 * h) (hz1 : z ≤ 1) :
      |f z - f x - (z - x) * y| ≤ q * (2 * h) := by
    have hb : z ∈ Metric.ball x d := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith
    have hz0 : 0 ≤ z := by linarith [(abs_le.mp hz).1]
    have he := hl ⟨hb, hz0, hz1⟩
    change ‖f z - f x - (z - x) • y‖ ≤ q * ‖z - x‖ at he
    simp only [Real.norm_eq_abs, smul_eq_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left hz hq.le)
  obtain ⟨htl, htu⟩ := ht
  obtain ⟨lo, hi⟩ := hs m (h ^ 2) (by positivity) hm t ⟨by linarith, by linarith⟩
  have u := (abs_le.mp (err t (by rw [abs_le]; constructor <;> linarith) (by linarith))).2
  have l := (abs_le.mp (err (t - h ^ 2)
    (by rw [abs_le]; constructor <;> nlinarith) (by nlinarith))).1
  rw [abs_le]
  constructor <;> linarith [mul_pos hq hh]

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R1_H1_R1.H1 := by
  intro h1 h2 f hf x hx hi hc
  rintro ⟨y, hy, hd⟩
  obtain ⟨ε, hε, hw⟩ := h2 x hx hi hc y hy
  let q := min y ε / 20
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨δ, hδ, hu⟩ := uniform_error f _ x y hx hy hd (h1 f hf) q hq
  obtain ⟨h, m, hh, hsmall, hm, hor⟩ := hw δ hδ
  specialize hu h m hh hsmall hm
  have hyq : 6 * q * h < y * h := by
    apply mul_lt_mul_of_pos_right _ hh
    unfold q
    linarith [min_le_left y ε]
  have heq : 12 * q * h < ε * h := by
    apply mul_lt_mul_of_pos_right _ hh
    unfold q
    linarith [min_le_right y ε]
  rcases hor with hs | ⟨a, b, c, ha, hab, hbc, hc', he, hbig⟩
  · have hl := (abs_le.mp (hu (x - h) ⟨le_rfl, by linarith⟩)).2
    have hr := (abs_le.mp (hu (x + h) ⟨by linarith, le_rfl⟩)).1
    linarith only [hl, hr, hs, hyq]
  · obtain ⟨al, au⟩ := abs_le.mp (hu a ⟨ha, hab.trans (hbc.trans hc')⟩)
    obtain ⟨bl, bu⟩ := abs_le.mp (hu b ⟨ha.trans hab, hbc.trans hc'⟩)
    obtain ⟨cl, cu⟩ := abs_le.mp (hu c ⟨(ha.trans hab).trans hbc, hc'⟩)
    have hel := congrArg (fun z : ℝ => z * y) he
    apply (not_lt_of_ge hbig)
    rw [abs_lt]
    constructor <;> linarith only [al, au, bl, bu, cl, cu, hel, heq]

end OMA.R_Erdos50_erdos_50_R1_H1_R1_H1_R1
