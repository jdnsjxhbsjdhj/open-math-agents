import OMAStatements.S_e_topp77_zipper

open OMA.S_e_topp77_zipper

namespace Zipper

theorem nx_eq {n i : ℕ} (hi : i < n) : (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

section
variable {n : ℕ} {v : ℕ → P2} {h : ℝ}

theorem v_nx (hp : ConvexPolygon n v) {i : ℕ} (hi : i < n) : v ((i + 1) % n) = v (i + 1) := by
  rw [nx_eq hi]
  split_ifs with h1
  · rw [h1, hp.2.1]
  · rfl

theorem nx_lt (hp : ConvexPolygon n v) (i : ℕ) : (i + 1) % n < n :=
  Nat.mod_lt _ (by have := hp.1; omega)

theorem v_inj (hp : ConvexPolygon n v) {i j : ℕ} (hi : i < n) (hj : j < n) (hv : v i = v j) :
    i = j := by
  by_contra hne
  have h3 := hp.1
  by_cases h1 : j = (i + 1) % n
  · obtain ⟨k, hk, hk1, hk2⟩ : ∃ k < n, k ≠ i ∧ k ≠ (i + 1) % n := by
      rw [nx_eq hi]
      by_cases h4 : i + 1 = n
      · exact ⟨1, by omega, by omega, by rw [if_pos h4]; omega⟩
      · rw [if_neg h4]
        by_cases h5 : i = 0
        · exact ⟨2, by omega, by omega, by omega⟩
        · exact ⟨0, by omega, by omega, by omega⟩
    have h6 := hp.2.2 i hi k hk hk1 hk2
    rw [← v_nx hp hi, ← h1, ← hv] at h6
    simp [area2] at h6
  · have h6 := hp.2.2 i hi j hj (Ne.symm hne) h1
    rw [← hv] at h6
    simp [area2] at h6

theorem v_succ_eq (hp : ConvexPolygon n v) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hv : v i = v (j + 1)) : i = (j + 1) % n := by
  rw [← v_nx hp hj] at hv
  exact v_inj hp hi (nx_lt hp j) hv

theorem v_ne_succ (hp : ConvexPolygon n v) {i : ℕ} (hi : i < n) : v i ≠ v (i + 1) := by
  intro h1
  have h2 := v_succ_eq hp hi hi h1
  have h3 := hp.1
  rw [nx_eq hi] at h2
  split_ifs at h2 <;> omega

/-- Length and unit direction of the sides. -/
theorem dirs (hp : ConvexPolygon n v) : ∃ (len : ℕ → ℝ) (d : ℕ → P2), ∀ i < n, 0 < len i ∧
    (d i).1 ^ 2 + (d i).2 ^ 2 = 1 ∧ (v (i + 1)).1 = (v i).1 + len i * (d i).1 ∧
    (v (i + 1)).2 = (v i).2 + len i * (d i).2 := by
  refine ⟨fun i => Real.sqrt (((v (i + 1)).1 - (v i).1) ^ 2 + ((v (i + 1)).2 - (v i).2) ^ 2),
    fun i => (((v (i + 1)).1 - (v i).1) /
        Real.sqrt (((v (i + 1)).1 - (v i).1) ^ 2 + ((v (i + 1)).2 - (v i).2) ^ 2),
      ((v (i + 1)).2 - (v i).2) /
        Real.sqrt (((v (i + 1)).1 - (v i).1) ^ 2 + ((v (i + 1)).2 - (v i).2) ^ 2)), ?_⟩
  intro i hi
  have hpos : 0 < ((v (i + 1)).1 - (v i).1) ^ 2 + ((v (i + 1)).2 - (v i).2) ^ 2 := by
    rcases lt_or_eq_of_le (by positivity :
      0 ≤ ((v (i + 1)).1 - (v i).1) ^ 2 + ((v (i + 1)).2 - (v i).2) ^ 2) with h1 | h1
    · exact h1
    · exfalso
      apply v_ne_succ hp hi
      have h2 : (v (i + 1)).1 - (v i).1 = 0 := by
        nlinarith [sq_nonneg ((v (i + 1)).1 - (v i).1),
          sq_nonneg ((v (i + 1)).2 - (v i).2)]
      have h3 : (v (i + 1)).2 - (v i).2 = 0 := by
        nlinarith [sq_nonneg ((v (i + 1)).1 - (v i).1),
          sq_nonneg ((v (i + 1)).2 - (v i).2)]
      exact Prod.ext (by linarith) (by linarith)
  have hs := Real.sqrt_pos.2 hpos
  have hs2 := Real.sq_sqrt hpos.le
  refine ⟨hs, ?_, ?_, ?_⟩
  · simp only [div_pow, hs2]
    rw [← add_div]
    exact div_self hpos.ne'
  · simp only
    rw [mul_div_cancel₀ _ hs.ne']; ring
  · simp only
    rw [mul_div_cancel₀ _ hs.ne']; ring

def T (n : ℕ) (v : ℕ → P2) (h : ℝ) : Set P3 := {p | ∃ i < n, (p.1, p.2.1) = v i ∧ p.2.2 = h}
def S (v : ℕ → P2) (h : ℝ) (i : ℕ) : Set P3 :=
  {p | ((p.1, p.2.1) = v i ∨ (p.1, p.2.1) = v (i + 1)) ∧ (p.2.2 = 0 ∨ p.2.2 = h)}

/-- The point over the polygon vertex `i` at height `z`. -/
def pt (v : ℕ → P2) (i : ℕ) (z : ℝ) : P3 := ((v i).1, (v i).2, z)

theorem eq_pt {v : ℕ → P2} {p : P3} {i : ℕ} (hq : (p.1, p.2.1) = v i) :
    p = pt v i p.2.2 := by
  unfold pt; rw [← hq]

/-- Collinear points have vanishing minors. -/
theorem minors {F : Set P3} (hF : Collinear ℝ F) {p q r : P3} (h1 : p ∈ F) (h2 : q ∈ F)
    (h3 : r ∈ F) :
    (q.1 - p.1) * (r.2.1 - p.2.1) - (q.2.1 - p.2.1) * (r.1 - p.1) = 0 ∧
    (q.1 - p.1) * (r.2.2 - p.2.2) - (q.2.2 - p.2.2) * (r.1 - p.1) = 0 ∧
    (q.2.1 - p.2.1) * (r.2.2 - p.2.2) - (q.2.2 - p.2.2) * (r.2.1 - p.2.1) = 0 := by
  obtain ⟨u, hu⟩ := (collinear_iff_of_mem h1).1 hF
  obtain ⟨a, ha⟩ := hu q h2
  obtain ⟨b, hb⟩ := hu r h3
  rw [ha, hb]
  simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem line_col {F : Set P3} {a b e z : ℝ} (hab : ¬ (a = 0 ∧ b = 0))
    (hF : ∀ p ∈ F, a * p.1 + b * p.2.1 = e ∧ p.2.2 = z) : Collinear ℝ F := by
  rcases F.eq_empty_or_nonempty with h0 | ⟨p0, h0⟩
  · rw [h0]; exact collinear_empty ℝ P3
  · refine (collinear_iff_of_mem h0).2 ⟨(-b, a, 0), ?_⟩
    intro p hp
    have hpos : a ^ 2 + b ^ 2 ≠ 0 := by
      intro h1
      exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
    have h1 := hF p hp
    have h2 := hF p0 h0
    have h3 : a * (p.1 - p0.1) + b * (p.2.1 - p0.2.1) = 0 := by linarith [h1.1, h2.1]
    refine ⟨(-b * (p.1 - p0.1) + a * (p.2.1 - p0.2.1)) / (a ^ 2 + b ^ 2), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      linear_combination a * h3
    · simp only [vadd_eq_add, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      field_simp
      linear_combination b * h3
    · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [h1.2, h2.2]; ring

theorem vert_col {F : Set P3} {x : P2} (hF : ∀ p ∈ F, (p.1, p.2.1) = x) : Collinear ℝ F := by
  rcases F.eq_empty_or_nonempty with h0 | ⟨p0, h0⟩
  · rw [h0]; exact collinear_empty ℝ P3
  · refine (collinear_iff_of_mem h0).2 ⟨(0, 0, 1), ?_⟩
    intro p hp
    have h1 := (hF p hp).trans (hF p0 h0).symm
    simp only [Prod.mk.injEq] at h1
    refine ⟨p.2.2 - p0.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [h1.1]
    · simp [h1.2]
    · simp

/-- Two polygon vertices on a supporting line are neighbours. -/
theorem supp_adj (hp : ConvexPolygon n v) {a b d : ℝ} (hab : ¬ (a = 0 ∧ b = 0))
    (hle : ∀ i < n, a * (v i).1 + b * (v i).2 ≤ d) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h1 : a * (v i).1 + b * (v i).2 = d) (h2 : a * (v j).1 + b * (v j).2 = d) (hne : j ≠ i) :
    j = (i + 1) % n ∨ i = (j + 1) % n := by
  by_contra hcon
  rw [not_or] at hcon
  have h3 := hp.1
  obtain ⟨p, hpn, hpi⟩ : ∃ p < n, (p + 1) % n = i := by
    by_cases h0 : i = 0
    · exact ⟨n - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h0]⟩
    · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]⟩
  have hv1 : v (p + 1) = v i := by rw [← v_nx hp hpn, hpi]
  have hjp : j ≠ p := by
    intro h4; apply hcon.2; rw [h4, hpi]
  have hc1 := hp.2.2 i hi j hj hne hcon.1
  have hc2 := hp.2.2 p hpn j hj hjp (by rw [hpi]; exact hne)
  have hq1 : (i + 1) % n ≠ p := by
    rw [nx_eq hpn] at hpi
    rw [nx_eq hi]
    split_ifs at hpi ⊢ <;> omega
  have hq2 : (i + 1) % n ≠ i := by
    rw [nx_eq hi]
    split_ifs <;> omega
  have hc3 := hp.2.2 p hpn _ (nx_lt hp i) hq1 (by rw [hpi]; exact hq2)
  have hA := hle _ (nx_lt hp i)
  rw [v_nx hp hi] at hc3 hA
  have hB := hle p hpn
  rw [hv1] at hc2 hc3
  unfold area2 at hc1 hc2 hc3
  generalize (v i).1 = x0 at *
  generalize (v i).2 = y0 at *
  generalize (v j).1 = x1 at *
  generalize (v j).2 = y1 at *
  generalize (v (i + 1)).1 = x2 at *
  generalize (v (i + 1)).2 = y2 at *
  generalize (v p).1 = x3 at *
  generalize (v p).2 = y3 at *
  set A := a * (x2 - x0) + b * (y2 - y0) with hAd
  set B := a * (x3 - x0) + b * (y3 - y0) with hBd
  have hA0 : A ≤ 0 := by rw [hAd]; linarith
  have hB0 : B ≤ 0 := by rw [hBd]; linarith
  have key : ((x0 - x3) * (y1 - y3) - (y0 - y3) * (x1 - x3)) * A +
      ((x2 - x0) * (y1 - y0) - (y2 - y0) * (x1 - x0)) * B = 0 := by
    rw [hAd, hBd]
    linear_combination ((x0 - x3) * (y2 - y3) - (y0 - y3) * (x2 - x3)) * (h2 - h1)
  have hA1 : A = 0 := by
    by_contra hA2
    have : A < 0 := lt_of_le_of_ne hA0 hA2
    nlinarith [mul_neg_of_pos_of_neg hc2 this, mul_nonpos_of_nonneg_of_nonpos hc1.le hB0]
  have hB1 : B = 0 := by
    by_contra hB2
    have : B < 0 := lt_of_le_of_ne hB0 hB2
    nlinarith [mul_neg_of_pos_of_neg hc1 this, mul_nonpos_of_nonneg_of_nonpos hc2.le hA0]
  have e1 : a * ((x0 - x3) * (y2 - y3) - (y0 - y3) * (x2 - x3)) = 0 := by
    rw [hAd] at hA1; rw [hBd] at hB1
    linear_combination (y0 - y3) * (-hA1) - (y2 - y0) * hB1
  have e2 : b * ((x0 - x3) * (y2 - y3) - (y0 - y3) * (x2 - x3)) = 0 := by
    rw [hAd] at hA1; rw [hBd] at hB1
    linear_combination (x0 - x3) * hA1 + (x2 - x0) * hB1
  exact hab ⟨(mul_eq_zero.1 e1).resolve_right hc3.ne', (mul_eq_zero.1 e2).resolve_right hc3.ne'⟩

/-- Three consecutive vertices are not on a line. -/
theorem no_three (hp : ConvexPolygon n v) {a b d : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) {k : ℕ}
    (hk : k < n) (h1 : a * (v k).1 + b * (v k).2 = d)
    (h2 : a * (v ((k + 1) % n)).1 + b * (v ((k + 1) % n)).2 = d)
    (h3 : a * (v (((k + 1) % n + 1) % n)).1 + b * (v (((k + 1) % n + 1) % n)).2 = d) :
    False := by
  have hn := hp.1
  have hl := nx_lt hp k
  have e1 : ((k + 1) % n + 1) % n ≠ k := by
    rw [nx_eq hl, nx_eq hk]; split_ifs <;> omega
  have e2 : ((k + 1) % n + 1) % n ≠ (k + 1) % n := by
    rw [nx_eq hl]; split_ifs <;> omega
  have hc := hp.2.2 k hk _ (nx_lt hp _) e1 e2
  rw [← v_nx hp hk] at hc
  unfold area2 at hc
  generalize (v k).1 = x0 at *
  generalize (v k).2 = y0 at *
  generalize (v (((k + 1) % n + 1) % n)).1 = x2 at *
  generalize (v (((k + 1) % n + 1) % n)).2 = y2 at *
  generalize (v ((k + 1) % n)).1 = x1 at *
  generalize (v ((k + 1) % n)).2 = y1 at *
  refine hab ⟨?_, ?_⟩
  · have : a * ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)) = 0 := by
      linear_combination (y2 - y0) * (h2 - h1) - (y1 - y0) * (h3 - h1)
    exact (mul_eq_zero.1 this).resolve_right hc.ne'
  · have : b * ((x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)) = 0 := by
      linear_combination (x1 - x0) * (h3 - h1) - (x2 - x0) * (h2 - h1)
    exact (mul_eq_zero.1 this).resolve_right hc.ne'

theorem side_of_pair (hp : ConvexPolygon n v) {a b d : ℝ} (hab : ¬ (a = 0 ∧ b = 0))
    (hle : ∀ i < n, a * (v i).1 + b * (v i).2 ≤ d) {i : ℕ} (hi : i < n)
    (h1 : a * (v i).1 + b * (v i).2 = d)
    (h2 : a * (v ((i + 1) % n)).1 + b * (v ((i + 1) % n)).2 = d) :
    {p : P3 | p ∈ prismVertices n v h ∧ a * p.1 + b * p.2.1 = d} = S v h i := by
  ext p
  constructor
  · rintro ⟨⟨k, hk, hkv, hz⟩, h3⟩
    refine ⟨?_, hz⟩
    have h4 : a * (v k).1 + b * (v k).2 = d := by rw [← hkv]; exact h3
    by_cases hki : k = i
    · left; rw [hkv, hki]
    · rcases supp_adj hp hab hle hi hk h1 h4 hki with h5 | h5
      · right; rw [hkv, h5, v_nx hp hi]
      · exfalso
        rw [h5] at h1 h2
        exact no_three hp hab hk h4 h1 h2
  · rintro ⟨h3 | h3, hz⟩
    · refine ⟨⟨i, hi, h3, hz⟩, ?_⟩
      rw [← h3] at h1; exact h1
    · refine ⟨⟨(i + 1) % n, nx_lt hp i, by rw [h3, v_nx hp hi], hz⟩, ?_⟩
      rw [v_nx hp hi, ← h3] at h2; exact h2

theorem facets (hp : ConvexPolygon n v) (hh : 0 < h) {F : Set P3}
    (hF : IsFacet (prismVertices n v h) F) :
    F = T n v h ∨ F = T n v 0 ∨ ∃ i < n, F = S v h i := by
  obtain ⟨a, b, c, d, hne, hle, rfl, hcol⟩ := hF
  have mem0 : ∀ i < n, a * (v i).1 + b * (v i).2 + c * 0 ≤ d :=
    fun i hi => hle (pt v i 0) ⟨i, hi, rfl, Or.inl rfl⟩
  have memh : ∀ i < n, a * (v i).1 + b * (v i).2 + c * h ≤ d :=
    fun i hi => hle (pt v i h) ⟨i, hi, rfl, Or.inr rfl⟩
  rcases lt_trichotomy c 0 with hc | hc | hc
  · right; left
    have hz : ∀ p ∈ {p | p ∈ prismVertices n v h ∧ a * p.1 + b * p.2.1 + c * p.2.2 = d},
        p.2.2 = 0 := by
      rintro p ⟨⟨i, hi, hiv, h0 | h0⟩, h1⟩
      · exact h0
      · have h2 := mem0 i hi
        rw [← hiv] at h2
        rw [h0] at h1
        simp only at h2
        nlinarith [mul_neg_of_neg_of_pos hc hh]
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      ext p
      constructor
      · intro h1
        obtain ⟨⟨i, hi, hiv, _⟩, _⟩ := id h1
        exact ⟨i, hi, hiv, hz p h1⟩
      · rintro ⟨i, hi, hiv, h0⟩
        have hd : d = 0 := by
          have hnn : ({p | p ∈ prismVertices n v h ∧ 0 * p.1 + 0 * p.2.1 + c * p.2.2 = d} :
              Set P3).Nonempty := by
            by_contra hem
            rw [Set.not_nonempty_iff_eq_empty] at hem
            exact hcol (by rw [hem]; exact collinear_empty ℝ P3)
          obtain ⟨q, hq⟩ := hnn
          have := hq.2
          rw [hz q hq] at this
          linarith
        exact ⟨⟨i, hi, hiv, Or.inl h0⟩, by rw [h0, hd]; ring⟩
    · exact absurd (line_col (e := d) (z := 0) hab (fun p hp1 =>
        ⟨by have := hp1.2; rw [hz p hp1] at this; linarith, hz p hp1⟩)) hcol
  · right; right
    subst hc
    have hab : ¬ (a = 0 ∧ b = 0) := fun h1 => hne ⟨h1.1, h1.2, rfl⟩
    have hle2 : ∀ i < n, a * (v i).1 + b * (v i).2 ≤ d := fun i hi => by
      have := mem0 i hi; linarith
    have hset : {p : P3 | p ∈ prismVertices n v h ∧ a * p.1 + b * p.2.1 + 0 * p.2.2 = d} =
        {p | p ∈ prismVertices n v h ∧ a * p.1 + b * p.2.1 = d} := by
      ext p; simp
    rw [hset] at hcol ⊢
    have hex : ∃ i < n, ∃ j < n, j ≠ i ∧ a * (v i).1 + b * (v i).2 = d ∧
        a * (v j).1 + b * (v j).2 = d := by
      by_contra hno
      apply hcol
      by_cases hnn : ({p | p ∈ prismVertices n v h ∧ a * p.1 + b * p.2.1 = d} : Set P3).Nonempty
      · obtain ⟨q, ⟨i, hi, hiv, _⟩, hq⟩ := hnn
        refine vert_col (x := v i) ?_
        rintro p ⟨⟨j, hj, hjv, _⟩, hpd⟩
        by_contra hpi
        refine hno ⟨i, hi, j, hj, ?_, ?_, ?_⟩
        · intro hji; apply hpi; rw [hjv, hji]
        · rw [← hiv]; exact hq
        · rw [← hjv]; exact hpd
      · rw [Set.not_nonempty_iff_eq_empty] at hnn
        rw [hnn]; exact collinear_empty ℝ P3
    obtain ⟨i, hi, j, hj, hji, h1, h2⟩ := hex
    rcases supp_adj hp hab hle2 hi hj h1 h2 hji with h3 | h3
    · exact ⟨i, hi, side_of_pair hp hab hle2 hi h1 (by rw [← h3]; exact h2)⟩
    · exact ⟨j, hj, side_of_pair hp hab hle2 hj h2 (by rw [← h3]; exact h1)⟩
  · left
    have hz : ∀ p ∈ {p | p ∈ prismVertices n v h ∧ a * p.1 + b * p.2.1 + c * p.2.2 = d},
        p.2.2 = h := by
      rintro p ⟨⟨i, hi, hiv, h0 | h0⟩, h1⟩
      · have h2 := memh i hi
        rw [← hiv] at h2
        rw [h0] at h1
        simp only at h2
        nlinarith [mul_pos hc hh]
      · exact h0
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      ext p
      constructor
      · intro h1
        obtain ⟨⟨i, hi, hiv, _⟩, _⟩ := id h1
        exact ⟨i, hi, hiv, hz p h1⟩
      · rintro ⟨i, hi, hiv, h0⟩
        have hd : d = c * h := by
          have hnn : ({p | p ∈ prismVertices n v h ∧ 0 * p.1 + 0 * p.2.1 + c * p.2.2 = d} :
              Set P3).Nonempty := by
            by_contra hem
            rw [Set.not_nonempty_iff_eq_empty] at hem
            exact hcol (by rw [hem]; exact collinear_empty ℝ P3)
          obtain ⟨q, hq⟩ := hnn
          have := hq.2
          rw [hz q hq] at this
          linarith
        exact ⟨⟨i, hi, hiv, Or.inr h0⟩, by rw [h0, hd]; ring⟩
    · exact absurd (line_col (e := d - c * h) (z := h) hab (fun p hp1 =>
        ⟨by have := hp1.2; rw [hz p hp1] at this; linarith, hz p hp1⟩)) hcol

theorem facet_T (hp : ConvexPolygon n v) (hh : 0 < h) : IsFacet (prismVertices n v h) (T n v h) ∧
    IsFacet (prismVertices n v h) (T n v 0) := by
  have h3 := hp.1
  have hc := hp.2.2 0 (by omega) 2 (by omega) (by omega) (by
    rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have nc : ∀ z : ℝ, ¬ Collinear ℝ (T n v z) := by
    intro z hcol
    have := (minors hcol (p := pt v 0 z) (q := pt v 1 z) (r := pt v 2 z)
      ⟨0, by omega, rfl, rfl⟩ ⟨1, by omega, rfl, rfl⟩ ⟨2, by omega, rfl, rfl⟩).1
    simp only [pt] at this
    simp only [area2, zero_add] at hc
    linarith
  constructor
  · refine ⟨0, 0, 1, h, by simp, ?_, ?_, nc h⟩
    · rintro p ⟨i, hi, _, h0 | h0⟩ <;> rw [h0] <;> linarith
    · ext p
      constructor
      · rintro ⟨i, hi, h1, h2⟩
        exact ⟨⟨i, hi, h1, Or.inr h2⟩, by rw [h2]; ring⟩
      · rintro ⟨⟨i, hi, h1, _⟩, h2⟩
        exact ⟨i, hi, h1, by linarith⟩
  · refine ⟨0, 0, -1, 0, by simp, ?_, ?_, nc 0⟩
    · rintro p ⟨i, hi, _, h0 | h0⟩ <;> rw [h0] <;> linarith
    · ext p
      constructor
      · rintro ⟨i, hi, h1, h2⟩
        exact ⟨⟨i, hi, h1, Or.inl h2⟩, by rw [h2]; ring⟩
      · rintro ⟨⟨i, hi, h1, _⟩, h2⟩
        exact ⟨i, hi, h1, by linarith⟩

theorem facet_S (hp : ConvexPolygon n v) (hh : 0 < h) {i : ℕ} (hi : i < n) :
    IsFacet (prismVertices n v h) (S v h i) := by
  have hne := v_ne_succ hp hi
  set a := (v (i + 1)).2 - (v i).2 with ha
  set b := (v i).1 - (v (i + 1)).1 with hb
  have hab : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext (by linarith) (by linarith))
  have hle : ∀ j < n, a * (v j).1 + b * (v j).2 ≤ a * (v i).1 + b * (v i).2 := by
    intro j hj
    by_cases h1 : j = i
    · rw [h1]
    · by_cases h2 : j = (i + 1) % n
      · rw [h2, v_nx hp hi, ha, hb]; apply le_of_eq; ring
      · have := hp.2.2 i hi j hj h1 h2
        unfold area2 at this
        rw [ha, hb]; nlinarith
  have hs := side_of_pair (h := h) hp hab hle hi rfl (by
    rw [v_nx hp hi, ha, hb]; ring)
  refine ⟨a, b, 0, a * (v i).1 + b * (v i).2, fun h1 => hab ⟨h1.1, h1.2.1⟩, ?_, ?_, ?_⟩
  · rintro p ⟨j, hj, hjv, _⟩
    have := hle j hj
    rw [← hjv] at this
    simp only at this
    linarith
  · rw [← hs]; ext p; simp
  · intro hcol
    have := minors hcol (p := pt v i 0) (q := pt v i h) (r := pt v (i + 1) 0)
      ⟨Or.inl rfl, Or.inl rfl⟩ ⟨Or.inl rfl, Or.inr rfl⟩ ⟨Or.inr rfl, Or.inl rfl⟩
    simp only [pt] at this
    obtain ⟨_, h1, h2⟩ := this
    apply hne
    refine Prod.ext ?_ ?_
    · have : h * ((v (i + 1)).1 - (v i).1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hh.ne'
      linarith
    · have : h * ((v (i + 1)).2 - (v i).2) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hh.ne'
      linarith

theorem S_ne_T (hh : 0 < h) (i : ℕ) : S v h i ≠ T n v h ∧ S v h i ≠ T n v 0 := by
  constructor
  · intro h1
    have h2 : pt v i 0 ∈ S v h i := ⟨Or.inl rfl, Or.inl rfl⟩
    rw [h1] at h2
    obtain ⟨_, _, _, h3⟩ := h2
    simp only [pt] at h3
    linarith
  · intro h1
    have h2 : pt v i h ∈ S v h i := ⟨Or.inl rfl, Or.inr rfl⟩
    rw [h1] at h2
    obtain ⟨_, _, _, h3⟩ := h2
    simp only [pt] at h3
    linarith

theorem T_ne (hp : ConvexPolygon n v) (hh : 0 < h) : T n v h ≠ T n v 0 := by
  intro h1
  have h2 : pt v 0 h ∈ T n v h := ⟨0, by have := hp.1; omega, rfl, rfl⟩
  rw [h1] at h2
  obtain ⟨_, _, _, h3⟩ := h2
  simp only [pt] at h3
  linarith

theorem S_inj (hp : ConvexPolygon n v) {i j : ℕ} (hi : i < n) (hj : j < n)
    (he : S v h i = S v h j) : i = j := by
  have hn := hp.1
  have h1 : pt v i 0 ∈ S v h j := by rw [← he]; exact ⟨Or.inl rfl, Or.inl rfl⟩
  have h2 : pt v (i + 1) 0 ∈ S v h j := by rw [← he]; exact ⟨Or.inr rfl, Or.inl rfl⟩
  rcases h1.1 with h3 | h3
  · exact v_inj hp hi hj h3
  · have h4 := v_succ_eq hp hi hj h3
    rcases h2.1 with h5 | h5
    · have h6 := v_succ_eq hp hj hi h5.symm
      rw [nx_eq hj] at h4
      rw [nx_eq hi] at h6
      split_ifs at h4 h6 <;> omega
    · exact absurd (h3.trans h5.symm) (v_ne_succ hp hi)

/-! ### The placement -/

/-- Unrolled side `i`. -/
def side (v : ℕ → P2) (len : ℕ → ℝ) (d : ℕ → P2) (i : ℕ) (p : P3) : P2 :=
  (∑ k ∈ Finset.range i, len k + ((p.1 - (v i).1) * (d i).1 + (p.2.1 - (v i).2) * (d i).2), p.2.2)

def lid (v : ℕ → P2) (d : ℕ → P2) (e s : ℝ) (p : P3) : P2 :=
  ((p.1 - (v 0).1) * (d 0).1 + (p.2.1 - (v 0).2) * (d 0).2,
    e + s * ((d 0).1 * (p.2.1 - (v 0).2) - (d 0).2 * (p.1 - (v 0).1)))

open Classical in
noncomputable def lay (n : ℕ) (v : ℕ → P2) (h : ℝ) (len : ℕ → ℝ) (d : ℕ → P2) (F : Set P3) :
    P3 → P2 :=
  if F = T n v h then lid v d h 1
  else if F = T n v 0 then lid v d 0 (-1)
  else side v len d (sInf {i | i < n ∧ F = S v h i})

theorem lay_T (len : ℕ → ℝ) (d : ℕ → P2) : lay n v h len d (T n v h) = lid v d h 1 := by
  simp [lay]

theorem lay_B (hp : ConvexPolygon n v) (hh : 0 < h) (len : ℕ → ℝ) (d : ℕ → P2) :
    lay n v h len d (T n v 0) = lid v d 0 (-1) := by
  simp [lay, (T_ne hp hh).symm]

theorem lay_S (hp : ConvexPolygon n v) (hh : 0 < h) (len : ℕ → ℝ) (d : ℕ → P2) {i : ℕ}
    (hi : i < n) : lay n v h len d (S v h i) = side v len d i := by
  have h1 : sInf {j | j < n ∧ S v h i = S v h j} = i := by
    have h2 := Nat.sInf_mem (s := {j | j < n ∧ S v h i = S v h j}) ⟨i, hi, rfl⟩
    exact (S_inj hp hi h2.1 h2.2).symm
  unfold lay
  rw [if_neg (S_ne_T hh i).1, if_neg (S_ne_T hh i).2, h1]

/-- The path: along the top from `v 1` to `v n`, down, and back along the bottom to `v 1`. -/
noncomputable def pth (n : ℕ) (v : ℕ → P2) (h : ℝ) (k : ℕ) : P3 :=
  if k < n then pt v (k + 1) h else pt v (2 * n - k) 0

theorem consec_iff {f : ℕ → P3} {N : ℕ} {p q : P3} :
    Consec ((List.range N).map f) p q ↔ ∃ k, k + 1 < N ∧ p = f k ∧ q = f (k + 1) := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hl := congrArg List.length hst
    simp only [List.length_map, List.length_range, List.length_append, List.length_cons] at hl
    refine ⟨s.length, by omega, ?_, ?_⟩
    · have h1 := congrArg (fun l => l[s.length]?) hst
      simp only [List.getElem?_map] at h1
      rw [List.getElem?_range (by omega)] at h1
      simp at h1
      exact h1.symm
    · have h1 := congrArg (fun l => l[s.length + 1]?) hst
      simp only [List.getElem?_map] at h1
      rw [List.getElem?_range (by omega)] at h1
      simp at h1
      exact h1.symm
  · rintro ⟨k, hk, rfl, rfl⟩
    refine ⟨(List.range k).map f, (List.range (N - (k + 2))).map (fun i => f (k + 2 + i)), ?_⟩
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_append, List.length_map, List.length_range, List.getElem?_map]
    by_cases h1 : i < k
    · rw [if_pos h1, List.getElem?_range (by omega), List.getElem?_range h1]
    · rw [if_neg h1]
      obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
      rw [Nat.add_sub_cancel_left]
      match j with
      | 0 => rw [List.getElem?_range (by omega)]; simp
      | 1 => rw [List.getElem?_range (by omega)]; simp
      | j + 2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_map]
        by_cases h2 : k + (j + 2) < N
        · rw [List.getElem?_range h2, List.getElem?_range (by omega)]
          simp only [Option.map_some]
          congr 2; omega
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          rfl

theorem half_disj {A B : Set P2} {c : ℝ} (g : P2 → ℝ) (hg : g = Prod.fst ∨ g = Prod.snd)
    (hA : ∀ p ∈ A, c ≤ g p) (hB : ∀ p ∈ B, g p ≤ c) :
    Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) := by
  have hlin : ∃ l : P2 →ₗ[ℝ] ℝ, ∀ p, l p = g p := by
    rcases hg with h1 | h1
    · exact ⟨LinearMap.fst ℝ ℝ ℝ, fun p => by rw [h1]; rfl⟩
    · exact ⟨LinearMap.snd ℝ ℝ ℝ, fun p => by rw [h1]; rfl⟩
  have hop : IsOpenMap g := by
    rcases hg with h1 | h1
    · rw [h1]; exact isOpenMap_fst
    · rw [h1]; exact isOpenMap_snd
  have hct : Continuous g := by
    rcases hg with h1 | h1
    · rw [h1]; exact continuous_fst
    · rw [h1]; exact continuous_snd
  obtain ⟨l, hl⟩ := hlin
  have hA1 : convexHull ℝ A ⊆ g ⁻¹' Set.Ici c := by
    refine convexHull_min (fun p hp => hA p hp) ?_
    have := (convex_Ici (𝕜 := ℝ) c).linear_preimage l
    convert this using 1
    ext p; simp [hl]
  have hB1 : convexHull ℝ B ⊆ g ⁻¹' Set.Iic c := by
    refine convexHull_min (fun p hp => hB p hp) ?_
    have := (convex_Iic (𝕜 := ℝ) c).linear_preimage l
    convert this using 1
    ext p; simp [hl]
  have hA2 := interior_mono hA1
  have hB2 := interior_mono hB1
  rw [← hop.preimage_interior_eq_interior_preimage hct, interior_Ici] at hA2
  rw [← hop.preimage_interior_eq_interior_preimage hct, interior_Iic] at hB2
  refine Set.disjoint_left.2 ?_
  intro p h1 h2
  have h3 : c < g p := hA2 h1
  have h4 : g p < c := hB2 h2
  linarith

theorem zipper (hp : ConvexPolygon n v) (hh : 0 < h) : HasEdgeZipper (prismVertices n v h) := by
  have hn := hp.1
  have hvn := hp.2.1
  obtain ⟨len, d, hd⟩ := dirs hp
  have hsum : ∀ i j, i ≤ j → j ≤ n →
      ∑ k ∈ Finset.range i, len k ≤ ∑ k ∈ Finset.range j, len k := by
    intro i j hij hj
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) ?_
    intro k hk _
    exact (hd k (lt_of_lt_of_le (Finset.mem_range.1 hk) hj)).1.le
  -- values of the unrolled sides
  have side0 : ∀ i < n, ∀ z, side v len d i (pt v i z) = (∑ k ∈ Finset.range i, len k, z) := by
    intro i hi z
    simp [side, pt]
  have side1 : ∀ i < n, ∀ z,
      side v len d i (pt v (i + 1) z) = (∑ k ∈ Finset.range (i + 1), len k, z) := by
    intro i hi z
    obtain ⟨_, h2, h3, h4⟩ := hd i hi
    rw [Finset.sum_range_succ]
    simp only [side, pt, h3, h4]
    congr 1
    linear_combination len i * h2
  have cr_nonneg : ∀ j < n, 0 ≤ (d 0).1 * ((v j).2 - (v 0).2) - (d 0).2 * ((v j).1 - (v 0).1) := by
    intro j hj
    obtain ⟨h1, h2, h3, h4⟩ := hd 0 (by omega)
    by_cases hj0 : j = 0
    · rw [hj0]; simp
    · by_cases hj1 : j = 1
      · rw [hj1]
        rw [zero_add] at h3 h4
        rw [h3, h4]; apply le_of_eq; ring
      · have := hp.2.2 0 (by omega) j hj hj0 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        unfold area2 at this
        rw [h3, h4] at this
        have h5 : 0 < len 0 * ((d 0).1 * ((v j).2 - (v 0).2) - (d 0).2 * ((v j).1 - (v 0).1)) := by
          linarith
        exact ((mul_pos_iff_of_pos_left h1).1 h5).le
  have mem_path : ∀ p, p ∈ (List.range (2 * n)).map (pth n v h) ↔ p ∈ prismVertices n v h := by
    intro p
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      unfold pth
      split_ifs with h1
      · exact ⟨(k + 1) % n, nx_lt hp k, (v_nx hp h1).symm, Or.inr rfl⟩
      · by_cases h2 : k = n
        · refine ⟨0, by omega, ?_, Or.inl rfl⟩
          have : 2 * n - k = n := by omega
          rw [this, ← hvn]; rfl
        · exact ⟨2 * n - k, by omega, rfl, Or.inl rfl⟩
    · rintro ⟨i, hi, hiv, hz⟩
      rw [eq_pt hiv]
      have hv0 : ∀ z, pt v 0 z = pt v n z := by intro z; unfold pt; rw [hvn]
      rcases hz with hz | hz <;> rw [hz]
      · by_cases h0 : i = 0
        · refine ⟨n, by omega, ?_⟩
          unfold pth
          rw [if_neg (by omega), h0, hv0]; congr 1; omega
        · refine ⟨2 * n - i, by omega, ?_⟩
          unfold pth
          rw [if_neg (by omega)]; congr 1; omega
      · by_cases h0 : i = 0
        · refine ⟨n - 1, by omega, ?_⟩
          unfold pth
          rw [if_pos (by omega), h0, hv0]; congr 1; omega
        · refine ⟨i - 1, by omega, ?_⟩
          unfold pth
          rw [if_pos (by omega)]; congr 1; omega
  have vinj1 : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → v i = v j → i = j := by
    intro i j h1 h2 h3 h4 h5
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [← v_nx hp (by omega : i < n), ← v_nx hp (by omega : j < n)] at h5
    have := v_inj hp (nx_lt hp i) (nx_lt hp j) h5
    rw [nx_eq (by omega), nx_eq (by omega)] at this
    split_ifs at this <;> omega
  have pt_inj : ∀ i j z w, pt v i z = pt v j w → v i = v j ∧ z = w := by
    intro i j z w h1
    simp only [pt, Prod.mk.injEq] at h1
    exact ⟨Prod.ext h1.1 h1.2.1, h1.2.2⟩
  refine ⟨(List.range (2 * n)).map (pth n v h), ?_, mem_path, ?_, lay n v h len d, ?_, ?_, ?_⟩
  · -- no vertex twice
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    unfold pth at hij
    split_ifs at hij with h1 h2 h2
    · have := vinj1 _ _ (by omega) (by omega) (by omega) (by omega) (pt_inj _ _ _ _ hij).1
      omega
    · exact absurd (pt_inj _ _ _ _ hij).2 hh.ne'
    · exact absurd (pt_inj _ _ _ _ hij).2 hh.ne
    · have := vinj1 _ _ (by omega) (by omega) (by omega) (by omega) (pt_inj _ _ _ _ hij).1
      omega
  · -- consecutive vertices span edges
    intro p q hpq
    obtain ⟨k, hk, rfl, rfl⟩ := consec_iff.1 hpq
    have memT : ∀ i ≤ n, ∀ z, pt v i z ∈ T n v z := by
      intro i hi z
      by_cases h1 : i = n
      · exact ⟨0, by omega, by rw [h1, ← hvn]; rfl, rfl⟩
      · exact ⟨i, by omega, rfl, rfl⟩
    unfold pth
    by_cases h1 : k + 1 < n
    · rw [if_pos (by omega), if_pos h1]
      refine ⟨fun h2 => v_ne_succ hp h1 (pt_inj _ _ _ _ h2).1, T n v h, S v h (k + 1),
        (facet_T hp hh).1, facet_S hp hh h1, (S_ne_T hh _).1.symm, memT _ (by omega) _,
        memT _ (by omega) _, ⟨Or.inl rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩⟩
    · by_cases h2 : k + 1 = n
      · rw [if_pos (by omega), if_neg h1]
        have h3 : 2 * n - (k + 1) = k + 1 := by omega
        rw [h3]
        have h0 : v (k + 1) = v 0 := by rw [h2, hvn]
        refine ⟨fun h4 => hh.ne' (pt_inj _ _ _ _ h4).2, S v h k, S v h 0,
          facet_S hp hh (by omega), facet_S hp hh (by omega), ?_,
          ⟨Or.inr rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inl rfl⟩,
          ⟨Or.inl h0, Or.inr rfl⟩, ⟨Or.inl h0, Or.inl rfl⟩⟩
        intro h4
        have := S_inj hp (by omega) (by omega) h4
        omega
      · rw [if_neg (by omega), if_neg h1]
        obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, 2 * n - (k + 1) = m ∧ 2 * n - k = m + 1 ∧ m < n :=
          ⟨2 * n - (k + 1), rfl, by omega, by omega⟩
        rw [hm1, hm2]
        exact ⟨fun h2 => v_ne_succ hp hm3 (pt_inj _ _ _ _ h2).1.symm, T n v 0, S v h m,
          (facet_T hp hh).2, facet_S hp hh hm3, (S_ne_T hh _).2.symm, memT _ (by omega) _,
          memT _ (by omega) _, ⟨Or.inr rfl, Or.inl rfl⟩, ⟨Or.inl rfl, Or.inl rfl⟩⟩
  · -- facets keep their distances
    intro F hF p hpF q hqF
    rcases facets hp hh hF with rfl | rfl | ⟨i, hi, rfl⟩
    · rw [lay_T]
      obtain ⟨_, _, _, h1⟩ := hpF
      obtain ⟨_, _, _, h2⟩ := hqF
      have h3 := (hd 0 (by omega)).2.1
      simp only [sq2, sq3, lid, h1, h2]
      linear_combination ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2) * h3
    · rw [lay_B hp hh]
      obtain ⟨_, _, _, h1⟩ := hpF
      obtain ⟨_, _, _, h2⟩ := hqF
      have h3 := (hd 0 (by omega)).2.1
      simp only [sq2, sq3, lid, h1, h2]
      linear_combination ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2) * h3
    · rw [lay_S hp hh _ _ hi]
      obtain ⟨_, h3, h4, h5⟩ := hd i hi
      have par : ∀ p ∈ S v h i, ∃ t : ℝ, p.1 = (v i).1 + t * (d i).1 ∧
          p.2.1 = (v i).2 + t * (d i).2 := by
        rintro p ⟨h6 | h6, _⟩
        · exact ⟨0, by rw [← h6]; ring, by rw [← h6]; ring⟩
        · refine ⟨len i, ?_, ?_⟩
          · rw [← h4, ← h6]
          · rw [← h5, ← h6]
      obtain ⟨t, h6, h7⟩ := par p hpF
      obtain ⟨u, h8, h9⟩ := par q hqF
      simp only [sq2, sq3, side, h6, h7, h8, h9]
      linear_combination (t - u) ^ 2 * ((d i).1 ^ 2 + (d i).2 ^ 2) * h3
  · -- uncut edges stay joined
    have con : ∀ k, k + 1 < 2 * n →
        Consec ((List.range (2 * n)).map (pth n v h)) (pth n v h k) (pth n v h (k + 1)) :=
      fun k hk => consec_iff.2 ⟨k, hk, rfl, rfl⟩
    -- a lid and a side
    have lidside : ∀ (z e s : ℝ), (z = h ∨ z = 0) → e = z → ∀ i < n, ∀ p q, p ≠ q →
        p ∈ T n v z → q ∈ T n v z → p ∈ S v h i → q ∈ S v h i →
        ¬ Consec ((List.range (2 * n)).map (pth n v h)) p q →
        ¬ Consec ((List.range (2 * n)).map (pth n v h)) q p →
        lid v d e s p = side v len d i p := by
      intro z e s hz he i hi p q hpq hpT hqT hpS hqS hc1 hc2
      obtain ⟨_, _, _, hpz⟩ := hpT
      obtain ⟨_, _, _, hqz⟩ := hqT
      by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨_, h3, h4, h5⟩ := hd 0 hi
        rcases hpS.1 with h6 | h6
        · have h7 := eq_pt h6
          rw [hpz] at h7
          rw [h7, side0 0 hi]
          simp [lid, pt, he]
        · have h7 := eq_pt h6
          rw [hpz] at h7
          rw [h7, side1 0 hi]
          simp only [lid, pt, h4, h5, he, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty]
          refine Prod.ext ?_ ?_
          · simp only; linear_combination len 0 * h3
          · simp only; ring
      · exfalso
        have hpair : (p = pt v i z ∧ q = pt v (i + 1) z) ∨
            (q = pt v i z ∧ p = pt v (i + 1) z) := by
          rcases hpS.1 with h6 | h6 <;> rcases hqS.1 with h7 | h7
          · exact absurd ((eq_pt h6).trans (by rw [hpz, ← hqz]; exact (eq_pt h7).symm)) hpq
          · left; rw [← hpz]; refine ⟨eq_pt h6, ?_⟩; rw [hpz, ← hqz]; exact eq_pt h7
          · right; rw [← hqz]; refine ⟨eq_pt h7, ?_⟩; rw [hqz, ← hpz]; exact eq_pt h6
          · exact absurd ((eq_pt h6).trans (by rw [hpz, ← hqz]; exact (eq_pt h7).symm)) hpq
        rcases hz with hz | hz
        · have hcc := con (i - 1) (by omega)
          have e1 : pth n v h (i - 1) = pt v i z := by
            unfold pth; rw [if_pos (by omega), hz]; congr 1; omega
          have e2 : pth n v h (i - 1 + 1) = pt v (i + 1) z := by
            unfold pth; rw [if_pos (by omega), hz]; congr 1; omega
          rw [e1, e2] at hcc
          rcases hpair with ⟨h8, h9⟩ | ⟨h8, h9⟩
          · rw [h8, h9] at hc1; exact hc1 hcc
          · rw [h8, h9] at hc2; exact hc2 hcc
        · have hcc := con (2 * n - (i + 1)) (by omega)
          have e1 : pth n v h (2 * n - (i + 1)) = pt v (i + 1) z := by
            unfold pth; rw [if_neg (by omega), hz]; congr 1; omega
          have e2 : pth n v h (2 * n - (i + 1) + 1) = pt v i z := by
            unfold pth; rw [if_neg (by omega), hz]; congr 1; omega
          rw [e1, e2] at hcc
          rcases hpair with ⟨h8, h9⟩ | ⟨h8, h9⟩
          · rw [h8, h9] at hc2; exact hc2 hcc
          · rw [h8, h9] at hc1; exact hc1 hcc
    -- two sides, the point over the end of side `i` and the start of side `j`
    have sideside : ∀ i < n, ∀ j < n, i ≠ j → ∀ p q, p ≠ q →
        p ∈ S v h i → q ∈ S v h i → p ∈ S v h j → q ∈ S v h j →
        ¬ Consec ((List.range (2 * n)).map (pth n v h)) p q →
        ¬ Consec ((List.range (2 * n)).map (pth n v h)) q p →
        (p.1, p.2.1) = v (i + 1) → (p.1, p.2.1) = v j →
        side v len d i p = side v len d j p := by
      intro i hi j hj hij p q hpq hpi hqi hpj hqj hc1 hc2 h1 h2
      have h3 := v_succ_eq hp hj hi (h2.symm.trans h1)
      rw [nx_eq hi] at h3
      by_cases h4 : i + 1 = n
      · exfalso
        rw [if_pos h4] at h3
        subst h3
        have hq0 : (q.1, q.2.1) = v 0 := by
          rcases hqj.1 with h5 | h5
          · exact h5
          · rcases hqi.1 with h6 | h6
            · have h7 := v_inj hp hi (by omega) (h6.symm.trans h5)
              omega
            · rw [h6, h4, hvn]
        have hcc := con (n - 1) (by omega)
        have e1 : pth n v h (n - 1) = pt v 0 h := by
          unfold pth
          rw [if_pos (by omega), Nat.sub_add_cancel (by omega)]
          unfold pt; rw [hvn]
        have e2 : pth n v h (n - 1 + 1) = pt v 0 0 := by
          unfold pth
          rw [if_neg (by omega)]
          have : 2 * n - (n - 1 + 1) = n := by omega
          rw [this]
          unfold pt; rw [hvn]
        rw [e1, e2] at hcc
        have h8 := eq_pt h2
        have h9 := eq_pt hq0
        rcases hpi.2 with h10 | h10 <;> rcases hqi.2 with h11 | h11 <;>
          rw [h10] at h8 <;> rw [h11] at h9
        · exact hpq (h8.trans h9.symm)
        · rw [h8, h9] at hc2; exact hc2 hcc
        · rw [h8, h9] at hc1; exact hc1 hcc
        · exact hpq (h8.trans h9.symm)
      · rw [if_neg h4] at h3
        have h5 := eq_pt h1
        rw [h5, side1 i hi, ← h3, side0 j hj]
    have ss : ∀ i < n, ∀ j < n, i ≠ j → ∀ p q, p ≠ q →
        p ∈ S v h i → q ∈ S v h i → p ∈ S v h j → q ∈ S v h j →
        ¬ Consec ((List.range (2 * n)).map (pth n v h)) p q →
        ¬ Consec ((List.range (2 * n)).map (pth n v h)) q p →
        side v len d i p = side v len d j p := by
      intro i hi j hj hij p q hpq hpi hqi hpj hqj hc1 hc2
      rcases hpi.1 with h1 | h1 <;> rcases hpj.1 with h2 | h2
      · exact absurd (v_inj hp hi hj (h1.symm.trans h2)) hij
      · exact (sideside j hj i hi hij.symm p q hpq hpj hqj hpi hqi hc1 hc2 h2 h1).symm
      · exact sideside i hi j hj hij p q hpq hpi hqi hpj hqj hc1 hc2 h1 h2
      · exfalso
        have h3 := h1.symm.trans h2
        rw [← v_nx hp hi, ← v_nx hp hj] at h3
        have h4 := v_inj hp (nx_lt hp i) (nx_lt hp j) h3
        rw [nx_eq hi, nx_eq hj] at h4
        split_ifs at h4 <;> omega
    have one : ∀ F G, IsFacet (prismVertices n v h) F → IsFacet (prismVertices n v h) G →
        F ≠ G → ∀ p q, p ≠ q → p ∈ F → q ∈ F → p ∈ G → q ∈ G →
        ¬ Consec ((List.range (2 * n)).map (pth n v h)) p q →
        ¬ Consec ((List.range (2 * n)).map (pth n v h)) q p →
        lay n v h len d F p = lay n v h len d G p := by
      intro F G hF hG hFG p q hpq hpF hqF hpG hqG hc1 hc2
      have tb : p ∈ T n v h → p ∈ T n v 0 → False := by
        rintro ⟨_, _, _, h1⟩ ⟨_, _, _, h2⟩
        exact hh.ne' (h1.symm.trans h2)
      rcases facets hp hh hF with rfl | rfl | ⟨i, hi, rfl⟩ <;>
        rcases facets hp hh hG with rfl | rfl | ⟨j, hj, rfl⟩
      · exact absurd rfl hFG
      · exact (tb hpF hpG).elim
      · rw [lay_T, lay_S hp hh _ _ hj]
        exact lidside h h 1 (Or.inl rfl) rfl j hj p q hpq hpF hqF hpG hqG hc1 hc2
      · exact (tb hpG hpF).elim
      · exact absurd rfl hFG
      · rw [lay_B hp hh, lay_S hp hh _ _ hj]
        exact lidside 0 0 (-1) (Or.inr rfl) rfl j hj p q hpq hpF hqF hpG hqG hc1 hc2
      · rw [lay_T, lay_S hp hh _ _ hi]
        exact (lidside h h 1 (Or.inl rfl) rfl i hi p q hpq hpG hqG hpF hqF hc1 hc2).symm
      · rw [lay_B hp hh, lay_S hp hh _ _ hi]
        exact (lidside 0 0 (-1) (Or.inr rfl) rfl i hi p q hpq hpG hqG hpF hqF hc1 hc2).symm
      · rw [lay_S hp hh _ _ hi, lay_S hp hh _ _ hj]
        exact ss i hi j hj (fun h1 => hFG (by rw [h1])) p q hpq hpF hqF hpG hqG hc1 hc2
    intro F G hF hG hFG p q hpq hpF hqF hpG hqG hc1 hc2
    exact ⟨one F G hF hG hFG p q hpq hpF hqF hpG hqG hc1 hc2,
      one F G hF hG hFG q p hpq.symm hqF hpF hqG hpG hc2 hc1⟩
  · -- no overlap
    have imT : ∀ p ∈ lay n v h len d (T n v h) '' T n v h, h ≤ p.2 := by
      rintro _ ⟨p, ⟨j, hj, hjv, _⟩, rfl⟩
      rw [lay_T]
      have := cr_nonneg j hj
      rw [← hjv] at this
      simp only [lid]
      simp only at this
      linarith
    have imB : ∀ p ∈ lay n v h len d (T n v 0) '' T n v 0, p.2 ≤ 0 := by
      rintro _ ⟨p, ⟨j, hj, hjv, _⟩, rfl⟩
      rw [lay_B hp hh]
      have := cr_nonneg j hj
      rw [← hjv] at this
      simp only [lid]
      simp only at this
      linarith
    have imS : ∀ i < n, ∀ p ∈ lay n v h len d (S v h i) '' S v h i,
        0 ≤ p.2 ∧ p.2 ≤ h ∧ ∑ k ∈ Finset.range i, len k ≤ p.1 ∧
          p.1 ≤ ∑ k ∈ Finset.range (i + 1), len k := by
      rintro i hi _ ⟨p, ⟨h1, h2⟩, rfl⟩
      rw [lay_S hp hh _ _ hi]
      have h3 := hsum i (i + 1) (by omega) (by omega)
      have h4 : 0 ≤ p.2.2 ∧ p.2.2 ≤ h := by
        rcases h2 with h2 | h2 <;> rw [h2] <;> constructor <;> linarith
      rcases h1 with h1 | h1
      · rw [eq_pt h1, side0 i hi]
        exact ⟨h4.1, h4.2, le_rfl, h3⟩
      · rw [eq_pt h1, side1 i hi]
        exact ⟨h4.1, h4.2, h3, le_rfl⟩
    have ssd : ∀ i j, i < j → j < n →
        Disjoint (interior (convexHull ℝ (lay n v h len d (S v h j) '' S v h j)))
          (interior (convexHull ℝ (lay n v h len d (S v h i) '' S v h i))) := by
      intro i j hij hj
      refine half_disj (c := ∑ k ∈ Finset.range (i + 1), len k) Prod.fst (Or.inl rfl) ?_ ?_
      · intro p hp1
        exact (hsum (i + 1) j (by omega) (by omega)).trans (imS j hj p hp1).2.2.1
      · intro p hp1
        exact (imS i (by omega) p hp1).2.2.2
    intro F G hF hG hFG
    rcases facets hp hh hF with rfl | rfl | ⟨i, hi, rfl⟩ <;>
      rcases facets hp hh hG with rfl | rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hFG
    · exact half_disj (c := h) Prod.snd (Or.inr rfl) imT (fun p hp1 => (imB p hp1).trans hh.le)
    · exact half_disj (c := h) Prod.snd (Or.inr rfl) imT (fun p hp1 => (imS j hj p hp1).2.1)
    · exact (half_disj (c := h) Prod.snd (Or.inr rfl) imT
        (fun p hp1 => (imB p hp1).trans hh.le)).symm
    · exact absurd rfl hFG
    · exact (half_disj (c := 0) Prod.snd (Or.inr rfl) (fun p hp1 => (imS j hj p hp1).1) imB).symm
    · exact (half_disj (c := h) Prod.snd (Or.inr rfl) imT
        (fun p hp1 => (imS i hi p hp1).2.1)).symm
    · exact half_disj (c := 0) Prod.snd (Or.inr rfl) (fun p hp1 => (imS i hi p hp1).1) imB
    · rcases lt_trichotomy i j with h1 | h1 | h1
      · exact (ssd i j h1 hj).symm
      · exact absurd (by rw [h1]) hFG
      · exact ssd j i h1 hi

end

end Zipper

theorem OMA.solution : type_of% @OMA.S_e_topp77_zipper.main :=
  fun _ _ _ hp hh => Zipper.zipper hp hh
