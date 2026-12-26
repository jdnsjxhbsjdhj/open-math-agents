import OMAStatements.S_arxiv_2301_05310

namespace OMA.P_arxiv_2301_05310

open OMA.S_arxiv_2301_05310

theorem profit_curve (α β c v p : ℝ) : profit (curve α β) c v p = v * (α * p - β * p ^ 2) - c * p := rfl

theorem profit_lin (η c v p : ℝ) : profit (fun x => η * x) c v p = v * (η * p) - c * p := rfl

theorem seg_eq (α β δ x : ℝ) (hδ : δ ≠ 0) :
    curve α β x - segments (curve α β) δ x
      = β * (x - (⌊x / δ⌋₊ : ℝ) * δ) * (((⌊x / δ⌋₊ : ℝ) + 1) * δ - x) := by
  simp only [segments, curve]
  field_simp
  ring

theorem seg_err (α β δ x : ℝ) (hβ : 0 ≤ β) (hδ : 0 < δ) (hx : 0 ≤ x) :
    0 ≤ curve α β x - segments (curve α β) δ x ∧ curve α β x - segments (curve α β) δ x ≤ β * δ ^ 2 / 4 := by
  have hk1 : ((⌊x / δ⌋₊ : ℕ) : ℝ) ≤ x / δ := Nat.floor_le (div_nonneg hx hδ.le)
  have hk2 : x / δ < ((⌊x / δ⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [seg_eq α β δ x hδ.ne']
  generalize ((⌊x / δ⌋₊ : ℕ) : ℝ) = k at hk1 hk2 ⊢
  have h1 : k * δ ≤ x := (le_div_iff₀ hδ).1 hk1
  have h2 : x < (k + 1) * δ := (div_lt_iff₀ hδ).1 hk2
  refine ⟨mul_nonneg (mul_nonneg hβ (sub_nonneg.2 h1)) (sub_nonneg.2 h2.le), ?_⟩
  have h3 : (x - k * δ) * ((k + 1) * δ - x) ≤ δ ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * (x - k * δ) - δ)]
  calc β * (x - k * δ) * ((k + 1) * δ - x) = β * ((x - k * δ) * ((k + 1) * δ - x)) := by ring
    _ ≤ β * (δ ^ 2 / 4) := mul_le_mul_of_nonneg_left h3 hβ
    _ = β * δ ^ 2 / 4 := by ring

theorem part1 (α β P v c : ℝ) (hβ : 0 < β) (hP : 0 < P) (hv : 0 < v) (N : ℕ) (p : ℝ) (hN : 0 < N)
    (hp : IsDispatch (segments (curve α β) (P / N)) c v P p) (x : ℝ) (hx0 : 0 ≤ x) (hxP : x ≤ P) :
    profit (curve α β) c v x - profit (curve α β) c v p ≤ v * β * P ^ 2 / (4 * (N : ℝ) ^ 2) := by
  have hδ : 0 < P / (N : ℝ) := div_pos hP (Nat.cast_pos.2 hN)
  obtain ⟨hp0, hpP, hopt⟩ := hp
  have h1 := (seg_err α β (P / N) p hβ.le hδ hp0).1
  have h2 := (seg_err α β (P / N) x hβ.le hδ hx0).2
  have h3 := hopt x hx0 hxP
  unfold profit at h3 ⊢
  have h4 : v * (curve α β x - segments (curve α β) (P / N) x) ≤ v * (β * (P / (N : ℝ)) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left h2 hv.le
  have h5 : 0 ≤ v * (curve α β p - segments (curve α β) (P / N) p) := mul_nonneg hv.le h1
  have h6 : v * (β * (P / (N : ℝ)) ^ 2 / 4) = v * β * P ^ 2 / (4 * (N : ℝ) ^ 2) := by ring
  have h7 : v * (curve α β x - segments (curve α β) (P / N) x)
      = v * curve α β x - v * segments (curve α β) (P / N) x := by ring
  have h8 : v * (curve α β p - segments (curve α β) (P / N) p)
      = v * curve α β p - v * segments (curve α β) (P / N) p := by ring
  rw [h7] at h4
  rw [h8] at h5
  linarith

theorem loss_id (α β v c s p : ℝ) (hs : v * α - c = s * (2 * v * β)) :
    profit (curve α β) c v s - profit (curve α β) c v p = v * β * (p - s) ^ 2 := by
  rw [profit_curve, profit_curve]
  linear_combination (s - p) * hs

theorem part3 (α β P v c : ℝ) (hβ : 0 < β) (hP : 0 < P) (hv : 0 < v) (hlo : v * (α - 2 * β * P) < c)
    (hhi : c < v * α) :
    IsDispatch (curve α β) c v P ((v * α - c) / (2 * v * β)) ∧
      ∀ p : ℝ, profit (curve α β) c v ((v * α - c) / (2 * v * β)) - profit (curve α β) c v p
        = v * β * (p - (v * α - c) / (2 * v * β)) ^ 2 := by
  have hvβ : 0 < v * β := mul_pos hv hβ
  have hden : 0 < 2 * v * β := by positivity
  have hs : v * α - c = (v * α - c) / (2 * v * β) * (2 * v * β) := (div_eq_iff hden.ne').1 rfl
  refine ⟨⟨div_nonneg (by linarith) hden.le, ?_, fun x _ _ => ?_⟩, fun p => loss_id α β v c _ p hs⟩
  · rw [div_le_iff₀ hden]
    nlinarith
  · have h := loss_id α β v c _ x hs
    have h2 : 0 ≤ v * β * (x - (v * α - c) / (2 * v * β)) ^ 2 := mul_nonneg hvβ.le (sq_nonneg _)
    linarith

theorem part2 (α β P v c : ℝ) (hβ : 0 < β) (hP : 0 < P) (hv : 0 < v) (η p : ℝ) (hne : c ≠ v * η)
    (hp : IsDispatch (fun x => η * x) c v P p) :
    IsDispatch (curve α β) c v P p ↔
      (c < v * η ∧ c ≤ v * (α - 2 * β * P)) ∨ (v * η < c ∧ v * α ≤ c) := by
  obtain ⟨hp0, hpP, hopt⟩ := hp
  have hvβ : 0 < v * β := mul_pos hv hβ
  have hden : 0 < 2 * v * β := by positivity
  have hs : v * α - c = (v * α - c) / (2 * v * β) * (2 * v * β) := (div_eq_iff hden.ne').1 rfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- the model runs the electrolyzer at full load
    have hpeq : p = P := by
      have h := hopt P hP.le le_rfl
      rw [profit_lin, profit_lin] at h
      by_contra hne'
      have hlt' : p < P := lt_of_le_of_ne hpP hne'
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt')]
    rw [hpeq]
    constructor
    · rintro ⟨-, -, ho⟩
      left
      refine ⟨hlt, ?_⟩
      by_contra hcon
      rw [not_le] at hcon
      rcases lt_or_ge c (v * α) with hca | hca
      · have hps0 : 0 ≤ (v * α - c) / (2 * v * β) := div_nonneg (by linarith) hden.le
        have hpsP : (v * α - c) / (2 * v * β) < P := by
          rw [div_lt_iff₀ hden]
          nlinarith
        have h := ho _ hps0 hpsP.le
        have hid := loss_id α β v c _ P hs
        have hpos : 0 < v * β * (P - (v * α - c) / (2 * v * β)) ^ 2 :=
          mul_pos hvβ (pow_pos (sub_pos.2 hpsP) 2)
        linarith
      · have h := ho 0 le_rfl hP.le
        rw [profit_curve, profit_curve] at h
        nlinarith [mul_pos hvβ (mul_pos hP hP), mul_nonneg hP.le (sub_nonneg.2 hca)]
    · rintro (⟨-, hle⟩ | ⟨hgt, -⟩)
      · refine ⟨hP.le, le_rfl, fun x hx0 hxP => ?_⟩
        rw [profit_curve, profit_curve]
        nlinarith [mul_nonneg (sub_nonneg.2 hxP) (sub_nonneg.2 hle),
          mul_nonneg (mul_nonneg hvβ.le (sub_nonneg.2 hxP)) (sub_nonneg.2 hxP)]
      · exact absurd hgt (not_lt.2 hlt.le)
  · -- the model switches the electrolyzer off
    have hpeq : p = 0 := by
      have h := hopt 0 le_rfl hP.le
      rw [profit_lin, profit_lin] at h
      by_contra hne'
      have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hne')
      nlinarith [mul_pos (sub_pos.2 hgt) hpos]
    rw [hpeq]
    constructor
    · rintro ⟨-, -, ho⟩
      right
      refine ⟨hgt, ?_⟩
      by_contra hcon
      rw [not_le] at hcon
      rcases lt_or_ge (v * (α - 2 * β * P)) c with hca | hca
      · have hps0 : 0 < (v * α - c) / (2 * v * β) := div_pos (by linarith) hden
        have hpsP : (v * α - c) / (2 * v * β) ≤ P := by
          rw [div_le_iff₀ hden]
          nlinarith
        have h := ho _ hps0.le hpsP
        have hid := loss_id α β v c _ 0 hs
        have hpos : 0 < v * β * (0 - (v * α - c) / (2 * v * β)) ^ 2 := by
          have h0 : (0 - (v * α - c) / (2 * v * β)) ^ 2 = ((v * α - c) / (2 * v * β)) ^ 2 := by ring
          rw [h0]
          exact mul_pos hvβ (pow_pos hps0 2)
        linarith
      · have h := ho P hP.le le_rfl
        rw [profit_curve, profit_curve] at h
        nlinarith [mul_pos hvβ (mul_pos hP hP), mul_nonneg hP.le (sub_nonneg.2 hca)]
    · rintro (⟨hlt', -⟩ | ⟨-, hge⟩)
      · exact absurd hlt' (not_lt.2 hgt.le)
      · refine ⟨le_rfl, hP.le, fun x hx0 hxP => ?_⟩
        rw [profit_curve, profit_curve]
        nlinarith [mul_nonneg hx0 (sub_nonneg.2 hge), mul_nonneg hvβ.le (mul_nonneg hx0 hx0)]

end OMA.P_arxiv_2301_05310

open OMA.P_arxiv_2301_05310 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_05310.main := by
  intro α β P v c hβ hP hv
  exact ⟨fun N p hN hp x hx0 hxP => part1 α β P v c hβ hP hv N p hN hp x hx0 hxP,
    fun η p hne hp => part2 α β P v c hβ hP hv η p hne hp,
    fun hlo hhi => part3 α β P v c hβ hP hv hlo hhi⟩
