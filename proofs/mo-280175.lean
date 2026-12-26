import OMAStatements.S_mo_280175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280175.main := by
  have p1 : 1 / Real.pi < 1 / 3.14159265358979323846 :=
    one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_d20
  have p2 : 1 / 3.14159265358979323847 < 1 / Real.pi :=
    one_div_lt_one_div_of_lt Real.pi_pos Real.pi_lt_d20
  have a1 : (1.414213562373095048801688724209 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have a2 : Real.sqrt 2 < (1.414213562373095048801688724210 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have b1 : (4.358898943540673552236981983859 : ℝ) < Real.sqrt 19 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have b2 : Real.sqrt 19 < (4.358898943540673552236981983860 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have c1 : (3.316624790355399849114932736670 : ℝ) < Real.sqrt 11 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have c2 : Real.sqrt 11 < (3.316624790355399849114932736671 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hs : 0 < 466578 * Real.sqrt 19 := by positivity
  have g1 : OMA.S_mo_280175.G190 < 1 / 3.14159265358979323847 - 528 / 10 ^ 19 := by
    unfold OMA.S_mo_280175.G190
    rw [div_lt_iff₀ hs]
    norm_num at *
    linarith
  have g2 : 1 / 3.14159265358979323846 - 529 / 10 ^ 19 < OMA.S_mo_280175.G190 := by
    unfold OMA.S_mo_280175.G190
    rw [lt_div_iff₀ hs]
    norm_num at *
    linarith
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · unfold OMA.S_mo_280175.G253
    norm_num at p1 p2 c1 c2 ⊢
    constructor <;> linarith
  · unfold OMA.S_mo_280175.G58
    norm_num at p1 p2 a1 a2 ⊢
    constructor <;> linarith
