import OMAStatements.S_mo_267736
import Mathlib

open OMA.S_mo_267736

theorem OMA.solution : type_of% @OMA.S_mo_267736.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Odd-degree square-zero implies Aomoto d_eta^2 = 0
    intro K _ A _ _ η h2 hskew
    have h2η : (2 : K) • (η * η) = 0 := by
      rw [two_smul]
      calc η * η + η * η = -(η * η) + η * η := by rw [← hskew]
        _ = 0 := neg_add_cancel _
    have h0 : η * η = 0 := by
      have := congr_arg ((2 : K)⁻¹ • ·) h2η
      simpa [smul_smul, inv_mul_cancel₀ h2] using this
    exact ⟨h0, fun x => by rw [← mul_assoc, h0, zero_mul]⟩
  · -- (2) Resonance variety criterion for H^1(A_alpha) != 0
    intro K _ H1 H2 _ _ _ _ w α _
    rw [SetLike.not_le_iff_exists]
    constructor
    · rintro ⟨β, hker, hnot⟩
      exact ⟨β, hker, fun c hc => hnot (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)⟩
    · rintro ⟨β, hker, hnot⟩
      refine ⟨β, hker, fun hmem => ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact hnot c hc.symm
  · -- (3) Aomoto/Koszul complex on Lambda^*(K^3) and exact acyclicity for alpha != 0
    intro K _ α
    refine ⟨?_, ?_, ?_⟩
    · intro c; ext i; fin_cases i <;> simp [aomoto1, aomoto0] <;> ring
    · intro x; simp [aomoto2, aomoto1]; ring
    · intro hne
      have hex : ∃ v : Fin 3 → K, α 0 * v 0 + α 1 * v 1 + α 2 * v 2 = 1 := by
        by_cases h0 : α 0 ≠ 0
        · exact ⟨![(α 0)⁻¹, 0, 0], by simp [mul_inv_cancel₀ h0]⟩
        · push Not at h0
          by_cases h1 : α 1 ≠ 0
          · exact ⟨![0, (α 1)⁻¹, 0], by simp [mul_inv_cancel₀ h1]⟩
          · push Not at h1
            have h2 : α 2 ≠ 0 := by
              intro h2; apply hne; ext i; fin_cases i <;> assumption
            exact ⟨![0, 0, (α 2)⁻¹], by simp [mul_inv_cancel₀ h2]⟩
      obtain ⟨v, hv⟩ := hex
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- H^0 = 0
        intro c hc
        have hsum : (α 0 * v 0 + α 1 * v 1 + α 2 * v 2) * c = 0 := by
          have e0 := congr_fun hc 0
          have e1 := congr_fun hc 1
          have e2 := congr_fun hc 2
          simp only [aomoto0, Pi.zero_apply] at e0 e1 e2
          linear_combination v 0 * e0 + v 1 * e1 + v 2 * e2
        rwa [hv, one_mul] at hsum
      · -- H^1 = 0 via contracting homotopy c = v . x
        intro x hx
        refine ⟨v 0 * x 0 + v 1 * x 1 + v 2 * x 2, ?_⟩
        have e0 := congr_fun hx 0
        have e1 := congr_fun hx 1
        have e2 := congr_fun hx 2
        simp [aomoto1] at e0 e1 e2
        ext i; fin_cases i <;> simp [aomoto0]
        · linear_combination -x 0 * hv - v 1 * e2 + v 2 * e1
        · linear_combination -x 1 * hv - v 2 * e0 + v 0 * e2
        · linear_combination -x 2 * hv - v 0 * e1 + v 1 * e0
      · -- H^2 = 0 via contracting homotopy x = y x v
        intro y hy
        refine ⟨![y 1 * v 2 - y 2 * v 1, y 2 * v 0 - y 0 * v 2, y 0 * v 1 - y 1 * v 0], ?_⟩
        simp [aomoto2] at hy
        ext i; fin_cases i <;> simp [aomoto1]
        · linear_combination -y 0 * hv + v 0 * hy
        · linear_combination -y 1 * hv + v 1 * hy
        · linear_combination -y 2 * hv + v 2 * hy
      · -- H^3 = 0 via y = z * v
        intro z
        refine ⟨fun i => z * v i, ?_⟩
        simp [aomoto2]; linear_combination -z * hv
