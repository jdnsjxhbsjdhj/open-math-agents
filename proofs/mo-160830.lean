import OMAStatements.S_mo_160830

/-!
Source: https://mathoverflow.net/questions/160830
Credit: @Kay0k1

First-order quantified tense logic (K_t + BF and partial-order extensions):
1. Soundness of the Barcan formulas (BF_G, BF_H) and Converse Barcan formulas
   (CBF_G, CBF_H) over every constant-domain temporal Kripke frame (W, R).
2. Soundness of the tense interaction axioms (phi -> G P phi, phi -> H F phi)
   on all frames, and reflexivity/transitivity axioms (G phi -> phi,
   H phi -> phi, G phi -> G G phi, H phi -> H H phi) on partial-order frames.
3. Canonical-frame converse duality and partial-order properties for sets of
   maximally consistent theories validating K_t, T, and 4.
4. Explicit 2-world partial-order expanding-domain countermodel showing the
   future Barcan formula fails when domains are not constant.
Does not formalize the full Henkin-Lindenbaum completeness construction for
unbounded languages.
-/

open OMA.S_mo_160830

theorem OMA.solution : type_of% @OMA.S_mo_160830.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W D M w ρ i φ
    refine ⟨fun h v hv d => h d v hv,
            fun h d v hv => h v hv d,
            fun h v hv d => h d v hv,
            fun h d v hv => h v hv d⟩
  · intro W D M w ρ φ
    constructor
    · intro hφ v hv hH
      exact hH w hv hφ
    · intro hφ v hv hG
      exact hG w hv hφ
  · intro W D M hRefl hTrans w ρ φ
    refine ⟨fun h => h w (hRefl w),
            fun h => h w (hRefl w),
            fun h u hwu v huv => h v (hTrans w u v hwu huv),
            fun h u huw v hvu => h v (hTrans v u w hvu huw)⟩
  · intro W hTot hCons hGP hHF hHnn hGnn hT h4
    intro Rg
    refine ⟨?_, ?_, ?_⟩
    · intro w hw v hv
      constructor
      · intro hRg φ hHv
        rcases hTot w hw φ with hφ | hneg
        · exact hφ
        · have hGPw : TForm.G (TForm.P φ.neg) ∈ w := hGP w hw φ.neg hneg
          have hPv : TForm.P φ.neg ∈ v := hRg _ hGPw
          exact False.elim (hCons v hv (TForm.H φ.neg.neg) ⟨hHnn v hv φ hHv, hPv⟩)
      · intro hRh φ hGw
        rcases hTot v hv φ with hφ | hneg
        · exact hφ
        · have hHFv : TForm.H (TForm.F φ.neg) ∈ v := hHF v hv φ.neg hneg
          have hFw : TForm.F φ.neg ∈ w := hRh _ hHFv
          exact False.elim (hCons w hw (TForm.G φ.neg.neg) ⟨hGnn w hw φ hGw, hFw⟩)
    · intro w hw φ hGw
      exact hT w hw φ hGw
    · intro w hw u hu v hv hwu huv φ hGw
      exact huv φ (hwu (TForm.G φ) (h4 w hw φ hGw))
  · let M : EModel Bool Bool :=
      { R := fun a b => a = false ∨ b = true
        dom := fun a d => a = true ∨ d = false
        mono := by
          intro w v hR d hd
          cases w <;> cases v <;> cases d <;> simp_all
        val := fun _ _ d => d = false }
    refine ⟨M, fun _ => false, ?_, ?_, ?_, ?_⟩
    · intro a; cases a <;> simp [M]
    · intro a b c hab hbc; cases a <;> cases b <;> cases c <;> simp_all [M]
    · intro a b hab hba; cases a <;> cases b <;> simp_all [M]
    · intro h
      have hprem : esat M false (fun _ => false) (.all 0 (.G (.atom 0 0))) := by
        intro d hd v hv
        have hd0 : d = false := hd.resolve_left (by decide)
        simp [esat, M, hd0]
      have hconc := h hprem true (Or.inl rfl) true (Or.inl rfl)
      simp [esat, M] at hconc
