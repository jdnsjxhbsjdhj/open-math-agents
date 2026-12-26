import OMAStatements.S_mo_294680
import Mathlib

open OMA.S_mo_294680

private lemma finrank_idx_congr {V : Type u} [AddCommGroup V] [Module ℂ V]
    (G : ℤ → Submodule ℂ V) {x y : ℤ} (h : x = y) :
    Module.finrank ℂ (G x) = Module.finrank ℂ (G y) := by
  subst h; rfl

theorem OMA.solution : type_of% @OMA.S_mo_294680.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ W F Fc k l
    have hW0 : twistInc 0 W = W := by funext w; simp [twistInc]
    have hF0 : twistDec 0 F = F := by funext p; simp [twistDec]
    have hWkl : twistInc l (twistInc k W) = twistInc (k + l) W := by
      funext w; dsimp [twistInc]; congr 1; omega
    have hFkl : twistDec l (twistDec k F) = twistDec (k + l) F := by
      funext p; dsimp [twistDec]; congr 1; omega
    have hWmono : Monotone W → Monotone (twistInc k W) :=
      fun h x y hxy => h (by omega)
    have hFanti : Antitone F → Antitone (twistDec k F) :=
      fun h x y hxy => h (by omega)
    have hgrF : ∀ r : ℤ, grDecDim (twistDec k F) r = grDecDim F (r + k) := fun r => by
      have h1 : Module.finrank ℂ (twistDec k F r) = Module.finrank ℂ (F (r + k)) := rfl
      have h2 : Module.finrank ℂ (twistDec k F (r + 1)) = Module.finrank ℂ (F (r + k + 1)) := by
        exact (finrank_idx_congr F (by omega : r + 1 + k = r + k + 1))
      change Module.finrank ℂ (twistDec k F r) - Module.finrank ℂ (twistDec k F (r + 1)) =
        Module.finrank ℂ (F (r + k)) - Module.finrank ℂ (F (r + k + 1))
      rw [h1, h2]
    have hgrW : ∀ w : ℤ, grIncDim (twistInc k W) w = grIncDim W (w + 2 * k) := fun w => by
      have h1 : Module.finrank ℂ (twistInc k W w) = Module.finrank ℂ (W (w + 2 * k)) := rfl
      have h2 : Module.finrank ℂ (twistInc k W (w - 1)) = Module.finrank ℂ (W (w + 2 * k - 1)) := by
        exact (finrank_idx_congr W (by omega : w - 1 + 2 * k = w + 2 * k - 1))
      change Module.finrank ℂ (twistInc k W w) - Module.finrank ℂ (twistInc k W (w - 1)) =
        Module.finrank ℂ (W (w + 2 * k)) - Module.finrank ℂ (W (w + 2 * k - 1))
      rw [h1, h2]
    have hopp : ∀ w : ℤ, IsOpposed F Fc w ↔
        IsOpposed (twistDec k F) (twistDec k Fc) (w - 2 * k) := fun w => by
      constructor
      · intro h p
        dsimp [twistDec]
        have hidx : w - 2 * k - p + 1 + k = w - (p + k) + 1 := by omega
        rw [hidx]
        exact h (p + k)
      · intro h p
        have hp := h (p - k)
        dsimp [twistDec] at hp
        have h1 : p - k + k = p := by omega
        have h2 : w - 2 * k - (p - k) + 1 + k = w - p + 1 := by omega
        rwa [h1, h2] at hp
    have hpure : ∀ w p q : ℤ, IsPure W F Fc w p q →
        IsPure (twistInc k W) (twistDec k F) (twistDec k Fc) (w - 2 * k) (p - k) (q - k) := by
      rintro w p q ⟨hpq, hWbot, hWtop, hFtop, hFbot, hFctop, hFcbot, hO⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, (hopp w).mp hO⟩
      · change W (w - 2 * k - 1 + 2 * k) = ⊥
        have h1 : w - 2 * k - 1 + 2 * k = w - 1 := by omega
        rwa [h1]
      · change W (w - 2 * k + 2 * k) = ⊤
        have h1 : w - 2 * k + 2 * k = w := by omega
        rwa [h1]
      · change F (p - k + k) = ⊤
        have h1 : p - k + k = p := by omega
        rwa [h1]
      · change F (p - k + 1 + k) = ⊥
        have h1 : p - k + 1 + k = p + 1 := by omega
        rwa [h1]
      · change Fc (q - k + k) = ⊤
        have h1 : q - k + k = q := by omega
        rwa [h1]
      · change Fc (q - k + 1 + k) = ⊥
        have h1 : q - k + 1 + k = q + 1 := by omega
        rwa [h1]
    have hspec : ∀ p : ℤ, IsPure W F Fc 0 0 0 →
        IsPure (twistInc (-p) W) (twistDec (-p) F) (twistDec (-p) Fc) (2 * p) p p ∧
          twistInc p (twistInc (-p) W) = W ∧ twistDec p (twistDec (-p) F) = F := by
      intro p h0
      refine ⟨?_, ?_, ?_⟩
      · rcases h0 with ⟨_, hWb, hWt, hFt, hFb, hFct, hFcb, hO⟩
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change W (2 * p - 1 + 2 * (-p)) = ⊥
          have h1 : 2 * p - 1 + 2 * (-p) = 0 - 1 := by omega
          rwa [h1]
        · change W (2 * p + 2 * (-p)) = ⊤
          have h1 : 2 * p + 2 * (-p) = 0 := by omega
          rwa [h1]
        · change F (p + (-p)) = ⊤
          have h1 : p + (-p) = 0 := by omega
          rwa [h1]
        · change F (p + 1 + (-p)) = ⊥
          have h1 : p + 1 + (-p) = 0 + 1 := by omega
          rwa [h1]
        · change Fc (p + (-p)) = ⊤
          have h1 : p + (-p) = 0 := by omega
          rwa [h1]
        · change Fc (p + 1 + (-p)) = ⊥
          have h1 : p + 1 + (-p) = 0 + 1 := by omega
          rwa [h1]
        · intro r
          change IsCompl (F (r + (-p))) (Fc (2 * p - r + 1 + (-p)))
          have h1 : 2 * p - r + 1 + (-p) = 0 - (r + (-p)) + 1 := by omega
          rw [h1]
          exact hO (r + (-p))
      · funext w; dsimp [twistInc]; congr 1; omega
      · funext q; dsimp [twistDec]; congr 1; omega
    exact ⟨hW0, hF0, hWkl, hFkl, hWmono, hFanti, hgrF, hgrW, hopp, hpure, hspec⟩
  · let W : ℤ → Submodule ℂ ℂ := fun w => if 0 ≤ w then ⊤ else ⊥
    let F : ℤ → Submodule ℂ ℂ := fun q => if q ≤ 0 then ⊤ else ⊥
    have hfr_top : ∀ r : ℤ, r ≤ 0 → Module.finrank ℂ (F r) = 1 := fun r hr => by
      have h : F r = ⊤ := if_pos hr
      have : Module.finrank ℂ (F r) = Module.finrank ℂ (⊤ : Submodule ℂ ℂ) := by rw [h]
      rw [this, finrank_top]
      exact Module.finrank_self ℂ
    have hfr_bot : ∀ r : ℤ, ¬ r ≤ 0 → Module.finrank ℂ (F r) = 0 := fun r hr => by
      have h : F r = ⊥ := if_neg hr
      have : Module.finrank ℂ (F r) = Module.finrank ℂ (⊥ : Submodule ℂ ℂ) := by rw [h]
      rw [this, finrank_bot]
    refine ⟨W, F, F, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      dsimp [W]
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact bot_le
      · exact le_rfl
    · intro x y hxy
      dsimp [F]
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact bot_le
      · exact le_rfl
    · intro x y hxy
      dsimp [F]
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact bot_le
      · exact le_rfl
    · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [W]
      · simp [W]
      · simp [F]
      · simp [F]
      · simp [F]
      · simp [F]
      · intro r
        dsimp [F]
        split_ifs with h1 h2
        · omega
        · exact isCompl_top_bot
        · exact isCompl_bot_top
        · omega
    · intro p
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change W (2 * p - 1 + 2 * (-p)) = ⊥; dsimp [W]; split_ifs <;> first | rfl | omega
        · change W (2 * p + 2 * (-p)) = ⊤; dsimp [W]; split_ifs <;> first | rfl | omega
        · change F (p + (-p)) = ⊤; dsimp [F]; split_ifs <;> first | rfl | omega
        · change F (p + 1 + (-p)) = ⊥; dsimp [F]; split_ifs <;> first | rfl | omega
        · change F (p + (-p)) = ⊤; dsimp [F]; split_ifs <;> first | rfl | omega
        · change F (p + 1 + (-p)) = ⊥; dsimp [F]; split_ifs <;> first | rfl | omega
        · intro r
          change IsCompl (F (r + (-p))) (F (2 * p - r + 1 + (-p)))
          dsimp [F]
          split_ifs with h1 h2
          · omega
          · exact isCompl_top_bot
          · exact isCompl_bot_top
          · omega
      · change Module.finrank ℂ (F (p + -p)) - Module.finrank ℂ (F (p + 1 + -p)) = 1
        rw [hfr_top (p + -p) (by omega), hfr_bot (p + 1 + -p) (by omega)]
      · intro r hr
        change Module.finrank ℂ (F (r + -p)) - Module.finrank ℂ (F (r + 1 + -p)) = 0
        by_cases hlt : r < p
        · rw [hfr_top (r + -p) (by omega), hfr_top (r + 1 + -p) (by omega)]
        · rw [hfr_bot (r + -p) (by omega), hfr_bot (r + 1 + -p) (by omega)]
