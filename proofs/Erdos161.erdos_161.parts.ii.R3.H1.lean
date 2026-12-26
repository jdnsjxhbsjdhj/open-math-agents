import OMAReductions.R_Erdos161_erdos_161_parts_ii_R3

-- Credit: @Oceanswave
/-! Threshold nonemptiness (`n + 1`), density-monotonicity, and `=Θ`-synthesis bridge
(`Erdos161.erdos_161.parts.ii.R3.H1`). -/

open Filter Asymptotics

private lemma balancedColoringThreshold_mono {n t : ℕ} {α β : ℝ} (hαβ : α ≤ β) :
    Hypergraph.balancedColoringThreshold n t α ≤ Hypergraph.balancedColoringThreshold n t β := by
  unfold Hypergraph.balancedColoringThreshold
  have hne : {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
      ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
      0 < count ∧ β * (X.card.choose t : ℝ) ≤ count}.Nonempty := by
    refine ⟨n + 1, fun _ => true, fun X hX => ?_⟩
    have hle : X.card ≤ n := by
      simpa using Finset.card_le_univ X
    omega
  have hsub :
      {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ β * (X.card.choose t : ℝ) ≤ count} ⊆
      {m : ℕ | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
        ∀ b : Bool, let count := ((X.powersetCard t).filter (fun e ↦ c e = b)).card
        0 < count ∧ α * (X.card.choose t : ℝ) ≤ count} := by
    rintro m ⟨c, hc⟩
    refine ⟨c, fun X hX b => ?_⟩
    obtain ⟨hpos, hβ⟩ := hc X hX b
    refine ⟨hpos, ?_⟩
    exact (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)).trans hβ
  exact csInf_le_csInf (OrderBot.bddBelow _) hne hsub

theorem OMA.solution : OMA.R_Erdos161_erdos_161_parts_ii_R3.H1 := by
  intro h2 t ht α β hα0 hα1 hβ0 hβ1
  set δ : ℝ := min (min α β) (min (1 / 2 - α) (1 / 2 - β))
  have hδ : 0 < δ := lt_min (lt_min hα0 hβ0) (lt_min (by linarith) (by linarith))
  set k : ℕ := max 3 ⌈1 / δ⌉₊
  have hk : 3 ≤ k := le_max_left _ _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hinv : 1 / (k : ℝ) ≤ δ := by
    have h : 1 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 ⌈1 / δ⌉₊))
    rw [div_le_iff₀ hkpos]
    rw [div_le_iff₀ hδ] at h
    linarith
  have alo : 1 / (k : ℝ) ≤ α := hinv.trans ((min_le_left _ _).trans (min_le_left _ _))
  have blo : 1 / (k : ℝ) ≤ β := hinv.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ahi : α ≤ 1 / 2 - 1 / (k : ℝ) := by
    have h := hinv.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have bhi : β ≤ 1 / 2 - 1 / (k : ℝ) := by
    have h := hinv.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨C, N, hCN⟩ := h2 t ht k hk
  have hnat (x y : ℝ) (hx : x ≤ 1 / 2 - 1 / (k : ℝ))
      (hy : 1 / (k : ℝ) ≤ y) (n : ℕ) (hn : N ≤ n) :
      Hypergraph.balancedColoringThreshold n t x ≤
        C * Hypergraph.balancedColoringThreshold n t y :=
    (balancedColoringThreshold_mono hx).trans
      ((hCN n hn).trans (Nat.mul_le_mul_left C (balancedColoringThreshold_mono hy)))
  have hO (x y : ℝ) (hx : x ≤ 1 / 2 - 1 / (k : ℝ))
      (hy : 1 / (k : ℝ) ≤ y) :
      (fun n ↦ (Hypergraph.balancedColoringThreshold n t x : ℝ)) =O[atTop]
        (fun n ↦ (Hypergraph.balancedColoringThreshold n t y : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(C : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hnat x y hx hy n hn
  exact ⟨hO α β ahi blo, hO β α bhi alo⟩
