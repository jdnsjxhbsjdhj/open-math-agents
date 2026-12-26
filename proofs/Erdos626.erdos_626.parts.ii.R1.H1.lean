import OMAReductions.R_Erdos626_erdos_626_parts_ii_R1

-- Credit: @Oceanswave
/-! Unconditional `m ≤ 2` resolution (`L = 1`), explicit coloring `sSup` bounds on `Erdos626.h m n`,
and log-ratio `Tendsto` bridge (`Erdos626.erdos_626.parts.ii.R1.H1`). -/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R1.H1 := by
  intro h2 m
  by_cases hm : m ≤ 2
  · refine ⟨1, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨2, fun n hn => ?_⟩
    rw [Erdos626.h_of_le_two m n hm]
    have hp : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [div_self hp.ne', dist_self]
    exact hε
  · obtain ⟨L, hL⟩ := h2 m (by omega)
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hL (ε / 2) (by positivity)
    refine ⟨max N 2, fun n hn => ?_⟩
    have hnN : N ≤ n := (le_max_left N 2).trans hn
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    obtain ⟨hup, ⟨G₀, hG₀_girth, hG₀_notcol⟩⟩ := hN n hnN
    have hbdd : BddAbove {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} := by
      refine ⟨n, ?_⟩
      rintro c ⟨G, -, hG⟩
      exact_mod_cast (by simpa [hG, Fintype.card_fin] using G.chromaticNumber_le_card)
    have hfin : G₀.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top n)
        (by simpa [Fintype.card_fin] using G₀.chromaticNumber_le_card)
    let c₀ := G₀.chromaticNumber.toNat
    have hc₀ : G₀.chromaticNumber = c₀ := (ENat.natCast_toNat hfin).symm
    have hmem : c₀ ∈ {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c} :=
      ⟨G₀, hG₀_girth, hc₀⟩
    have hlow : (n : ℝ) ^ (L - ε / 2) ≤ (c₀ : ℝ) := by
      by_contra h
      push Not at h
      have hcol : G₀.Colorable c₀ :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hc₀])
      obtain ⟨col⟩ := hcol
      exact hG₀_notcol c₀ h ⟨col, fun u v h => col.valid h⟩
    have hsup : c₀ ≤ Erdos626.h m n := le_csSup hbdd hmem
    have hlow' : (n : ℝ) ^ (L - ε / 2) ≤ (Erdos626.h m n : ℝ) :=
      hlow.trans (by exact_mod_cast hsup)
    have hnat : Erdos626.h m n ≤ ⌊(n : ℝ) ^ (L + ε / 2)⌋₊ := by
      unfold Erdos626.h
      refine csSup_le ⟨c₀, hmem⟩ ?_
      rintro c ⟨G, hGgirth, hGchi⟩
      obtain ⟨f, hf⟩ := hup G hGgirth
      have hcol : G.Colorable ⌊(n : ℝ) ^ (L + ε / 2)⌋₊ :=
        ⟨SimpleGraph.Coloring.mk f (fun h => hf _ _ h)⟩
      have hle := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
      rw [hGchi] at hle
      exact_mod_cast hle
    have hhigh : (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ (L + ε / 2) := by
      have h : (Erdos626.h m n : ℝ) ≤ (⌊(n : ℝ) ^ (L + ε / 2)⌋₊ : ℝ) := by
        exact_mod_cast hnat
      exact h.trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
    have hpow : (0 : ℝ) < (n : ℝ) ^ (L - ε / 2) := Real.rpow_pos_of_pos hnpos _
    have hpos : (0 : ℝ) < (Erdos626.h m n : ℝ) := lt_of_lt_of_le hpow hlow'
    have hlo : (L - ε / 2) * Real.log (n : ℝ) ≤ Real.log (Erdos626.h m n : ℝ) := by
      have h := Real.log_le_log hpow hlow'
      rwa [Real.log_rpow hnpos] at h
    have hhi : Real.log (Erdos626.h m n : ℝ) ≤ (L + ε / 2) * Real.log (n : ℝ) := by
      have h := Real.log_le_log hpos hhigh
      rwa [Real.log_rpow hnpos] at h
    have hdivlo : L - ε / 2 ≤ Real.log (Erdos626.h m n : ℝ) / Real.log (n : ℝ) :=
      (le_div_iff₀ hp).mpr hlo
    have hdivhi : Real.log (Erdos626.h m n : ℝ) / Real.log (n : ℝ) ≤ L + ε / 2 :=
      (div_le_iff₀ hp).mpr hhi
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
