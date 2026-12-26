import OMAStatements.S_mo_409648
import Mathlib

open OMA.S_mo_409648

theorem OMA.solution : type_of% @OMA.S_mo_409648.main := by
  have hdense : ∀ b2 : ℕ, DenseRange (qCast (b2 := b2)) := by
    intro b2
    exact DenseRange.piMap fun _ : Fin b2 => Rat.denseRange_cast
  refine ⟨hdense, ?_, ?_⟩
  · intro b2 K hKo hKne hcone
    have hex_q : ∃ q : Fin b2 → ℚ, qCast q ∈ K := by
      obtain ⟨v, hv⟩ := (hdense b2).inter_open_nonempty K hKo hKne
      obtain ⟨q, rfl⟩ := hv.2
      exact ⟨q, hv.1⟩
    refine ⟨hex_q, ?_⟩
    obtain ⟨q, hqK⟩ := hex_q
    let D : ℕ := ∏ i : Fin b2, (q i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    let m : Fin b2 → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hcast : zCast m = (D : ℝ) • qCast q := by
      funext i
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
      have hmulD : (q i).den * (D / (q i).den) = D := Nat.mul_div_cancel' hdvd
      have hden_ne : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).pos.ne'
      calc zCast m i
          = ((q i).num : ℝ) * ((D / (q i).den : ℕ) : ℝ) := by
              dsimp only [zCast, m]
              rw [Int.cast_mul, Int.cast_natCast]
        _ = ((q i).num : ℝ) * ((D : ℝ) / ((q i).den : ℝ)) := by
            congr 1
            rw [eq_div_iff hden_ne, mul_comm]
            exact_mod_cast hmulD
        _ = (D : ℝ) * (((q i).num : ℝ) / ((q i).den : ℝ)) := by ring
        _ = ((D : ℝ) • qCast q) i := by simp [qCast, Rat.cast_def]
    have hmK : zCast m ∈ K := by
      rw [hcast]
      exact hcone (D : ℝ) (qCast q) hDposR hqK
    refine ⟨m, hmK, fun h0 hm0 => h0 ?_⟩
    have hz : zCast m = 0 := by rw [hm0]; funext i; simp [zCast]
    rwa [← hz]
  · intro h11 h21
    dsimp only
    refine ⟨by ring, by ring, by norm_num, by norm_num⟩
