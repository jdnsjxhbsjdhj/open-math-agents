import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R1

namespace OMA.R_Erdos1029_erdos_1029_R2_H2_R1_H2_R1

open SimpleGraph Filter

/-- Ordinary monotonicity before normalization. -/
def H1 : Prop := Monotone diagonalRamsey

/-- Bounded recovery time. Only one of the next D sizes needs to match
the current normalized value. This sufficient condition may be stronger
than the desired comparison, which allows arbitrarily long shallow dips. -/
def H2 : Prop :=
  ∃ D K : ℕ, ∀ k : ℕ, K ≤ k → ∃ j : ℕ, k < j ∧ j ≤ k + D ∧ ((diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))) ≤ ((diagonalRamsey j : ℝ) / ((j : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 2)))

theorem ordinary_monotonicity : H1 := by
  have eqn (k : ℕ) : diagonalRamsey k = sInf {n | ∀ G : SimpleGraph (Fin n),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} := by
    simp only [diagonalRamsey, classicalRamsey, graphRamsey,
      not_and_or, not_cliqueFree_iff_top_isContained]
  intro k m hkm
  rw [eqn k, eqn m]
  apply Nat.sInf_le
  have hm : sInf {n | ∀ G : SimpleGraph (Fin n),
      ¬ (G.CliqueFree m ∧ Gᶜ.CliqueFree m)} ∈
      {n | ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree m ∧ Gᶜ.CliqueFree m)} :=
    Nat.sInf_mem ⟨_, OMA.R_Erdos1029_erdos_1029_R2.forcesClique_choose m⟩
  intro G h
  exact hm G ⟨CliqueFree.mono hkm h.1, CliqueFree.mono hkm h.2⟩

lemma window_bound (h : H1) (D k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hw : m ≤ k + D) :
    ((diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))) ≤ (((D : ℝ) + 1) * 2 ^ ((D : ℝ) / 2)) * ((diagonalRamsey m : ℝ) / ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2))) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : 1 ≤ m := hk.trans hkm
  have hw' : (m : ℝ) ≤ (k : ℝ) + D := by exact_mod_cast hw
  have hs : ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2)) ≤ (((D : ℝ) + 1) * 2 ^ ((D : ℝ) / 2)) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by
    calc
      _ ≤ (((D : ℝ) + 1) * k) * 2 ^ ((D : ℝ) / 2 + (k : ℝ) / 2) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · nlinarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) D)]
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
  have sk : 0 < ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by positivity
  have sm : 0 < ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ sk sm]
  calc
    _ ≤ (diagonalRamsey m : ℝ) * ((((D : ℝ) + 1) * 2 ^ ((D : ℝ) / 2)) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))) :=
      mul_le_mul (by exact_mod_cast (show diagonalRamsey k ≤ diagonalRamsey m from h hkm))
        hs sm.le (by positivity)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2_H2_R1.H2 := by
  rintro h ⟨D, K, recover⟩
  apply OMA.R_Erdos1029_erdos_1029_R2_H2_R1.gauge_of_quasimonotone
  refine ⟨((D : ℝ) + 1) * 2 ^ ((D : ℝ) / 2), by positivity,
    eventually_atTop.mpr ⟨max K 1, ?_⟩⟩
  intro k hk m hkm
  change ((diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))) ≤ _ * ((diagonalRamsey m : ℝ) / ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2)))
  suffices aux : ∀ n i : ℕ, max K 1 ≤ i → i ≤ m → m - i ≤ n →
      ((diagonalRamsey i : ℝ) / ((i : ℝ) * (2 : ℝ) ^ ((i : ℝ) / 2))) ≤ (((D : ℝ) + 1) * 2 ^ ((D : ℝ) / 2)) * ((diagonalRamsey m : ℝ) / ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2))) from
    aux (m - k) k hk hkm le_rfl
  intro n
  induction n with
  | zero =>
    intro i hi him hn
    exact window_bound h D i m (by omega) him (by omega)
  | succ n ih =>
    intro i hi him hn
    by_cases hw : m ≤ i + D
    · exact window_bound h D i m (by omega) him hw
    obtain ⟨j, hij, hj, hr⟩ := recover i (by omega)
    exact hr.trans (ih j (by omega) (by omega) (by omega))

end OMA.R_Erdos1029_erdos_1029_R2_H2_R1_H2_R1
