import OMAStatements.S_mo_138724
import Mathlib

open OMA.S_mo_138724

private lemma hockey_stick (n d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), Nat.choose (n + k) k) = Nat.choose (n + 1 + d) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega,
      Nat.choose_succ_succ, show n + (d + 1) = n + 1 + d by omega, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_138724.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V1 V0 _ _ _ _ _ _ _ δ
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range δ)
    have hr := LinearMap.finrank_range_add_finrank_ker δ
    refine ⟨by omega, fun hinj => ?_⟩
    have hk : Module.finrank K (LinearMap.ker δ) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    omega
  · intro n
    induction n with
    | zero =>
      intro d
      have heq : homogExps 0 d = {fun _ : Fin 1 => d} := by
        ext e
        simp only [homogExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, h0⟩; funext i; fin_cases i; exact h0
        · rintro rfl; exact ⟨fun _ => by dsimp only; omega, rfl⟩
      rw [heq, Finset.card_singleton, zero_add, Nat.choose_self]
    | succ n ih =>
      intro d
      have hpart : (homogExps (n + 1) d).card =
          ∑ k ∈ Finset.range (d + 1), (homogExps n (d - k)).card := by
        have hbi : (homogExps (n + 1) d).card =
            ((Finset.range (d + 1)).sigma (fun k => homogExps n (d - k))).card := by
          refine Finset.card_bij (fun e _ => ⟨e (Fin.last (n + 1)), Fin.init e⟩) ?_ ?_ ?_
          · intro e he
            simp only [homogExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at he
            have hsum : (∑ i : Fin (n + 1), Fin.init e i) + e (Fin.last (n + 1)) = d := by
              simpa [Fin.sum_univ_castSucc, Fin.init] using he.2
            refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
            simp only [homogExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
            refine ⟨fun i => ?_, by omega⟩
            have hi := he.1 i.castSucc
            have hle : Fin.init e i ≤ ∑ j : Fin (n + 1), Fin.init e j :=
              Finset.single_le_sum (f := Fin.init e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          · intro e1 _ e2 _ h
            have hlast : e1 (Fin.last (n + 1)) = e2 (Fin.last (n + 1)) := congrArg Sigma.fst h
            have hinit : Fin.init e1 = Fin.init e2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
            funext i
            refine Fin.lastCases hlast (fun j => congrFun hinit j) i
          · intro q hq
            have h1 := Finset.mem_sigma.mp hq
            have hk : q.1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1.1)
            have h2 := h1.2
            simp only [homogExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at h2
            refine ⟨Fin.snoc q.2 q.1, ?_, ?_⟩
            · simp only [homogExps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
              refine ⟨fun i => ?_, ?_⟩
              · refine Fin.lastCases (by simp; omega) (fun j => by
                  simp only [Fin.snoc_castSucc]; have := h2.1 j; omega) i
              · rw [Fin.sum_univ_castSucc]
                simp only [Fin.snoc_castSucc, Fin.snoc_last, h2.2]; omega
            · refine Sigma.ext (by simp) (heq_of_eq (by funext j; simp [Fin.init]))
        rw [hbi, Finset.card_sigma]
      rw [hpart]
      have hsum : (∑ k ∈ Finset.range (d + 1), (homogExps n (d - k)).card) =
          ∑ j ∈ Finset.range (d + 1), Nat.choose (n + j) j := by
        simp_rw [ih]
        exact Finset.sum_range_reflect (fun j => Nat.choose (n + j) j) (d + 1)
      rw [hsum, hockey_stick]
  · intro K _ n e d f hf hfh g1 g2 heq
    exact ⟨mul_left_cancel₀ hf heq, fun hg => hfh.mul hg⟩
  · intro r m
    refine ⟨∑ j : Fin r, (-m j).toNat, fun j => ?_⟩
    have hle : (-m j).toNat ≤ ∑ i : Fin r, (-m i).toNat :=
      Finset.single_le_sum (f := fun i : Fin r => (-m i).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
