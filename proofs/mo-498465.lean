import OMAStatements.S_mo_498465
import Mathlib

open OMA.S_mo_498465

theorem OMA.solution : type_of% @OMA.S_mo_498465.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G m n p α β x
    exact ⟨rfl, rfl⟩
  · intro G e n x
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext j; change Fin.cons (α := fun _ => G) e x ((0 : Fin (n + 2)).succAbove j) = x j
      rw [Fin.succAbove_zero, Fin.cons_succ]
    · intro i
      cases n with
      | zero =>
        funext j
        fin_cases i; fin_cases j
        change Fin.cons (α := fun _ => G) e x ((Fin.succ (0 : Fin 1)).succAbove (0 : Fin 1)) = e
        rw [Fin.succAbove_of_castSucc_lt (Fin.succ (0 : Fin 1)) (0 : Fin 1) (Fin.lt_def.mpr (by dsimp; omega)),
          show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, Fin.cons_zero]
      | succ m =>
        funext j
        change Fin.cons (α := fun _ => G) e x (i.succ.succAbove j) =
          Fin.cons (α := fun _ => G) e (fun k => x (i.succAbove k)) j
        refine Fin.cases ?_ ?_ j
        · rw [Fin.cons_zero]
          have h0 : i.succ.succAbove 0 = 0 := by
            rw [Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.lt_def.mpr (by dsimp; omega))]
            rfl
          rw [h0, Fin.cons_zero]
        · intro k
          rw [Fin.cons_succ]
          have hk' : i.succ.succAbove k.succ = (i.succAbove k).succ := by
            by_cases h : k.1 < i.1
            · rw [Fin.succAbove_of_castSucc_lt i.succ k.succ (Fin.lt_def.mpr (by dsimp; omega)),
                Fin.succAbove_of_castSucc_lt i k (Fin.lt_def.mpr (by dsimp; omega))]
              rfl
            · rw [Fin.succAbove_of_le_castSucc i.succ k.succ (Fin.le_def.mpr (by dsimp; omega)),
                Fin.succAbove_of_le_castSucc i k (Fin.le_def.mpr (by dsimp; omega))]
          rw [hk', Fin.cons_succ]
    · intro i
      funext j
      change Fin.cons (α := fun _ => G) e x (i.succ.predAbove j) =
        Fin.cons (α := fun _ => G) e (fun k => x (i.predAbove k)) j
      refine Fin.cases ?_ ?_ j
      · rw [Fin.cons_zero]
        have h0 : i.succ.predAbove 0 = 0 := by
          rw [Fin.predAbove_of_le_castSucc i.succ 0 (Fin.le_def.mpr (by dsimp; omega))]
          rfl
        rw [h0, Fin.cons_zero]
      · intro k
        rw [Fin.cons_succ]
        by_cases h : k.1 ≤ i.1
        · rw [Fin.predAbove_of_le_castSucc i.succ k.succ (Fin.le_def.mpr (by dsimp; omega)),
            Fin.predAbove_of_le_castSucc i k (Fin.le_def.mpr (by dsimp; omega))]
          rfl
        · rw [Fin.predAbove_of_castSucc_lt i.succ k.succ (Fin.lt_def.mpr (by dsimp; omega)),
            Fin.predAbove_of_castSucc_lt i k (Fin.lt_def.mpr (by dsimp; omega)), Fin.pred_succ]
          cases k using Fin.cases with
          | zero => dsimp at h; omega
          | succ r => rfl
    · intro y; funext j; fin_cases j; rfl
  · intro G e x y
    refine ⟨Fin.cons (x 0) y, ?_, ?_⟩
    · funext j; fin_cases j; rfl
    · funext j; fin_cases j; rfl
  · intro G e n f hf
    let z : EGObj G (n + 2) := fun k =>
      if hk : k.1 = 0 then f 1 0 else f 0 ⟨k.1 - 1, by omega⟩
    refine ⟨z, ?_⟩
    intro i
    funext j
    change z (i.succAbove j) = f i j
    by_cases hi0 : i.1 = 0
    · have hieq : i = 0 := Fin.ext hi0
      subst hieq
      have hs : (0 : Fin (n + 3)).succAbove j = j.succ := congrFun Fin.succAbove_zero j
      rw [hs]
      dsimp only [z]
      simp
    · by_cases hj0 : j.1 = 0
      · have hjeq : j = 0 := Fin.ext hj0
        subst hjeq
        have hs : i.succAbove 0 = 0 :=
          Fin.succAbove_of_castSucc_lt i 0 (Fin.lt_def.mpr (by dsimp; omega))
        rw [hs]
        dsimp only [z]
        simp only [Fin.val_zero, ↓reduceDIte]
        by_cases hi1 : i.1 = 1
        · have hieq : i = ⟨1, Nat.succ_lt_succ (Nat.succ_pos (n + 1))⟩ := Fin.ext hi1
          have h1eq : (1 : Fin (n + 3)) = ⟨1, Nat.succ_lt_succ (Nat.succ_pos (n + 1))⟩ :=
            Fin.ext (by change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos (n + 1))))
          rw [hieq, h1eq]
        · have h1lt_n3 : (1 : ℕ) < n + 3 := Nat.succ_lt_succ (Nat.succ_pos (n + 1))
          have hlt : (⟨1, h1lt_n3⟩ : Fin (n + 3)) < i := Fin.lt_def.mpr (by change 1 < i.1; omega)
          have h1lt : (1 : Fin (n + 3)).1 = 1 := by
            change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt h1lt_n3
          have hge2 : 2 ≤ i.1 := by omega
          have hc := congrFun (hf ⟨1, h1lt_n3⟩ i hlt) 0
          change f i ((⟨1, by omega⟩ : Fin (n + 2)).succAbove 0) =
            f ⟨1, h1lt_n3⟩ ((⟨i.1 - 1, by omega⟩ : Fin (n + 2)).succAbove 0) at hc
          have h1 : (⟨1, by omega⟩ : Fin (n + 2)).succAbove 0 = 0 :=
            Fin.succAbove_of_castSucc_lt (⟨1, by omega⟩ : Fin (n + 2)) 0 (Fin.lt_def.mpr (by change 0 < 1; omega))
          have h2 : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)).succAbove 0 = 0 :=
            Fin.succAbove_of_castSucc_lt (⟨i.1 - 1, by omega⟩ : Fin (n + 2)) 0 (Fin.lt_def.mpr (by change 0 < i.1 - 1; omega))
          rw [h1, h2] at hc
          have h1eq : (1 : Fin (n + 3)) = ⟨1, h1lt_n3⟩ := Fin.ext h1lt
          rw [h1eq]; exact hc.symm
      · have hpos : (i.succAbove j).1 ≠ 0 := by
          by_cases h : j.1 < i.1
          · rw [Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr h)]; exact hj0
          · rw [Fin.succAbove_of_le_castSucc i j (Fin.le_def.mpr (by dsimp; omega))]; dsimp; omega
        dsimp only [z]
        rw [dif_neg hpos]
        have hlt : (0 : Fin (n + 3)) < i := Fin.lt_def.mpr (by dsimp; omega)
        have hc := congrFun (hf 0 i hlt) ⟨j.1 - 1, by omega⟩
        change f i ((0 : Fin (n + 2)).succAbove ⟨j.1 - 1, by omega⟩) =
          f 0 ((⟨i.1 - 1, by omega⟩ : Fin (n + 2)).succAbove ⟨j.1 - 1, by omega⟩) at hc
        have h1 : (0 : Fin (n + 2)).succAbove ⟨j.1 - 1, by omega⟩ = j := by
          rw [Fin.succAbove_zero]; exact Fin.ext (by dsimp; omega)
        have h2 : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)).succAbove ⟨j.1 - 1, by omega⟩ =
            ⟨(i.succAbove j).1 - 1, by omega⟩ := by
          apply Fin.ext
          by_cases h : j.1 < i.1
          · have hs := Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr h)
            have ht := Fin.succAbove_of_castSucc_lt (⟨i.1 - 1, by omega⟩ : Fin (n + 2)) ⟨j.1 - 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp; omega))
            simp only [ht, hs, Fin.val_castSucc]
          · have hs := Fin.succAbove_of_le_castSucc i j (Fin.le_def.mpr (by dsimp; omega))
            have ht := Fin.succAbove_of_le_castSucc (⟨i.1 - 1, by omega⟩ : Fin (n + 2)) ⟨j.1 - 1, by omega⟩
              (Fin.le_def.mpr (by dsimp; omega))
            simp only [ht, hs, Fin.val_succ]; omega
        rw [h1, h2] at hc
        exact hc.symm
  · intro G M e
    refine ⟨
      { toFun := fun f => f.1 0 (fun _ => e)
        invFun := fun m => ⟨fun _ _ => m, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
        left_inv := fun f => by
          apply Subtype.ext; funext n x
          have hconst : ∀ k (y : EGObj G k), f.1 k y = f.1 0 (fun _ => e) := by
            intro k y
            have h1 : f.1 (k + 1) (egExtra e y) = f.1 k y :=
              (f.2.1 k 0 (egExtra e y)).symm.trans (congrArg (f.1 k) (by
                funext j; change Fin.cons (α := fun _ => G) e y ((0 : Fin (k + 2)).succAbove j) = y j
                rw [Fin.succAbove_zero, Fin.cons_succ]))
            have hiter : ∀ m (w : EGObj G m), f.1 m w = f.1 0 (fun _ => w 0) := by
              intro m
              induction m with
              | zero => intro w; exact congrArg (f.1 0) (funext fun j => by fin_cases j; rfl)
              | succ m ih =>
                intro w
                calc f.1 (m + 1) w = f.1 m (egFace (Fin.last (m + 1)) w) := (f.2.1 m (Fin.last (m + 1)) w).symm
                  _ = f.1 0 (fun _ => egFace (Fin.last (m + 1)) w 0) := ih _
                  _ = f.1 0 (fun _ => w 0) := by
                      exact congrArg (f.1 0) (funext fun _ => by
                        change w ((Fin.last (m + 1)).succAbove 0) = w 0
                        rw [Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) 0 (Fin.lt_def.mpr (by dsimp; omega))]
                        rfl)
            have h0eq : ∀ a b : G, f.1 0 (fun _ => a) = f.1 0 (fun _ => b) := by
              intro a b
              let w : EGObj G 1 := Fin.cons a (fun _ => b)
              have ha := f.2.1 0 1 w
              have hb := f.2.1 0 0 w
              have hwa : egFace 1 w = fun _ => a := by funext j; fin_cases j; rfl
              have hwb : egFace 0 w = fun _ => b := by funext j; fin_cases j; rfl
              rw [hwa] at ha; rw [hwb] at hb
              exact ha.trans hb.symm
            exact (hiter k y).trans (h0eq (y 0) e)
          exact (hconst n x).symm
        right_inv := fun _ => rfl }⟩
  · intro G _ n g h x
    exact ⟨fun _ => rfl, funext fun i => (mul_assoc _ _ _).symm, fun hi => by
      have h0 := congrFun hi 0
      dsimp only [egRightAct] at h0
      exact mul_left_cancel (h0.trans (mul_one (x 0)).symm)⟩
