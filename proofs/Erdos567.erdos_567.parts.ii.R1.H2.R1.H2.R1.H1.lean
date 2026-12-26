import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma cubeBound (m : ℕ) (hm : 0 < m) :
    ∃ d : ℕ, m ≤ d^3 ∧ d^3 ≤ 8*m := by
  have ex : ∃ d : ℕ, m ≤ d^3 := ⟨m, Nat.le_self_pow (by decide) _⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  have h := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero => simp [e] at h; omega
  | succ a =>
    have ha : a^3 < m := lt_of_not_ge (Nat.find_min ex (show a < Nat.find ex by omega))
    by_cases hz : a = 0
    · subst a; norm_num; omega
    calc
      _ ≤ (2*a)^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow]; omega

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1.H1 := by
  classical
  refine ⟨16777216, ?_⟩
  intro c hc n hn H hi
  let E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  let m := E.card
  have hnm : n ≤ 2*m := by
    have sub : univ ⊆ E.image Prod.fst ∪ E.image Prod.snd := by
      intro v _
      obtain ⟨w, hw⟩ := hi v
      rcases hw.ne.lt_or_gt with l | l
      · exact mem_union_left _ (mem_image.mpr ⟨(v,w), mem_filter.mpr
          ⟨mem_univ _, l, hw⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(w,v), mem_filter.mpr
          ⟨mem_univ _, l, hw.symm⟩, rfl⟩)
    simpa [two_mul, m] using (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  intro _ N he C no
  change N = c*m at he
  have big : 16777216*m ≤ N := by rw [he]; exact Nat.mul_le_mul_right m hc
  have pos : 0 < N := by omega
  obtain ⟨d, hd, hd'⟩ := cubeBound m (by omega)
  obtain ⟨t, ht, ht'⟩ := cubeBound N pos
  have scale : 128*d ≤ t := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    omega
  have tp : 1 ≤ t^2 := by
    have : 0 < t := Nat.pos_of_ne_zero (by intro e; simp [e] at ht; omega)
    exact Nat.pow_pos this
  let D := 3*t^2
  let U := fun x : Fin N => univ.filter (C.Adj x)
  let B := univ.filter (fun x => D < (U x).card)
  let T : Finset (Fin 3 ↪ Fin N) := univ
  let r := fun (x : Fin N) (a : Fin 3 ↪ Fin N) => ∀ i, C.Adj x (a i)
  have count : B.card * (2*t^2)^3 ≤ T.card * 2 := by
    apply card_mul_le_card_mul r
    · intro x hx
      have high : 3*t^2 < (U x).card := (mem_filter.mp hx).2
      let f : (Fin 3 ↪ ↥(U x)) → (Fin 3 ↪ Fin N) :=
        fun a => a.trans (Function.Embedding.subtype _)
      calc
        _ ≤ ((U x).card + 1 - 3)^3 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (U x).card.descFactorial 3 := Nat.pow_sub_le_descFactorial _ _
        _ = (univ : Finset (Fin 3 ↪ ↥(U x))).card := by simp
        _ ≤ _ := by
          apply card_le_card_of_injOn f
          · intro a _
            exact mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp (a i).property).2⟩
          · intro a _ b _ e
            exact Function.Embedding.ext fun i => Subtype.ext
              (congrArg (fun g : Fin 3 ↪ Fin N => g i) e)
    · intro a _
      by_contra! h
      let V := B.bipartiteBelow r a
      obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin 3) ≤ Fintype.card ↥V by
          rw [Fintype.card_fin, Fintype.card_coe]; exact h)
      have adj (i j : Fin 3) : C.Adj (b i).val (a j) :=
        (mem_filter.mp (b i).property).2 j
      exact no ⟨fun i => (b i).val, a, fun _ _ e => b.injective (Subtype.ext e),
        a.injective, fun i j => (adj i j).ne, adj⟩
  have small : 2*B.card ≤ N := by
    have upper : T.card ≤ N^3 := by
      simp only [T, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*N^2 by positivity)
    calc
      _ = B.card * (4*N^2) := by ring
      _ ≤ B.card * (4*(t^3)^2) := by gcongr
      _ ≤ B.card * (2*t^2)^3 := by ring_nf; omega
      _ ≤ T.card * 2 := count
      _ ≤ N^3 * 2 := Nat.mul_le_mul_right _ upper
      _ = _ := by ring
  have room : 128*(d*D) ≤ 24*N := calc
    _ = 128*d * (3*t^2) := by unfold D; ring
    _ ≤ t * (3*t^2) := Nat.mul_le_mul_right _ scale
    _ = 3*t^3 := by ring
    _ ≤ _ := by omega
  have size : Bᶜ.card = N - B.card := by simp [card_compl]
  refine ⟨d, D, Bᶜ, hd, by omega, by omega, ?_⟩
  intro x hx
  exact le_of_not_gt fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _, h⟩)
