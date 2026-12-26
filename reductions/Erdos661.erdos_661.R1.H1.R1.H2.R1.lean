import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1

open Filter

namespace OMA.R_Erdos661_erdos_661_R1_H1_R1_H2_R1

/-- At dyadic sizes allow up to one exceptional pair per four rows. -/
def H1 : Prop :=
  ∀ c : ℕ, 0 < c → ∀ᶠ m : ℕ in atTop,
    ∃ (p : (Fin (2^m) ⊕ Fin (2^m)) ↪ ℝ × ℝ) (D : Finset ℝ)
      (E : Finset (Fin (2^m) × Fin (2^m))),
      (c * D.card)^2 * m ≤ (2^m)^2 ∧ 4 * E.card ≤ 2^m ∧
      ∀ i j, (i,j) ∉ E →
        ((p (.inl i)).1 - (p (.inr j)).1)^2 +
        ((p (.inl i)).2 - (p (.inr j)).2)^2 ∈ D

/-- The sum of the two coordinate outer products realizes squared differences. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι ↪ ℝ × ℝ),
    ∃ G : Matrix ι ι ℝ, G.PosSemidef ∧ G.rank ≤ 2 ∧
      ∀ i j, G i i + G j j - 2 * G i j =
        ((p i).1 - (p j).1)^2 + ((p i).2 - (p j).2)^2

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R1_H1_R1.H2 := by
  classical
  intro configs gram k hk
  obtain ⟨t, ht⟩ := eventually_atTop.1 (configs (4*k) (by omega))
  filter_upwards [eventually_ge_atTop (2^t : ℕ)] with n hn
  let m := Nat.log 2 n + 2
  have hm : t ≤ m := le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2) hn)
    (Nat.le_add_right _ _)
  have lo : 2*n ≤ 2^m := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    unfold m
    rw [pow_succ]
    omega
  have hi : 2^m ≤ 4*n := by
    have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
    have h := Nat.pow_log_le_self 2 pos.ne'
    unfold m
    rw [pow_add]
    omega
  obtain ⟨p,D,E,budget,errors,good⟩ := ht m hm
  let f := Fin.castLEEmb lo
  let g := Function.Embedding.sumMap f f
  let x := g.trans p
  obtain ⟨G,hp,hr,hq⟩ := gram _ x
  refine ⟨G,D,hp,hr,?_,?_,?_⟩
  · have h : 16 * ((k * D.card)^2 * (Nat.log 2 n + 1)) ≤ 16 * n^2 := by
      calc
        _ ≤ ((4*k)*D.card)^2 * m := by
          rw [mul_assoc 4, mul_pow 4, mul_assoc (4^2)]
          exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ (Nat.le_succ _))
        _ ≤ (2^m)^2 := budget
        _ ≤ (4*n)^2 := Nat.pow_le_pow_left hi _
        _ = _ := by ring
    omega
  · intro i j hij
    simp only [hq]
    by_contra! h
    apply hij
    apply x.injective
    apply Prod.ext
    · by_contra ne
      exact (not_lt_of_ge h) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (sq_nonneg _))
    · by_contra ne
      exact (not_lt_of_ge h) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))
  · intro M _ _ bad
    have bound : M.card ≤ E.card := by
      apply Finset.card_le_card_of_injOn (fun e => (f e.1, f e.2))
      · intro e he
        by_contra h
        apply bad e he
        simp only [hq]
        exact good _ _ h
      · intro a _ b _ hab
        exact Prod.ext (f.injective (congrArg Prod.fst hab))
          (f.injective (congrArg Prod.snd hab))
    omega

end OMA.R_Erdos661_erdos_661_R1_H1_R1_H2_R1
