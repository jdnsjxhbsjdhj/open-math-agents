import OMAReductions.R_Erdos1052_erdos_1052_R47_H2_R1

private lemma pow_mod_eight (x : ZMod 8) (e : ℕ)
    (h : 1 + x ^ e = 0) : x = 7 := by
  induction e using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero] at h
    exact absurd h (by decide)
  | one =>
    rw [pow_one] at h
    exact (by decide : ∀ y : ZMod 8, 1 + y = 0 → y = 7) x h
  | more n ih _ =>
    rw [pow_add] at h
    exact ih ((by decide : ∀ y z : ZMod 8, 1 + y * z ^ 2 = 0 → 1 + y = 0) _ _ h)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R47_H2_R1.H1 := by
  intro a p e hp hd
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! h
  have hd8 : 8 ∣ 1 + p ^ e :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) (by positivity)).mpr h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd8
  push_cast at hz
  have h7 := congrArg ZMod.val (pow_mod_eight _ _ hz)
  rw [ZMod.val_natCast] at h7
  change p % 8 = 7 at h7
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr h7)
  have ha := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at ha
  have hs : IsSquare (-1 : ZMod p) := by
    refine ⟨x ^ a, ?_⟩
    rw [← mul_pow, ← hx]
    exact (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ha)).symm
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) (by omega)
