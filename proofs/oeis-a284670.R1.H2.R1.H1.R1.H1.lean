import OMAReductions.R_oeis_a284670_R1_H2_R1_H1_R1

-- Credit: @bdolan02
-- Source: OEIS A284670, formalized by @sntntHb. The bounded digit test
-- adapts @faddat's proof of oeis-a284670.R1.H1. See also @SultanovIlnur's
-- odd interval in PR #367266. Here we certify all 500 even exponents.

namespace A284670Even

/-- Stop at the end of the expansion so a leading zero cannot count. -/
def occurs (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | r + 1, x => x != 0 && (x % 10 == d || occurs d r (x / 10))

lemma occurs_sound (d r x : ℕ) (h : occurs d r x = true) :
    d ∈ Nat.digits 10 x := by
  induction r generalizing x with
  | zero => simp [occurs] at h
  | succ r ih =>
    simp only [occurs, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h.1, List.mem_cons]
    exact h.2.imp Eq.symm (ih _)

def complete (k : ℕ) : Bool :=
  (List.range 10).all fun d => occurs d 83 (5 ^ k)

lemma complete_sound (k : ℕ) (h : complete k = true) :
    (Nat.digits 10 (5 ^ k)).toFinset = Finset.range 10 := by
  ext d
  rw [List.mem_toFinset, Finset.mem_range]
  simp only [complete, List.all_eq_true, List.mem_range] at h
  exact ⟨Nat.digits_lt_base (by decide), fun hd => occurs_sound d _ _ (h d hd)⟩

def block (a count : ℕ) : Bool :=
  (List.range count).all fun i => complete (a + 2 * i)

lemma block_sound {a count k : ℕ} (h : block a count = true)
    (i : ℕ) (hi : i < count) (hk : k = a + 2 * i) :
    (Nat.digits 10 (5 ^ k)).toFinset = Finset.range 10 := by
  simp only [block, List.all_eq_true, List.mem_range] at h
  exact complete_sound k (hk.symm ▸ h i hi)

theorem table : block 10002 500 = true := by decide +kernel

end A284670Even

theorem OMA.solution : OMA.R_oeis_a284670_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi heven _
  obtain ⟨m, hm⟩ := heven
  exact A284670Even.block_sound (k := k) A284670Even.table (m - 5001)
    (by omega) (by omega)
