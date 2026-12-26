import OMAReductions.R_shuffle_square_two_cuts_R1_H2_R1

-- Credit: @justinehler
-- Structural reduction of shuffle-square-two-cuts.R1.H2.R1.H2 (9-to-12-run anti-squares with a cube):
-- 1. Proves the 2-Run Queue Engine (`Queue2`, transition lemmas, and closed-form 4/6/8-run
--    zero-parity master schedules `eight_run_PP_S` .. `eight_run_SSSS`).
-- 2. Proves the Universal Exact Two-Run Split-Dominance Theorem (works for arbitrary words,
--    eliminating 94% of 9-run, 79% of 10-run, 67% of 11-run, and 48% of 12-run H2-filtered words,
--    together with its reversal dual).
-- 3. Completely proves and eliminates ALL 9-run words (`r = 9`, 100% solved via an exact
--    266-leaf rational polytope decision tree over Two-Run Split-Dominance and the 5 zero-parity
--    8-run schedules).
-- 4. Splits remaining non-Two-Run-Split-Dominant anti-squares with a cube into:
--      H1: exact 10-run words (`¬ (≤ 9 runs)` and `≤ 10 runs`),
--      H2: 11-to-12-run words (`¬ (≤ 10 runs)` and `≤ 12 runs`).

namespace OMA.R_shuffle_square_two_cuts_R1_H2_R1_H2_R1

open OMA.R_shuffle_square_two_cuts_R1_H2_R1

@[local simp] private lemma fin2_sub_zero : (1 : Fin 2) - 0 = 1 := rfl
@[local simp] private lemma fin2_sub_one : (1 : Fin 2) - 1 = 0 := rfl

private lemma fin2_other_ne (d : Fin 2) : 1 - d ≠ d := by
  fin_cases d <;> decide

private lemma fin2_eq_or_other (d x : Fin 2) : x = d ∨ x = 1 - d := by
  fin_cases d <;> fin_cases x <;> decide

private lemma count_map_flip (w : List (Fin 2)) (d : Fin 2) :
    (w.map (fun x : Fin 2 => 1 - x)).count d = w.count (1 - d) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    fin_cases x <;> fin_cases d <;> simp

private lemma map_flip_flip (w : List (Fin 2)) :
    (w.map (fun x : Fin 2 => 1 - x)).map (fun x : Fin 2 => 1 - x) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [ih]

private def TaggedSS (w : List (Fin 2)) : Prop :=
  ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
    (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst

private def CutSS (w : List (Fin 2)) : Prop :=
  ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    (TaggedSS (b ++ a ++ c) ∨ TaggedSS (a ++ c ++ b) ∨ TaggedSS (c ++ b ++ a))

private lemma cutSS_to_goal {w : List (Fin 2)} (h : CutSS w) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨a, b, c, hw, h1 | h2 | h3⟩ := h
  · obtain ⟨z, hm, he⟩ := h1; exact ⟨a, b, c, hw, z, Or.inl hm, he⟩
  · obtain ⟨z, hm, he⟩ := h2; exact ⟨a, b, c, hw, z, Or.inr (Or.inl hm), he⟩
  · obtain ⟨z, hm, he⟩ := h3; exact ⟨a, b, c, hw, z, Or.inr (Or.inr hm), he⟩

private lemma taggedSS_reverse {w : List (Fin 2)} (h : TaggedSS w) : TaggedSS w.reverse := by
  obtain ⟨z, hm, he⟩ := h
  refine ⟨z.reverse, by simp [List.map_reverse, hm], ?_⟩
  have h2 := congrArg List.reverse he
  simpa [List.filter_reverse, List.map_reverse] using h2

private lemma cutSS_reverse {w : List (Fin 2)} (h : CutSS w.reverse) : CutSS w := by
  obtain ⟨a, b, c, hw, hss⟩ := h
  have hw' : w = c.reverse ++ b.reverse ++ a.reverse := by
    have := congrArg List.reverse hw
    simpa [List.reverse_append, List.append_assoc] using this
  rcases hss with h1 | h2 | h3
  · refine ⟨c.reverse, b.reverse, a.reverse, hw', Or.inr (Or.inl ?_)⟩
    have := taggedSS_reverse h1
    simpa [List.reverse_append, List.append_assoc] using this
  · refine ⟨c.reverse, b.reverse, a.reverse, hw', Or.inl ?_⟩
    have := taggedSS_reverse h2
    simpa [List.reverse_append, List.append_assoc] using this
  · refine ⟨c.reverse, b.reverse, a.reverse, hw', Or.inr (Or.inr ?_)⟩
    have := taggedSS_reverse h3
    simpa [List.reverse_append, List.append_assoc] using this

private lemma taggedSS_flip {w : List (Fin 2)} (h : TaggedSS w) :
    TaggedSS (w.map (fun x : Fin 2 => 1 - x)) := by
  obtain ⟨z, hm, he⟩ := h
  refine ⟨z.map (fun p => (1 - p.1, p.2)), ?_, ?_⟩
  · have h1 := congrArg (List.map (fun x : Fin 2 => 1 - x)) hm
    simpa [List.map_map, Function.comp_def] using h1
  · have h2 := congrArg (List.map (fun x : Fin 2 => 1 - x)) he
    simpa [List.filter_map, List.map_map, Function.comp_def] using h2

private lemma cutSS_flip {w : List (Fin 2)} (h : CutSS (w.map (fun x : Fin 2 => 1 - x))) :
    CutSS w := by
  obtain ⟨a, b, c, hw, hss⟩ := h
  have hw' : w = a.map (fun x => 1 - x) ++ b.map (fun x => 1 - x) ++ c.map (fun x => 1 - x) := by
    have := congrArg (List.map (fun x : Fin 2 => 1 - x)) hw
    rw [map_flip_flip] at this
    simpa [List.map_append, List.append_assoc] using this
  refine ⟨a.map (fun x => 1 - x), b.map (fun x => 1 - x), c.map (fun x => 1 - x), hw', ?_⟩
  rcases hss with h1 | h2 | h3
  · left; simpa [List.map_append] using taggedSS_flip h1
  · right; left; simpa [List.map_append] using taggedSS_flip h2
  · right; right; simpa [List.map_append] using taggedSS_flip h3


private lemma fin2_sub_sub (d : Fin 2) : 1 - (1 - d) = d := by
  fin_cases d <;> decide

/-- A word `w` reaches 2-run queue state `(f, a, b)` if it has a 2-coloring whose
two projections differ by `f^a ++ (1-f)^b` on either side. -/
private def Queue2 (w : List (Fin 2)) (f : Fin 2) (a b : ℕ) : Prop :=
  ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
    ((∃ t : List (Fin 2),
        (z.filter Prod.snd).map Prod.fst = t ++ List.replicate a f ++ List.replicate b (1 - f) ∧
        (z.filter (fun p => !p.2)).map Prod.fst = t) ∨
     (∃ t : List (Fin 2),
        (z.filter Prod.snd).map Prod.fst = t ∧
        (z.filter (fun p => !p.2)).map Prod.fst = t ++ List.replicate a f ++ List.replicate b (1 - f)))

private lemma queue2_nil (f : Fin 2) : Queue2 [] f 0 0 :=
  ⟨[], rfl, Or.inl ⟨[], by simp, by simp⟩⟩

private lemma queue2_to_tagged (w : List (Fin 2)) (f : Fin 2) (h : Queue2 w f 0 0) :
    ∃ z : List (Fin 2 × Bool), z.map Prod.fst = w ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨z, hm, ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩⟩ := h
  · simp only [List.replicate_zero, List.append_nil] at ht; exact ⟨z, hm, ht.trans hf.symm⟩
  · simp only [List.replicate_zero, List.append_nil] at hf; exact ⟨z, hm, ht.trans hf.symm⟩

private lemma queue2_flip (w : List (Fin 2)) (f : Fin 2) (b : ℕ) (h : Queue2 w f 0 b) :
    Queue2 w (1 - f) b 0 := by
  obtain ⟨z, hm, ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩⟩ := h
  · exact ⟨z, hm, Or.inl ⟨t, by simpa [fin2_sub_sub] using ht, hf⟩⟩
  · exact ⟨z, hm, Or.inr ⟨t, ht, by simpa [fin2_sub_sub] using hf⟩⟩

private lemma queue2_push_back (w : List (Fin 2)) (f : Fin 2) (a b L : ℕ) (h : Queue2 w f a b) :
    Queue2 (w ++ List.replicate L (1 - f)) f a (b + L) := by
  obtain ⟨z, hm, ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩⟩ := h
  · refine ⟨z ++ List.replicate L (1 - f, true), by simp [hm], Or.inl ⟨t, ?_, ?_⟩⟩
    · simp [List.filter_append, ht, List.append_assoc]
    · simp [List.filter_append, hf]
  · refine ⟨z ++ List.replicate L (1 - f, false), by simp [hm], Or.inr ⟨t, ?_, ?_⟩⟩
    · simp [List.filter_append, ht]
    · simp [List.filter_append, hf, List.append_assoc]

private lemma queue2_pop_front (w : List (Fin 2)) (f : Fin 2) (a p b : ℕ) (h : Queue2 w f (p + a) b) :
    Queue2 (w ++ List.replicate p f) f a b := by
  obtain ⟨z, hm, ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩⟩ := h
  · refine ⟨z ++ List.replicate p (f, false), by simp [hm], Or.inl ⟨t ++ List.replicate p f, ?_, ?_⟩⟩
    · simp [List.filter_append, ht, List.append_assoc]
    · simp [List.filter_append, hf]
  · refine ⟨z ++ List.replicate p (f, true), by simp [hm], Or.inr ⟨t ++ List.replicate p f, ?_, ?_⟩⟩
    · simp [List.filter_append, ht]
    · simp [List.filter_append, hf, List.append_assoc]

private lemma queue2_push_front (w : List (Fin 2)) (f : Fin 2) (a L : ℕ) (h : Queue2 w f a 0) :
    Queue2 (w ++ List.replicate L f) f (a + L) 0 := by
  obtain ⟨z, hm, ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩⟩ := h
  · refine ⟨z ++ List.replicate L (f, true), by simp [hm], Or.inl ⟨t, ?_, ?_⟩⟩
    · simp [List.filter_append, ht, List.append_assoc]
    · simp [List.filter_append, hf]
  · refine ⟨z ++ List.replicate L (f, false), by simp [hm], Or.inr ⟨t, ?_, ?_⟩⟩
    · simp [List.filter_append, ht]
    · simp [List.filter_append, hf, List.append_assoc]

/-- Empty the front `a` copies of `f` and push remaining `L - a` copies of `f` onto the back
after flipping to front `1 - f` (Exact Cartesian-Box coordinate swap). -/
private lemma queue2_empty_and_swap (w : List (Fin 2)) (f : Fin 2) (a b L : ℕ) (ha : a ≤ L)
    (h : Queue2 w f a b) : Queue2 (w ++ List.replicate L f) (1 - f) b (L - a) := by
  have h1 : Queue2 (w ++ List.replicate a f) f 0 b := by
    apply queue2_pop_front w f 0 a b
    simpa using h
  have h2 : Queue2 (w ++ List.replicate a f) (1 - f) b 0 := queue2_flip _ f b h1
  have h3 := queue2_push_back (w ++ List.replicate a f) (1 - f) b 0 (L - a) h2
  have hL : List.replicate a f ++ List.replicate (L - a) f = List.replicate L f := by
    rw [← List.replicate_add]; congr 1; omega
  simpa [fin2_sub_sub, List.append_assoc, hL] using h3

/-- Process a run of `L` copies of `f` when `b = 0` to reach any `a'` of same parity in `[a - L, a + L]`. -/
private lemma queue2_self_b0 (w : List (Fin 2)) (f : Fin 2) (a L a' : ℕ)
    (h : Queue2 w f a 0) (hle : a' ≤ a + L) (hge : a ≤ a' + L) (hpar : (a + L) % 2 = a' % 2) :
    Queue2 (w ++ List.replicate L f) f a' 0 := by
  by_cases h1 : a + a' < L
  · -- Empty all `a` first, then cancel `k = (L - a - a') / 2` pairs on empty queue, then push `a'`
    have h0 : Queue2 (w ++ List.replicate a f) f 0 0 := by
      apply queue2_pop_front w f 0 a 0; simpa using h
    let k := (L - a - a') / 2
    have hpair : ∀ m : ℕ, ∀ u : List (Fin 2), Queue2 u f 0 0 →
        Queue2 (u ++ List.replicate (2 * m) f) f 0 0 := by
      intro m u hu
      have hp := queue2_push_front u f 0 m hu
      have hq := queue2_pop_front (u ++ List.replicate m f) f 0 m 0 (by simpa using hp)
      have h2m : List.replicate m f ++ List.replicate m f = List.replicate (2 * m) f := by
        rw [← List.replicate_add]; congr 1; omega
      simpa [List.append_assoc, h2m] using hq
    have h2 := hpair k (w ++ List.replicate a f) h0
    have h3 := queue2_push_front _ f 0 a' h2
    have hL : a + 2 * k + a' = L := by omega
    simpa [List.append_assoc, hL] using h3
  · -- L <= a + a': pop p = (a + L - a') / 2 <= min(a, L), then push q = L - p
    let p := (a + L - a') / 2
    let q := L - p
    have hp : p + (a - p) = a := by omega
    have h1' : Queue2 (w ++ List.replicate p f) f (a - p) 0 := by
      apply queue2_pop_front w f (a - p) p 0
      rwa [hp]
    have h2' := queue2_push_front (w ++ List.replicate p f) f (a - p) q h1'
    have hL : List.replicate p f ++ List.replicate q f = List.replicate L f := by
      rw [← List.replicate_add]; congr 1; omega
    have ha' : a - p + q = a' := by omega
    simpa [List.append_assoc, hL, ha'] using h2'

/-- Closed-form 6-run Clause 1: `c + e ≤ a ∧ b + d ≤ f` (no parity conditions!). -/
private lemma six_run_clause1 (a b c d e f : ℕ) (he0 : Even (a + c + e)) (he1 : Even (b + d + f))
    (h0 : c + e ≤ a) (h1 : b + d ≤ f) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1 ++ List.replicate e 0 ++ List.replicate f 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate a 0) 0 (c + e) 0 := by
    simpa using queue2_self_b0 [] 0 0 a (c + e) (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := he0; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 (c + e) 0 b q1
  have q3 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0) 0 e b := by
    apply queue2_pop_front _ 0 e c b
    simpa [Nat.add_comm] using q2
  have q4 := queue2_push_back _ 0 e b d q3
  have q5 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1 ++ List.replicate e 0) 1 (b + d) 0 := by
    simpa using queue2_empty_and_swap _ 0 e (b + d) e le_rfl q4
  exact queue2_self_b0 _ 1 (b + d) f 0 q5 (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := he1; omega)

/-- Closed-form 6-run Clause 2 (zig-zag): `e ≤ c ∧ c ≤ a + e ∧ b ≤ d ∧ d ≤ b + f` (no parity!). -/
private lemma six_run_clause2 (a b c d e f : ℕ) (he0 : Even (a + c + e)) (he1 : Even (b + d + f))
    (h0a : e ≤ c) (h0b : c ≤ a + e) (h1a : b ≤ d) (h1b : d ≤ b + f) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1 ++ List.replicate e 0 ++ List.replicate f 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate a 0) 0 (c - e) 0 := by
    simpa using queue2_self_b0 [] 0 0 a (c - e) (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := he0; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 (c - e) 0 b q1
  have q3 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0) 1 b e := by
    have h := queue2_empty_and_swap _ 0 (c - e) b c (by omega) q2
    have heq : c - (c - e) = e := by omega
    simpa [heq] using h
  have q4 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1) 0 e (d - b) := by
    simpa using queue2_empty_and_swap _ 1 b e d h1a q3
  have q5 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1 ++ List.replicate e 0) 1 (d - b) 0 := by
    simpa using queue2_empty_and_swap _ 0 e (d - b) e le_rfl q4
  exact queue2_self_b0 _ 1 (d - b) f 0 q5 (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := he1; omega)

/-- Closed-form 6-run Clause 3: `Even f ∧ b = d ∧ c ≤ a + e` (with `c ≥ 1`). -/
private lemma six_run_clause3 (a b c d e f : ℕ) (he0 : Even (a + c + e))
    (hf : Even f) (hbd : b = d) (hc1 : 1 ≤ c) (h0 : c ≤ a + e) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1 ++ List.replicate e 0 ++ List.replicate f 1) 1 0 0 := by
  subst hbd
  let x := if c ≤ a then (if c % 2 = a % 2 then c else c - 1) else a
  have hx_le_a : x ≤ a := by dsimp [x]; split_ifs <;> omega
  have hx_le_c : x ≤ c := by dsimp [x]; split_ifs <;> omega
  have hx_par : x % 2 = a % 2 := by dsimp [x]; split_ifs <;> omega
  have q1 : Queue2 (List.replicate a 0) 0 x 0 := by
    simpa using queue2_self_b0 [] 0 0 a x (queue2_nil 0) (by omega) (by omega) (by omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 x 0 b q1
  have q3 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0) 1 b (c - x) := by
    simpa using queue2_empty_and_swap _ 0 x b c hx_le_c q2
  have q4 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate b 1) 0 (c - x) 0 := by
    simpa using queue2_empty_and_swap _ 1 b (c - x) b le_rfl q3
  have hcx_le_e : c - x ≤ e := by
    obtain ⟨k0, hk0⟩ := he0
    dsimp [x]; split_ifs <;> omega
  have hcx_par : (c - x + e) % 2 = 0 := by
    obtain ⟨k0, hk0⟩ := he0
    omega
  have q5 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate b 1 ++ List.replicate e 0) 0 0 0 :=
    queue2_self_b0 _ 0 (c - x) e 0 q4 (by omega) (by omega) (by omega)
  have q5' : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate b 1 ++ List.replicate e 0) 1 0 0 := queue2_flip _ 0 0 q5
  exact queue2_self_b0 _ 1 0 f 0 q5' (by omega) (by omega) (by obtain ⟨kf, hkf⟩ := hf; omega)

/-- Closed-form 6-run Clause 5: `Even a ∧ Even f ∧ d ≤ b ∧ c ≤ e`. -/
private lemma six_run_clause5 (a b c d e f : ℕ) (he0 : Even (a + c + e)) (he1 : Even (b + d + f))
    (ha : Even a) (hf : Even f) (hdb : d ≤ b) (hce : c ≤ e) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1 ++ List.replicate e 0 ++ List.replicate f 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate a 0) 0 0 0 := by
    simpa using queue2_self_b0 [] 0 0 a 0 (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨ka, hka⟩ := ha; omega)
  have q1' : Queue2 (List.replicate a 0) 1 0 0 := queue2_flip _ 0 0 q1
  have q2 : Queue2 (List.replicate a 0 ++ List.replicate b 1) 1 d 0 :=
    queue2_self_b0 _ 1 0 b d q1' (by omega) (by omega)
      (by obtain ⟨k1, hk1⟩ := he1; obtain ⟨kf, hkf⟩ := hf; omega)
  have q3 := by simpa only [Nat.zero_add] using queue2_push_back _ 1 d 0 c q2
  have q4 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1) 0 c 0 := by
    simpa using queue2_empty_and_swap _ 1 d c d le_rfl q3
  have q5 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1 ++ List.replicate e 0) 0 0 0 :=
    queue2_self_b0 _ 0 c e 0 q4 (by omega) (by omega)
      (by obtain ⟨k0, hk0⟩ := he0; obtain ⟨ka, hka⟩ := ha; omega)
  exact queue2_self_b0 _ 1 0 f 0 (queue2_flip _ 0 0 q5) (by omega) (by omega)
    (by obtain ⟨kf, hkf⟩ := hf; omega)

/-- Closed-form 6-run Clause 6: `Even e ∧ Even f ∧ c ≤ a ∧ b ≤ d`. -/
private lemma six_run_clause6 (a b c d e f : ℕ) (he0 : Even (a + c + e)) (he1 : Even (b + d + f))
    (he : Even e) (hf : Even f) (hca : c ≤ a) (hbd : b ≤ d) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1 ++ List.replicate e 0 ++ List.replicate f 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate a 0) 0 c 0 := by
    simpa using queue2_self_b0 [] 0 0 a c (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k0, hk0⟩ := he0; obtain ⟨ke, hke⟩ := he; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 c 0 b q1
  have q3 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0) 1 b 0 := by
    simpa using queue2_empty_and_swap _ 0 c b c le_rfl q2
  have q4 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1) 1 0 0 :=
    queue2_self_b0 _ 1 b d 0 q3 (by omega) (by omega)
      (by obtain ⟨k1, hk1⟩ := he1; obtain ⟨kf, hkf⟩ := hf; omega)
  have q5 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1 ++ List.replicate e 0) 0 0 0 :=
    queue2_self_b0 _ 0 0 e 0 (queue2_flip _ 1 0 q4) (by omega) (by omega)
      (by obtain ⟨ke, hke⟩ := he; omega)
  exact queue2_self_b0 _ 1 0 f 0 (queue2_flip _ 0 0 q5) (by omega) (by omega)
    (by obtain ⟨kf, hkf⟩ := hf; omega)

/-- Closed-form 6-run Clause 7: `Even a ∧ Even b ∧ e ≤ c ∧ d ≤ f`. -/
private lemma six_run_clause7 (a b c d e f : ℕ) (he0 : Even (a + c + e)) (he1 : Even (b + d + f))
    (ha : Even a) (hb : Even b) (hec : e ≤ c) (hdf : d ≤ f) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1 ++ List.replicate e 0 ++ List.replicate f 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate a 0) 0 0 0 := by
    simpa using queue2_self_b0 [] 0 0 a 0 (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨ka, hka⟩ := ha; omega)
  have q2 : Queue2 (List.replicate a 0 ++ List.replicate b 1) 1 0 0 :=
    queue2_self_b0 _ 1 0 b 0 (queue2_flip _ 0 0 q1) (by omega) (by omega)
      (by obtain ⟨kb, hkb⟩ := hb; omega)
  have q3 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0) 0 e 0 :=
    queue2_self_b0 _ 0 0 c e (queue2_flip _ 1 0 q2) (by omega) (by omega)
      (by obtain ⟨k0, hk0⟩ := he0; obtain ⟨ka, hka⟩ := ha; omega)
  have q4 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 e 0 d q3
  have q5 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1 ++ List.replicate e 0) 1 d 0 := by
    simpa using queue2_empty_and_swap _ 0 e d e le_rfl q4
  exact queue2_self_b0 _ 1 d f 0 q5 (by omega) (by omega)
    (by obtain ⟨k1, hk1⟩ := he1; obtain ⟨kb, hkb⟩ := hb; omega)

/-- Closed-form 6-run Clause 4: `Even a ∧ c = e ∧ d ≤ b + f` (with `d ≥ 1`). -/
private lemma six_run_clause4 (a b c d e f : ℕ) (he1 : Even (b + d + f))
    (ha : Even a) (hce : c = e) (hd1 : 1 ≤ d) (h1 : d ≤ b + f) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1 ++ List.replicate e 0 ++ List.replicate f 1) 1 0 0 := by
  subst hce
  let y := if d ≤ b then (if d % 2 = b % 2 then d else d - 1) else b
  have hy_le_b : y ≤ b := by dsimp [y]; split_ifs <;> omega
  have hy_le_d : y ≤ d := by dsimp [y]; split_ifs <;> omega
  have hy_par : y % 2 = b % 2 := by dsimp [y]; split_ifs <;> omega
  have q1 : Queue2 (List.replicate a 0) 0 0 0 := by
    simpa using queue2_self_b0 [] 0 0 a 0 (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨ka, hka⟩ := ha; omega)
  have q2 : Queue2 (List.replicate a 0 ++ List.replicate b 1) 1 y 0 :=
    queue2_self_b0 _ 1 0 b y (queue2_flip _ 0 0 q1) (by omega) (by omega) (by omega)
  have q3 := by simpa only [Nat.zero_add] using queue2_push_back _ 1 y 0 c q2
  have q4 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1) 0 c (d - y) := by
    simpa using queue2_empty_and_swap _ 1 y c d hy_le_d q3
  have q5 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
      List.replicate d 1 ++ List.replicate c 0) 1 (d - y) 0 := by
    simpa using queue2_empty_and_swap _ 0 c (d - y) c le_rfl q4
  have hdy_le_f : d - y ≤ f := by
    obtain ⟨k1, hk1⟩ := he1
    dsimp [y]; split_ifs <;> omega
  have hdy_par : (d - y + f) % 2 = 0 := by
    obtain ⟨k1, hk1⟩ := he1
    omega
  exact queue2_self_b0 _ 1 (d - y) f 0 q5 (by omega) (by omega) (by omega)

/-- Closed-form 6-run Clause 8: all 6 run lengths even. -/
private lemma six_run_clause8 (a b c d e f : ℕ)
    (ha : Even a) (hb : Even b) (hc : Even c) (hd : Even d) (he : Even e) (hf : Even f) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1 ++ List.replicate e 0 ++ List.replicate f 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate a 0) 0 0 0 := by
    simpa using queue2_self_b0 [] 0 0 a 0 (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := ha; omega)
  have q2 := queue2_self_b0 _ 1 0 b 0 (queue2_flip _ 0 0 q1) (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := hb; omega)
  have q3 := queue2_self_b0 _ 0 0 c 0 (queue2_flip _ 1 0 q2) (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := hc; omega)
  have q4 := queue2_self_b0 _ 1 0 d 0 (queue2_flip _ 0 0 q3) (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := hd; omega)
  have q5 := queue2_self_b0 _ 0 0 e 0 (queue2_flip _ 1 0 q4) (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := he; omega)
  exact queue2_self_b0 _ 1 0 f 0 (queue2_flip _ 0 0 q5) (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := hf; omega)

private lemma queue2_append_empty (u v : List (Fin 2)) (f₁ f₂ : Fin 2)
    (hu : Queue2 u f₁ 0 0) (hv : Queue2 v f₂ 0 0) :
    Queue2 (u ++ v) f₂ 0 0 := by
  obtain ⟨zu, hmu, heu⟩ := queue2_to_tagged u f₁ hu
  obtain ⟨zv, hmv, hev⟩ := queue2_to_tagged v f₂ hv
  refine ⟨zu ++ zv, by rw [List.map_append, hmu, hmv], Or.inl ⟨(zu.filter Prod.snd).map Prod.fst ++ (zv.filter Prod.snd).map Prod.fst, ?_, ?_⟩⟩
  · simp [List.filter_append, List.map_append]
  · simp [List.filter_append, List.map_append, heu, hev]

/-- Closed-form 4-run Master Lemma: `0^a 1^b 0^c 1^d` with `c ≤ a ∧ b ≤ d` (even counts). -/
private lemma four_run_basic (a b c d : ℕ) (he0 : Even (a + c)) (he1 : Even (b + d))
    (h0 : c ≤ a) (h1 : b ≤ d) :
    Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0 ++
            List.replicate d 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate a 0) 0 c 0 := by
    simpa using queue2_self_b0 [] 0 0 a c (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := he0; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 c 0 b q1
  have q3 : Queue2 (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 0) 1 b 0 := by
    simpa using queue2_empty_and_swap _ 0 c b c le_rfl q2
  exact queue2_self_b0 _ 1 b d 0 q3 (by omega) (by omega) (by obtain ⟨k, hk⟩ := he1; omega)

/-- Closed-form 8-run Schedule 1 (PP-S, zero parity):
`x2 + x3 + x4 ≤ x1 ∧ y1 + y2 + y3 ≤ y4`. -/
private lemma eight_run_PP_S (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx : x2 + x3 + x4 ≤ x1) (hy : y1 + y2 + y3 ≤ y4) :
    Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
            List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
            List.replicate x4 0 ++ List.replicate y4 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate x1 0) 0 (x2 + x3 + x4) 0 := by
    simpa using queue2_self_b0 [] 0 0 x1 (x2 + x3 + x4) (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := he0; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 (x2 + x3 + x4) 0 y1 q1
  have q3 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0)
      0 (x3 + x4) y1 := by
    apply queue2_pop_front _ 0 (x3 + x4) x2 y1
    have hadd : x2 + (x3 + x4) = x2 + x3 + x4 := by omega
    simpa [hadd] using q2
  have q4 := queue2_push_back _ 0 (x3 + x4) y1 y2 q3
  have q5 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0) 0 x4 (y1 + y2) := by
    apply queue2_pop_front _ 0 x4 x3 (y1 + y2)
    simpa [Nat.add_comm] using q4
  have q6 := queue2_push_back _ 0 x4 (y1 + y2) y3 q5
  have q7 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
      List.replicate x4 0) 1 (y1 + y2 + y3) 0 := by
    simpa using queue2_empty_and_swap _ 0 x4 (y1 + y2 + y3) x4 le_rfl q6
  exact queue2_self_b0 _ 1 (y1 + y2 + y3) y4 0 q7 (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := he1; omega)

/-- Closed-form 8-run Schedule 2 (PS-S-S, zero parity):
`x4 ≤ x3 ∧ x2 + x3 ≤ x1 + x4 ∧ y1 + y2 ≤ y3 ∧ y3 ≤ y1 + y2 + y4`. -/
private lemma eight_run_PS_SS (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx1 : x4 ≤ x3) (hx2 : x2 + x3 ≤ x1 + x4)
    (hy1 : y1 + y2 ≤ y3) (hy2 : y3 ≤ y1 + y2 + y4) :
    Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
            List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
            List.replicate x4 0 ++ List.replicate y4 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate x1 0) 0 (x2 + x3 - x4) 0 := by
    simpa using queue2_self_b0 [] 0 0 x1 (x2 + x3 - x4) (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := he0; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 (x2 + x3 - x4) 0 y1 q1
  have q3 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0)
      0 (x3 - x4) y1 := by
    apply queue2_pop_front _ 0 (x3 - x4) x2 y1
    have hadd : x2 + (x3 - x4) = x2 + x3 - x4 := by omega
    simpa [hadd] using q2
  have q4 := queue2_push_back _ 0 (x3 - x4) y1 y2 q3
  have q5 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0) 1 (y1 + y2) x4 := by
    have h := queue2_empty_and_swap _ 0 (x3 - x4) (y1 + y2) x3 (by omega) q4
    have heq : x3 - (x3 - x4) = x4 := by omega
    simpa [heq] using h
  have q6 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1)
      0 x4 (y3 - (y1 + y2)) := by
    simpa using queue2_empty_and_swap _ 1 (y1 + y2) x4 y3 hy1 q5
  have q7 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
      List.replicate x4 0) 1 (y3 - (y1 + y2)) 0 := by
    simpa using queue2_empty_and_swap _ 0 x4 (y3 - (y1 + y2)) x4 le_rfl q6
  exact queue2_self_b0 _ 1 (y3 - (y1 + y2)) y4 0 q7 (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := he1; omega)

/-- Closed-form 8-run Schedule 3 (SP-S-S, zero parity):
`x3 ≤ x4 ∧ x4 ≤ x2 + x3 ∧ x2 + x3 ≤ x1 + x4 ∧ y2 ≤ y1 ∧ y1 ≤ y2 + y3 ∧ y2 + y3 ≤ y1 + y4`. -/
private lemma eight_run_SP_SS (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx1 : x3 ≤ x4) (hx2 : x4 ≤ x2 + x3) (hx3 : x2 + x3 ≤ x1 + x4)
    (hy1 : y2 ≤ y1) (hy2 : y1 ≤ y2 + y3) (hy3 : y2 + y3 ≤ y1 + y4) :
    Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
            List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
            List.replicate x4 0 ++ List.replicate y4 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate x1 0) 0 (x2 + x3 - x4) 0 := by
    simpa using queue2_self_b0 [] 0 0 x1 (x2 + x3 - x4) (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := he0; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 (x2 + x3 - x4) 0 y1 q1
  have q3 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0)
      1 y1 (x4 - x3) := by
    have h := queue2_empty_and_swap _ 0 (x2 + x3 - x4) y1 x2 (by omega) q2
    have heq : x2 - (x2 + x3 - x4) = x4 - x3 := by omega
    simpa [heq] using h
  have q4 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1) 1 (y1 - y2) (x4 - x3) := by
    apply queue2_pop_front _ 1 (y1 - y2) y2 (x4 - x3)
    have hadd : y2 + (y1 - y2) = y1 := by omega
    simpa [hadd] using q3
  have q5 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0) 1 (y1 - y2) x4 := by
    have h := queue2_push_back _ 1 (y1 - y2) (x4 - x3) x3 q4
    have hadd : x4 - x3 + x3 = x4 := by omega
    simpa [hadd] using h
  have q6 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1)
      0 x4 (y3 - (y1 - y2)) := by
    simpa using queue2_empty_and_swap _ 1 (y1 - y2) x4 y3 (by omega) q5
  have q7 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
      List.replicate x4 0) 1 (y3 - (y1 - y2)) 0 := by
    simpa using queue2_empty_and_swap _ 0 x4 (y3 - (y1 - y2)) x4 le_rfl q6
  exact queue2_self_b0 _ 1 (y3 - (y1 - y2)) y4 0 q7 (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := he1; omega)

/-- Closed-form 8-run Schedule 4 (SS-P-S, zero parity):
`x3 + x4 ≤ x2 ∧ x2 ≤ x1 + x3 + x4 ∧ y1 ≤ y2 ∧ y2 + y3 ≤ y1 + y4`. -/
private lemma eight_run_SS_PS (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx1 : x3 + x4 ≤ x2) (hx2 : x2 ≤ x1 + x3 + x4)
    (hy1 : y1 ≤ y2) (hy2 : y2 + y3 ≤ y1 + y4) :
    Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
            List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
            List.replicate x4 0 ++ List.replicate y4 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate x1 0) 0 (x2 - x3 - x4) 0 := by
    simpa using queue2_self_b0 [] 0 0 x1 (x2 - x3 - x4) (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := he0; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 (x2 - x3 - x4) 0 y1 q1
  have q3 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0)
      1 y1 (x3 + x4) := by
    have h := queue2_empty_and_swap _ 0 (x2 - x3 - x4) y1 x2 (by omega) q2
    have heq : x2 - (x2 - x3 - x4) = x3 + x4 := by omega
    simpa [heq] using h
  have q4 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1) 0 (x3 + x4) (y2 - y1) := by
    simpa using queue2_empty_and_swap _ 1 y1 (x3 + x4) y2 hy1 q3
  have q5 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0) 0 x4 (y2 - y1) := by
    apply queue2_pop_front _ 0 x4 x3 (y2 - y1)
    simpa [Nat.add_comm] using q4
  have q6 := queue2_push_back _ 0 x4 (y2 - y1) y3 q5
  have q7 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
      List.replicate x4 0) 1 (y2 - y1 + y3) 0 := by
    simpa using queue2_empty_and_swap _ 0 x4 (y2 - y1 + y3) x4 le_rfl q6
  exact queue2_self_b0 _ 1 (y2 - y1 + y3) y4 0 q7 (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := he1; omega)

/-- Closed-form 8-run Schedule 5 (full zig-zag SS-S-S-S, zero parity):
`x4 ≤ x3 ∧ x3 ≤ x2 + x4 ∧ x2 + x4 ≤ x1 + x3 ∧ y1 ≤ y2 ∧ y2 ≤ y1 + y3 ∧ y1 + y3 ≤ y2 + y4`. -/
private lemma eight_run_SSSS (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx1 : x4 ≤ x3) (hx2 : x3 ≤ x2 + x4) (hx3 : x2 + x4 ≤ x1 + x3)
    (hy1 : y1 ≤ y2) (hy2 : y2 ≤ y1 + y3) (hy3 : y1 + y3 ≤ y2 + y4) :
    Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
            List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
            List.replicate x4 0 ++ List.replicate y4 1) 1 0 0 := by
  have q1 : Queue2 (List.replicate x1 0) 0 (x2 + x4 - x3) 0 := by
    simpa using queue2_self_b0 [] 0 0 x1 (x2 + x4 - x3) (queue2_nil 0) (by omega) (by omega)
      (by obtain ⟨k, hk⟩ := he0; omega)
  have q2 := by simpa only [Nat.zero_add] using queue2_push_back _ 0 (x2 + x4 - x3) 0 y1 q1
  have q3 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0)
      1 y1 (x3 - x4) := by
    have h := queue2_empty_and_swap _ 0 (x2 + x4 - x3) y1 x2 (by omega) q2
    have heq : x2 - (x2 + x4 - x3) = x3 - x4 := by omega
    simpa [heq] using h
  have q4 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1) 0 (x3 - x4) (y2 - y1) := by
    simpa using queue2_empty_and_swap _ 1 y1 (x3 - x4) y2 hy1 q3
  have q5 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0) 1 (y2 - y1) x4 := by
    have h := queue2_empty_and_swap _ 0 (x3 - x4) (y2 - y1) x3 (by omega) q4
    have heq : x3 - (x3 - x4) = x4 := by omega
    simpa [heq] using h
  have q6 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1)
      0 x4 (y3 - (y2 - y1)) := by
    simpa using queue2_empty_and_swap _ 1 (y2 - y1) x4 y3 (by omega) q5
  have q7 : Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
      List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
      List.replicate x4 0) 1 (y3 - (y2 - y1)) 0 := by
    simpa using queue2_empty_and_swap _ 0 x4 (y3 - (y2 - y1)) x4 le_rfl q6
  exact queue2_self_b0 _ 1 (y3 - (y2 - y1)) y4 0 q7 (by omega) (by omega)
    (by obtain ⟨k, hk⟩ := he1; omega)

/-- Closed-form 8-run 4+4 split (`M_2`): two consecutive 4-run Master words. -/
private lemma eight_run_split44 (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0a : Even (x1 + x2)) (he1a : Even (y1 + y2))
    (he0b : Even (x3 + x4)) (he1b : Even (y3 + y4))
    (hx1 : x2 ≤ x1) (hy1 : y1 ≤ y2) (hx2 : x4 ≤ x3) (hy2 : y3 ≤ y4) :
    Queue2 (List.replicate x1 0 ++ List.replicate y1 1 ++ List.replicate x2 0 ++
            List.replicate y2 1 ++ List.replicate x3 0 ++ List.replicate y3 1 ++
            List.replicate x4 0 ++ List.replicate y4 1) 1 0 0 := by
  have h1 := four_run_basic x1 y1 x2 y2 he0a he1a hx1 hy1
  have h2 := four_run_basic x3 y3 x4 y4 he0b he1b hx2 hy2
  simpa [List.append_assoc] using queue2_append_empty _ _ 1 1 h1 h2

/-- Reversal preserves tagged shuffle squares (hence `Queue2 · f 0 0`). -/
private lemma queue2_reverse (w : List (Fin 2)) (f : Fin 2) (h : Queue2 w f 0 0) :
    Queue2 w.reverse f 0 0 := by
  obtain ⟨z, hm, he⟩ := queue2_to_tagged w f h
  refine ⟨z.reverse, by simp [List.map_reverse, hm],
    Or.inl ⟨((z.filter Prod.snd).map Prod.fst).reverse, ?_, ?_⟩⟩
  · simp [List.filter_reverse, List.map_reverse]
  · have h2 := congrArg List.reverse he
    simpa [List.filter_reverse, List.map_reverse] using h2.symm

/-- Color-flip symmetry preserves `Queue2 · f 0 0`. -/
private lemma queue2_color_flip (w : List (Fin 2)) (f : Fin 2) (h : Queue2 w f 0 0) :
    Queue2 (w.map (fun x : Fin 2 => 1 - x)) f 0 0 := by
  obtain ⟨z, hm, he⟩ := queue2_to_tagged w f h
  let z' := z.map (fun p : Fin 2 × Bool => (1 - p.1, p.2))
  refine ⟨z', ?_,
    Or.inl ⟨((z.filter Prod.snd).map Prod.fst).map (fun x : Fin 2 => 1 - x), ?_, ?_⟩⟩
  · have h1 := congrArg (List.map (fun x : Fin 2 => 1 - x)) hm
    simpa [z', List.map_map, Function.comp_def] using h1
  · simp [z', List.filter_map, List.map_map, Function.comp_def]
  · have h2 := congrArg (List.map (fun x : Fin 2 => 1 - x)) he
    simpa [z', List.filter_map, List.map_map, Function.comp_def] using h2.symm


-- Color-generalized wrappers for the 5 zero-parity 8-run schedules
private lemma e8_s0 (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx : x2 + x3 + x4 ≤ x1) (hy : y1 + y2 + y3 ≤ y4) :
    Queue2 (List.replicate x1 c0 ++ List.replicate y1 (1 - c0) ++
            List.replicate x2 c0 ++ List.replicate y2 (1 - c0) ++
            List.replicate x3 c0 ++ List.replicate y3 (1 - c0) ++
            List.replicate x4 c0 ++ List.replicate y4 (1 - c0)) 1 0 0 := by
  fin_cases c0
  · dsimp only; exact eight_run_PP_S x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx hy
  · dsimp only
    simpa [List.map_append, List.map_replicate] using
      queue2_color_flip _ 1 (eight_run_PP_S x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx hy)

private lemma e8_s1 (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx1 : x4 ≤ x3) (hx2 : x2 + x3 ≤ x1 + x4)
    (hy1 : y1 + y2 ≤ y3) (hy2 : y3 ≤ y1 + y2 + y4) :
    Queue2 (List.replicate x1 c0 ++ List.replicate y1 (1 - c0) ++
            List.replicate x2 c0 ++ List.replicate y2 (1 - c0) ++
            List.replicate x3 c0 ++ List.replicate y3 (1 - c0) ++
            List.replicate x4 c0 ++ List.replicate y4 (1 - c0)) 1 0 0 := by
  fin_cases c0
  · dsimp only; exact eight_run_PS_SS x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx1 hx2 hy1 hy2
  · dsimp only
    simpa [List.map_append, List.map_replicate] using
      queue2_color_flip _ 1 (eight_run_PS_SS x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx1 hx2 hy1 hy2)

private lemma e8_s2 (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx1 : x3 ≤ x4) (hx2 : x4 ≤ x2 + x3) (hx3 : x2 + x3 ≤ x1 + x4)
    (hy1 : y2 ≤ y1) (hy2 : y1 ≤ y2 + y3) (hy3 : y2 + y3 ≤ y1 + y4) :
    Queue2 (List.replicate x1 c0 ++ List.replicate y1 (1 - c0) ++
            List.replicate x2 c0 ++ List.replicate y2 (1 - c0) ++
            List.replicate x3 c0 ++ List.replicate y3 (1 - c0) ++
            List.replicate x4 c0 ++ List.replicate y4 (1 - c0)) 1 0 0 := by
  fin_cases c0
  · dsimp only; exact eight_run_SP_SS x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx1 hx2 hx3 hy1 hy2 hy3
  · dsimp only
    simpa [List.map_append, List.map_replicate] using
      queue2_color_flip _ 1 (eight_run_SP_SS x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx1 hx2 hx3 hy1 hy2 hy3)

private lemma e8_s3 (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx1 : x3 + x4 ≤ x2) (hx2 : x2 ≤ x1 + x3 + x4)
    (hy1 : y1 ≤ y2) (hy2 : y2 + y3 ≤ y1 + y4) :
    Queue2 (List.replicate x1 c0 ++ List.replicate y1 (1 - c0) ++
            List.replicate x2 c0 ++ List.replicate y2 (1 - c0) ++
            List.replicate x3 c0 ++ List.replicate y3 (1 - c0) ++
            List.replicate x4 c0 ++ List.replicate y4 (1 - c0)) 1 0 0 := by
  fin_cases c0
  · dsimp only; exact eight_run_SS_PS x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx1 hx2 hy1 hy2
  · dsimp only
    simpa [List.map_append, List.map_replicate] using
      queue2_color_flip _ 1 (eight_run_SS_PS x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx1 hx2 hy1 hy2)

private lemma e8_s4 (c0 : Fin 2) (x1 y1 x2 y2 x3 y3 x4 y4 : ℕ)
    (he0 : Even (x1 + x2 + x3 + x4)) (he1 : Even (y1 + y2 + y3 + y4))
    (hx1 : x4 ≤ x3) (hx2 : x3 ≤ x2 + x4) (hx3 : x2 + x4 ≤ x1 + x3)
    (hy1 : y1 ≤ y2) (hy2 : y2 ≤ y1 + y3) (hy3 : y1 + y3 ≤ y2 + y4) :
    Queue2 (List.replicate x1 c0 ++ List.replicate y1 (1 - c0) ++
            List.replicate x2 c0 ++ List.replicate y2 (1 - c0) ++
            List.replicate x3 c0 ++ List.replicate y3 (1 - c0) ++
            List.replicate x4 c0 ++ List.replicate y4 (1 - c0)) 1 0 0 := by
  fin_cases c0
  · dsimp only; exact eight_run_SSSS x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx1 hx2 hx3 hy1 hy2 hy3
  · dsimp only
    simpa [List.map_append, List.map_replicate] using
      queue2_color_flip _ 1 (eight_run_SSSS x1 y1 x2 y2 x3 y3 x4 y4 he0 he1 hx1 hx2 hx3 hy1 hy2 hy3)

-- ============================================================================
-- Universal Exact Two-Run Split-Dominance Theorem (all run counts)
-- ============================================================================

private lemma filter_tag_eq (d : Fin 2) (s : List (Fin 2)) :
    ((s.map (fun e => (e, decide (e = d)))).filter Prod.snd).map Prod.fst =
      List.replicate (s.count d) d := by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases ha : a = d
    · subst ha; simp [List.count_cons_self, List.replicate_succ, ih]
    · simp [ha, ih]

private lemma filter_tag_ne (d : Fin 2) (s : List (Fin 2)) :
    ((s.map (fun e => (e, decide (e = d)))).filter (fun p => !p.2)).map Prod.fst =
      List.replicate (s.count (1 - d)) (1 - d) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rcases fin2_eq_or_other d a with rfl | rfl
    · simp [(fin2_other_ne a).symm, ih]
    · simp [List.count_cons_self, List.replicate_succ, fin2_other_ne, ih]

private lemma filter_tag_other_eq (d : Fin 2) (s : List (Fin 2)) :
    ((s.map (fun e => (e, decide (e = 1 - d)))).filter Prod.snd).map Prod.fst =
      List.replicate (s.count (1 - d)) (1 - d) :=
  filter_tag_eq (1 - d) s

private lemma filter_tag_other_ne (d : Fin 2) (s : List (Fin 2)) :
    ((s.map (fun e => (e, decide (e = 1 - d)))).filter (fun p => !p.2)).map Prod.fst =
      List.replicate (s.count d) d := by
  have h := filter_tag_ne (1 - d) s
  simpa [fin2_sub_sub] using h

private lemma count_replicate_other (k : ℕ) (d : Fin 2) :
    (List.replicate k d).count (1 - d) = 0 := by
  rw [List.count_eq_zero]
  intro h
  exact fin2_other_ne d (List.eq_of_mem_replicate h)

private lemma count_cons_other (d : Fin 2) (l : List (Fin 2)) :
    (d :: l).count (1 - d) = l.count (1 - d) := by
  fin_cases d <;> simp

private lemma count_replicate_self (k : ℕ) (d : Fin 2) :
    (List.replicate k d).count d = k := by
  simp

private lemma tagged_ends (d : Fin 2) (k₂ k₁ : ℕ) (x y : List (Fin 2))
    (hM : x.count (1 - d) = y.count (1 - d))
    (hk2 : x.count d ≤ k₂) (hk1 : y.count d ≤ k₁)
    (he2 : Even (k₂ - x.count d)) (he1 : Even (k₁ - y.count d)) :
    TaggedSS (List.replicate k₂ d ++ x ++ y ++ List.replicate k₁ d) := by
  obtain ⟨r, hr⟩ := he2
  obtain ⟨s, hs⟩ := he1
  let z : List (Fin 2 × Bool) :=
    List.replicate (x.count d + r) (d, true) ++ List.replicate r (d, false) ++
    x.map (fun e => (e, decide (e = 1 - d))) ++
    y.map (fun e => (e, decide (e = d))) ++
    List.replicate s (d, true) ++ List.replicate (y.count d + s) (d, false)
  refine ⟨z, ?_, ?_⟩
  · dsimp only [z]
    simp only [List.map_append, List.map_replicate, List.map_map, Function.comp_def, List.map_id',
      List.append_assoc]
    have h1 : List.replicate (x.count d + r) d ++ (List.replicate r d ++ (x ++ (y ++
        (List.replicate s d ++ List.replicate (y.count d + s) d)))) =
        List.replicate (x.count d + r + r) d ++ (x ++ (y ++ List.replicate (s + (y.count d + s)) d)) := by
      simp only [List.replicate_add, List.append_assoc]
    rw [h1]
    have e1 : x.count d + r + r = k₂ := by omega
    have e2 : s + (y.count d + s) = k₁ := by omega
    rw [e1, e2]
  · dsimp only [z]
    simp [filter_tag_other_eq, filter_tag_other_ne, filter_tag_eq,
      filter_tag_ne, List.append_assoc, hM]
    have hR : List.replicate r d ++ (List.replicate (x.count d) d ++
        (List.replicate (y.count (1 - d)) (1 - d) ++ List.replicate (y.count d + s) d)) =
        List.replicate (r + x.count d) d ++ (List.replicate (y.count (1 - d)) (1 - d) ++
        List.replicate (y.count d + s) d) := by
      simp only [List.replicate_add, List.append_assoc]
    rw [hR, Nat.add_comm r (x.count d)]

/-- Universal Exact Two-Run Split-Dominance Theorem: for ANY word `w` with even counts,
if two `d`-runs `k₁, k₂` satisfy `x.count d ≤ k₂` and `y.count d ≤ k₁` for a half-`1-d`
split `C ++ B ++ A = x ++ y`, then `w` is 2-cut solvable (`CutSS w`). -/
private theorem solve_two_run_split_dom (w : List (Fin 2)) (he : ∀ c, Even (w.count c))
    (h : ∃ A B C x y : List (Fin 2), ∃ d : Fin 2, ∃ k₁ k₂ : ℕ,
      w = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
      C ++ B ++ A = x ++ y ∧
      2 * x.count (1 - d) = w.count (1 - d) ∧
      x.count d ≤ k₂ ∧ y.count d ≤ k₁) :
    CutSS w := by
  obtain ⟨A, B, C, x, y, d, k₁, k₂, hw, hs, hxM, hxk2, hyk1⟩ := h
  have hcnt_o : w.count (1 - d) = x.count (1 - d) + y.count (1 - d) := by
    have h1 : w.count (1 - d) = (C ++ B ++ A).count (1 - d) := by
      rw [hw]
      simp only [List.count_append, count_replicate_other]
      omega
    rw [h1, hs, List.count_append]
  have hM : x.count (1 - d) = y.count (1 - d) := by omega
  have hcnt_d : w.count d = k₁ + k₂ + x.count d + y.count d := by
    have h1 : w.count d = k₁ + k₂ + (C ++ B ++ A).count d := by
      rw [hw]
      simp only [List.count_append, count_replicate_self]
      omega
    rw [h1, hs, List.count_append]
    omega
  obtain ⟨nd, hnd⟩ := he d
  by_cases hp : Even (k₂ - x.count d)
  · have hp1 : Even (k₁ - y.count d) := by
      obtain ⟨r, hr⟩ := hp
      exact ⟨nd - x.count d - y.count d - r, by omega⟩
    refine ⟨A ++ List.replicate k₁ d, B, List.replicate k₂ d ++ C, ?_, Or.inr (Or.inr ?_)⟩
    · rw [hw]; simp [List.append_assoc]
    · have hcba : List.replicate k₂ d ++ C ++ B ++ (A ++ List.replicate k₁ d) =
          List.replicate k₂ d ++ x ++ y ++ List.replicate k₁ d := by
        have := congrArg (fun t => List.replicate k₂ d ++ t ++ List.replicate k₁ d) hs
        simpa [List.append_assoc] using this
      rw [hcba]
      exact tagged_ends d k₂ k₁ x y hM hxk2 hyk1 hp hp1
  · have hodd2 : (k₂ - x.count d) % 2 = 1 := by
      by_contra h0
      exact hp ⟨(k₂ - x.count d) / 2, by omega⟩
    have hodd1 : (k₁ - y.count d) % 2 = 1 := by omega
    have hk2_pos : x.count d + 1 ≤ k₂ := by omega
    have hk1_pos : y.count d + 1 ≤ k₁ := by omega
    have hsp : C ++ (B ++ A) = x ++ y := by simpa [List.append_assoc] using hs
    rcases List.append_eq_append_iff.mp hsp with ⟨x₂, rfl, hba⟩ | ⟨c₂, rfl, hy_eq⟩
    · -- x = C ++ x₂ and B ++ A = x₂ ++ y: move 1 copy of d from k₁ to start of B
      have hk1_split : List.replicate (k₁ - 1) d ++ [d] = List.replicate k₁ d := by
        have : List.replicate (k₁ - 1) d ++ List.replicate 1 d = List.replicate (k₁ - 1 + 1) d :=
          (List.replicate_add (k₁ - 1) 1 d).symm
        simpa [show k₁ - 1 + 1 = k₁ by omega] using this
      refine ⟨A ++ List.replicate (k₁ - 1) d, [d] ++ B, List.replicate k₂ d ++ C, ?_, Or.inr (Or.inr ?_)⟩
      · rw [hw]
        have : A ++ List.replicate (k₁ - 1) d ++ ([d] ++ B) ++ (List.replicate k₂ d ++ C) =
            A ++ (List.replicate (k₁ - 1) d ++ [d]) ++ B ++ List.replicate k₂ d ++ C := by
          simp [List.append_assoc]
        rw [this, hk1_split]
      · have hcba : List.replicate k₂ d ++ C ++ ([d] ++ B) ++ (A ++ List.replicate (k₁ - 1) d) =
            List.replicate k₂ d ++ (C ++ [d] ++ x₂) ++ y ++ List.replicate (k₁ - 1) d := by
          have := congrArg (fun t => List.replicate k₂ d ++ C ++ [d] ++ t ++ List.replicate (k₁ - 1) d) hba
          simpa [List.append_assoc] using this
        rw [hcba]
        have hM' : (C ++ [d] ++ x₂).count (1 - d) = y.count (1 - d) := by
          have : (C ++ [d] ++ x₂).count (1 - d) = (C ++ x₂).count (1 - d) := by
            simp [List.count_append, count_cons_other]
          omega
        have hxd' : (C ++ [d] ++ x₂).count d = (C ++ x₂).count d + 1 := by
          simp [List.count_append, List.count_cons_self]; omega
        apply tagged_ends d k₂ (k₁ - 1) (C ++ [d] ++ x₂) y hM' (by omega) (by omega)
        · exact ⟨(k₂ - (C ++ [d] ++ x₂).count d) / 2, by omega⟩
        · exact ⟨(k₁ - 1 - y.count d) / 2, by omega⟩
    · -- C = x ++ c₂ and y = c₂ ++ (B ++ A): move 1 copy of d from k₂ to end of B
      have hk2_split : [d] ++ List.replicate (k₂ - 1) d = List.replicate k₂ d := by
        have : List.replicate 1 d ++ List.replicate (k₂ - 1) d = List.replicate (1 + (k₂ - 1)) d :=
          (List.replicate_add 1 (k₂ - 1) d).symm
        simpa [show 1 + (k₂ - 1) = k₂ by omega] using this
      refine ⟨A ++ List.replicate k₁ d, B ++ [d], List.replicate (k₂ - 1) d ++ (x ++ c₂), ?_, Or.inr (Or.inr ?_)⟩
      · rw [hw]
        have : A ++ List.replicate k₁ d ++ (B ++ [d]) ++ (List.replicate (k₂ - 1) d ++ (x ++ c₂)) =
            A ++ List.replicate k₁ d ++ B ++ ([d] ++ List.replicate (k₂ - 1) d) ++ (x ++ c₂) := by
          simp [List.append_assoc]
        rw [this, hk2_split]
      · have hcba : List.replicate (k₂ - 1) d ++ (x ++ c₂) ++ (B ++ [d]) ++ (A ++ List.replicate k₁ d) =
            List.replicate (k₂ - 1) d ++ x ++ (c₂ ++ B ++ [d] ++ A) ++ List.replicate k₁ d := by
          simp [List.append_assoc]
        rw [hcba]
        have hM' : x.count (1 - d) = (c₂ ++ B ++ [d] ++ A).count (1 - d) := by
          have : (c₂ ++ B ++ [d] ++ A).count (1 - d) = y.count (1 - d) := by
            rw [hy_eq]; simp [List.count_append, count_cons_other]
          omega
        have hyd' : (c₂ ++ B ++ [d] ++ A).count d = y.count d + 1 := by
          rw [hy_eq]; simp [List.count_append, List.count_cons_self]; omega
        apply tagged_ends d (k₂ - 1) k₁ x (c₂ ++ B ++ [d] ++ A) hM' (by omega) (by omega)
        · exact ⟨(k₂ - 1 - x.count d) / 2, by omega⟩
        · exact ⟨(k₁ - (c₂ ++ B ++ [d] ++ A).count d) / 2, by omega⟩

private lemma split_count_eq (d : Fin 2) :
    ∀ (s : List (Fin 2)) (j : ℕ), j ≤ s.count d →
      ∃ x y : List (Fin 2), s = x ++ y ∧ x.count d = j
  | [], 0, _ => ⟨[], [], rfl, rfl⟩
  | [], j + 1, h => by simp at h
  | a :: s, 0, _ => ⟨[], a :: s, rfl, rfl⟩
  | a :: s, j + 1, h => by
    by_cases ha : a = d
    · subst ha
      have hj : j ≤ s.count a := by simpa [List.count_cons_self] using h
      obtain ⟨x, y, hs, hx⟩ := split_count_eq a s j hj
      exact ⟨a :: x, y, by simp [hs], by simp [List.count_cons_self, hx]⟩
    · have hj : j + 1 ≤ s.count d := by simpa [List.count_cons, ha] using h
      obtain ⟨x, y, hs, hx⟩ := split_count_eq d s (j + 1) hj
      exact ⟨a :: x, y, by simp [hs], by simp [ha, hx]⟩

private lemma half_B {w l r : List (Fin 2)} {d : Fin 2} {k : ℕ}
    (he : ∀ c, Even (w.count c))
    (hw : w = l ++ List.replicate k d ++ r)
    (hle : w.count d ≤ 2 * k) : CutSS w := by
  obtain ⟨m, hm⟩ := he (1 - d)
  have hs1 : (r ++ l).count (1 - d) = 2 * m := by
    have : w.count (1 - d) = l.count (1 - d) + r.count (1 - d) := by
      rw [hw]; simp [List.count_append, count_replicate_other]
    simp [List.count_append]; omega
  obtain ⟨x, y, hsxy, hx1⟩ := split_count_eq (1 - d) (r ++ l) m (by omega)
  have hxd : x.count d ≤ k := by
    have h1 : w.count d = l.count d + k + r.count d := by
      rw [hw]; simp [List.count_append]; omega
    have h2 : x.count d + y.count d = r.count d + l.count d := by
      have := congrArg (List.count d) hsxy
      simpa [List.count_append] using this.symm
    omega
  apply solve_two_run_split_dom w he
  refine ⟨l, [], r, x, y, d, k - x.count d, x.count d, ?_, ?_, ?_, le_rfl, ?_⟩
  · rw [hw]
    have hsplit : List.replicate (k - x.count d) d ++ List.replicate (x.count d) d = List.replicate k d := by
      rw [← List.replicate_add]; congr 1; omega
    simpa [List.append_assoc] using congrArg (fun t => l ++ t ++ r) hsplit.symm
  · simpa using hsxy
  · omega
  · have h1 : w.count d = l.count d + k + r.count d := by
      rw [hw]; simp [List.count_append]; omega
    have h2 : x.count d + y.count d = r.count d + l.count d := by
      have := congrArg (List.count d) hsxy
      simpa [List.count_append] using this.symm
    omega

private def evalRuns (ps : List (Fin 2 × ℕ)) : List (Fin 2) :=
  ps.flatMap fun p => List.replicate p.2 p.1

private lemma evalRuns_append (ps qs : List (Fin 2 × ℕ)) :
    evalRuns (ps ++ qs) = evalRuns ps ++ evalRuns qs :=
  List.flatMap_append

private def cntRuns : Fin 2 → List (Fin 2 × ℕ) → ℕ
  | _, [] => 0
  | ⟨0, _⟩, (⟨0, _⟩, k) :: ps => k + cntRuns 0 ps
  | ⟨0, _⟩, (⟨1, _⟩, _) :: ps => cntRuns 0 ps
  | ⟨1, _⟩, (⟨1, _⟩, k) :: ps => k + cntRuns 1 ps
  | ⟨1, _⟩, (⟨0, _⟩, _) :: ps => cntRuns 1 ps

private lemma count_evalRuns (d : Fin 2) (ps : List (Fin 2 × ℕ)) :
    (evalRuns ps).count d = cntRuns d ps := by
  induction ps with
  | nil => fin_cases d <;> rfl
  | cons p ps ih =>
    rcases p with ⟨c, k⟩
    simp only [evalRuns, List.flatMap_cons, List.count_append]
    change (List.replicate k c).count d + (evalRuns ps).count d = cntRuns d ((c, k) :: ps)
    rw [ih]
    fin_cases d <;> fin_cases c <;> (dsimp only; simp [cntRuns, List.count_replicate])

private lemma trdRuns {ps : List (Fin 2 × ℕ)} (he : ∀ c, Even ((evalRuns ps).count c))
    (d : Fin 2) (k1 k2 L M : ℕ)
    (pA pB pC pP pQ : List (Fin 2 × ℕ))
    (hw : ps = pA ++ [(d, k1)] ++ pB ++ [(d, k2)] ++ pC)
    (hs : pC ++ pB ++ pA = pP ++ [(1 - d, L)] ++ pQ)
    (hM_eq : cntRuns (1 - d) ps = 2 * M)
    (hM1 : cntRuns (1 - d) pP ≤ M)
    (hM2 : M ≤ cntRuns (1 - d) pP + L)
    (hk2 : cntRuns d pP ≤ k2)
    (hk1 : cntRuns d pQ ≤ k1) :
    CutSS (evalRuns ps) := by
  let t := M - cntRuns (1 - d) pP
  let x := evalRuns pP ++ List.replicate t (1 - d)
  let y := List.replicate (L - t) (1 - d) ++ evalRuns pQ
  apply solve_two_run_split_dom (evalRuns ps) he
  refine ⟨evalRuns pA, evalRuns pB, evalRuns pC, x, y, d, k1, k2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw]; simp [evalRuns, List.append_assoc]
  · have h1 : evalRuns pC ++ evalRuns pB ++ evalRuns pA =
        evalRuns pP ++ List.replicate L (1 - d) ++ evalRuns pQ := by
      have := congrArg evalRuns hs
      simpa [evalRuns, List.append_assoc] using this
    rw [h1]
    dsimp only [x, y]
    have hL : List.replicate t (1 - d) ++ List.replicate (L - t) (1 - d) = List.replicate L (1 - d) := by
      rw [← List.replicate_add]; congr 1; omega
    rw [← hL]; simp only [List.append_assoc]
  · rw [count_evalRuns, hM_eq]
    dsimp only [x]
    rw [List.count_append, count_evalRuns, count_replicate_self]
    omega
  · dsimp only [x]
    rw [List.count_append, count_evalRuns]
    have h0 : (List.replicate t (1 - d)).count d = 0 := by
      rw [List.count_eq_zero]; intro h; exact fin2_other_ne d (List.eq_of_mem_replicate h).symm
    omega
  · dsimp only [y]
    rw [List.count_append, count_evalRuns]
    have h0 : (List.replicate (L - t) (1 - d)).count d = 0 := by
      rw [List.count_eq_zero]; intro h; exact fin2_other_ne d (List.eq_of_mem_replicate h).symm
    omega

private lemma trdRuns0 {ps : List (Fin 2 × ℕ)} (he : ∀ c, Even ((evalRuns ps).count c))
    (k1 k2 L M : ℕ) (pA pB pC pP pQ : List (Fin 2 × ℕ))
    (hw : ps = pA ++ [(0, k1)] ++ pB ++ [(0, k2)] ++ pC)
    (hs : pC ++ pB ++ pA = pP ++ [(1, L)] ++ pQ)
    (hM_eq : cntRuns 1 ps = 2 * M)
    (hM1 : cntRuns 1 pP ≤ M) (hM2 : M ≤ cntRuns 1 pP + L)
    (hk2 : cntRuns 0 pP ≤ k2) (hk1 : cntRuns 0 pQ ≤ k1) :
    CutSS (evalRuns ps) :=
  trdRuns he 0 k1 k2 L M pA pB pC pP pQ hw hs hM_eq hM1 hM2 hk2 hk1

private lemma trdRuns1 {ps : List (Fin 2 × ℕ)} (he : ∀ c, Even ((evalRuns ps).count c))
    (k1 k2 L M : ℕ) (pA pB pC pP pQ : List (Fin 2 × ℕ))
    (hw : ps = pA ++ [(1, k1)] ++ pB ++ [(1, k2)] ++ pC)
    (hs : pC ++ pB ++ pA = pP ++ [(0, L)] ++ pQ)
    (hM_eq : cntRuns 0 ps = 2 * M)
    (hM1 : cntRuns 0 pP ≤ M) (hM2 : M ≤ cntRuns 0 pP + L)
    (hk2 : cntRuns 1 pP ≤ k2) (hk1 : cntRuns 1 pQ ≤ k1) :
    CutSS (evalRuns ps) :=
  trdRuns he 1 k1 k2 L M pA pB pC pP pQ hw hs hM_eq hM1 hM2 hk2 hk1

private lemma cutRuns_cba {ps : List (Fin 2 × ℕ)} (pA pB pC : List (Fin 2 × ℕ))
    (hw : ps = pA ++ pB ++ pC) {f : Fin 2}
    (hq : Queue2 (evalRuns (pC ++ pB ++ pA)) f 0 0) :
    CutSS (evalRuns ps) := by
  refine ⟨evalRuns pA, evalRuns pB, evalRuns pC, ?_, Or.inr (Or.inr ?_)⟩
  · rw [hw]; simp [evalRuns_append]
  · simpa [TaggedSS, evalRuns_append] using queue2_to_tagged _ f hq

private lemma cutRuns_bac {ps : List (Fin 2 × ℕ)} (pA pB pC : List (Fin 2 × ℕ))
    (hw : ps = pA ++ pB ++ pC) {f : Fin 2}
    (hq : Queue2 (evalRuns (pB ++ pA ++ pC)) f 0 0) :
    CutSS (evalRuns ps) := by
  refine ⟨evalRuns pA, evalRuns pB, evalRuns pC, ?_, Or.inl ?_⟩
  · rw [hw]; simp [evalRuns_append]
  · simpa [TaggedSS, evalRuns_append] using queue2_to_tagged _ f hq

private lemma cutRuns_acb {ps : List (Fin 2 × ℕ)} (pA pB pC : List (Fin 2 × ℕ))
    (hw : ps = pA ++ pB ++ pC) {f : Fin 2}
    (hq : Queue2 (evalRuns (pA ++ pC ++ pB)) f 0 0) :
    CutSS (evalRuns ps) := by
  refine ⟨evalRuns pA, evalRuns pB, evalRuns pC, ?_, Or.inr (Or.inl ?_)⟩
  · rw [hw]; simp [evalRuns_append]
  · simpa [TaggedSS, evalRuns_append] using queue2_to_tagged _ f hq

private lemma alt9_branch_0 {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (_ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (_hb : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (_ha1 : a1 ≤ n) (_ha2 : a2 ≤ n) (_ha3 : a3 ≤ n) (_ha4 : a4 ≤ n)
    (_ha04 : a0 + a4 ≤ n)
    (_hb0 : b0 ≤ m) (_hb1 : b1 ≤ m) (_hb2 : b2 ≤ m) (_hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (_hp0 : b3 ≤ b2)
    (_hp1 : b1 ≤ b0)
    (_hp2 : a3 + a4 ≤ a0 + a1 + a2)
    : CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  by_cases h1 : a0 + a2 ≤ a1 + a3 + a4
  ·
    exact trdRuns1 he b0 b2 a1 n [(0, a0)] [(0, a1), (1, b1), (0, a2)] [(0, a3), (1, b3), (0, a4)] [(0, a3), (1, b3), (0, a4)] [(1, b1), (0, a2), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
  ·
    by_cases h2 : b1 + b3 ≤ b2
    ·
      exact trdRuns1 he b0 b2 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2)] [(0, a3), (1, b3), (0, a4)] [(0, a3), (1, b3), (0, a4), (0, a1), (1, b1)] [(0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
    ·
      by_cases h3 : a1 ≤ a2
      ·
        by_cases h4 : a0 ≤ a1 + a3 + a4
        ·
          by_cases h5 : b2 + b3 ≤ b0 + b1
          ·
            by_cases h6 : a1 ≤ a0
            ·
              by_cases h7 : a3 + a4 ≤ a2
              ·
                exact trdRuns0 he a0 a2 b0 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h8 : a2 ≤ a1 + a3
                ·
                  exact cutRuns_cba [] [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b0 a1 b1 a2 b2 a3 b3 (a4 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h9 : b2 + b3 ≤ b0
                  ·
                    exact cutRuns_acb [(0, a0)] [(1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a0 + a2) b2 a3 b3 a4 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b1 a2 b2 a3 b3 a4 b0 (a1 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              exact trdRuns0 he a1 a2 b1 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
          ·
            by_cases h10 : a0 + a1 ≤ a2
            ·
              by_cases h11 : a4 ≤ a3
              ·
                exact trdRuns0 he a2 a3 b2 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                exact trdRuns0 he a2 a4 b3 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h12 : a1 + a4 ≤ a0
              ·
                exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a2 b2 a3 b3 (a4 + a1) b1 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h13 : b0 ≤ b3
                ·
                  by_cases h14 : a0 + a3 + a4 ≤ a1 + a2
                  ·
                    exact trdRuns1 he b2 b3 a1 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3), (0, a0), (1, b0)] [(1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h15 : b0 + b1 ≤ b2
                    ·
                      exact trdRuns1 he b2 b3 a0 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3)] [(1, b0), (0, a1), (1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_bac [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a0 b0 a1 b1 a2 b2 (a3 + a4) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h16 : b0 ≤ b1 + b3
                  ·
                    by_cases h17 : a2 ≤ a1 + a3 + a4
                    ·
                      exact cutRuns_acb [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 (a1 + a3) b3 a4 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                    ·
                      by_cases h18 : a0 + a1 + a3 ≤ a2 + a4
                      ·
                        exact cutRuns_bac [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b0 a1 b1 a2 b2 (a0 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h19 : a0 + a4 ≤ a1 + a3
                        ·
                          exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b2 a3 b3 (a4 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                        ·
                          by_cases h20 : a3 ≤ a4
                          ·
                            exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b2 a3 b3 a4 b0 a1 b1 (a2 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                          ·
                            exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          by_cases h21 : b2 + b3 ≤ b0 + b1
          ·
            by_cases h22 : a3 + a4 ≤ a2
            ·
              exact trdRuns0 he a0 a2 b0 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h23 : a2 ≤ a1 + a3
              ·
                exact cutRuns_cba [] [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b0 a1 b1 a2 b2 a3 b3 (a4 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h24 : b2 + b3 ≤ b0
                ·
                  exact cutRuns_acb [(0, a0)] [(1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a0 + a2) b2 a3 b3 a4 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b1 a2 b2 a3 b3 a4 b0 (a1 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          ·
            by_cases h25 : a3 ≤ a2
            ·
              exact trdRuns0 he a0 a2 b3 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3)] [(0, a4), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              exact cutRuns_cba [] [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b0 a1 b1 a2 b2 a3 b3 (a4 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      ·
        by_cases h26 : b1 + b2 ≤ b0 + b3
        ·
          by_cases h27 : a2 + a3 ≤ a1
          ·
            exact trdRuns0 he a0 a1 b3 m [] [(1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
          ·
            by_cases h28 : b0 ≤ b1 + b3
            ·
              by_cases h29 : a0 + a4 ≤ a1 + a3
              ·
                exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b2 a3 b3 (a4 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h30 : b3 ≤ b0
                ·
                  exact cutRuns_acb [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 (a1 + a3) b3 a4 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h31 : a2 + a4 ≤ a1 + a3
                  ·
                    exact cutRuns_acb [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 0 a0 b0 (a1 + a3) b3 a4 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b2 a3 b3 a4 b0 a1 b1 (a2 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              by_cases h32 : a1 + a2 ≤ a0 + a3
              ·
                by_cases h33 : b1 + b2 ≤ b0
                ·
                  exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h34 : a4 ≤ a3
                  ·
                    by_cases h35 : a1 + a2 ≤ a0
                    ·
                      exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h36 : a2 ≤ a3 + a4
                      ·
                        exact cutRuns_acb [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 a1 b1 a2 b2 (a4 + a3) b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h37 : b2 + b3 ≤ b0 + b1
                        ·
                          exact trdRuns0 he a0 a2 b0 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                        ·
                          exact trdRuns0 he a0 a2 b3 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3)] [(0, a4), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    exact cutRuns_bac [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 1 b0 a1 b1 a2 b2 (a0 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h38 : b2 + b3 ≤ b0 + b1
                ·
                  by_cases h39 : a0 ≤ a1
                  ·
                    exact trdRuns0 he a1 a2 b1 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h40 : a3 + a4 ≤ a2
                    ·
                      exact trdRuns0 he a0 a2 b0 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h41 : b1 + b2 ≤ b0
                      ·
                        exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                      ·
                        exact cutRuns_acb [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 a1 b1 a2 b2 (a4 + a3) b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          exact trdRuns0 he a0 a1 b2 m [] [(1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(1, b1), (0, a2)] [(0, a3), (1, b3), (0, a4), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)

private lemma alt9_branch_1 {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (_ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (_hb : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (_ha1 : a1 ≤ n) (_ha2 : a2 ≤ n) (_ha3 : a3 ≤ n) (_ha4 : a4 ≤ n)
    (_ha04 : a0 + a4 ≤ n)
    (_hb0 : b0 ≤ m) (_hb1 : b1 ≤ m) (_hb2 : b2 ≤ m) (_hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (_hp0 : b3 ≤ b2)
    (_hp1 : b1 ≤ b0)
    (_hp2 : a0 + a1 + a2 ≤ a3 + a4)
    : CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  exact trdRuns1 he b0 b2 a4 n [(0, a0)] [(0, a1), (1, b1), (0, a2)] [(0, a3), (1, b3), (0, a4)] [(0, a3), (1, b3)] [(0, a1), (1, b1), (0, a2), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)

private lemma alt9_branch_2 {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (_ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (_hb : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (_ha1 : a1 ≤ n) (_ha2 : a2 ≤ n) (_ha3 : a3 ≤ n) (_ha4 : a4 ≤ n)
    (_ha04 : a0 + a4 ≤ n)
    (_hb0 : b0 ≤ m) (_hb1 : b1 ≤ m) (_hb2 : b2 ≤ m) (_hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (_hp0 : b3 ≤ b2)
    (_hp1 : b0 ≤ b1)
    (_hp2 : a3 + a4 ≤ a0 + a1 + a2)
    : CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  by_cases h1 : a0 + a1 ≤ a2 + a3 + a4
  ·
    exact trdRuns1 he b1 b2 a2 n [(0, a0), (1, b0), (0, a1)] [(0, a2)] [(0, a3), (1, b3), (0, a4)] [(0, a3), (1, b3), (0, a4)] [(0, a0), (1, b0), (0, a1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
  ·
    exact trdRuns1 he b1 b2 a0 n [(0, a0), (1, b0), (0, a1)] [(0, a2)] [(0, a3), (1, b3), (0, a4)] [(0, a3), (1, b3), (0, a4), (0, a2)] [(1, b0), (0, a1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)

private lemma alt9_branch_3 {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (_ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (_hb : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (_ha1 : a1 ≤ n) (_ha2 : a2 ≤ n) (_ha3 : a3 ≤ n) (_ha4 : a4 ≤ n)
    (_ha04 : a0 + a4 ≤ n)
    (_hb0 : b0 ≤ m) (_hb1 : b1 ≤ m) (_hb2 : b2 ≤ m) (_hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (_hp0 : b3 ≤ b2)
    (_hp1 : b0 ≤ b1)
    (_hp2 : a0 + a1 + a2 ≤ a3 + a4)
    : CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  exact trdRuns1 he b1 b2 a4 n [(0, a0), (1, b0), (0, a1)] [(0, a2)] [(0, a3), (1, b3), (0, a4)] [(0, a3), (1, b3)] [(0, a2), (0, a0), (1, b0), (0, a1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)

private lemma alt9_branch_4 {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (_ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (_hb : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (_ha1 : a1 ≤ n) (_ha2 : a2 ≤ n) (_ha3 : a3 ≤ n) (_ha4 : a4 ≤ n)
    (_ha04 : a0 + a4 ≤ n)
    (_hb0 : b0 ≤ m) (_hb1 : b1 ≤ m) (_hb2 : b2 ≤ m) (_hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (_hp0 : b2 ≤ b3)
    (_hp1 : b0 ≤ b1)
    (_hp2 : a0 + a1 ≤ a2 + a3 + a4)
    : CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  by_cases h1 : a2 + a4 ≤ a0 + a1 + a3
  ·
    exact trdRuns1 he b1 b3 a3 n [(0, a0), (1, b0), (0, a1)] [(0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a2), (1, b2)] [(0, a0), (1, b0), (0, a1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
  ·
    by_cases h2 : b0 + b2 ≤ b1
    ·
      exact trdRuns1 he b1 b3 a2 n [(0, a0), (1, b0), (0, a1)] [(0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4)] [(1, b2), (0, a3), (0, a0), (1, b0), (0, a1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
    ·
      by_cases h3 : a3 ≤ a2
      ·
        by_cases h4 : a4 ≤ a0 + a1 + a3
        ·
          by_cases h5 : b0 + b1 ≤ b2 + b3
          ·
            by_cases h6 : a3 ≤ a4
            ·
              by_cases h7 : a0 + a1 ≤ a2
              ·
                exact trdRuns0 he a2 a4 b3 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h8 : a2 ≤ a1 + a3
                ·
                  exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a4 + a0) b0 a1 b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h9 : a0 + a3 ≤ a4
                  ·
                    exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b2 (a3 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    by_cases h10 : b0 + b1 ≤ b3
                    ·
                      exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b2 a3 b3 a4 b0 a1 b1 (a2 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                    ·
                      exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a4 + a3) b3 a0 b0 a1 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              exact trdRuns0 he a2 a3 b2 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
          ·
            by_cases h11 : a3 + a4 ≤ a2
            ·
              by_cases h12 : a0 ≤ a1
              ·
                exact trdRuns0 he a1 a2 b1 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                exact trdRuns0 he a0 a2 b0 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h13 : a0 + a3 ≤ a4
              ·
                exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b2 (a3 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h14 : b3 ≤ b0
                ·
                  by_cases h15 : a0 + a1 + a4 ≤ a2 + a3
                  ·
                    exact trdRuns1 he b0 b1 a3 n [(0, a0)] [(0, a1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(0, a2), (1, b2)] [(1, b3), (0, a4), (0, a1), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h16 : b2 + b3 ≤ b1
                    ·
                      exact trdRuns1 he b0 b1 a4 n [(0, a0)] [(0, a1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(0, a2), (1, b2), (0, a3), (1, b3)] [(0, a1), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h17 : b3 ≤ b0 + b2
                  ·
                    by_cases h18 : a2 ≤ a0 + a1 + a3
                    ·
                      exact cutRuns_bac [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b1 a2 b2 a0 b0 (a1 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                    ·
                      by_cases h19 : a4 ≤ a1 + a3
                      ·
                        exact cutRuns_acb [(0, a0)] [(1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a0 + a2) b2 a3 b3 a4 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h20 : a1 + a3 + a4 ≤ a0 + a2
                        ·
                          exact cutRuns_acb [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 a0 b0 (a4 + a1) b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                        ·
                          exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a4 + a2) b2 a3 b3 a0 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          by_cases h21 : b0 + b1 ≤ b2 + b3
          ·
            by_cases h22 : a0 + a1 ≤ a2
            ·
              exact trdRuns0 he a2 a4 b3 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h23 : a2 ≤ a1 + a3
              ·
                exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a4 + a0) b0 a1 b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h24 : b0 + b1 ≤ b3
                ·
                  exact cutRuns_bac [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b2 a3 b3 a0 b0 a1 b1 (a2 + a4) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a4 + a3) b3 a0 b0 a1 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          ·
            by_cases h25 : a1 ≤ a2
            ·
              exact trdRuns0 he a2 a4 b0 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3), (1, b3), (0, a0)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a4 + a0) b0 a1 b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      ·
        by_cases h26 : b1 + b2 ≤ b0 + b3
        ·
          by_cases h27 : a1 + a2 ≤ a3
          ·
            exact trdRuns0 he a3 a4 b0 m [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3)] [] [(1, b3), (0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
          ·
            by_cases h28 : b3 ≤ b0 + b2
            ·
              by_cases h29 : a0 + a4 ≤ a1 + a3
              ·
                exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 a2 b2 a3 b3 (a4 + a0) b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h30 : b0 ≤ b3
                ·
                  exact cutRuns_bac [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b1 a2 b2 a0 b0 (a1 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h31 : a0 + a2 ≤ a1 + a3
                  ·
                    exact cutRuns_bac [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 1 b1 a2 b2 a0 b0 (a1 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a4 + a2) b2 a3 b3 a0 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              by_cases h32 : b1 + b2 ≤ b3
              ·
                by_cases h33 : a2 + a3 ≤ a0 + a1 + a4
                ·
                  exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a4 + a1) b1 a2 b2 a3 b3 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h34 : b0 + b1 ≤ b2 + b3
                  ·
                    by_cases h35 : a4 ≤ a3
                    ·
                      exact trdRuns0 he a2 a3 b2 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact trdRuns0 he a2 a4 b3 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h36 : a2 + a3 ≤ a1 + a4
                ·
                  by_cases h37 : a2 + a3 ≤ a4
                  ·
                    exact trdRuns0 he a1 a4 b3 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h38 : a2 ≤ a0 + a1
                    ·
                      exact cutRuns_bac [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b0 (a0 + a1) b1 a2 b2 a3 b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                    ·
                      by_cases h39 : b0 + b1 ≤ b2 + b3
                      ·
                        exact trdRuns0 he a2 a4 b3 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                      ·
                        exact trdRuns0 he a2 a4 b0 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3), (1, b3), (0, a0)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                ·
                  by_cases h40 : a1 + a4 ≤ a0 + a3
                  ·
                    exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 a2 b2 a3 b3 (a4 + a1) b1 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    by_cases h41 : b0 + b1 ≤ b3
                    ·
                      by_cases h42 : a3 ≤ a4
                      ·
                        exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b2 a3 b3 a4 b0 a1 b1 (a2 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                      ·
                        exact trdRuns0 he a2 a3 b2 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h43 : b2 ≤ b0
                      ·
                        exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                      ·
                        exact cutRuns_acb [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a0 + a3) b3 a4 b0 a1 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        ·
          exact trdRuns0 he a3 a4 b1 m [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3)] [] [(1, b3), (0, a0), (1, b0), (0, a1)] [(0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)

private lemma alt9_branch_5 {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (_ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (_hb : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (_ha1 : a1 ≤ n) (_ha2 : a2 ≤ n) (_ha3 : a3 ≤ n) (_ha4 : a4 ≤ n)
    (_ha04 : a0 + a4 ≤ n)
    (_hb0 : b0 ≤ m) (_hb1 : b1 ≤ m) (_hb2 : b2 ≤ m) (_hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (_hp0 : b2 ≤ b3)
    (_hp1 : b0 ≤ b1)
    (_hp2 : a2 + a3 + a4 ≤ a0 + a1)
    : CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  exact trdRuns1 he b1 b3 a0 n [(0, a0), (1, b0), (0, a1)] [(0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a2), (1, b2), (0, a3)] [(1, b0), (0, a1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)

private lemma alt9_branch_6 {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (_ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (_hb : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (_ha1 : a1 ≤ n) (_ha2 : a2 ≤ n) (_ha3 : a3 ≤ n) (_ha4 : a4 ≤ n)
    (_ha04 : a0 + a4 ≤ n)
    (_hb0 : b0 ≤ m) (_hb1 : b1 ≤ m) (_hb2 : b2 ≤ m) (_hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (_hp0 : b2 ≤ b3)
    (_hp1 : b1 ≤ b0)
    (_hp2 : b1 + b2 ≤ b3)
    : CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  by_cases h1 : a2 + a3 ≤ a0 + a1 + a4
  ·
    by_cases h2 : a4 ≤ a3
    ·
      exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
    ·
      by_cases h3 : b1 + b2 ≤ b0
      ·
        by_cases h4 : a0 + a2 + a3 ≤ a1 + a4
        ·
          exact trdRuns1 he b0 b3 a1 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4)] [(1, b1), (0, a2), (1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
      ·
        by_cases h5 : b1 ≤ b2
        ·
          by_cases h6 : a0 + a3 + a4 ≤ a1 + a2
          ·
            exact trdRuns1 he b2 b3 a1 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3), (0, a0), (1, b0)] [(1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
          ·
            by_cases h7 : a0 ≤ a3
            ·
              exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a4 + a1) b1 a2 b2 a3 b3 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
            ·
              by_cases h8 : b0 + b1 ≤ b3
              ·
                by_cases h9 : a1 + a4 ≤ a0 + a2 + a3
                ·
                  exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b2 a3 b3 a4 b0 a1 b1 (a2 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h10 : a2 + a3 ≤ a4
                  ·
                    exact trdRuns0 he a1 a4 b3 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h11 : a3 + a4 ≤ a1 + a2
                    ·
                      exact cutRuns_acb [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 a1 b1 a2 b2 (a4 + a3) b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                    ·
                      by_cases h12 : a2 ≤ a3
                      ·
                        exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a4 + a0) b0 a1 b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        exact cutRuns_bac [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b2 a3 b3 a0 b0 a1 b1 (a2 + a4) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h13 : a1 + a4 ≤ a0 + a2 + a3
                ·
                  exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                ·
                  by_cases h14 : a2 + a3 ≤ a4
                  ·
                    exact trdRuns0 he a1 a4 b3 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b1 a2 b2 (a3 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        ·
          by_cases h15 : a2 + a4 ≤ a0 + a1 + a3
          ·
            by_cases h16 : a4 ≤ a1
            ·
              by_cases h17 : a1 ≤ a2 + a4
              ·
                exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h18 : a1 ≤ a0 + a2 + a4
                ·
                  by_cases h19 : a4 ≤ a0
                  ·
                    exact trdRuns0 he a0 a1 b3 m [] [(1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h20 : a2 + a3 ≤ a4
                    ·
                      exact trdRuns0 he a1 a4 b3 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h21 : a2 ≤ a4
                      ·
                        exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b1 a2 b2 (a3 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h22 : b0 + b1 ≤ b2 + b3
                        ·
                          exact trdRuns0 he a1 a2 b3 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3)] [(0, a4), (1, b1), (0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                        ·
                          exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h23 : a2 + a3 ≤ a4
                  ·
                    exact trdRuns0 he a1 a4 b3 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h24 : a0 ≤ a3
                    ·
                      exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a4 + a1) b1 a2 b2 a3 b3 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                    ·
                      by_cases h25 : a4 ≤ a0
                      ·
                        exact trdRuns0 he a0 a1 b3 m [] [(1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                      ·
                        by_cases h26 : a0 + a3 + a4 ≤ a1
                        ·
                          exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 1 b3 a4 b2 (a3 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                        ·
                          exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b1 a2 b2 (a3 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              by_cases h27 : a0 ≤ a3
              ·
                exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a4 + a1) b1 a2 b2 a3 b3 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h28 : a1 + a4 ≤ a0 + a2 + a3
                ·
                  exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                ·
                  by_cases h29 : a2 + a3 ≤ a4
                  ·
                    exact trdRuns0 he a1 a4 b3 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b1 a2 b2 (a3 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          ·
            by_cases h30 : a1 + a4 ≤ a0 + a2 + a3
            ·
              exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h31 : a2 + a3 ≤ a4
              ·
                exact trdRuns0 he a1 a4 b3 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h32 : a0 ≤ a3
                ·
                  exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a4 + a1) b1 a2 b2 a3 b3 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h33 : a1 ≤ a0 + a2
                  ·
                    exact cutRuns_bac [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b3 a0 b0 a1 b1 a2 b2 (a3 + a4) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    by_cases h34 : a0 + a3 + a4 ≤ a1
                    ·
                      exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 1 b3 a4 b2 (a3 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                    ·
                      by_cases h35 : a2 ≤ a4
                      ·
                        exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b1 a2 b2 (a3 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h36 : b0 + b1 ≤ b2 + b3
                        ·
                          exact trdRuns0 he a1 a2 b3 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3)] [(0, a4), (1, b1), (0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                        ·
                          exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  ·
    by_cases h37 : a0 + a3 ≤ a1 + a2 + a4
    ·
      by_cases h38 : b2 ≤ b0
      ·
        exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
      ·
        by_cases h39 : a0 + a3 + a4 ≤ a1 + a2
        ·
          exact trdRuns1 he b2 b3 a1 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3), (0, a0), (1, b0)] [(1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          by_cases h40 : a3 ≤ a0 + a4
          ·
            exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b2 a3 b3 (a4 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
          ·
            by_cases h41 : a0 + a1 ≤ a2
            ·
              exact trdRuns0 he a2 a3 b2 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h42 : a2 + a4 ≤ a0 + a3
              ·
                exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 1 b3 a4 b1 a2 b2 (a3 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h43 : a0 + a3 ≤ a1 + a4
                ·
                  exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b3 a4 b2 (a3 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h44 : b0 + b1 ≤ b2
                  ·
                    by_cases h45 : a0 + a1 + a2 ≤ a3 + a4
                    ·
                      exact trdRuns1 he b2 b3 a3 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4)] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact trdRuns1 he b2 b3 a0 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3)] [(1, b0), (0, a1), (1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h46 : a1 ≤ a0 + a4
                    ·
                      by_cases h47 : a0 + a4 ≤ a1 + a2
                      ·
                        exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 (a4 + a0) b0 a1 b1 a2 b2 a3 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        exact trdRuns0 he a3 a4 b0 m [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3)] [] [(1, b3), (0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a4 + a0) b0 a1 b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    ·
      exact trdRuns1 he b0 b3 a3 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)

private lemma alt9_branch_7 {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (_ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (_hb : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (_ha1 : a1 ≤ n) (_ha2 : a2 ≤ n) (_ha3 : a3 ≤ n) (_ha4 : a4 ≤ n)
    (_ha04 : a0 + a4 ≤ n)
    (_hb0 : b0 ≤ m) (_hb1 : b1 ≤ m) (_hb2 : b2 ≤ m) (_hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (_hp0 : b2 ≤ b3)
    (_hp1 : b1 ≤ b0)
    (_hp2 : b3 ≤ b1 + b2)
    : CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  by_cases h1 : a2 + a3 ≤ a0 + a1 + a4
  ·
    by_cases h2 : a2 ≤ a1
    ·
      by_cases h3 : a1 ≤ a2 + a3
      ·
        exact cutRuns_cba [] [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b0 a1 b1 a2 b2 a3 b3 (a4 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      ·
        by_cases h4 : a4 ≤ a0
        ·
          exact trdRuns0 he a0 a1 b3 m [] [(1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          by_cases h5 : a2 + a3 ≤ a4
          ·
            exact trdRuns0 he a1 a4 b3 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [] [(1, b1), (0, a2), (1, b2), (0, a3)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
          ·
            by_cases h6 : b1 + b2 ≤ b0
            ·
              exact trdRuns1 he b0 b3 a1 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4)] [(1, b1), (0, a2), (1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h7 : b2 ≤ b0
              ·
                by_cases h8 : a2 ≤ a4
                ·
                  exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b1 a2 b2 (a3 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h9 : b2 + b3 ≤ b0 + b1
                  ·
                    by_cases h10 : a3 + a4 ≤ a2
                    ·
                      exact trdRuns0 he a1 a2 b1 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h11 : a0 + a3 + a4 ≤ a1
                      ·
                        by_cases h12 : b0 + b2 ≤ b1 + b3
                        ·
                          exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 1 b3 a4 b2 (a3 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                        ·
                          by_cases h13 : b0 ≤ b2 + b3
                          ·
                            by_cases h14 : a3 ≤ a2
                            ·
                              exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b1 a2 b2 a3 b3 (a4 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                            ·
                              by_cases h15 : a3 ≤ a0 + a2 + a4
                              ·
                                exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b2 a3 b3 a4 b1 (a2 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                              ·
                                exact trdRuns0 he a1 a3 b2 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b1), (0, a2)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                          ·
                            by_cases h16 : b2 + b3 ≤ b1
                            ·
                              by_cases h17 : a2 + a3 + a4 ≤ a0 + a1
                              ·
                                exact trdRuns1 he b0 b1 a1 n [(0, a0)] [(0, a1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                              ·
                                exact trdRuns1 he b0 b1 a4 n [(0, a0)] [(0, a1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(0, a2), (1, b2), (0, a3), (1, b3)] [(0, a1), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                            ·
                              by_cases h18 : a3 ≤ a4
                              ·
                                exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                              ·
                                by_cases h19 : a3 ≤ a0 + a2 + a4
                                ·
                                  exact cutRuns_cba [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b2 a3 b3 a4 b1 (a2 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                                ·
                                  exact trdRuns0 he a1 a3 b2 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b1), (0, a2)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                      ·
                        exact cutRuns_bac [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b0 a1 b1 a2 b2 (a0 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    by_cases h20 : a0 + a4 ≤ a1
                    ·
                      by_cases h21 : a3 ≤ a2
                      ·
                        exact trdRuns0 he a1 a2 b3 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3)] [(0, a4), (1, b1), (0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                      ·
                        by_cases h22 : b1 ≤ b2
                        ·
                          by_cases h23 : b0 ≤ b3
                          ·
                            exact trdRuns1 he b2 b3 a1 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3), (0, a0), (1, b0)] [(1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                          ·
                            by_cases h24 : a3 ≤ a2 + a4
                            ·
                              exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                            ·
                              exact trdRuns0 he a1 a3 b2 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b1), (0, a2)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                        ·
                          exact trdRuns0 he a1 a3 b1 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a2), (1, b2), (0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_bac [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b0 a1 b1 a2 b2 (a0 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h25 : a0 + a3 + a4 ≤ a1 + a2
                ·
                  exact trdRuns1 he b2 b3 a1 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3), (0, a0), (1, b0)] [(1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                ·
                  by_cases h26 : a2 ≤ a3
                  ·
                    exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a4 + a0) b0 a1 b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact cutRuns_bac [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b0 a1 b1 a2 b2 (a0 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    ·
      by_cases h27 : a2 ≤ a0 + a1
      ·
        by_cases h28 : a0 + a1 ≤ a2 + a3
        ·
          exact cutRuns_bac [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b0 (a0 + a1) b1 a2 b2 a3 b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        ·
          by_cases h29 : b2 + b3 ≤ b0 + b1
          ·
            by_cases h30 : a3 + a4 ≤ a2
            ·
              by_cases h31 : a1 ≤ a0
              ·
                exact trdRuns0 he a0 a2 b0 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                exact trdRuns0 he a1 a2 b1 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h32 : b2 + b3 ≤ b0
              ·
                by_cases h33 : b2 + b3 ≤ b1
                ·
                  exact cutRuns_cba [] [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b0 a1 b1 a2 b2 a3 b3 (a4 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h34 : a1 ≤ a4
                  ·
                    exact cutRuns_acb [(0, a0)] [(1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a0 + a2) b2 a3 b3 a4 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                  ·
                    by_cases h35 : a1 + a2 ≤ a0 + a3 + a4
                    ·
                      by_cases h36 : b1 + b2 ≤ b0
                      ·
                        exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h37 : a0 ≤ a2 + a3
                        ·
                          exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a4 + a1) b1 a2 b2 a3 b3 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                        ·
                          by_cases h38 : b1 + b3 ≤ b0 + b2
                          ·
                            exact cutRuns_acb [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 (a1 + a3) b3 a4 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                          ·
                            exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                    ·
                      exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 a2 b2 a3 b3 (a4 + a0) b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h39 : b3 ≤ b0
                ·
                  by_cases h40 : a3 ≤ a2
                  ·
                    exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b1 a2 b2 a3 b3 a4 b0 (a1 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    by_cases h41 : a1 + a2 ≤ a0
                    ·
                      exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h42 : b0 ≤ b1 + b2
                      ·
                        exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a4 + a0) b0 a1 b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h43 : a4 ≤ a1
                        ·
                          exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                        ·
                          by_cases h44 : a0 + a3 ≤ a1 + a2 + a4
                          ·
                            exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                          ·
                            exact cutRuns_acb [(0, a0), (1, b0)] [(0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 a2 b2 a3 b3 (a4 + a1) b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h45 : a2 + a3 ≤ a0 + a4
                  ·
                    exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 1 b1 a2 b2 a3 b3 (a4 + a0) b0 a1 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact cutRuns_cba [] [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a1 b1 a2 b2 a3 b3 (a4 + a0) b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          ·
            by_cases h46 : a3 ≤ a2
            ·
              by_cases h47 : a1 + a4 ≤ a0
              ·
                exact trdRuns0 he a0 a2 b3 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3)] [(0, a4), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h48 : b0 ≤ b3
                ·
                  by_cases h49 : b1 ≤ b2
                  ·
                    by_cases h50 : a0 + a3 + a4 ≤ a1 + a2
                    ·
                      exact trdRuns1 he b2 b3 a1 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3), (0, a0), (1, b0)] [(1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h51 : b2 ≤ b0 + b1
                      ·
                        by_cases h52 : a1 ≤ a4
                        ·
                          exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                        ·
                          by_cases h53 : a0 + a4 ≤ a1 + a2
                          ·
                            exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 (a4 + a0) b0 a1 b1 a2 b2 a3 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                          ·
                            exact cutRuns_bac [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a0 b0 a1 b1 a2 b2 (a3 + a4) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        exact trdRuns1 he b2 b3 a0 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3)] [(1, b0), (0, a1), (1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h54 : a1 + a4 ≤ a0 + a2 + a3
                    ·
                      exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_bac [(0, a0), (1, b0), (0, a1)] [(1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b1 a2 b2 a0 b0 (a1 + a3) b3 a4 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h55 : a1 + a4 ≤ a0 + a2 + a3
                  ·
                    exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h56 : b1 + b2 ≤ b0
                    ·
                      exact trdRuns1 he b0 b3 a1 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4)] [(1, b1), (0, a2), (1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_bac [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b2 a3 b3 a0 b0 a1 b1 (a2 + a4) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              by_cases h57 : a1 + a2 ≤ a0
              ·
                exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h58 : b0 ≤ b1 + b2
                ·
                  exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 (a4 + a0) b0 a1 b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  exact cutRuns_bac [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a0 b0 a1 b1 a2 b2 (a3 + a4) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      ·
        by_cases h59 : b2 + b3 ≤ b0 + b1
        ·
          by_cases h60 : a0 + a3 ≤ a4
          ·
            exact trdRuns0 he a2 a4 b0 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3), (1, b3), (0, a0)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
          ·
            by_cases h61 : a1 ≤ a0
            ·
              by_cases h62 : a3 + a4 ≤ a2
              ·
                exact trdRuns0 he a0 a2 b0 m [] [(1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h63 : b2 + b3 ≤ b0
                ·
                  exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s1 0 (a4 + a2) b2 a3 b3 a0 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  exact cutRuns_acb [(0, a0), (1, b0)] [(0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 a2 b2 a3 b3 (a4 + a1) b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              by_cases h64 : a3 + a4 ≤ a2
              ·
                exact trdRuns0 he a1 a2 b1 m [(0, a0), (1, b0)] [(1, b1)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(1, b2), (0, a3), (1, b3), (0, a4)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h65 : b1 ≤ b2 + b3
                ·
                  by_cases h66 : b1 ≤ b3
                  ·
                    exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    exact cutRuns_cba [] [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a1 b1 a2 b2 a3 b3 (a4 + a0) b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  exact trdRuns1 he b0 b1 a4 n [(0, a0)] [(0, a1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(0, a2), (1, b2), (0, a3), (1, b3)] [(0, a1), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          exact trdRuns0 he a2 a4 b3 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
  ·
    by_cases h67 : b3 ≤ b0
    ·
      by_cases h68 : b2 ≤ b1
      ·
        exact trdRuns1 he b0 b1 a3 n [(0, a0)] [(0, a1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] [(0, a2), (1, b2)] [(1, b3), (0, a4), (0, a1), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
      ·
        by_cases h69 : a0 + a3 ≤ a1 + a2 + a4
        ·
          exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          by_cases h70 : a0 + a1 + a4 ≤ a3
          ·
            exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 0 a2 b2 a3 b3 (a4 + a1) b1 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
          ·
            by_cases h71 : b1 + b2 ≤ b0
            ·
              by_cases h72 : a4 ≤ a1
              ·
                exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h73 : a1 + a2 ≤ a0
                ·
                  exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                ·
                  by_cases h74 : a3 ≤ a2 + a4
                  ·
                    exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    by_cases h75 : a0 ≤ a4
                    ·
                      exact trdRuns0 he a3 a4 b0 m [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3)] [] [(1, b3), (0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h76 : a2 ≤ a0
                      ·
                        exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a1) b1 a2 b2 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h77 : b2 + b3 ≤ b0 + b1
                        ·
                          exact trdRuns0 he a2 a3 b0 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b2), (0, a0)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                        ·
                          exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              by_cases h78 : b0 + b1 ≤ b2 + b3
              ·
                by_cases h79 : a1 + a2 ≤ a0 + a4
                ·
                  exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 0 a3 b3 (a4 + a0) b0 a1 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h80 : a1 ≤ a0 + a4
                  ·
                    exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 (a4 + a0) b0 a1 b1 a2 b2 a3 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact trdRuns0 he a1 a3 b2 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b1), (0, a2)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
              ·
                by_cases h81 : a0 + a4 ≤ a3
                ·
                  by_cases h82 : a1 ≤ a2
                  ·
                    exact trdRuns0 he a2 a3 b0 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b2), (0, a0)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h83 : a0 ≤ a1
                    ·
                      exact trdRuns0 he a1 a3 b2 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b1), (0, a2)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 a3 b3 (a4 + a0) b0 a1 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h84 : a1 + a2 ≤ a0
                  ·
                    exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h85 : a3 ≤ a2 + a4
                    ·
                      exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                    ·
                      exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b2 a3 b3 (a4 + a0) b0 a1 b1 a2 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    ·
      by_cases h86 : b0 + b1 ≤ b2 + b3
      ·
        by_cases h87 : a4 ≤ a3
        ·
          by_cases h88 : a0 + a1 ≤ a2
          ·
            exact trdRuns0 he a2 a3 b2 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
          ·
            by_cases h89 : b3 ≤ b0 + b1
            ·
              by_cases h90 : a1 ≤ a2
              ·
                exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a0) b0 a1 b1 a2 b2 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h91 : b0 + b2 ≤ b1 + b3
                ·
                  by_cases h92 : a0 + a2 ≤ a1
                  ·
                    exact trdRuns0 he a1 a3 b1 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a2), (1, b2), (0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h93 : a0 ≤ a1
                    ·
                      exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a2) b2 a0 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                    ·
                      by_cases h94 : a1 + a2 ≤ a0
                      ·
                        exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                      ·
                        exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a1) b1 a2 b2 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h95 : a2 + a4 ≤ a3
                  ·
                    by_cases h96 : a0 ≤ a1
                    ·
                      exact trdRuns0 he a1 a3 b2 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b1), (0, a2)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h97 : a1 + a2 ≤ a0
                      ·
                        exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                      ·
                        exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a1) b1 a2 b2 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    exact cutRuns_cba [] [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 a1 b1 a2 b2 a3 b3 (a4 + a0) b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            ·
              by_cases h98 : b1 + b3 ≤ b0 + b2
              ·
                by_cases h99 : a2 + a4 ≤ a3
                ·
                  by_cases h100 : a0 ≤ a1
                  ·
                    exact trdRuns0 he a1 a3 b2 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b1), (0, a2)] [(0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h101 : a0 + a1 + a4 ≤ a3
                    ·
                      exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s3 0 a2 b2 a3 b3 (a4 + a1) b1 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega))
                    ·
                      by_cases h102 : a1 + a2 ≤ a0
                      ·
                        exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                      ·
                        by_cases h103 : a2 ≤ a0
                        ·
                          exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a1) b1 a2 b2 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                        ·
                          exact cutRuns_acb [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3)] [(0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a0 b0 (a4 + a1) b1 a2 b2 a3 b3 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  exact cutRuns_acb [(0, a0)] [(1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a0 + a1) b1 a2 b2 a3 b3 a4 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h104 : a1 + a2 ≤ a0 + a3 + a4
                ·
                  by_cases h105 : b0 + b1 ≤ b2
                  ·
                    by_cases h106 : a0 + a1 + a2 ≤ a3 + a4
                    ·
                      exact trdRuns1 he b2 b3 a3 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4)] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact trdRuns1 he b2 b3 a0 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3)] [(1, b0), (0, a1), (1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h107 : a0 + a4 ≤ a1 + a2
                    ·
                      by_cases h108 : a1 ≤ a0 + a4
                      ·
                        exact cutRuns_cba [] [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 (a4 + a0) b0 a1 b1 a2 b2 a3 ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h109 : a1 ≤ a0 + a2 + a4
                        ·
                          exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a2) b2 a0 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                        ·
                          exact trdRuns0 he a1 a3 b1 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a2), (1, b2), (0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      by_cases h110 : a1 ≤ a4
                      ·
                        by_cases h111 : a1 + a3 ≤ a0 + a2 + a4
                        ·
                          exact cutRuns_acb [(0, a0)] [(1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a0 + a2) b2 a3 b3 a4 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                        ·
                          by_cases h112 : a0 ≤ a4
                          ·
                            exact trdRuns0 he a3 a4 b0 m [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3)] [] [(1, b3), (0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                          ·
                            by_cases h113 : a1 + a2 ≤ a0
                            ·
                              exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                            ·
                              exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                      ·
                        by_cases h114 : a1 + a2 ≤ a0
                        ·
                          exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                        ·
                          exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a1) b1 a2 b2 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  exact trdRuns1 he b2 b3 a1 n [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)] [(0, a3)] [(0, a4)] [(0, a4), (0, a3), (0, a0), (1, b0)] [(1, b1), (0, a2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          exact trdRuns0 he a2 a4 b3 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2), (0, a3), (1, b3)] [] [(1, b2), (0, a3)] [(0, a0), (1, b0), (0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
      ·
        by_cases h115 : a0 + a3 ≤ a1 + a2 + a4
        ·
          exact trdRuns1 he b0 b3 a2 n [(0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(0, a4)] [(0, a4), (0, a1), (1, b1)] [(1, b2), (0, a3), (0, a0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
        ·
          by_cases h116 : a0 + a4 ≤ a3
          ·
            by_cases h117 : a1 ≤ a2
            ·
              exact trdRuns0 he a2 a3 b0 m [(0, a0), (1, b0), (0, a1), (1, b1)] [(1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4), (1, b2), (0, a0)] [(0, a1), (1, b1)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h118 : a1 ≤ a2 + a4
              ·
                by_cases h119 : a4 ≤ a1
                ·
                  exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                ·
                  by_cases h120 : a0 ≤ a4
                  ·
                    exact trdRuns0 he a3 a4 b0 m [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3)] [] [(1, b3), (0, a0)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                  ·
                    by_cases h121 : a1 + a2 ≤ a0
                    ·
                      exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a1) b1 a2 b2 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                by_cases h122 : a0 + a2 ≤ a1
                ·
                  exact trdRuns0 he a1 a3 b1 m [(0, a0), (1, b0)] [(1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a2), (1, b2), (0, a0), (1, b0)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                ·
                  by_cases h123 : a0 ≤ a1
                  ·
                    exact cutRuns_cba [(0, a0), (1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a2) b2 a0 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
                  ·
                    by_cases h124 : a1 + a2 ≤ a0
                    ·
                      exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
                    ·
                      exact cutRuns_cba [(0, a0), (1, b0)] [(0, a1), (1, b1), (0, a2), (1, b2)] [(0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s2 0 a3 b3 (a4 + a1) b1 a2 b2 a0 b0 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          ·
            by_cases h125 : a1 + a2 ≤ a0
            ·
              exact trdRuns0 he a0 a3 b0 m [] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2)] [(1, b3), (0, a4)] [(1, b3), (0, a4)] [(0, a1), (1, b1), (0, a2), (1, b2)] rfl rfl (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega) (by dsimp [cntRuns]; omega)
            ·
              by_cases h126 : a1 ≤ a4
              ·
                exact cutRuns_acb [(0, a0)] [(1, b0), (0, a1), (1, b1)] [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 0 (a0 + a2) b2 a3 b3 a4 b0 a1 b1 ⟨n, by omega⟩ ⟨m, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
              ·
                exact cutRuns_cba [(0, a0)] [(1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)] [(1, b3), (0, a4)] rfl (by simpa only [evalRuns, List.cons_append, List.nil_append, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.replicate_add, List.replicate_zero, fin2_sub_zero, fin2_sub_one] using e8_s4 1 b3 a4 b0 a1 b1 a2 b2 (a3 + a0) ⟨m, by omega⟩ ⟨n, by omega⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

private lemma cutSS_alt9_le {a0 b0 a1 b1 a2 b2 a3 b3 a4 n m : ℕ}
    (ha : a0 + a1 + a2 + a3 + a4 = 2 * n) (hb : b0 + b1 + b2 + b3 = 2 * m)
    (ha0 : a0 ≤ n) (ha1 : a1 ≤ n) (ha2 : a2 ≤ n) (ha3 : a3 ≤ n) (ha4 : a4 ≤ n)
    (ha04 : a0 + a4 ≤ n)
    (hb0 : b0 ≤ m) (hb1 : b1 ≤ m) (hb2 : b2 ≤ m) (hb3 : b3 ≤ m)
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d)) :
    CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  by_cases d1 : b3 ≤ b2
  ·
    by_cases d2 : b1 ≤ b0
    ·
      by_cases d3 : a3 + a4 ≤ a0 + a1 + a2
      ·
        exact alt9_branch_0 ha hb ha0 ha1 ha2 ha3 ha4 ha04 hb0 hb1 hb2 hb3 he (by omega) (by omega) (by omega)
      ·
        exact alt9_branch_1 ha hb ha0 ha1 ha2 ha3 ha4 ha04 hb0 hb1 hb2 hb3 he (by omega) (by omega) (by omega)
    ·
      by_cases d4 : a3 + a4 ≤ a0 + a1 + a2
      ·
        exact alt9_branch_2 ha hb ha0 ha1 ha2 ha3 ha4 ha04 hb0 hb1 hb2 hb3 he (by omega) (by omega) (by omega)
      ·
        exact alt9_branch_3 ha hb ha0 ha1 ha2 ha3 ha4 ha04 hb0 hb1 hb2 hb3 he (by omega) (by omega) (by omega)
  ·
    by_cases d5 : b0 ≤ b1
    ·
      by_cases d6 : a0 + a1 ≤ a2 + a3 + a4
      ·
        exact alt9_branch_4 ha hb ha0 ha1 ha2 ha3 ha4 ha04 hb0 hb1 hb2 hb3 he (by omega) (by omega) (by omega)
      ·
        exact alt9_branch_5 ha hb ha0 ha1 ha2 ha3 ha4 ha04 hb0 hb1 hb2 hb3 he (by omega) (by omega) (by omega)
    ·
      by_cases d7 : b1 + b2 ≤ b3
      ·
        exact alt9_branch_6 ha hb ha0 ha1 ha2 ha3 ha4 ha04 hb0 hb1 hb2 hb3 he (by omega) (by omega) (by omega)
      ·
        exact alt9_branch_7 ha hb ha0 ha1 ha2 ha3 ha4 ha04 hb0 hb1 hb2 hb3 he (by omega) (by omega) (by omega)

-- Complete proof for any 9-run word satisfying even counts and non-wrap-dominant ends
private lemma cutSS_alt9 {a0 b0 a1 b1 a2 b2 a3 b3 a4 : ℕ}
    (he : ∀ d, Even ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count d))
    (hwrap0 : ∀ k₁ k₂ : ℕ, ∀ m : List (Fin 2),
      evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] =
        List.replicate k₁ 0 ++ m ++ List.replicate k₂ 0 →
      ¬ ((evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]).count 0 ≤ 2 * (k₁ + k₂))) :
    CutSS (evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]) := by
  let ps9 : List (Fin 2 × ℕ) := [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)]
  obtain ⟨n, hn⟩ := he 0
  obtain ⟨m, hm⟩ := he 1
  have ha : a0 + a1 + a2 + a3 + a4 = 2 * n := by
    have h0 := count_evalRuns 0 ps9
    dsimp [ps9, cntRuns] at h0
    omega
  have hb : b0 + b1 + b2 + b3 = 2 * m := by
    have h1 := count_evalRuns 1 ps9
    dsimp [ps9, cntRuns] at h1
    omega
  have ha04 : a0 + a4 ≤ n := by
    by_contra hgt
    have hEq : evalRuns ps9 = List.replicate a0 0 ++
        (List.replicate b0 1 ++ List.replicate a1 0 ++ List.replicate b1 1 ++
         List.replicate a2 0 ++ List.replicate b2 1 ++ List.replicate a3 0 ++ List.replicate b3 1) ++
        List.replicate a4 0 := by
      simp [ps9, evalRuns, List.append_assoc]
    have hle : (evalRuns ps9).count 0 ≤ 2 * (a0 + a4) := by
      rw [count_evalRuns]; dsimp [ps9, cntRuns]; omega
    exact hwrap0 a0 a4 _ hEq hle
  have ha0 : a0 ≤ n := by omega
  have ha4 : a4 ≤ n := by omega
  by_cases ha1 : n < a1
  · exact half_B he (d := 0) (k := a1)
      (l := evalRuns [(0, a0), (1, b0)])
      (r := evalRuns [(1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)])
      (by simp [evalRuns, List.append_assoc]) (by rw [count_evalRuns]; dsimp [cntRuns]; omega)
  by_cases ha2 : n < a2
  · exact half_B he (d := 0) (k := a2)
      (l := evalRuns [(0, a0), (1, b0), (0, a1), (1, b1)])
      (r := evalRuns [(1, b2), (0, a3), (1, b3), (0, a4)])
      (by simp [evalRuns, List.append_assoc]) (by rw [count_evalRuns]; dsimp [cntRuns]; omega)
  by_cases ha3 : n < a3
  · exact half_B he (d := 0) (k := a3)
      (l := evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2)])
      (r := evalRuns [(1, b3), (0, a4)])
      (by simp [evalRuns, List.append_assoc]) (by rw [count_evalRuns]; dsimp [cntRuns]; omega)
  by_cases hb0 : m < b0
  · exact half_B he (d := 1) (k := b0)
      (l := evalRuns [(0, a0)])
      (r := evalRuns [(0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)])
      (by simp [evalRuns, List.append_assoc]) (by rw [count_evalRuns]; dsimp [cntRuns]; omega)
  by_cases hb1 : m < b1
  · exact half_B he (d := 1) (k := b1)
      (l := evalRuns [(0, a0), (1, b0), (0, a1)])
      (r := evalRuns [(0, a2), (1, b2), (0, a3), (1, b3), (0, a4)])
      (by simp [evalRuns, List.append_assoc]) (by rw [count_evalRuns]; dsimp [cntRuns]; omega)
  by_cases hb2 : m < b2
  · exact half_B he (d := 1) (k := b2)
      (l := evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2)])
      (r := evalRuns [(0, a3), (1, b3), (0, a4)])
      (by simp [evalRuns, List.append_assoc]) (by rw [count_evalRuns]; dsimp [cntRuns]; omega)
  by_cases hb3 : m < b3
  · exact half_B he (d := 1) (k := b3)
      (l := evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3)])
      (r := evalRuns [(0, a4)])
      (by simp [evalRuns, List.append_assoc]) (by rw [count_evalRuns]; dsimp [cntRuns]; omega)
  exact cutSS_alt9_le ha hb ha0 (by omega) (by omega) (by omega) ha4 ha04
    (by omega) (by omega) (by omega) (by omega) he

-- Run-list coalescing and 9-run representation
private def pushRun (p : Fin 2 × ℕ) : List (Fin 2 × ℕ) → List (Fin 2 × ℕ)
  | [] => if p.2 = 0 then [] else [p]
  | q :: qs =>
    if p.2 = 0 then q :: qs
    else if p.1 = q.1 then (p.1, p.2 + q.2) :: qs
    else p :: q :: qs

private lemma evalRuns_pushRun (p : Fin 2 × ℕ) (qs : List (Fin 2 × ℕ)) :
    evalRuns (pushRun p qs) = List.replicate p.2 p.1 ++ evalRuns qs := by
  cases qs with
  | nil => dsimp [pushRun, evalRuns]; split_ifs with h <;> simp [h]
  | cons q qs =>
    dsimp [pushRun]
    split_ifs with h1 h2
    · simp [h1]
    · simp only [evalRuns, h2, List.flatMap_cons, List.replicate_add, List.append_assoc]
    · simp only [evalRuns, List.flatMap_cons]

private lemma length_pushRun (p : Fin 2 × ℕ) (qs : List (Fin 2 × ℕ)) :
    (pushRun p qs).length ≤ qs.length + 1 := by
  cases qs with
  | nil => dsimp [pushRun]; split_ifs <;> simp
  | cons q qs => dsimp [pushRun]; split_ifs <;> simp

private def AltRuns : List (Fin 2 × ℕ) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.1 ≠ y.1 ∧ AltRuns (y :: rest)

private lemma pushRun_alt (p : Fin 2 × ℕ) (qs : List (Fin 2 × ℕ))
    (hqs : AltRuns qs) :
    AltRuns (pushRun p qs) := by
  cases qs with
  | nil => dsimp [pushRun]; split_ifs <;> trivial
  | cons q qs =>
    dsimp [pushRun]
    split_ifs with h1 h2
    · exact hqs
    · cases qs with
      | nil => trivial
      | cons r rs =>
        simp only [AltRuns] at hqs ⊢
        exact ⟨by rw [h2]; exact hqs.1, hqs.2⟩
    · exact ⟨h2, hqs⟩

private def collapse (ps : List (Fin 2 × ℕ)) : List (Fin 2 × ℕ) :=
  ps.foldr pushRun []

private lemma evalRuns_collapse (ps : List (Fin 2 × ℕ)) :
    evalRuns (collapse ps) = evalRuns ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change evalRuns (pushRun p (collapse ps)) = List.replicate p.2 p.1 ++ evalRuns ps
    rw [evalRuns_pushRun, ih]

private lemma length_collapse_le (ps : List (Fin 2 × ℕ)) :
    (collapse ps).length ≤ ps.length := by
  induction ps with
  | nil => simp [collapse]
  | cons p ps ih =>
    simp only [collapse, List.foldr_cons, List.length_cons]
    exact (length_pushRun p _).trans (Nat.succ_le_succ ih)

private lemma collapse_alt (ps : List (Fin 2 × ℕ)) :
    AltRuns (collapse ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact pushRun_alt p _ ih

private lemma mono_to_evalRuns (rs : List (List (Fin 2)))
    (hm : ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) :
    ∃ ps : List (Fin 2 × ℕ), ps.length = rs.length ∧ evalRuns ps = rs.flatMap id := by
  induction rs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨d, hd⟩ := hm r List.mem_cons_self
    have hrep : r = List.replicate r.length d := List.eq_replicate_iff.mpr ⟨rfl, hd⟩
    obtain ⟨ps, hlen, hev⟩ := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    refine ⟨(d, r.length) :: ps, by simp [hlen], ?_⟩
    change List.replicate r.length d ++ evalRuns ps = r ++ rs.flatMap id
    rw [hev, ← hrep]

private lemma eq_other_of_ne {a b : Fin 2} (h : a ≠ b) : b = 1 - a := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma alt_list_to_alt9 (ps : List (Fin 2 × ℕ))
    (hlen : ps.length ≤ 9)
    (hch : AltRuns ps) :
    ∃ a0 b0 a1 b1 a2 b2 a3 b3 a4 : ℕ,
      evalRuns ps = evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] ∨
      (evalRuns ps).map (fun x : Fin 2 => 1 - x) =
        evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] := by
  have helper : ∀ (c0 : Fin 2) (k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ),
      ∃ a0 b0 a1 b1 a2 b2 a3 b3 a4 : ℕ,
        evalRuns [(c0, k0), (1 - c0, k1), (c0, k2), (1 - c0, k3), (c0, k4), (1 - c0, k5), (c0, k6), (1 - c0, k7), (c0, k8)] =
          evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] ∨
        (evalRuns [(c0, k0), (1 - c0, k1), (c0, k2), (1 - c0, k3), (c0, k4), (1 - c0, k5), (c0, k6), (1 - c0, k7), (c0, k8)]).map (fun x : Fin 2 => 1 - x) =
          evalRuns [(0, a0), (1, b0), (0, a1), (1, b1), (0, a2), (1, b2), (0, a3), (1, b3), (0, a4)] := by
    intro c0 k0 k1 k2 k3 k4 k5 k6 k7 k8
    refine ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, ?_⟩
    fin_cases c0
    · dsimp only; left; simp [evalRuns]
    · dsimp only; right; simp [evalRuns, List.map_append, List.map_replicate]
  match ps with
  | [] => exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, Or.inl (by simp [evalRuns])⟩
  | [(c0, k0)] =>
    simpa [evalRuns, List.append_assoc] using helper c0 k0 0 0 0 0 0 0 0 0
  | [(c0, k0), (c1, k1)] =>
    simp only [AltRuns, and_true] at hch
    have h1 : c1 = 1 - c0 := eq_other_of_ne hch
    simpa [evalRuns, h1, List.append_assoc] using helper c0 k0 k1 0 0 0 0 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2)] =>
    simp only [AltRuns, and_true] at hch
    have h1 : c1 = 1 - c0 := eq_other_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_other_of_ne hch.2, h1, fin2_sub_sub]
    simpa [evalRuns, h1, h2, List.append_assoc] using helper c0 k0 k1 k2 0 0 0 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3)] =>
    simp only [AltRuns, and_true] at hch
    have h1 : c1 = 1 - c0 := eq_other_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_other_of_ne hch.2.1, h1, fin2_sub_sub]
    have h3 : c3 = 1 - c0 := by rw [eq_other_of_ne hch.2.2, h2]
    simpa [evalRuns, h1, h2, h3, List.append_assoc] using helper c0 k0 k1 k2 k3 0 0 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4)] =>
    simp only [AltRuns, and_true] at hch
    have h1 : c1 = 1 - c0 := eq_other_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_other_of_ne hch.2.1, h1, fin2_sub_sub]
    have h3 : c3 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_other_of_ne hch.2.2.2, h3, fin2_sub_sub]
    simpa [evalRuns, h1, h2, h3, h4, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 0 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4), (c5, k5)] =>
    simp only [AltRuns, and_true] at hch
    have h1 : c1 = 1 - c0 := eq_other_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_other_of_ne hch.2.1, h1, fin2_sub_sub]
    have h3 : c3 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_other_of_ne hch.2.2.2.1, h3, fin2_sub_sub]
    have h5 : c5 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.2.2, h4]
    simpa [evalRuns, h1, h2, h3, h4, h5, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 k5 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4), (c5, k5), (c6, k6)] =>
    simp only [AltRuns, and_true] at hch
    have h1 : c1 = 1 - c0 := eq_other_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_other_of_ne hch.2.1, h1, fin2_sub_sub]
    have h3 : c3 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_other_of_ne hch.2.2.2.1, h3, fin2_sub_sub]
    have h5 : c5 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.2.2.1, h4]
    have h6 : c6 = c0 := by rw [eq_other_of_ne hch.2.2.2.2.2, h5, fin2_sub_sub]
    simpa [evalRuns, h1, h2, h3, h4, h5, h6, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 k5 k6 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4), (c5, k5), (c6, k6), (c7, k7)] =>
    simp only [AltRuns, and_true] at hch
    have h1 : c1 = 1 - c0 := eq_other_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_other_of_ne hch.2.1, h1, fin2_sub_sub]
    have h3 : c3 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_other_of_ne hch.2.2.2.1, h3, fin2_sub_sub]
    have h5 : c5 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.2.2.1, h4]
    have h6 : c6 = c0 := by rw [eq_other_of_ne hch.2.2.2.2.2.1, h5, fin2_sub_sub]
    have h7 : c7 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.2.2.2.2, h6]
    simpa [evalRuns, h1, h2, h3, h4, h5, h6, h7, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 k5 k6 k7 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4), (c5, k5), (c6, k6), (c7, k7), (c8, k8)] =>
    simp only [AltRuns, and_true] at hch
    have h1 : c1 = 1 - c0 := eq_other_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_other_of_ne hch.2.1, h1, fin2_sub_sub]
    have h3 : c3 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_other_of_ne hch.2.2.2.1, h3, fin2_sub_sub]
    have h5 : c5 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.2.2.1, h4]
    have h6 : c6 = c0 := by rw [eq_other_of_ne hch.2.2.2.2.2.1, h5, fin2_sub_sub]
    have h7 : c7 = 1 - c0 := by rw [eq_other_of_ne hch.2.2.2.2.2.2.1, h6]
    have h8 : c8 = c0 := by rw [eq_other_of_ne hch.2.2.2.2.2.2.2, h7, fin2_sub_sub]
    simpa [evalRuns, h1, h2, h3, h4, h5, h6, h7, h8, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 k5 k6 k7 k8
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hlen; omega

/-- Complete Nine-Run Theorem: every even binary word with `≤ 9` monochromatic runs
and no wrap-around dominant run is 2-cut solvable (`CutSS w`). -/
private theorem solve_nine_runs (w : List (Fin 2)) (he : ∀ d, Even (w.count d))
    (hr9 : ∃ rs : List (List (Fin 2)), rs.length ≤ 9 ∧ rs.flatMap id = w ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d)
    (hwrap : ¬ (∃ d : Fin 2, ∃ k₁ k₂ : ℕ, ∃ m : List (Fin 2),
        w = List.replicate k₁ d ++ m ++ List.replicate k₂ d ∧ w.count d ≤ 2 * (k₁ + k₂))) :
    CutSS w := by
  obtain ⟨rs, hlen, hflat, hmono⟩ := hr9
  obtain ⟨ps, hplen, hpev⟩ := mono_to_evalRuns rs hmono
  have hq_len : (collapse ps).length ≤ 9 := (length_collapse_le ps).trans (by omega)
  have hq_ev : evalRuns (collapse ps) = w := (evalRuns_collapse ps).trans (hpev.trans hflat)
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, h1 | h2⟩ :=
    alt_list_to_alt9 (collapse ps) hq_len (collapse_alt ps)
  · rw [hq_ev] at h1
    rw [h1] at he hwrap ⊢
    exact cutSS_alt9 he (fun k₁ k₂ m hm hle => hwrap ⟨0, k₁, k₂, m, hm, hle⟩)
  · rw [hq_ev] at h2
    apply cutSS_flip
    rw [h2]
    apply cutSS_alt9
    · intro d
      rw [← h2, count_map_flip]
      exact he (1 - d)
    · intro k₁ k₂ m hm hle
      have hm' := congrArg (List.map (fun x : Fin 2 => 1 - x)) (h2.trans hm)
      rw [map_flip_flip] at hm'
      have hcnt : w.count 1 ≤ 2 * (k₁ + k₂) := by
        have := count_map_flip w 0
        rw [h2] at this
        simpa using this.symm.le.trans hle
      exact hwrap ⟨1, k₁, k₂, m.map (fun x => 1 - x), by
        simpa [List.map_append, List.map_replicate] using hm', hcnt⟩

-- ============================================================================
-- Subgoals after eliminating all r = 9 words and all Two-Run Split-Dominant words
-- ============================================================================

def H1 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) → w.count 0 ≤ w.count 1 →
    (∃ l r d, w = l ++ [d, d, d] ++ r) →
    ¬ (∃ rs : List (List (Fin 2)), rs.length ≤ 9 ∧ rs.flatMap id = w ∧ ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) →
    (∃ rs : List (List (Fin 2)), rs.length ≤ 10 ∧ rs.flatMap id = w ∧ ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) →
    ¬ (∃ x y, w = x ++ y ∧ ∃ z : List (Fin 2 × Bool), z.map Prod.fst = y ++ x ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) →
    ¬ (∃ d k₁ k₂ m, w = List.replicate k₁ d ++ m ++ List.replicate k₂ d ∧ w.count d ≤ 2 * (k₁ + k₂)) →
    ¬ (∃ A B C d k₁ k₂, w = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
        w.count d ≤ 2 * k₁ + k₂ ∧ w.count d ≤ k₁ + 2 * k₂) →
    ¬ (∃ A B C d, w = A ++ [d] ++ B ++ [d] ++ C ∧
        (∃ rA : List (Fin 2 × ℕ), A = rA.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rB : List (Fin 2 × ℕ), B = rB.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rC : List (Fin 2 × ℕ), C = rC.flatMap (fun p => List.replicate (2 * p.2) p.1))) →
    ¬ (∃ v, (v = w ∨ v = w.reverse) ∧ ∃ A B C x y d k₁ k₂,
        v = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
        C ++ B ++ A = x ++ y ∧ 2 * x.count (1 - d) = v.count (1 - d) ∧
        x.count d ≤ k₂ ∧ y.count d ≤ k₁) →
    ∃ a b c, w = a ++ b ++ c ∧ ∃ z : List (Fin 2 × Bool),
      (z.map Prod.fst = b ++ a ++ c ∨ z.map Prod.fst = a ++ c ++ b ∨ z.map Prod.fst = c ++ b ++ a) ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst

def H2 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) → w.count 0 ≤ w.count 1 →
    (∃ l r d, w = l ++ [d, d, d] ++ r) →
    ¬ (∃ rs : List (List (Fin 2)), rs.length ≤ 10 ∧ rs.flatMap id = w ∧ ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) →
    (∃ rs : List (List (Fin 2)), rs.length ≤ 12 ∧ rs.flatMap id = w ∧ ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) →
    ¬ (∃ x y, w = x ++ y ∧ ∃ z : List (Fin 2 × Bool), z.map Prod.fst = y ++ x ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) →
    ¬ (∃ d k₁ k₂ m, w = List.replicate k₁ d ++ m ++ List.replicate k₂ d ∧ w.count d ≤ 2 * (k₁ + k₂)) →
    ¬ (∃ A B C d k₁ k₂, w = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
        w.count d ≤ 2 * k₁ + k₂ ∧ w.count d ≤ k₁ + 2 * k₂) →
    ¬ (∃ A B C d, w = A ++ [d] ++ B ++ [d] ++ C ∧
        (∃ rA : List (Fin 2 × ℕ), A = rA.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rB : List (Fin 2 × ℕ), B = rB.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rC : List (Fin 2 × ℕ), C = rC.flatMap (fun p => List.replicate (2 * p.2) p.1))) →
    ¬ (∃ v, (v = w ∨ v = w.reverse) ∧ ∃ A B C x y d k₁ k₂,
        v = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
        C ++ B ++ A = x ++ y ∧ 2 * x.count (1 - d) = v.count (1 - d) ∧
        x.count d ≤ k₂ ∧ y.count d ≤ k₁) →
    ∃ a b c, w = a ++ b ++ c ∧ ∃ z : List (Fin 2 × Bool),
      (z.map Prod.fst = b ++ a ++ c ∨ z.map Prod.fst = a ++ c ++ b ∨ z.map Prod.fst = c ++ b ++ a) ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst

theorem main : H1 → H2 → OMA.R_shuffle_square_two_cuts_R1_H2_R1.H2 := by
  intro h1 h2 w he h01 hcube _ hr12 hrot hwrap hsemi hdef2
  by_cases htrd : ∃ v, (v = w ∨ v = w.reverse) ∧ ∃ A B C x y d k₁ k₂,
      v = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
      C ++ B ++ A = x ++ y ∧ 2 * x.count (1 - d) = v.count (1 - d) ∧
      x.count d ≤ k₂ ∧ y.count d ≤ k₁
  · obtain ⟨v, rfl | rfl, h⟩ := htrd
    · exact cutSS_to_goal (solve_two_run_split_dom v he h)
    · have heR : ∀ d, Even (w.reverse.count d) := by
        intro d; simpa [List.count_reverse] using he d
      exact cutSS_to_goal (cutSS_reverse (solve_two_run_split_dom w.reverse heR h))
  by_cases hr9 : ∃ rs : List (List (Fin 2)), rs.length ≤ 9 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d
  · exact cutSS_to_goal (solve_nine_runs w he hr9 hwrap)
  by_cases hr10 : ∃ rs : List (List (Fin 2)), rs.length ≤ 10 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d
  · exact h1 w he h01 hcube hr9 hr10 hrot hwrap hsemi hdef2 htrd
  · exact h2 w he h01 hcube hr10 hr12 hrot hwrap hsemi hdef2 htrd

end OMA.R_shuffle_square_two_cuts_R1_H2_R1_H2_R1
