import OMAStatements.S_mo_321409

namespace OMA.P_mo_321409

open OMA.S_mo_321409

/-- A weakly decreasing sequence in a set with DCC is eventually constant. -/
lemma stab {S : Set ℝ} (hS : DCC S) {f : ℕ → ℝ} (hf : Antitone f) (hm : ∀ n, f n ∈ S) : ∃ N, ∀ n, N ≤ n → f n = f N := by
  by_contra hc
  push Not at hc
  have hlt : ∀ N, ∃ n, f n < f N := fun N => by
    obtain ⟨n, h1, h2⟩ := hc N
    exact ⟨n, lt_of_le_of_ne (hf h1) h2⟩
  choose g hg using hlt
  let u : ℕ → ℕ := fun n => Nat.rec 0 (fun _ k => g k) n
  exact hS ⟨fun n => f (u n), strictAnti_nat_of_succ_lt fun n => hg (u n), fun n => hm _⟩

lemma program_iff (S : Set ℝ) (Lam : ℝ → Set ℝ) :
    (¬ ∃ x, InfiniteProgram S Lam x) ↔ (DCC {μ | μ ∈ S ∧ (Lam μ).Nonempty} ∧ ∀ μ ∈ S, DCC (Lam μ)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, hm⟩
      choose l hl using fun n => (hm n).2
      exact h ⟨fun n => ⟨f n, l n, 0⟩, fun n => ⟨(hm n).1, hl n, Or.inl (hf (Nat.lt_succ_self n))⟩⟩
    · rintro μ hμ ⟨f, hf, hm⟩
      exact h ⟨fun n => ⟨μ, f n, 0⟩, fun n => ⟨hμ, hm n, Or.inr ⟨rfl, Or.inl (hf (Nat.lt_succ_self n))⟩⟩⟩
  · rintro ⟨h1, h2⟩ ⟨x, hx⟩
    have hanti : Antitone fun n => (x n).mu := antitone_nat_of_succ_le fun n => by
      rcases (hx n).2.2 with h | h
      · exact h.le
      · exact h.1.le
    obtain ⟨N, hN⟩ := stab h1 hanti fun n => ⟨(hx n).1, ⟨_, (hx n).2.1⟩⟩
    have hmu : ∀ n, (x (N + n)).mu = (x N).mu := fun n => hN _ (Nat.le_add_right _ _)
    have hstep : ∀ n, (x (N + n + 1)).lam < (x (N + n)).lam ∨
        ((x (N + n + 1)).lam = (x (N + n)).lam ∧ (x (N + n + 1)).e < (x (N + n)).e) := by
      intro n
      rcases (hx (N + n)).2.2 with h | h
      · have e1 := hmu (n + 1)
        rw [← add_assoc] at e1
        rw [e1, hmu n] at h
        exact absurd h (lt_irrefl _)
      · exact h.2
    have hanti2 : Antitone fun n => (x (N + n)).lam := antitone_nat_of_succ_le fun n => by
      rcases hstep n with h | h
      · exact h.le
      · exact h.1.le
    obtain ⟨M, hM⟩ := stab (h2 _ (hx N).1) hanti2 fun n => by
      have := (hx (N + n)).2.1
      rwa [hmu n] at this
    have he : ∀ n, (x (N + (M + n) + 1)).e < (x (N + (M + n))).e := by
      intro n
      rcases hstep (M + n) with h | h
      · have e1 : (x (N + (M + n) + 1)).lam = (x (N + M)).lam := hM (M + n + 1) (by omega)
        have e2 : (x (N + (M + n))).lam = (x (N + M)).lam := hM (M + n) (by omega)
        rw [e1, e2] at h
        exact absurd h (lt_irrefl _)
      · exact h.2
    have hb : ∀ n, (x (N + (M + n))).e + n ≤ (x (N + (M + 0))).e := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := he n
        have e3 : N + (M + (n + 1)) = N + (M + n) + 1 := by omega
        rw [e3]
        omega
    have := hb ((x (N + (M + 0))).e + 1)
    omega

lemma thresholds_disc (r N : ℕ) (hr : 0 < r) : ∃ M : ℕ, 0 < M ∧ ∀ μ ∈ thresholds r N, ∃ n : ℕ, μ = n / M := by
  refine ⟨(r * N).factorial, Nat.factorial_pos _, ?_⟩
  rintro μ ⟨kc, hc, h0, hN, ⟨a, ha⟩, ⟨b, hb⟩, hc0, he⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ha0 : 0 < a := by
    have : (0 : ℝ) < a := by rw [← ha]; positivity
    exact_mod_cast this
  have hb0 : 0 ≤ b := by
    have : (0 : ℝ) ≤ b := by rw [← hb]; positivity
    exact_mod_cast this
  have haN : a ≤ r * N := by
    have : (a : ℝ) ≤ r * N := by rw [← ha]; exact mul_le_mul_of_nonneg_left hN hr'.le
    exact_mod_cast this
  lift a to ℕ using ha0.le
  lift b to ℕ using hb0
  have ha0' : 0 < a := by exact_mod_cast ha0
  have haN' : a ≤ r * N := by exact_mod_cast haN
  obtain ⟨d, hd⟩ := Nat.dvd_factorial ha0' haN'
  refine ⟨b * d, ?_⟩
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd; exact absurd hd (Nat.factorial_pos _).ne'
    · exact h
  rw [hd]
  have ea : (r : ℝ) * kc = (a : ℝ) := by exact_mod_cast ha
  have eb : (r : ℝ) * hc = (b : ℝ) := by exact_mod_cast hb
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha0'
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd0
  push_cast
  rw [eq_div_iff (by positivity), ← eb, ← ea, he]
  ring

lemma disc_finite {S : Set ℝ} {M : ℕ} (hM : 0 < M) (h : ∀ μ ∈ S, ∃ n : ℕ, μ = n / M) (b : ℝ) : {μ | μ ∈ S ∧ μ ≤ b}.Finite := by
  refine ((Set.finite_Iic ⌊b * M⌋₊).image fun n : ℕ => (n : ℝ) / M).subset ?_
  rintro μ ⟨h1, h2⟩
  obtain ⟨n, rfl⟩ := h μ h1
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact ⟨n, Nat.le_floor ((div_le_iff₀ hM').1 h2), rfl⟩

lemma dcc_of_finite {S : Set ℝ} (h : ∀ b : ℝ, {μ | μ ∈ S ∧ μ ≤ b}.Finite) : DCC S := by
  rintro ⟨f, hf, hm⟩
  exact Set.infinite_range_of_injective hf.injective
    ((h (f 0)).subset (by rintro _ ⟨n, rfl⟩; exact ⟨hm n, hf.antitone (Nat.zero_le n)⟩))

lemma unbounded (N : ℕ) (hN : 1 ≤ N) : ¬ DCC {μ | ∃ r : ℕ, 0 < r ∧ μ ∈ thresholds r N} := by
  intro h
  refine h ⟨fun n => 1 / ((n : ℝ) + 1), fun a b hab => ?_, fun n => ⟨n + 1, Nat.succ_pos n, 1, 1 / ((n : ℝ) + 1), one_pos, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have : (a : ℝ) < b := by exact_mod_cast hab
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · exact_mod_cast hN
  · exact ⟨n + 1, by push_cast; ring⟩
  · refine ⟨1, ?_⟩
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  · positivity
  · ring

lemma acc_iff (T : Set ℝ) (hT : ∀ c ∈ T, 0 < c) : ACC T ↔ DCC {l | ∃ c ∈ T, l = 1 / c} := by
  constructor
  · rintro h ⟨f, hf, hm⟩
    choose c hc he using hm
    refine h ⟨c, fun a b hab => ?_, hc⟩
    have := hf hab
    rw [he a, he b] at this
    exact (one_div_lt_one_div (hT _ (hc b)) (hT _ (hc a))).1 this
  · rintro h ⟨f, hf, hm⟩
    exact h ⟨fun n => 1 / f n, fun a b hab => one_div_lt_one_div_of_lt (hT _ (hm a)) (hf hab), fun n => ⟨f n, hm n, rfl⟩⟩

end OMA.P_mo_321409

open OMA.S_mo_321409 OMA.P_mo_321409 in
theorem OMA.solution : type_of% @OMA.S_mo_321409.main := by
  have key : ∀ r N : ℕ, 0 < r → (∃ M : ℕ, 0 < M ∧ ∀ μ ∈ thresholds r N, ∃ n : ℕ, μ = n / M) ∧
      (∀ b : ℝ, {μ | μ ∈ thresholds r N ∧ μ ≤ b}.Finite) ∧ DCC (thresholds r N) := by
    intro r N hr
    obtain ⟨M, hM, h⟩ := thresholds_disc r N hr
    exact ⟨⟨M, hM, h⟩, disc_finite hM h, dcc_of_finite (disc_finite hM h)⟩
  refine ⟨program_iff, key, unbounded, acc_iff, fun r N T hr hT hA => ?_⟩
  rw [program_iff]
  refine ⟨?_, fun _ _ => (acc_iff T hT).1 hA⟩
  rintro ⟨f, hf, hm⟩
  exact (key r N hr).2.2 ⟨f, hf, fun n => (hm n).1⟩
