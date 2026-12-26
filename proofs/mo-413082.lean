import OMAStatements.S_mo_413082

open OMA.S_mo_413082

theorem OMA.solution : type_of% @OMA.S_mo_413082.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X ζ hζ
    rcases hζ with ⟨h1, hm, hh, hs⟩
    constructor
    · intro c
      have h0 : ζ (fun _ => 0) = 0 := by
        simpa using hh 0 (fun _ => 1) (by norm_num)
      simpa [h0] using hs c (fun _ => 0)
    · intro f g ε _ h
      rw [abs_le]
      constructor
      · have hg := hm g (fun x => f x + ε) (fun x => by
          have hx := (abs_le.mp (h x)).1
          linarith)
        rw [hs] at hg
        linarith
      · have hf := hm f (fun x => g x + ε) (fun x => by
          have hx := (abs_le.mp (h x)).2
          linarith)
        rw [hs] at hf
        linarith
  · intro X ζ K1 K2 _ h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hn
      have hu := (h1 (fun _ => 0) 0).1 (fun x hx => False.elim (hn ⟨x, hx⟩))
      have hl := (h1 (fun _ => 0) 1).2 (fun x hx => False.elim (hn ⟨x, hx⟩))
      linarith
    · intro hs f c
      exact ⟨fun h => (h1 f c).1 (fun x hx => h x (hs hx)),
        fun h => (h1 f c).2 (fun x hx => h x (hs hx))⟩
    · intro h2
      by_contra hn
      let f : X → ℝ := fun x => if x ∈ K1 then 0 else 1
      have hu := (h1 f 0).1 (fun x hx => by simp [f, hx])
      have hl := (h2 f 1).2 (fun x hx => by
        have hnx : x ∉ K1 := fun hx1 => hn ⟨x, hx1, hx⟩
        simp [f, hnx])
      linarith
    · intro f c h
      exact le_antisymm ((h1 f c).1 (fun x hx => (h x hx).le))
        ((h1 f c).2 (fun x hx => (h x hx).ge))
  · intro X ζ K f g _ hK hfg hf hg
    have hz (u : X → ℝ) (hu : ∀ x ∈ K, u x = 0) : ζ u = 0 :=
      le_antisymm ((hK u 0).1 (fun x hx => (hu x hx).le))
        ((hK u 0).2 (fun x hx => (hu x hx).ge))
    rw [hz (fun x => f x - g x) (fun x hx => sub_eq_zero.mpr (hfg x hx)),
      add_zero] at hf
    rw [hz (fun x => g x - f x) (fun x hx => sub_eq_zero.mpr (hfg x hx).symm),
      add_zero] at hg
    exact le_antisymm hf hg
  · intro μ D hD h n k
    have step (j : ℕ) :
        |μ (2 ^ (j + 1) * n) - 2 * μ (2 ^ j * n)| ≤ D := by
      convert h (2 ^ j * n) (2 ^ j * n) using 2 <;> ring_nf
    have bound (j : ℕ) :
        |μ (2 ^ j * n) - (2 : ℝ) ^ j * μ n| ≤ ((2 : ℝ) ^ j - 1) * D := by
      induction j with
      | zero => simp
      | succ j ih =>
        calc
          _ = |(μ (2 ^ (j + 1) * n) - 2 * μ (2 ^ j * n)) +
                2 * (μ (2 ^ j * n) - (2 : ℝ) ^ j * μ n)| := by
                  congr 1
                  rw [pow_succ (2 : ℝ)]
                  ring
          _ ≤ |μ (2 ^ (j + 1) * n) - 2 * μ (2 ^ j * n)| +
                |2 * (μ (2 ^ j * n) - (2 : ℝ) ^ j * μ n)| := abs_add_le _ _
          _ ≤ D + 2 * (((2 : ℝ) ^ j - 1) * D) := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            linarith [step j]
          _ = _ := by rw [pow_succ (2 : ℝ)]; ring
    have hp : 0 < (2 : ℝ) ^ k := by positivity
    have hps : 0 < (2 : ℝ) ^ (k + 1) := by positivity
    constructor
    · have he :
          μ (2 ^ (k + 1) * n) / (2 : ℝ) ^ (k + 1) -
            μ (2 ^ k * n) / (2 : ℝ) ^ k =
          (μ (2 ^ (k + 1) * n) - 2 * μ (2 ^ k * n)) / (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ (2 : ℝ)]
        field_simp
        <;> ring
      rw [he, abs_div, abs_of_pos hps]
      exact div_le_div_of_nonneg_right (step k) hps.le
    · have he :
          μ (2 ^ k * n) / (2 : ℝ) ^ k - μ n =
          (μ (2 ^ k * n) - (2 : ℝ) ^ k * μ n) / (2 : ℝ) ^ k := by
        field_simp
      rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      linarith [bound k]
