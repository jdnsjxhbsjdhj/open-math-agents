import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2

/-!
Choose a pair `(M, a)` with `1 ≤ M ≤ N` and `a ≤ N` that maximizes
`|A ∩ [a + 1, a + M]| * (log M) ^ 3 / M`, and let `B` be that intersection moved down by `a`.
The pair `(N, 0)` gives the weight inequality. A sub-interval of length `m` at offset `a'`
is the pair `(m, a + a')`, or it does not meet `A` when `a + a' > N`.
-/

namespace OMA.E142F3

/-- A set whose points all move into `A` under one integer shift is free of `k`-term progressions
when `A` is. -/
theorem translate_free (A : Set ℕ) (k : ℕ) (hA : A.IsAPOfLengthFree k) (t : ℤ)
    (B : Set ℕ) (hB : ∀ x ∈ B, ∃ y ∈ A, (y : ℤ) = x + t) : B.IsAPOfLengthFree k := by
  intro s hs hAP
  obtain ⟨a', d', hcard, heq⟩ := hAP
  by_contra hk1
  push Not at hk1
  have hval : ∀ x ∈ s, 0 ≤ (x : ℤ) + t ∧ ((x : ℤ) + t).toNat ∈ A := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hB x (hs hx)
    have h0 : 0 ≤ (x : ℤ) + t := by omega
    have h1 : ((x : ℤ) + t).toNat = y := by omega
    exact ⟨h0, h1 ▸ hy⟩
  have ha' : a' ∈ s := by
    rw [heq]
    exact ⟨0, by exact_mod_cast lt_trans zero_lt_one hk1, by simp⟩
  have hinj : Set.InjOn (fun x : ℕ => ((x : ℤ) + t).toNat) s := by
    intro x hx y hy hxy
    have h1 := (hval x hx).1
    have h2 := (hval y hy).1
    have h3 : ((x : ℤ) + t).toNat = ((y : ℤ) + t).toNat := hxy
    omega
  have hsub : (fun x : ℕ => ((x : ℤ) + t).toNat) '' s ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hval x hx).2
  have h0 := (hval a' ha').1
  have key : ∀ n : ℕ, (((a' + n • d' : ℕ) : ℤ) + t).toNat = ((a' : ℤ) + t).toNat + n • d' := by
    intro n
    rw [smul_eq_mul]
    generalize n * d' = w
    push_cast
    omega
  have hAP' : ((fun x : ℕ => ((x : ℤ) + t).toNat) '' s).IsAPOfLength k := by
    refine ⟨((a' : ℤ) + t).toNat, d', ?_, ?_⟩
    · rw [ENat.card_image_of_injOn hinj]
      exact hcard
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [heq] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        exact ⟨n, hn, (key n).symm⟩
      · rintro ⟨n, hn, rfl⟩
        refine ⟨a' + n • d', ?_, key n⟩
        rw [heq]
        exact ⟨n, hn, rfl⟩
  exact absurd (hA _ hsub hAP') (not_le.mpr hk1)

end OMA.E142F3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R2_H1_R2.H1 := by
  intro k N hN A hA hfree
  have hne : (Finset.Icc 1 N ×ˢ Finset.range (N + 1)).Nonempty :=
    ⟨(N, 0), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hN, le_rfl⟩, Finset.mem_range.mpr (by omega)⟩⟩
  obtain ⟨⟨M, a⟩, hmem, hmax⟩ := Finset.exists_max_image
    (Finset.Icc 1 N ×ˢ Finset.range (N + 1))
    (fun p : ℕ × ℕ => ((A ∩ Finset.Icc (p.2 + 1) (p.2 + p.1)).card : ℝ) *
      Real.log (p.1 : ℝ) ^ 3 / (p.1 : ℝ)) hne
  have hM' : M ∈ Finset.Icc 1 N := (Finset.mem_product.mp hmem).1
  obtain ⟨hM1, hMN⟩ := Finset.mem_Icc.mp hM'
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax' : ∀ m a' : ℕ, 1 ≤ m → m ≤ N → a' ≤ N →
      ((A ∩ Finset.Icc (a' + 1) (a' + m)).card : ℝ) * Real.log (m : ℝ) ^ 3 * (M : ℝ) ≤
      ((A ∩ Finset.Icc (a + 1) (a + M)).card : ℝ) * Real.log (M : ℝ) ^ 3 * (m : ℝ) := by
    intro m a' h1 h2 h3
    have h := hmax (m, a') (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_range.mpr (by omega)⟩)
    dsimp only at h
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rwa [div_le_div_iff₀ hmpos hMpos] at h
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = A ∩ Finset.Icc (a + 1) (a + M) := ⟨_, rfl⟩
  rw [← hS] at hmax'
  have hSmem : ∀ y ∈ S, y ∈ A ∧ a + 1 ≤ y ∧ y ≤ a + M := by
    intro y hy
    rw [hS, Finset.mem_inter, Finset.mem_Icc] at hy
    exact hy
  have hinj : Set.InjOn (fun x : ℕ => x - a) (S : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hSmem x hx
    have h2 := hSmem y hy
    have h3 : x - a = y - a := hxy
    omega
  have hBcard : (S.image (fun x : ℕ => x - a)).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hBmem : ∀ x ∈ S.image (fun x : ℕ => x - a), ∃ y ∈ S, x + a = y := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    have h1 := hSmem y hy
    have hyx' : y - a = x := hyx
    exact ⟨y, hy, by omega⟩
  refine ⟨M, by omega, hMN, S.image (fun x : ℕ => x - a), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hBmem x hx
    have h1 := hSmem y hy
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · apply OMA.E142F3.translate_free (A : Set ℕ) k hfree (a : ℤ)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hBmem x (Finset.mem_coe.mp hx)
    exact ⟨y, Finset.mem_coe.mpr (hSmem y hy).1, by omega⟩
  · rw [hBcard]
    have h := hmax' N 0 hN le_rfl (Nat.zero_le N)
    have hAeq : A ∩ Finset.Icc (0 + 1) (0 + N) = A := by
      rw [zero_add, zero_add]; exact Finset.inter_eq_left.mpr hA
    rw [hAeq] at h
    exact h
  · intro m hm2 hmM a'
    rw [hBcard]
    have hlog : 0 ≤ Real.log (m : ℝ) ^ 3 := pow_nonneg (Real.log_natCast_nonneg m) 3
    have hlogM : 0 ≤ Real.log (M : ℝ) ^ 3 := pow_nonneg (Real.log_natCast_nonneg M) 3
    have hcard : ((S.image (fun x : ℕ => x - a)) ∩ Finset.Icc (a' + 1) (a' + m)).card ≤
        (A ∩ Finset.Icc (a + a' + 1) (a + a' + m)).card := by
      apply Finset.card_le_card_of_injOn (fun x : ℕ => x + a)
      · intro x hx
        have hx' : x ∈ (S.image (fun x : ℕ => x - a)) ∩ Finset.Icc (a' + 1) (a' + m) := hx
        rw [Finset.mem_inter, Finset.mem_Icc] at hx'
        obtain ⟨y, hy, hxy⟩ := hBmem x hx'.1
        have h1 := hSmem y hy
        have hgoal : x + a ∈ A ∩ Finset.Icc (a + a' + 1) (a + a' + m) := by
          rw [Finset.mem_inter, Finset.mem_Icc]
          refine ⟨?_, by omega, by omega⟩
          rw [hxy]; exact h1.1
        exact hgoal
      · intro x _ y _ hxy
        have h3 : x + a = y + a := hxy
        omega
    by_cases hcase : a + a' ≤ N
    · have h := hmax' m (a + a') (by omega) (by omega) hcase
      have hc : (((S.image (fun x : ℕ => x - a)) ∩ Finset.Icc (a' + 1) (a' + m)).card : ℝ) ≤
          ((A ∩ Finset.Icc (a + a' + 1) (a + a' + m)).card : ℝ) := by exact_mod_cast hcard
      exact le_trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hlog) hMpos.le) h
    · have hz : (A ∩ Finset.Icc (a + a' + 1) (a + a' + m)).card = 0 := by
        by_contra hne0
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        rw [Finset.mem_inter, Finset.mem_Icc] at hx
        have h1 := Finset.mem_Icc.mp (hA hx.1)
        omega
      have hz' : ((S.image (fun x : ℕ => x - a)) ∩ Finset.Icc (a' + 1) (a' + m)).card = 0 := by
        omega
      rw [hz', Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogM) (Nat.cast_nonneg _)
