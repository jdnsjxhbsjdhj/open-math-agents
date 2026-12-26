import OMAStatements.S_mo_137726

open OMA.S_mo_137726

theorem OMA.solution : type_of% @OMA.S_mo_137726.main := by
  intro r b hsymm hcoerc
  constructor
  · intro l y₀ y
    simp only [potential, map_add, LinearMap.add_apply]
    rw [hsymm y y₀]
    ring
  · intro l
    set c : ℤ := ∑ i : Fin r, |l (Pi.single i 1)| with hc_def
    have hc_nonneg : 0 ≤ c := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hl_bound : ∀ y : Fin r → ℤ, |l y| ≤ c * ∑ i : Fin r, |y i| := by
      intro y
      have hy : y = ∑ i : Fin r, y i • Pi.single i (1 : ℤ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      calc |∑ i : Fin r, l (y i • Pi.single i 1)|
          ≤ ∑ i : Fin r, |l (y i • Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin r, |y i| * |l (Pi.single i 1)| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_eq_mul, abs_mul]
        _ ≤ ∑ i : Fin r, |y i| * c := by
            refine Finset.sum_le_sum fun i _ => ?_
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact Finset.single_le_sum (f := fun j => |l (Pi.single j 1)|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        _ = c * ∑ i : Fin r, |y i| := by rw [← Finset.sum_mul, mul_comm]
    -- Show that outside the box `∀ i, |y i| ≤ B`, `potential b l y > 0 = potential b l 0`.
    have hM2 : ∀ y : Fin r → ℤ,
        (∃ i : Fin r, (r : ℤ) * c ^ 2 + 2 * c + 1 < |y i|) → 0 < potential b l y := by
      intro y ⟨i₀, hi₀⟩
      set B : ℤ := (r : ℤ) * c ^ 2 + 2 * c + 1
      have hlow : ∀ i : Fin r, -c ^ 2 ≤ (y i) ^ 2 - 2 * c * |y i| := by
        intro i
        nlinarith [sq_abs (y i), sq_nonneg (|y i| - c)]
      have hsum_bound : ∑ i : Fin r, ((y i) ^ 2 - 2 * c * |y i|) =
          (∑ i : Fin r, (y i) ^ 2) - 2 * c * ∑ i : Fin r, |y i| := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hpot : ∑ i : Fin r, ((y i) ^ 2 - 2 * c * |y i|) ≤ potential b l y := by
        rw [hsum_bound]
        have h1 := hcoerc y
        have h2 := neg_abs_le (l y)
        have h3 := hl_bound y
        simp only [potential]
        linarith
      have hsplit : ∑ i : Fin r, ((y i) ^ 2 - 2 * c * |y i|) =
          ((y i₀) ^ 2 - 2 * c * |y i₀|) +
          ∑ i ∈ Finset.univ.erase i₀, ((y i) ^ 2 - 2 * c * |y i|) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      have hrest : -((r : ℤ) * c ^ 2) ≤
          ∑ i ∈ Finset.univ.erase i₀, ((y i) ^ 2 - 2 * c * |y i|) := by
        calc -((r : ℤ) * c ^ 2)
            ≤ -((Finset.univ.erase i₀).card : ℤ) * c ^ 2 := by
              have hcard : (Finset.univ.erase i₀).card ≤ r := by
                calc (Finset.univ.erase i₀).card ≤ (Finset.univ : Finset (Fin r)).card :=
                      Finset.card_erase_le
                  _ = r := by simp
              nlinarith [sq_nonneg c]
          _ = ∑ _i ∈ Finset.univ.erase i₀, (-c ^ 2) := by
              simp [Finset.sum_const]
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, ((y i) ^ 2 - 2 * c * |y i|) :=
              Finset.sum_le_sum fun i _ => hlow i
      have hbig : (r : ℤ) * c ^ 2 < (y i₀) ^ 2 - 2 * c * |y i₀| := by
        have hsq : (y i₀) ^ 2 = |y i₀| ^ 2 := (sq_abs (y i₀)).symm
        rw [hsq]
        have hrc : 0 ≤ (r : ℤ) * c ^ 2 := by positivity
        nlinarith
      linarith
    set B : ℤ := (r : ℤ) * c ^ 2 + 2 * c + 1
    let box : Finset (Fin r → ℤ) :=
      Fintype.piFinset fun _ : Fin r => Finset.Icc (-B) B
    have h0_mem : (0 : Fin r → ℤ) ∈ box := by
      simp only [box, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Icc]
      intro _
      have hB : 0 ≤ B := by
        have : 0 ≤ (r : ℤ) * c ^ 2 := by positivity
        linarith
      constructor <;> linarith
    obtain ⟨m, hm_mem, hm_min⟩ :=
      box.exists_min_image (potential b l) ⟨0, h0_mem⟩
    refine ⟨m, fun y => ?_⟩
    by_cases hy : y ∈ box
    · exact hm_min y hy
    · have hex : ∃ i : Fin r, B < |y i| := by
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hy
        obtain ⟨i, hi⟩ := hy
        refine ⟨i, ?_⟩
        rw [not_and_or, not_le, not_le] at hi
        have hB : 0 < B := by
          have : 0 ≤ (r : ℤ) * c ^ 2 := by positivity
          linarith
        rcases hi with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hm0 : potential b l m ≤ 0 := by
        simpa [potential] using hm_min 0 h0_mem
      exact le_trans hm0 (le_of_lt (hM2 y hex))
