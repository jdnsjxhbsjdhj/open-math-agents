import OMAReductions.R_Erdos357_erdos_357_parts_i_R1

/-!
A repeated finite word reduction. Record every offset from a unit jump up to
and including the end of a second nearby unit jump. This fixes all the local
interval sums as affine functions of the starting value. Starts with no such
successor are separated and admit an elementary packing bound.
-/

namespace OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R2

open Finset

def H1 : Prop :=
  ∀ (k c D : ℕ) (a : Fin k → ℤ) (s : Finset (Fin k)), 0 < D →
    (∀ i ∈ s, (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ)) →
    (∀ i ∈ s, ∀ j ∈ s, i < j → a i + D ≤ a j) →
    s.card ≤ c / D + 1

theorem packing : H1 := by
  intro k c D a s hD hr hs
  have hp : (0 : ℤ) < D := by exact_mod_cast hD
  let f := fun i => (a i - c) / (D : ℤ)
  have step : ∀ i ∈ s, ∀ j ∈ s, i < j → f i < f j := by
    intro i hi j hj hij
    have h := Int.ediv_le_ediv hp
      (show a i - c + 1 * (D : ℤ) ≤ a j - c by linarith [hs i hi j hj hij])
    rw [Int.add_mul_ediv_right _ _ hp.ne'] at h
    exact h
  have h := card_le_card_of_injOn f (s := s) (t := Icc (0 : ℤ) ((c : ℤ) / D))
    (by
      intro i hi
      obtain ⟨hl, hu⟩ := hr i hi
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hp.le, Int.ediv_le_ediv hp (by omega)⟩)
    (by
      intro i hi j hj e
      rcases lt_trichotomy i j with l | l | l
      · exact (step i hi j hj l).ne e |>.elim
      · exact l
      · exact (step j hj i hi l).ne e.symm |>.elim)
  rw [Int.card_Icc, ← Int.natCast_div] at h
  generalize c / D = q at h ⊢
  omega

def H2 : Prop :=
  ∀ w : Finset ℤ, (0 ∈ w ∧ 1 ∈ w ∧ ∃ d : ℤ, 0 < d ∧ d ∈ w ∧ d + 1 ∈ w ∧ w ⊆ Icc 0 (d + 1)) → ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ c : ℕ, C ≤ c →
    ∀ (k : ℕ) (a : Fin k → ℤ), StrictMono a → Erdos357.HasDistinctSums a →
      ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
    ∃ j : Fin k, (Icc i j).image (fun t => a t - a i) = w)).card : ℝ) ≤ ε * c

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_parts_i_R1.H1 := by
  classical
  intro pack words ε he
  obtain ⟨D, hD⟩ := exists_nat_gt (4 / ε)
  have hp : (0 : ℝ) < D := lt_trans (by positivity) hD
  have hd : 0 < D := by exact_mod_cast hp
  let Word := fun w : Finset ℤ => 0 ∈ w ∧ 1 ∈ w ∧ ∃ d : ℤ, 0 < d ∧ d ∈ w ∧ d + 1 ∈ w ∧ w ⊆ Icc 0 (d + 1)
  let copies := fun {k : ℕ} (a : Fin k → ℤ) (c : ℕ) (w : Finset ℤ) =>
    univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
    ∃ j : Fin k, (Icc i j).image (fun t => a t - a i) = w)
  let W := (Icc (0 : ℤ) (D : ℤ)).powerset.filter Word
  let δ := ε / (2 * (W.card + 1 : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have aux : ∀ w : Finset ℤ, ∃ C : ℕ, ∀ c : ℕ, w ∈ W → C ≤ c →
      ∀ (k : ℕ) (a : Fin k → ℤ), StrictMono a → Erdos357.HasDistinctSums a →
        ((copies a c w).card : ℝ) ≤ δ * c := by
    intro w
    by_cases hw : w ∈ W
    · obtain ⟨C, hC⟩ := words w (mem_filter.mp hw).2 δ hδ
      exact ⟨C, fun c _ => hC c⟩
    · exact ⟨0, fun _ h => (hw h).elim⟩
  choose C hC using aux
  refine ⟨D + ∑ w ∈ W, C w, ?_⟩
  intro c hc k a hm ha
  let S := univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + 1)
  let U := W.biUnion (copies a c)
  have sep : ∀ i ∈ S \ U, ∀ j ∈ S \ U, i < j → a i + D ≤ a j := by
    intro i hi j hj hij
    by_contra! small
    obtain ⟨hiS, hiU⟩ := mem_sdiff.mp hi
    obtain ⟨_, hl, hu, pi, ei⟩ := mem_filter.mp hiS
    obtain ⟨_, _, _, pj, ej⟩ := mem_filter.mp (mem_sdiff.mp hj).1
    let b : Fin k := ⟨j.val + 1, pj⟩
    let w := (Icc i b).image (fun t => a t - a i)
    have jb : j < b := by simp [b, Fin.lt_def]
    have eb : a b = a j + 1 := ej
    have sub : w ⊆ Icc 0 (a j - a i + 1) := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      obtain ⟨l,u⟩ := mem_Icc.mp ht
      exact mem_Icc.mpr ⟨sub_nonneg.mpr (hm.monotone l), by linarith [hm.monotone u]⟩
    apply hiU
    refine mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · exact sub.trans (Icc_subset_Icc le_rfl (by omega))
    · refine ⟨mem_image.mpr ⟨i, mem_Icc.mpr ⟨le_rfl, (hij.trans jb).le⟩, sub_self _⟩,
        mem_image.mpr ⟨⟨i.val + 1, pi⟩, mem_Icc.mpr ⟨?_, ?_⟩, by omega⟩,
        a j - a i, sub_pos.mpr (hm hij),
        mem_image.mpr ⟨j, mem_Icc.mpr ⟨hij.le, jb.le⟩, rfl⟩,
        mem_image.mpr ⟨b, mem_Icc.mpr ⟨(hij.trans jb).le, le_rfl⟩, by omega⟩, sub⟩
      · simp [Fin.le_def]
      · exact le_trans (show (⟨i.val + 1, pi⟩ : Fin k) ≤ j from hij) jb.le
    · exact mem_filter.mpr ⟨mem_univ _, hl, hu, b, rfl⟩
  have hs := pack k c D a (S \ U) hd (by
    intro i hi
    obtain ⟨_, l, u, _⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    exact ⟨l,u⟩) sep
  have hU : (U.card : ℝ) ≤ ε / 2 * c := by
    calc
      _ ≤ ((∑ w ∈ W, (copies a c w).card : ℕ) : ℝ) := by
        exact_mod_cast card_biUnion_le (s := W) (t := copies a c)
      _ ≤ ∑ _w ∈ W, δ * c := by
        rw [Nat.cast_sum]
        apply sum_le_sum
        intro w hw
        have := single_le_sum (f := C) (fun _ _ => Nat.zero_le _) hw
        exact hC w c hw (by omega) k a hm ha
      _ ≤ ε / 2 * c := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold δ
        field_simp
        linarith
  have hq : ((c / D + 1 : ℕ) : ℝ) ≤ ε / 2 * c := by
    have hmul : ((c / D + 1 : ℕ) : ℝ) * D ≤ 2 * (c : ℝ) := by
      exact_mod_cast (show (c / D + 1) * D ≤ 2 * c by
        rw [add_mul, one_mul]; have := Nat.div_mul_le_self c D; omega)
    apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hD).le
      (Nat.cast_nonneg (α := ℝ) c)]
  have count : S.card ≤ c / D + 1 + U.card := by
    rw [card_sdiff] at hs
    have := card_le_card (inter_subset_left (s₁ := U) (s₂ := S))
    omega
  change (S.card : ℝ) ≤ _
  have cr : (S.card : ℝ) ≤ ((c / D + 1 : ℕ) : ℝ) + U.card := by exact_mod_cast count
  linarith

end OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R2
