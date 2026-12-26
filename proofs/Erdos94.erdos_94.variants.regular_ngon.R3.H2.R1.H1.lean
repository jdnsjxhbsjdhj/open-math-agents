import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R3_H2_R1

/-! Counting the two orientations of each chord of a regular polygon. -/

open Finset EuclideanGeometry Real
namespace Polygon94
noncomputable section

def v (n i : ℕ) : ℝ² :=
  !₂[Real.cos (2 * π * i / n), Real.sin (2 * π * i / n)]

def chord (n d : ℕ) : ℝ := √(2 - 2 * Real.cos (2 * π * d / n))

lemma formula (n i j : ℕ) :
    dist (v n i) (v n j) =
      √(2 - 2 * Real.cos (2 * π * j / n - 2 * π * i / n)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.cos_sub]
  simp [v, Real.dist_eq, sq_abs]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * i / n),
    Real.sin_sq_add_cos_sq (2 * π * j / n)]

lemma forward (n i j : ℕ) (h : i ≤ j) :
    dist (v n i) (v n j) = chord n (j-i) := by
  rw [formula, chord, Nat.cast_sub h, mul_sub, sub_div]

lemma sep (n i j : ℕ) (h : i < j) (hj : j < n) : v n i ≠ v n j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (0 : ℝ) < ↑(j-i) := by exact_mod_cast Nat.sub_pos_of_lt h
  have he : ((j-i : ℕ) : ℝ) < n := by exact_mod_cast (show j-i < n by omega)
  let x := 2 * π * ((j-i : ℕ) : ℝ) / n
  have hx : 0 < x := by unfold x; positivity
  have hy : x < 2 * π := (div_lt_iff₀ hn).mpr (by gcongr)
  have hc : Real.cos x < 1 := by
    rw [← Real.cos_zero]
    by_cases a : x ≤ π
    · exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.le,a⟩ hx
    rw [← Real.cos_two_pi_sub x]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith,by linarith⟩
      (by linarith)
  apply dist_pos.mp
  rw [forward n i j h.le, chord]
  exact Real.sqrt_pos.mpr (show 0 < 2 - 2 * Real.cos x by linarith)

lemma inj (n : ℕ) : Set.InjOn (v n) ↑(range n) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · exact (sep n i j h (mem_range.mp hj) e).elim
  · exact h
  · exact (sep n j i h (mem_range.mp hi) e.symm).elim


def shift (n d i : ℕ) := if i+d < n then i+d else i+d-n

lemma bound (n d : ℕ) (hd : 0 < d) (hn : d < n) (hne : 2*d ≠ n) :
    n ≤ distanceMultiplicity (Erdos94.regularNGon n) (chord n d) := by
  classical
  have hs (i : ℕ) (hi : i ∈ range n) : shift n d i ∈ range n := by
    simp only [mem_range] at *
    unfold shift
    split <;> omega
  have hm (i : ℕ) (hi : i ∈ range n) : v n i ∈ Erdos94.regularNGon n :=
    mem_image.mpr ⟨i, hi, rfl⟩
  let f := fun i => (v n i, v n (shift n d i))
  let s := (range n).image f
  have hc : s.card = n := by
    rw [show s = _ from rfl, card_image_of_injOn, card_range]
    exact fun i hi j hj e => inj n hi hj (congrArg Prod.fst e)
  have dis : Disjoint s (s.image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨q,hq,e⟩ := mem_image.mp hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have a := inj n (hs j hj) hi (congrArg Prod.fst e)
    have b := inj n hj (hs i hi) (congrArg Prod.snd e)
    unfold shift at a b
    split_ifs at a b <;> omega
  have good (p : ℝ² × ℝ²) (hp : p ∈ s) :
      p ∈ (Erdos94.regularNGon n).offDiag ∧ dist p.1 p.2 = chord n d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine ⟨mem_offDiag.mpr ⟨hm i hi, hm _ (hs i hi), ?_⟩, ?_⟩
    · intro e
      have a := inj n hi (hs i hi) e
      unfold shift at a
      split at a <;> omega
    · change dist (v n i) (v n (shift n d i)) = _
      rw [formula, chord]
      unfold shift
      split
      next => rw [Nat.cast_add, mul_add, add_div, add_sub_cancel_left]
      next h =>
        have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_add,
          show 2 * π * ((i : ℝ) + d - n) / n - 2 * π * i / n =
            2 * π * d / n - 2 * π by field_simp; ring, Real.cos_sub_two_pi]
  unfold distanceMultiplicity
  apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
  have count : (s ∪ s.image Prod.swap).card = n * 2 := by
    rw [card_union_of_disjoint dis, card_image_of_injective _ Prod.swap_injective, hc, mul_two]
  rw [← count]
  apply card_le_card
  intro p hp
  apply mem_filter.mpr
  rcases mem_union.mp hp with h|h
  · exact good p h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := good q hq
  obtain ⟨c,e,g⟩ := mem_offDiag.mp a
  exact ⟨mem_offDiag.mpr ⟨e,c,g.symm⟩, (dist_comm _ _).trans b⟩


lemma offset (n : ℕ) (u : ℝ) (hu : u ∈ distanceSet (Erdos94.regularNGon n)) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ u = chord n d := by
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
  change x ≠ y at hne
  change x ∈ (range n).image (v n) at hx
  change y ∈ (range n).image (v n) at hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne (congrArg (v n) e)) with h|h
  · exact ⟨j-i, by omega, by omega, forward n i j h.le⟩
  · exact ⟨i-j, by omega, by omega, (dist_comm _ _).trans (forward n j i h.le)⟩

lemma rounding (n k d : ℕ) (h : 2*d = n) :
    (n : ℝ)^2 / 4 ≤ n / 2 * |(n.choose 2 : ℝ) - n * (k : ℝ)| := by
  rw [Nat.cast_choose_two]
  have a : (n : ℝ) / 2 ≤ |(n : ℝ) * (n - 1) / 2 - n * k| := by
    rcases le_or_gt d k with b|b
    · apply le_trans _ (neg_le_abs _)
      have c : (n : ℝ) ≤ 2 * k := by exact_mod_cast (show n ≤ 2*k by omega)
      nlinarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) n)]
    · apply le_trans _ (le_abs_self _)
      have c : 2 * (k : ℝ) + 2 ≤ n := by exact_mod_cast (show 2*k+2 ≤ n by omega)
      nlinarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) n)]
  nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n)]

end
end Polygon94

open Polygon94

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3_H2_R1.H1 := by
  intro n k
  let P := Erdos94.regularNGon n
  let s := distanceSet P
  let m := fun u => (distanceMultiplicity P u : ℝ)
  let C := (n : ℝ) / 2 * |(n.choose 2 : ℝ) - n * (k : ℝ)|
  have hc : P.card = n := by
    change ((range n).image (v n)).card = n
    rw [card_image_of_injOn (inj n), card_range]
  have total : ∑ u ∈ s, m u = (n.choose 2 : ℝ) := by
    unfold s m
    rw [← Nat.cast_sum, sum_distanceMultiplicity, hc]
  have h : ∑ u ∈ s, ((n : ℝ) * m u - m u ^ 2) ≤
      ∑ u ∈ s, if u = chord n (n/2) then C else 0 := by
    apply sum_le_sum
    intro u hu
    obtain ⟨d,hd,hn,e⟩ := offset n u hu
    by_cases a : 2*d = n
    · rw [if_pos (show u = chord n (n/2) by rw [e, show n/2 = d by omega])]
      exact le_trans (by nlinarith [sq_nonneg (m u - (n : ℝ)/2)]) (rounding n k d a)
    have b : (n : ℝ) ≤ m u := by
      rw [e]
      unfold m P
      exact_mod_cast bound n d hd hn a
    have c : 0 ≤ m u := by unfold m; positivity
    apply le_trans (show (n : ℝ) * m u - m u ^ 2 ≤ 0 by nlinarith)
    split
    · unfold C
      positivity
    · exact le_rfl
  rw [sum_sub_distrib, ← mul_sum, total, sum_ite_eq'] at h
  change _ ≤ (∑ u ∈ s, m u ^ 2) + C
  have hn : 0 ≤ C := by unfold C; positivity
  split at h <;> linarith

