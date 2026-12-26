import OMAReductions.R_mse_4815847_R2_H2_R1_H1_R1

-- Step mse-4815847.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction mse-4815847.R2.H2.R1.H1.R1
-- Credit: @mattdax
-- H2 := ∀ N : ℕ, 305 < N → ∀ a b c : ℝ,     0 < a → b < 0 → 0 < a + b → a + 2 * b ≤ 0 →     (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →     OMA.S_mse_4815847.side a b c (2, 1) < 0 →     0 < OMA.S_mse_4815847.side a b c (N, N / 2) →     OMA.S_mse_4815847.side a b c (N, N - 2) < 0 →     ∑ p ∈ (OMA.S_mse_4815847.entries N).filter         (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠       ∑ p ∈ (OMA.S_mse_4815847.entries N).filter         (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

/-!
Reflect each row so that the two coefficients of the side test become negative.
Put R = 2⌊N/2⌋ and J = N − ⌊N/2⌋ − 1. The columns before J together with the
part of column J through row R fall short of half the total by J + 1.

If the positive region contains (R,J), it contains this whole reference set.
Every extra entry weighs at least J + 2. If it misses (R,J), the total it
can gain from columns beyond J is at most the weight of that one missing
entry, by two applications of the hockey-stick identity.

The imported column sums, reflection and half-total formulas are used below.
The earlier integer-coefficient comparison in the R1 branch is related.
The proof here works directly with real coefficients and the order on
columns and row-plus-column sums.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R2.H2.R1.lean (via LTS Wiki)
-- Related: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-4815847.R1.H2.R2.lean

namespace PascalColumnComparison

open Finset OMA.S_mse_4815847 OMA.R_mse_4815847_R2 OMA.R_mse_4815847_R2_H2_R1

private def mass (S : Finset (ℕ × ℕ)) : ℕ :=
  ∑ p ∈ S, p.1.choose p.2

private lemma mass_mono {S T : Finset (ℕ × ℕ)} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset h

private def reference (N R J : ℕ) : Finset (ℕ × ℕ) :=
  (entries N).filter fun p => p.2 < J ∨ (p.2 = J ∧ p.1 ≤ R)

private def later (N R J : ℕ) : Finset (ℕ × ℕ) :=
  (entries N).filter fun p => J < p.2 ∧ p.1 + p.2 < R + J

private lemma below_middle {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma nearer_middle {n a b : ℕ} (hab : a ≤ b) (hs : n ≤ a + b) :
    n.choose b ≤ n.choose a := by
  rcases le_or_gt b n with h | h
  · rw [← Nat.choose_symm h]
    by_cases ha : a ≤ n / 2
    · exact below_middle (by omega) ha
    · rw [← Nat.choose_symm (show a ≤ n by omega)]
      exact below_middle (by omega) (by omega)
  · rw [Nat.choose_eq_zero_of_lt h]
    exact Nat.zero_le _

private lemma hockey (m k : ℕ) :
    (∑ r ∈ range m, r.choose k) = m.choose (k + 1) := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- At column k > J the allowed rows end strictly before R + J − k.
The resulting binomial coefficients can be bounded in one fixed column. -/
private lemma later_bound {N R J : ℕ} (hj : 1 ≤ J) (hn : N ≤ R + 1) (hr : R ≤ 2 * J + 2) :
    mass (later N R J) ≤ R.choose J := by
  rw [mass, later, sum_filter, sum_entries_cols]
  calc
    _ ≤ ∑ k ∈ Ioo 0 N, if J < k then (R + J - k).choose (J + 2) else 0 := by
      refine sum_le_sum fun k _ => ?_
      change (∑ r ∈ Ioc k N, if J < k ∧ r + k < R + J then r.choose k else 0) ≤ _
      by_cases hk : J < k
      · rw [if_pos hk, ← sum_filter]
        calc
          _ ≤ ∑ r ∈ range (R + J - k), r.choose k := by
            apply sum_le_sum_of_subset
            intro r hr'
            have := (mem_filter.mp hr').2.2
            rw [mem_range]
            omega
          _ = (R + J - k).choose (k + 1) := hockey _ _
          _ ≤ _ := nearer_middle (by omega) (by omega)
      · simp [hk]
    _ ≤ ∑ t ∈ range R, t.choose (J + 2) := by
      rw [← sum_filter]
      have hinj : Set.InjOn (fun k => R + J - k) ↑((Ioo 0 N).filter (fun k => J < k)) := by
        intro x hx y hy he
        simp only [mem_coe, mem_filter, mem_Ioo] at hx hy
        change R + J - x = R + J - y at he
        omega
      rw [← sum_image (f := fun t : ℕ => t.choose (J + 2)) hinj]
      apply sum_le_sum_of_subset
      intro t ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      simp only [mem_filter, mem_Ioo] at hk
      rw [mem_range]
      omega
    _ = R.choose (J + 3) := hockey _ _
    _ ≤ R.choose J := nearer_middle (by omega) (by omega)

private lemma even_mass (m : ℕ) (hm : 1 ≤ m) :
    mass (reference (2*m) (2*m) (m-1)) + (m-1+1) + (2*m+1) = 2 ^ (2*m) := by
  have hs : reference (2*m) (2*m) (m-1) = (entries (2*m)).filter (fun p => p.2 < m) := by
    ext p
    simp only [reference, mem_filter, mem_entries]
    omega
  rw [hs, Nat.sub_add_cancel hm]
  exact col_prefix_sum_even hm

/-- In an odd triangle the part of the middle column before the bottom
weighs one less than the bottom entry. -/
private lemma last_column (m : ℕ) (hm : 1 ≤ m) :
    mass ((entries (2*m+1)).filter (fun p => p.2 = m ∧ p.1 ≤ 2*m)) + 1 =
      (2*m+1).choose m := by
  rw [mass, sum_filter, sum_entries_cols, sum_eq_single_of_mem m (mem_Ioo.mpr ⟨hm, by omega⟩)]
  · simp only [true_and, ← sum_filter]
    have hs : (Ioc m (2*m+1)).filter (fun r => r ≤ 2*m) = Ioc m (2*m) := by
      ext r
      simp only [mem_filter, mem_Ioc]
      omega
    rw [hs, col_sum_add (by omega), Nat.choose_symm_half]
  · intro k _ hk
    simp [hk]

private lemma odd_mass (m : ℕ) (hm : 1 ≤ m) :
    mass (reference (2*m+1) (2*m) m) + (m+1) + (2*m+1+1) = 2 ^ (2*m+1) := by
  let S := (entries (2*m+1)).filter fun p => p.2 < m
  let T := (entries (2*m+1)).filter fun p => p.2 = m ∧ p.1 ≤ 2*m
  have hst : Disjoint S T := by
    rw [disjoint_left]
    intro p hp hq
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2.1
    omega
  have he : reference (2*m+1) (2*m) m = S ∪ T := by
    ext p
    simp only [reference, S, T, mem_union, mem_filter]
    tauto
  have hins : (entries (2*m+1)).filter (fun p => p.2 < m ∨ p = (2*m+1,m)) =
      insert (2*m+1,m) S := by
    ext ⟨r,k⟩
    simp only [S, mem_filter, mem_insert, Prod.mk.injEq, mem_entries]
    omega
  have hnot : (2*m+1,m) ∉ S := by simp [S]
  have hprefix := col_prefix_sum_odd hm
  rw [hins, sum_insert hnot] at hprefix
  have hlast : mass T + 1 = (2*m+1).choose m := last_column m hm
  change (2*m+1).choose m + mass S + m + (2*m+2) = _ at hprefix
  rw [← hlast] at hprefix
  rw [mass, he, sum_union hst]
  change mass S + mass T + (m+1) + (2*m+1+1) = _
  omega

/-- For these signs the side test decreases in both k and r+k. -/
private lemma side_order {a b : ℝ} (c : ℝ) (ha : a < 0) (hb : b ≤ a)
    {p q : ℕ × ℕ} (hk : p.2 ≤ q.2) (hr : p.1 + p.2 ≤ q.1 + q.2) :
    side a b c q ≤ side a b c p := by
  have h₁ : a * ((q.1 : ℝ) + q.2) ≤ a * ((p.1 : ℝ) + p.2) :=
    mul_le_mul_of_nonpos_left (by exact_mod_cast hr) ha.le
  have h₂ : (b - a) * (q.2 : ℝ) ≤ (b - a) * (p.2 : ℝ) :=
    mul_le_mul_of_nonpos_left (by exact_mod_cast hk) (sub_nonpos.mpr hb)
  unfold side
  linarith only [h₁, h₂]

private theorem compare_mass {N R J : ℕ}
    (hj : 1 ≤ J) (hjr : J + 1 ≤ R) (hrn : R ≤ N) (hnr : N ≤ R + 1)
    (hrj : R ≤ 2 * J + 2)
    (hbase : mass (reference N R J) + (J + 1) + (N + 1) = 2 ^ N)
    {a b c : ℝ} (ha : a < 0) (hb : b ≤ a) :
    mass ((entries N).filter fun p => 0 < side a b c p) + N + 1 ≠ 2 ^ N := by
  let S := (entries N).filter fun p => 0 < side a b c p
  let B := reference N R J
  have hpiv : (R,J) ∈ B := mem_filter.mpr
    ⟨mem_entries.mpr ⟨hrn, hj, hjr⟩, Or.inr ⟨rfl, le_rfl⟩⟩
  intro heq
  change mass S + N + 1 = _ at heq
  change mass B + (J+1) + (N+1) = _ at hbase
  have hgap : mass S = mass B + (J+1) := by omega
  by_cases hpos : 0 < side a b c (R,J)
  · -- All reference entries are present, so at least one extra entry is needed.
    have hsub : B ⊆ S := by
      intro p hp
      obtain ⟨hpe,hcut⟩ := mem_filter.mp hp
      have hrow := (mem_entries.mp hpe).1
      have hle : side a b c (R,J) ≤ side a b c p :=
        side_order c ha hb (by omega) (by omega)
      exact mem_filter.mpr ⟨hpe, hpos.trans_le hle⟩
    have hextra : ¬ S ⊆ B := by
      intro h
      have := mass_mono h
      omega
    obtain ⟨p,hp,hout⟩ := not_subset.mp hextra
    have hpe := (mem_filter.mp hp).1
    have hm := mem_entries.mp hpe
    have hnot : ¬ (p.2 < J ∨ (p.2 = J ∧ p.1 ≤ R)) :=
      fun h => hout (mem_filter.mpr ⟨hpe,h⟩)
    have hcost := self_le_choose p.1 p.2 hm.2.1 hm.2.2
    have hle := mass_mono (show insert p B ⊆ S from insert_subset hp hsub)
    have hadd : mass (insert p B) = p.1.choose p.2 + mass B := by
      rw [mass, mass, sum_insert hout]
    omega
  · -- A missing pivot bounds each later column by the diagonal through it.
    have hsub : S ⊆ B.erase (R,J) ∪ later N R J := by
      intro p hp
      obtain ⟨hpe,hs⟩ := mem_filter.mp hp
      have hno : ¬ (J ≤ p.2 ∧ R + J ≤ p.1 + p.2) := by
        rintro ⟨hk,hr⟩
        exact hpos (hs.trans_le (side_order c ha hb hk hr))
      rw [mem_union]
      by_cases hle : p.2 ≤ J
      · have hne : p ≠ (R,J) := by
          rintro rfl
          exact hno ⟨le_rfl,le_rfl⟩
        exact Or.inl (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hpe, by omega⟩⟩)
      · exact Or.inr (mem_filter.mpr ⟨hpe, by omega⟩)
    have hd : Disjoint (B.erase (R,J)) (later N R J) := by
      rw [disjoint_left]
      intro p hp hq
      have hb' := (mem_filter.mp (mem_erase.mp hp).2).2
      have ht := (mem_filter.mp hq).2
      omega
    have hle := mass_mono hsub
    have hadd : mass (B.erase (R,J) ∪ later N R J) =
        mass (B.erase (R,J)) + mass (later N R J) := by
      unfold mass
      rw [sum_union hd]
    have hers : mass (B.erase (R,J)) + R.choose J = mass B :=
      sum_erase_add B (fun p => p.1.choose p.2) hpiv
    have htail := later_bound hj hnr hrj
    omega

end PascalColumnComparison

open PascalColumnComparison OMA.R_mse_4815847_R2_H2_R1

theorem OMA.solution : OMA.R_mse_4815847_R2_H2_R1_H1_R1.H2 := by
  intro N hN a b c _ _ hab hdir hav _ _ _ heq
  have hh := eq_half_of_balanced (reflect_line_nonzero hav) (reflect_line_balanced heq)
  have ha : -a - b < 0 := by linarith
  have hb : b ≤ -a - b := by linarith
  obtain ⟨m,hm⟩ : ∃ m : ℕ, N = 2*m ∨ N = 2*m+1 := ⟨N/2, by omega⟩
  rcases hm with rfl | rfl
  · exact compare_mass (by omega) (by omega) (by omega) (by omega) (by omega)
      (even_mass m (by omega)) ha hb hh
  · exact compare_mass (by omega) (by omega) (by omega) (by omega) (by omega)
      (odd_mass m (by omega)) ha hb hh
