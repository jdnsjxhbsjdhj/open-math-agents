import OMAStatements.S_mo_115849

/-! The counterexample to https://mathoverflow.net/questions/115849
uses the four indicators in the earlier formal disproof by @MMexicann. -/

open OMA.S_mo_115849

namespace OMA.Levinson

private theorem vectorFourThree {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private theorem vectorFiveTwo {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl

private theorem vectorFiveThree {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl

def A : Finset (Fin 5) := {0, 1}
def B : Finset (Fin 5) := {2, 3}
def C : Finset (Fin 5) := {0, 2}
def D : Finset (Fin 5) := {1, 3}

def S : Finset (Finset (Fin 5)) := {A, B}
def SC : Finset (Finset (Fin 5)) := insert C S
def SD : Finset (Finset (Fin 5)) := insert D S
def SCD : Finset (Finset (Fin 5)) := insert C SD

noncomputable def probe (k : Fin 3) : levinsonSimplex 5 :=
  ⟨![![1 / 100, 1 / 100, 1 / 100, 1 / 100, 71 / 100],
      ![1 / 10, 1 / 100, 1 / 10, 1 / 100, 53 / 100],
      ![1 / 100, 1 / 10, 1 / 100, 1 / 10, 53 / 100]] k,
    by
      constructor
      · intro i
        fin_cases k <;> fin_cases i <;> norm_num [Fin.ext_iff]
      · fin_cases k <;> norm_num [Fin.sum_univ_succ]⟩

noncomputable abbrev small := probe 0
noncomputable abbrev probeC := probe 1
noncomputable abbrev probeD := probe 2

theorem feasible {T : Finset (Finset (Fin 5))} (hT : T ⊆ SCD) :
    levinsonIndicator T ∈ levinsonFeasible 5 := by
  refine ⟨T, ?_, ⟨small, ?_⟩, rfl⟩
  · have hcard : ∀ E ∈ SCD, E.card = 2 := by decide +kernel
    intro E hE F hF hsub
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard E (hT hE), hcard F (hT hF)])
  · have hall : ∀ E ∈ SCD, levinsonFacet E small := by
      norm_num [SCD, SD, S, A, B, C, D, levinsonFacet, small, probe, Fin.sum_univ_succ,
        Finset.forall_mem_insert, Finset.sum_insert, Fin.ext_iff, vectorFiveTwo, vectorFiveThree]
    classical
    have h : ∀ E ∈ T, levinsonFacet E small := fun E hE => hall E (hT hE)
    unfold levinsonIndicator
    rw [if_pos h]

theorem balance_facets {x : levinsonSimplex 5} (hA : levinsonFacet A x)
    (hB : levinsonFacet B x) : levinsonFacet C x ∨ levinsonFacet D x := by
  by_contra! hn
  simp [levinsonFacet, A, B, C, D, Finset.sum_insert, Fin.ext_iff] at hA hB hn
  linarith [hn.1, hn.2]

open Classical in
theorem indicator_insert (E : Finset (Fin 5)) (T : Finset (Finset (Fin 5)))
    (x : levinsonSimplex 5) :
    levinsonIndicator (insert E T) x =
      if levinsonFacet E x then levinsonIndicator T x else 0 := by
  by_cases hE : levinsonFacet E x <;> simp [levinsonIndicator, hE]

/-- Inclusion-exclusion gives a relation because C or D holds wherever S holds. -/
theorem relation (x : levinsonSimplex 5) :
    levinsonIndicator S x - levinsonIndicator SC x - levinsonIndicator SD x +
      levinsonIndicator SCD x = 0 := by
  simp only [SC, SD, SCD, indicator_insert]
  by_cases hC : levinsonFacet C x <;> by_cases hD : levinsonFacet D x <;> simp [hC, hD]
  have hS : ¬ ∀ E ∈ S, levinsonFacet E x := by
    intro hs
    exact (balance_facets (hs A (by simp [S])) (hs B (by simp [S]))).elim hC hD
  simp [levinsonIndicator, hS]

noncomputable def family : Fin 4 → levinsonFeasible 5 :=
  ![⟨levinsonIndicator S, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SC, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SD, feasible (by decide +kernel)⟩,
    ⟨levinsonIndicator SCD, feasible (by decide +kernel)⟩]

theorem probe_values (i : Fin 4) :
    (family i).val probeC = (![1, 0, 1, 0] : Fin 4 → ℂ) i ∧
    (family i).val probeD = (![1, 1, 0, 0] : Fin 4 → ℂ) i := by
  fin_cases i <;>
    norm_num [family, levinsonIndicator, levinsonFacet, SCD, SC, SD, S, A, B, C, D,
      probeC, probeD, probe, -Matrix.cons_val', Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, vectorFourThree, Fin.sum_univ_succ,
      Finset.forall_mem_insert,
      Finset.sum_insert, Fin.ext_iff, vectorFiveTwo, vectorFiveThree]

theorem family_injective : Function.Injective family := by
  intro i j he
  have hC := congrArg (fun f : levinsonFeasible 5 => f.val probeC) he
  have hD := congrArg (fun f : levinsonFeasible 5 => f.val probeD) he
  rw [(probe_values i).1, (probe_values j).1] at hC
  rw [(probe_values i).2, (probe_values j).2] at hD
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] at hC <;>
    norm_num [Fin.ext_iff] at hD <;> norm_num [Fin.ext_iff]

end OMA.Levinson

open OMA.Levinson

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115849.main) := by
  intro h
  have hi : LinearIndependent ℂ (fun i => (family i).val) := (h 5).comp family family_injective
  let c : Fin 4 → ℂ := ![1, -1, -1, 1]
  have hsum : ∑ i, c i • (family i).val = 0 := by
    funext x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    change 1 * levinsonIndicator S x +
      ((-1) * levinsonIndicator SC x +
        ((-1) * levinsonIndicator SD x + 1 * levinsonIndicator SCD x)) = 0
    linear_combination relation x
  have hc := (linearIndependent_iff'.1 hi) Finset.univ c hsum 0 (Finset.mem_univ 0)
  norm_num [c] at hc

namespace OMA.S_mo_115849.Cover

variable {n : ℕ}

private theorem between (L U : Finset ℝ) (hL : L.Nonempty)
    (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ t : ℝ, (∀ l ∈ L, l < t) ∧ ∀ u ∈ U, t < u := by
  by_cases hU : U.Nonempty
  · obtain ⟨t, ht, ht'⟩ := exists_between (h _ (L.max'_mem hL) _ (U.min'_mem hU))
    exact ⟨t, fun l hl => lt_of_le_of_lt (L.le_max' l hl) ht,
      fun u hu => ht'.trans_le (U.min'_le u hu)⟩
  · exact ⟨L.max' hL + 1, fun l hl => lt_of_le_of_lt (L.le_max' l hl) (lt_add_one _),
      fun u hu => (hU ⟨u, hu⟩).elim⟩

-- Eliminate one variable. Only positive integral combinations of rows
-- are needed, so an obstruction never needs rational approximation.
private theorem alternative (s : Finset (Fin n)) (P : (Fin n → ℤ) → Prop)
    (add : ∀ a b, P a → P b → ∀ p q : ℤ, 0 < p → 0 < q →
      P (fun j => p * a j + q * b j))
    (pos : ∀ a, P a → ∃ i ∈ s, 0 < a i)
    (R : Finset (Fin n → ℤ)) (hr : ∀ a ∈ R, P a) :
    ∃ w : Fin n → ℝ, (∀ j ∈ s, 0 < w j) ∧ ∀ a ∈ R, 0 < ∑ j ∈ s, (a j : ℝ) * w j := by
  classical
  induction s using Finset.induction_on generalizing P R with
  | empty =>
    exact ⟨0, by simp, fun a ha => by simpa using pos a (hr a ha)⟩
  | @insert i s hi ih =>
    let L := R.filter fun a => 0 < a i
    let U := R.filter fun b => b i < 0
    let mix := fun z : (Fin n → ℤ) × (Fin n → ℤ) =>
      fun j => -z.2 i * z.1 j + z.1 i * z.2 j
    let T := R.filter (fun a => a i ≤ 0) ∪ (L ×ˢ U).image mix
    have ht : ∀ a ∈ T, P a ∧ a i ≤ 0 := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (Finset.mem_filter.mp ha).imp_left (hr a)
      obtain ⟨⟨r, t⟩, h, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hr', ht'⟩ := Finset.mem_product.mp h
      obtain ⟨ra, rp⟩ := Finset.mem_filter.mp hr'
      obtain ⟨ta, tn⟩ := Finset.mem_filter.mp ht'
      exact ⟨add r t (hr _ ra) (hr _ ta) _ _ (neg_pos.mpr tn) rp, by dsimp [mix]; exact le_of_eq (by ring)⟩
    obtain ⟨w, hw, hw'⟩ := ih (fun a => P a ∧ a i ≤ 0)
      (fun a b ha hb p q hp hq => ⟨add _ _ ha.1 hb.1 p q hp hq, by exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le ha.2) (mul_nonpos_of_nonneg_of_nonpos hq.le hb.2)⟩)
      (by
        intro a ha
        obtain ⟨j, hj, hj'⟩ := pos _ ha.1
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (not_lt.mpr ha.2 hj').elim
        exact ⟨j, hj, hj'⟩) T ht
    let r (a : Fin n → ℤ) := ∑ j ∈ s, (a j : ℝ) * w j
    let lo (a : Fin n → ℤ) := -r a / (a i : ℝ)
    let up (b : Fin n → ℤ) := r b / -(b i : ℝ)
    have hp (b) (hb : b ∈ U) : 0 < -(b i : ℝ) := by
      exact neg_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hb).2)
    have hsep : ∀ l ∈ insert 0 (L.image lo), ∀ u ∈ U.image up, l < u := by
      intro l hl u hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      rcases Finset.mem_insert.mp hl with rfl | hl
      · have hb' := (Finset.mem_filter.mp hb).1
        -- A negative row alone also constrains the remaining variables.
        exact div_pos (hw' b (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb', (Finset.mem_filter.mp hb).2.le⟩))) (hp b hb)
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      have ha' : 0 < (a i : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ha).2
      have hm := hw' (mix (a,b)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_product.mpr ⟨ha,hb⟩)))
      simp only [mix, Int.cast_add, Int.cast_mul, Int.cast_neg, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum] at hm
      apply (div_lt_div_iff₀ ha' (hp b hb)).mpr
      unfold r
      linarith
    obtain ⟨t, htl, htu⟩ := between _ _ (Finset.insert_nonempty _ _) hsep
    refine ⟨Function.update w i t, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa using htl 0 (Finset.mem_insert_self _ _)
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hw j hj
    intro a ha
    rw [Finset.sum_insert hi, Function.update_self,
      Finset.sum_congr (s₁ := s) (s₂ := s) (g := fun j => (a j : ℝ) * w j) rfl
        (by intro j hj; rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])]
    change 0 < (a i : ℝ) * t + r a
    rcases lt_trichotomy (a i) 0 with hn | he | hp'
    · have hu : a ∈ U := Finset.mem_filter.mpr ⟨ha, hn⟩
      have h := (lt_div_iff₀ (hp a hu)).mp (htu _ (Finset.mem_image_of_mem up hu))
      linarith
    · have h : 0 < r a := hw' _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, he.le⟩))
      simpa [he] using h
    · have hl : a ∈ L := Finset.mem_filter.mpr ⟨ha, hp'⟩
      have h := (div_lt_iff₀ (show 0 < (a i : ℝ) by exact_mod_cast hp')).mp
        (htl _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lo hl)))
      linarith

private def row (A : Finset (Fin n)) (i : Fin n) : ℤ :=
  1 - 4 * if i ∈ A then 1 else 0

private theorem row_eval (A : Finset (Fin n)) (w : Fin n → ℝ) :
    ∑ j, (row A j : ℝ) * w j = (∑ j, w j) - 4 * ∑ j ∈ A, w j := by
  simp only [row, Int.cast_sub, Int.cast_one, sub_mul, one_mul, Finset.sum_sub_distrib]
  simp [Finset.mul_sum]

private theorem obstruction (S : Finset (Finset (Fin n))) (y : S → ℕ) (j : Fin n) :
    (∑ A : S, (y A : ℤ) * row A.val j) ≤ 0 ↔
      ∑ A : S, y A ≤ 4 * ∑ A : S, if j ∈ A.val then y A else 0 := by
  simp only [row, mul_sub, mul_one, mul_ite, mul_zero,
    Finset.sum_sub_distrib, sub_nonpos]
  norm_cast
  simp [Finset.mul_sum, mul_comm]

theorem weights_iff (hn : 0 < n) (S : Finset (Finset (Fin n))) :
    Weights S ↔ ¬ HasCover S := by
  classical
  constructor
  · rintro ⟨w, hw, ht, hA⟩ ⟨y, hy, hj⟩
    have hpos : 0 < ∑ A : S, (y A : ℝ) * ∑ j, (row A.val j : ℝ) * w j := by
      have h (A : S) : 0 < ∑ j, (row A.val j : ℝ) * w j := by
        rw [row_eval]
        linarith [hA _ A.property]
      apply Finset.sum_pos'
      · exact fun A _ => mul_nonneg (Nat.cast_nonneg _) (h A).le
      obtain ⟨A, hmem, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy.ne'
      exact ⟨A, hmem, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ha) (h A)⟩
    simp_rw [Finset.mul_sum, ← mul_assoc] at hpos
    rw [Finset.sum_comm] at hpos
    apply (not_le.mpr hpos)
    apply Finset.sum_nonpos
    intro j _
    rw [← Finset.sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (obstruction S y j).mpr (hj j))
      (hw j).le
  · intro hno
    let P := fun a : Fin n → ℤ => ∃ y : S → ℕ, 0 < ∑ A, y A ∧
      ∀ j, a j = ∑ A : S, (y A : ℤ) * row A.val j
    have hadd : ∀ a b, P a → P b → ∀ p q : ℤ, 0 < p → 0 < q →
        P (fun j => p * a j + q * b j) := by
      rintro a b ⟨y, hy, ey⟩ ⟨z, hz, ez⟩ p q hp hq
      refine ⟨fun A => p.toNat * y A + q.toNat * z A, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_pos (mul_pos (by omega) hy) (mul_pos (by omega) hz)
      intro j
      simp only [ey, ez, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hp.le,
        Int.toNat_of_nonneg hq.le, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    have hpos : ∀ a, P a → ∃ i ∈ Finset.univ, 0 < a i := by
      rintro a ⟨y, hy, ey⟩
      by_contra! h
      exact hno ⟨y, hy, fun j => (obstruction S y j).mp (ey j ▸ h j (Finset.mem_univ _))⟩
    have hr : ∀ a ∈ S.image row, P a := by
      intro a ha
      obtain ⟨A, ha', rfl⟩ := Finset.mem_image.mp ha
      let B : S := ⟨A, ha'⟩
      refine ⟨fun C => if C = B then 1 else 0, by simp, fun j => ?_⟩
      simp [ite_mul, B]
    obtain ⟨w, hw, hw'⟩ := alternative _ _ hadd hpos _ hr
    let L := insert (0 : ℝ) (S.image (fun A => ∑ j ∈ A, w j))
    have hlt : ∀ l ∈ L, ∀ u ∈ ({(∑ j, w j) / 4} : Finset ℝ), l < u := by
      intro l hl u hu
      obtain rfl := Finset.mem_singleton.mp hu
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact div_pos (Finset.sum_pos hw ⟨⟨0, hn⟩, Finset.mem_univ _⟩) (by norm_num)
      obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hl
      have h := hw' _ (Finset.mem_image_of_mem row ha)
      rw [row_eval] at h
      linarith
    obtain ⟨t, htl, htu⟩ := between _ _ (Finset.insert_nonempty _ _) hlt
    have ht := htl 0 (Finset.mem_insert_self _ _)
    refine ⟨fun j => w j / t, fun j => div_pos (hw j (Finset.mem_univ _)) ht, ?_, ?_⟩
    · rw [← Finset.sum_div, lt_div_iff₀ ht]
      linarith [htu _ (Finset.mem_singleton_self _)]
    intro A ha
    rw [← Finset.sum_div, div_lt_one ht]
    exact htl _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))

private theorem feasible_iff (hn : 0 < n) (S : Finset (Finset (Fin n))) :
    (∃ x, ∀ A ∈ S, levinsonFacet A x) ↔ Weights S := by
  constructor
  · rintro ⟨x, hx⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨A, ha⟩
    · exact (weights_iff hn _).mpr (by
        rintro ⟨y, hy, _⟩
        simp at hy)
    let t := ∑ i, x.val i
    have ht : t < 1 := x.property.2
    have hp : 0 < t - 1/2 := by
      have h : 1/2 < t - 2 * ∑ i ∈ A, x.val i := hx A ha
      linarith [Finset.sum_nonneg (s := A) (f := x.val) (fun i _ => (x.property.1 i).le)]
    refine ⟨fun i => 2 * x.val i / (t - 1/2),
      fun i => div_pos (mul_pos (by norm_num) (x.property.1 i)) hp, ?_, ?_⟩
    · rw [← Finset.sum_div, ← Finset.mul_sum, lt_div_iff₀ hp]
      change 4 * (t - 1/2) < 2 * t
      linarith
    intro B hb
    rw [← Finset.sum_div, ← Finset.mul_sum, div_lt_one hp]
    have h : 1/2 < t - 2 * ∑ i ∈ B, x.val i := hx B hb
    linarith
  · rintro ⟨w, hw, ht, hA⟩
    let d := 2 * ((∑ i, w i) - 2)
    have hd : 0 < d := by unfold d; linarith
    refine ⟨⟨fun i => w i / d, fun i => div_pos (hw i) hd, ?_⟩, ?_⟩
    · rw [← Finset.sum_div, div_lt_one hd]
      unfold d
      linarith
    intro A ha
    change 1 / 2 < (∑ i, w i / d) - 2 * ∑ i ∈ A, w i / d
    rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc, ← sub_div, lt_div_iff₀ hd]
    unfold d
    linarith [hA A ha]

/-- Exact integer multicover criterion for Question 1, including the empty family. -/
theorem zero_iff (hn : 0 < n) (S : Finset (Finset (Fin n))) :
    levinsonIndicator S = 0 ↔ HasCover S := by
  classical
  rw [← not_iff_not, ← weights_iff hn, ← feasible_iff hn]
  simp [funext_iff, levinsonIndicator]

end OMA.S_mo_115849.Cover
