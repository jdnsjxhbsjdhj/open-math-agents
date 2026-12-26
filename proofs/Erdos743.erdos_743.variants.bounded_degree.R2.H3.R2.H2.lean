import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R2

/- Rafael Jeronimo de Lima e Silva (@rafajero) with Codex.
   Conditional expectations for the finite selection step of @science-prince's
   reduction #302459. The potential charges only the unused part of each budget. -/
open Finset
open scoped Classical

namespace CapacityChoice

lemma initial {q L : ℕ} (h : 0 < q) (b : ℕ)
    (hb : 2 * b ≤ L / 2 * q) :
    Real.exp ((b : ℝ) / q) ≤ 2 ^ (L / 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast h
  have hs : (2 : ℝ) * b ≤ ((L / 2 : ℕ) : ℝ) * q := by exact_mod_cast hb
  have hh : Real.exp (1 / 2) ≤ 2 := by
    refine (Real.exp_le_two_add_div_two_sub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans ?_
    norm_num
  calc
    _ ≤ Real.exp (((L / 2 : ℕ) : ℝ) * (1 / 2)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hq]
      linarith
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hh _

lemma average {q : ℕ} (hq : 0 < q) (b : ℕ) (C : Fin q → Prop)
    (hc : (univ.filter C).card ≤ b) (w : ℝ) (hw : 0 ≤ w) :
    (∑ a : Fin q, if C a then w * 2 else w) ≤
      (q : ℝ) * (w * Real.exp ((b : ℝ) / q)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hcount : (((univ.filter C).card : ℕ) : ℝ) ≤ b := by exact_mod_cast hc
  calc
    _ = ∑ a : Fin q, ((if C a then w else 0) + w) := by
      apply sum_congr rfl
      intro a _
      split <;> ring
    _ = (((univ.filter C).card : ℝ) + q) * w := by
      rw [sum_add_distrib, ← sum_filter]
      simp [add_mul]
    _ ≤ ((b : ℝ) + q) * w := mul_le_mul_of_nonneg_right (by gcongr) hw
    _ = (q : ℝ) * (w * ((b : ℝ) / q + 1)) := by field_simp
    _ ≤ _ := by gcongr; exact Real.add_one_le_exp _

end CapacityChoice

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R2.H2 := by
  classical
  intro g q L t B D p E ok hq hL hb step
  let count (i : ℕ) (f : ℕ → ℕ) (z : Fin t) :=
    ((range i).filter fun j => E j (f j) z).card
  let budget (i : ℕ) (z : Fin t) : ℝ :=
    ((∑ j ∈ range g, (p j z : ℝ)) - ∑ j ∈ range i, (p j z : ℝ)) / q
  let weight (i : ℕ) (f : ℕ → ℕ) (z : Fin t) : ℝ :=
    2 ^ count i f z * Real.exp (budget i z)
  have inv : ∀ i ≤ g, ∃ f, ok (range i) f ∧ (∑ z, weight i f z) < 2 ^ L := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun _ => 0, by simp [ok], ?_⟩
      calc
        _ ≤ ∑ _z : Fin t, (2 : ℝ) ^ (L / 2) := by
          apply sum_le_sum
          intro z _
          simpa [weight, count, budget] using CapacityChoice.initial hq _ (hb z)
        _ = (t : ℝ) * 2 ^ (L / 2) := by simp
        _ < _ := by exact_mod_cast hL
    | succ i ih =>
      intro hi
      have hig : i < g := hi
      obtain ⟨f, hf, hsmall⟩ := ih hig.le
      have safe : ∀ z, count i f z < L := by
        intro z
        have hz : 0 ≤ budget i z := by
          apply div_nonneg _ (by positivity)
          exact sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (range_mono hig.le)
            (by intros; positivity))
        by_contra! hbad
        apply (not_le.mpr hsmall)
        calc
          _ ≤ (2 : ℝ) ^ count i f z := pow_le_pow_right₀ (by norm_num) hbad
          _ ≤ weight i f z := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hz)
          _ ≤ _ := single_le_sum (f := weight i f) (by intros; unfold weight; positivity)
            (mem_univ z)
      obtain ⟨x, hx, hp⟩ := step i hig f hf safe
      let F (a : Fin q) := Function.update f i (x a)
      have old (a : Fin q) (j : ℕ) (hj : j < i) : F a j = f j :=
        Function.update_of_ne hj.ne _ _
      have now (a : Fin q) : F a i = x a := Function.update_self _ _ _
      have bound (z : Fin t) :
          (∑ a : Fin q, weight (i+1) (F a) z) ≤ (q : ℝ) * weight i f z := by
        let w : ℝ := 2 ^ count i f z * Real.exp (budget (i+1) z)
        have shift : budget i z = budget (i+1) z + (p i z : ℝ) / q := by
          unfold budget
          rw [sum_range_succ (fun j => (p j z : ℝ)) i]
          ring
        have pay : weight i f z = w * Real.exp ((p i z : ℝ) / q) := by
          unfold weight w
          rw [shift, Real.exp_add, mul_assoc]
        rw [pay]
        refine le_trans (le_of_eq ?_) (CapacityChoice.average hq (p i z)
          (fun a => E i (x a) z) (hp z) w (by unfold w; positivity))
        apply sum_congr rfl
        intro a _
        have prev : count i (F a) z = count i f z := by
          unfold count
          congr 1
          exact filter_congr fun j hj => by rw [old a j (mem_range.mp hj)]
        have inc : count (i+1) (F a) z =
            if E i (x a) z then count i f z + 1 else count i f z := by
          rw [← prev]
          unfold count
          rw [range_add_one, filter_insert, now a]
          split <;> simp
        unfold weight w
        rw [inc]
        split <;> simp [pow_succ]
        ring
      have total : (∑ a : Fin q, ∑ z, weight (i+1) (F a) z) < (q : ℝ) * 2 ^ L := by
        rw [sum_comm]
        refine lt_of_le_of_lt (sum_le_sum fun z _ => bound z) ?_
        rw [← mul_sum]
        exact mul_lt_mul_of_pos_left hsmall (by exact_mod_cast hq)
      have pick : ∃ a : Fin q, (∑ z, weight (i+1) (F a) z) < 2 ^ L := by
        by_contra! hall
        exact (not_le.mpr total) (by simpa using sum_le_sum (s := univ) (fun a _ => hall a))
      obtain ⟨a, ha⟩ := pick
      refine ⟨F a, ?_, ha⟩
      intro j hj
      rcases Nat.lt_succ_iff.mp (mem_range.mp hj) |>.eq_or_lt with rfl | hj'
      · rw [now a]
        refine ⟨(hx a).1, fun k _ hk => ?_⟩
        rw [old a k hk]
        exact (hx a).2 k hk
      · rw [old a j hj']
        obtain ⟨hmem, hpair⟩ := hf j (mem_range.mpr hj')
        refine ⟨hmem, fun k _ hk => ?_⟩
        rw [old a k (hk.trans hj')]
        exact hpair k (mem_range.mpr (hk.trans hj')) hk
  obtain ⟨f, hf, _⟩ := inv g le_rfl
  exact ⟨f, hf⟩
