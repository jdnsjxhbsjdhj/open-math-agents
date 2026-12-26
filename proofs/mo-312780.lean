import OMAStatements.S_mo_312780

namespace OMA.S_mo_312780

open Filter

/- 固定 k。把所有项看成相同，但令长为 k 的等式和全称式为假。
   缺少这种长度的推导仍然保持该解释。 -/
private def holds (k : ℕ) : Fm → Prop
  | .bot => False
  | .eq _ _ => 3 ≠ k
  | .mem _ _ => False
  | .imp p q => holds k p → holds k q
  | .all p => width p + 1 ≠ k ∧ holds k p

private lemma sub_width (p : Fm) (σ : ℕ → Option ℕ) : width (sub σ p) = width p := by
  induction p generalizing σ <;> simp_all [width, sub]

private lemma sub_holds (k : ℕ) (p : Fm) (σ : ℕ → Option ℕ) :
    holds k (sub σ p) ↔ holds k p := by
  induction p generalizing σ <;> simp_all [holds, sub, sub_width]

private def correct (k : ℕ) (Γ : List Fm) (p : Fm) : Prop :=
  (∀ a ∈ Γ, holds k a) → holds k p

private lemma extend {k : ℕ} {Γ : List Fm} {p : Fm}
    (h : ∀ a ∈ Γ, holds k a) (hp : holds k p) : ∀ a ∈ p :: Γ, holds k a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hp
  · exact h a ha

private lemma step_correct {d : List Line} {Γ : List Fm} {p : Fm} {k : ℕ}
    (s : Step d Γ p) (hne : width p ≠ k)
    (prev : ∀ {Δ q}, (Δ, q) ∈ d → correct k Δ q) : correct k Γ p := by
  intro h
  cases s with
  | hyp hmem => exact h _ hmem
  | refl => exact hne
  | eqE _ hq =>
    have hq' := prev hq h
    simp only [inst, sub_holds] at hq' ⊢
    exact hq'
  | impI hq =>
    intro hp
    exact prev hq (extend h hp)
  | impE hpq hp => exact (prev hpq h) (prev hp h)
  | raa hf =>
    by_contra hn
    exact prev hf (extend h hn)
  | allI hp =>
    refine ⟨hne, prev hp ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (sub_holds _ _ _).2 (h _ hb)
  | allE t hp => exact (sub_holds _ _ _).2 (prev hp h).2
  | cut hp hq => exact prev hq (extend h (prev hp h))

private def printed (d : List Line) : List ℕ :=
  d.flatMap fun l => (l.2 :: l.1).map width

private lemma omission {d : List Line} (hd : Derivation d) {k : ℕ}
    (hk : k ∉ printed d) : ∀ {Γ p}, (Γ, p) ∈ d → correct k Γ p := by
  induction hd with
  | nil => simp
  | @add d Γ p hd s ih =>
    change k ∉ width p :: (Γ.map width ++ printed d) at hk
    simp only [List.mem_cons, List.mem_append, not_or] at hk
    intro Δ q hq
    rcases List.mem_cons.mp hq with he | hm
    · cases he
      exact step_correct s (Ne.symm hk.1) (fun hm => ih hk.2.2 hm)
    · exact ih hk.2.2 hm

private lemma width_tower (n : ℕ) : width (tower n) = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower, width, ih]

private lemma fails (n i : ℕ) (hi : i ≤ n) : ¬ holds (i + 3) (tower n) := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact fun h => h rfl
  | succ n ih =>
    rw [tower, holds, width_tower]
    intro h
    exact ih (by omega) h.2

private lemma unavoidable {n : ℕ} {d : List Line} (hd : Derivation (([], tower n) :: d))
    (i : ℕ) (hi : i ≤ n) : i + 3 ∈ printed (([], tower n) :: d) := by
  by_contra h
  exact fails n i hi (omission hd h List.mem_cons_self (by simp))

private lemma distinct_sum (l : List ℕ) : (∑ a ∈ l.toFinset, a) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      omega
    · rw [Finset.sum_insert ha]
      omega

private def total (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (i + 3)

private lemma lower {n m : ℕ} (hm : m ∈ costs (tower n)) : total n ≤ m := by
  obtain ⟨d, hd, rfl⟩ := hm
  let l := printed (([], tower n) :: d)
  have hs : (Finset.range (n + 1)).image (fun i => i + 3) ⊆ l.toFinset := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (unavoidable hd i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  calc
    total n = ∑ a ∈ (Finset.range (n + 1)).image (fun i => i + 3), a := by
      rw [Finset.sum_image]
      · rfl
      · intro i _ j _ hij
        exact Nat.add_right_cancel hij
    _ ≤ ∑ a ∈ l.toFinset, a := Finset.sum_le_sum_of_subset hs
    _ ≤ l.sum := distinct_sum l

private lemma total_succ (n : ℕ) : total (n + 1) = total n + (n + 1 + 3) :=
  Finset.sum_range_succ _ _

private lemma total_formula (n : ℕ) : 2 * total n = (n + 1) * (n + 6) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_succ, Nat.mul_add, ih]
    ring

private lemma attained (n : ℕ) : total n ∈ costs (tower n) := by
  induction n with
  | zero =>
    refine ⟨[], .add .nil .refl, ?_⟩
    simp [total, tower, width]
  | succ n ih =>
    obtain ⟨d, hd, he⟩ := ih
    refine ⟨([], tower n) :: d, .add hd (.allI List.mem_cons_self), ?_⟩
    change total (n + 1) = width (tower (n + 1)) + (printed (([], tower n) :: d)).sum
    rw [total_succ, width_tower, add_comm]
    exact congrArg (fun a => n + 1 + 3 + a) he

private lemma script_length (n : ℕ) : (script n).length = n + 1 := by
  induction n <;> simp_all [script]

private lemma accepted (n : ℕ) : scan (tower n) (script n) = (true, n + 1) := by
  induction n <;> simp_all [tower, script, scan]

private lemma scan_spec (p : Fm) (w : List Bool) : (scan p w).2 ≤ w.length + 1 ∧
    ((scan p w).1 = true → ∃ d : List Line, Derivation (([], p) :: d)) := by
  fun_induction scan p w
  case case1 ih =>
    refine ⟨Nat.succ_le_succ ih.1, fun h => ?_⟩
    obtain ⟨d, hd⟩ := ih.2 h
    exact ⟨([], _) :: d, .add hd (.allI List.mem_cons_self)⟩
  case case2 =>
    exact ⟨by decide, fun _ => ⟨[], .add .nil .refl⟩⟩
  all_goals simp

private lemma separation (C : ℝ) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ costs (tower n),
      let L : ℝ := ↑(width (tower n) + (script n).length)
      C * L * (Real.log L) ^ r < (m : ℝ) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 4) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog := ((Real.isLittleO_pow_log_id_atTop (n := r)).const_mul_left C).def
    (show (0 : ℝ) < 1 / 16 by norm_num)
  filter_upwards [ht.eventually hlog] with n hn
  intro m hm
  have hL : (↑(width (tower n) + (script n).length) : ℝ) = 2 * (n : ℝ) + 4 := by
    rw [width_tower, script_length]
    push_cast
    ring
  dsimp only
  rw [hL]
  have hpos : 0 ≤ 2 * (n : ℝ) + 4 := by positivity
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hpos] at hn
  have hb := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hn) hpos
  have hbound : ((n : ℝ) + 1) * (n + 6) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (total_formula n).symm.le.trans (Nat.mul_le_mul_left 2 (lower hm))
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end OMA.S_mo_312780

open OMA.S_mo_312780

theorem OMA.solution : type_of% @OMA.S_mo_312780.main := by
  refine ⟨scan_spec, fun n => ⟨width_tower n, script_length n, accepted n, ?_⟩, separation⟩
  rw [← total_formula n, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨attained n, fun _ hm => lower hm⟩
