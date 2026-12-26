import OMAStatements.S_mo_302660

open OMA.S_mo_302660
open Filter Finset Topology

private theorem extractCycle (g : ℕ) (v l : Fin g → ℝ) (r : ℕ → ℝ) (C : ℝ)
    (hv : ∀ j, 0 < v j) (hanti : StrictAnti v) (hr : ∀ n, |r n| ≤ C)
    (k : Fin g) :
    Tendsto (fun n : ℕ => ((∑ j, (n : ℝ) ^ (v j) * l j) + r n -
      ∑ j ∈ univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j) /
      (n : ℝ) ^ (v k)) atTop (𝓝 (l k)) := by
  have hp (a : ℝ) (ha : a < 0) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun x : ℝ => x ^ a) atTop (𝓝 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr ha)
    exact h'.comp h
  have hrem : Tendsto (fun n : ℕ => r n / (n : ℝ) ^ (v k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => C * (n : ℝ) ^ (-v k))
    · intro n
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hr n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · simpa using (hp (-v k) (neg_neg_of_pos (hv k))).const_mul C
  have htail : Tendsto (fun n : ℕ =>
      ∑ j ∈ univ.filter (fun j : Fin g => k < j), (n : ℝ) ^ (v j - v k) * l j)
      atTop (𝓝 0) := by
    have h (j : Fin g) (hj : j ∈ univ.filter (fun j : Fin g => k < j)) :
        Tendsto (fun n : ℕ => (n : ℝ) ^ (v j - v k) * l j) atTop (𝓝 0) := by
      simpa using (hp _ (sub_neg.mpr (hanti (mem_filter.mp hj).2))).mul_const (l j)
    simpa using tendsto_finset_sum _ h
  have ht := (tendsto_const_nhds (x := l k)).add (htail.add hrem)
  simp only [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hz := ne_of_gt (Real.rpow_pos_of_pos hn' (v k))
  have hsplit (f : Fin g → ℝ) : (∑ j, f j) =
      (∑ j ∈ univ.filter (fun j : Fin g => j < k), f j) +
      (f k + ∑ j ∈ univ.filter (fun j : Fin g => k < j), f j) := by
    rw [← sum_filter_add_sum_filter_not univ (fun j : Fin g => j < k) f]
    congr 1
    have he : univ.filter (fun j : Fin g => ¬ j < k) =
        insert k (univ.filter (fun j : Fin g => k < j)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      grind
    rw [he, sum_insert (by simp)]
  rw [hsplit (fun j => (n : ℝ) ^ (v j) * l j)]
  rw [show ∀ a b c d : ℝ, a + (b + c) + d - a = b + (c + d) by intros; ring]
  rw [add_div, add_div, mul_div_cancel_left₀ _ hz, sum_div]
  congr 2
  apply sum_congr rfl
  intro j _
  rw [Real.rpow_sub hn', div_mul_eq_mul_div]

private theorem lagrangian (g : ℕ) (l : Fin g → Fin (2 * g) → ℝ)
    (hl : LinearIndependent ℝ l) (hi : ∀ i j, sympInt g (l i) (l j) = 0) :
    let L := Submodule.span ℝ (Set.range l)
    Module.finrank ℝ L = g ∧ L ≤ intOrth g L ∧ L = intOrth g L := by
  classical
  let L := Submodule.span ℝ (Set.range l)
  change Module.finrank ℝ L = g ∧ L ≤ intOrth g L ∧ L = intOrth g L
  have hd : Module.finrank ℝ L = g := by
    simpa [L] using finrank_span_eq_card hl
  have hle : L ≤ intOrth g L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change l i ∈ LinearMap.ker _
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    change sympInt g (l i) z = 0
    have hz : (z : Fin (2 * g) → ℝ) ∈ LinearMap.ker (sympInt g (l i)) :=
      (Submodule.span_le.mpr (by
        rintro _ ⟨j, rfl⟩
        exact hi i j) : L ≤ _) z.property
    exact hz
  have hinj : Function.Injective (sympInt g) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    ext a
    change u a = 0
    let i : Fin g := ⟨a.val / 2, by omega⟩
    let e (j : Fin g) : Fin (2 * g) := ⟨2*j.val, by omega⟩
    let o (j : Fin g) : Fin (2 * g) := ⟨2*j.val+1, by omega⟩
    have he (j : Fin g) : e j = e i ↔ j = i := by
      simp [e, Fin.ext_iff]
    have ho (j : Fin g) : o j = o i ↔ j = i := by
      simp [o, Fin.ext_iff]
    have hne (j k : Fin g) : e j ≠ o k := by
      intro h
      have := congrArg Fin.val h
      dsimp [e, o] at this
      omega
    have h₁ := LinearMap.congr_fun hu (fun b => if b = o i then 1 else 0)
    have h₂ := LinearMap.congr_fun hu (fun b => if b = e i then 1 else 0)
    simp only [LinearMap.zero_apply, sympInt, LinearMap.coe_mk, AddHom.coe_mk] at h₁ h₂
    change (∑ j : Fin g, (u (e j) * (if o j = o i then 1 else 0) -
      u (o j) * (if e j = o i then 1 else 0))) = 0 at h₁
    change (∑ j : Fin g, (u (e j) * (if o j = e i then 1 else 0) -
      u (o j) * (if e j = e i then 1 else 0))) = 0 at h₂
    simp [hne, ho, mul_ite] at h₁
    have hne' (j k : Fin g) : o j ≠ e k := Ne.symm (hne k j)
    simp [hne', he, mul_ite, Finset.sum_neg_distrib] at h₂
    have ha : a = e i ∨ a = o i := by
      simp only [Fin.ext_iff, e, o, i]
      omega
    rcases ha with h | h
    · simpa [h] using h₁
    · simpa [h] using h₂
  have hsur : Function.Surjective (sympInt g) := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq.symm : _ = Module.finrank ℝ
        (Module.Dual ℝ (Fin (2 * g) → ℝ)))).mp hinj
  let f := ((sympInt g).flip.comp L.subtype).flip
  have hf : Function.Surjective f := by
    intro u
    obtain ⟨w, rfl⟩ := Subspace.dualRestrict_surjective (W := L) u
    obtain ⟨z, rfl⟩ := hsur w
    exact ⟨z, rfl⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Subspace.dual_finrank_eq, hd] at hdim
  have hambient : Module.finrank ℝ (Fin (2*g) → ℝ) = 2*g := by simp
  rw [hambient] at hdim
  refine ⟨hd, hle, Submodule.eq_of_le_of_finrank_le hle ?_⟩
  change Module.finrank ℝ (LinearMap.ker f) ≤ Module.finrank ℝ L
  omega

theorem OMA.solution : type_of% @OMA.S_mo_302660.main := by
  refine ⟨extractCycle, ?_, lagrangian⟩
  intro g v l l' r r' C hv ha hr hc
  funext k
  induction k using (measure (fun j : Fin g => j.val)).wf.induction with
  | h k ih =>
    have he (n : ℕ) :
        (∑ j ∈ univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l j) =
        ∑ j ∈ univ.filter (fun j : Fin g => j < k), (n : ℝ) ^ (v j) * l' j := by
      exact sum_congr rfl fun j hj => by rw [ih j (mem_filter.mp hj).2]
    apply tendsto_nhds_unique (extractCycle g v l r C hv ha (fun n => (hr n).1) k)
    apply (extractCycle g v l' r' C hv ha (fun n => (hr n).2) k).congr
    intro n
    rw [hc n, he n]
