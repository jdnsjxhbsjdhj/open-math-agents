import OMAStatements.S_mo_361376
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_361376

lemma tau_id {α : Type*} [LinearOrder α] [Finite α] (τ : Equiv.Perm α) (h : StrictMono τ) :
    τ = 1 := by
  have h2 : StrictMono τ.symm := by
    intro a b hab
    by_contra hc
    have := h.monotone (not_lt.mp hc)
    simp at this
    exact absurd hab (not_lt.mpr this)
  ext x
  apply le_antisymm
  · have := h2.le_apply (x := τ x)
    simpa using this
  · exact h.le_apply

lemma count_one {n : ℕ} (s : Finset (Fin n)) (F : Finset (Equiv.Perm (Fin n)))
    (hF : ∀ σ ∈ F, StrictMonoOn σ (s : Set (Fin n))) :
    Nat.factorial s.card * F.card ≤ Nat.factorial n := by
  classical
  have h1 : Nat.factorial s.card * F.card
      = ((Finset.univ : Finset (Equiv.Perm {x // x ∈ s})) ×ˢ F).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_coe]
  have h2 : Nat.factorial n = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [h1, h2]
  apply Finset.card_le_card_of_injOn (fun p => p.2 * Equiv.Perm.ofSubtype p.1)
  · intro _ _; simp
  · rintro ⟨π, σ⟩ hp ⟨π', σ'⟩ hp' h
    have hσ := hF σ (by simpa using hp)
    have hσ' := hF σ' (by simpa using hp')
    have hv : ∀ x, σ (Equiv.Perm.ofSubtype π x) = σ' (Equiv.Perm.ofSubtype π' x) :=
      fun x => by simpa using congrArg (fun q : Equiv.Perm (Fin n) => q x) h
    have hs : ∀ x : {x // x ∈ s}, σ (x : Fin n) = σ' ((π' (π⁻¹ x) : {x // x ∈ s}) : Fin n) := by
      intro x
      have := hv ((π⁻¹ x : {x // x ∈ s}) : Fin n)
      rw [Equiv.Perm.ofSubtype_apply_coe, Equiv.Perm.ofSubtype_apply_coe] at this
      simpa using this
    have ht : π' * π⁻¹ = 1 := by
      apply tau_id
      intro a b hab
      have h3 : σ (a : Fin n) < σ (b : Fin n) := hσ a.2 b.2 hab
      rw [hs a, hs b] at h3
      exact (hσ'.lt_iff_lt (Subtype.prop _) (Subtype.prop _)).1 h3
    have hπ : π' = π := by rwa [mul_inv_eq_one] at ht
    subst hπ
    have : σ = σ' := by
      have h' : σ * Equiv.Perm.ofSubtype π' = σ' * Equiv.Perm.ofSubtype π' := h
      exact mul_right_cancel h'
    rw [this]

lemma count (n k : ℕ) : Nat.factorial k *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => k ≤ lis σ)).card ≤
        Nat.choose n k * Nat.factorial n := by
  classical
  have hsub : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => k ≤ lis σ)) ⊆
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion
        (fun s => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          StrictMonoOn σ (s : Set (Fin n)))) := by
    intro σ hσ
    have hk : k ≤ lis σ := by simpa using hσ
    unfold lis at hk
    obtain ⟨t, ht, hte⟩ := Finset.exists_mem_eq_sup
      ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun (s : Finset (Fin n)) => StrictMonoOn σ (s : Set (Fin n))))
      ⟨∅, by simp [StrictMonoOn]⟩ Finset.card
    have hk' : k ≤ t.card := by rw [← hte]; convert hk
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hk'
    have htm : StrictMonoOn σ (t : Set (Fin n)) := by simpa using ht
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨s, ⟨Finset.subset_univ _, hc⟩, htm.mono (by exact_mod_cast hs)⟩
  calc _ ≤ Nat.factorial k * ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          StrictMonoOn σ (s : Set (Fin n)))).card :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), Nat.factorial k *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          StrictMonoOn σ (s : Set (Fin n)))).card := Finset.mul_sum _ _ _
    _ ≤ ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), Nat.factorial n := by
        apply Finset.sum_le_sum
        intro s hs
        rw [← (Finset.mem_powersetCard.1 hs).2]
        exact count_one s _ (fun σ hσ => by simpa using hσ)
    _ = _ := by simp

open Classical in
noncomputable def L {n : ℕ} (r : Fin n → Fin n → Prop) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun s =>
    (∀ x ∈ s, ∀ y ∈ s, x < y → r x y) ∧ i ∈ s ∧ ∀ x ∈ s, x ≤ i)).sup Finset.card

lemma L_ex {n : ℕ} (r : Fin n → Fin n → Prop) (i : Fin n) : ∃ s : Finset (Fin n),
    ((∀ x ∈ s, ∀ y ∈ s, x < y → r x y) ∧ i ∈ s ∧ ∀ x ∈ s, x ≤ i) ∧ L r i = s.card := by
  classical
  obtain ⟨t, ht, hte⟩ := Finset.exists_mem_eq_sup
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun s =>
      (∀ x ∈ s, ∀ y ∈ s, x < y → r x y) ∧ i ∈ s ∧ ∀ x ∈ s, x ≤ i))
    ⟨{i}, by simp⟩ Finset.card
  refine ⟨t, (Finset.mem_filter.1 ht).2, ?_⟩
  rw [← hte]; unfold L; congr!

lemma L_lt {n : ℕ} (r : Fin n → Fin n → Prop) (htr : ∀ a b c, r a b → r b c → r a c)
    {i j : Fin n} (hij : i < j) (h : r i j) : L r i < L r j := by
  classical
  obtain ⟨s, ⟨h1, h2, h3⟩, h4⟩ := L_ex r i
  have hj : j ∉ s := fun hj => absurd (h3 j hj) (not_le.2 hij)
  have : (insert j s).card ≤ L r j := by
    unfold L
    apply Finset.le_sup (f := Finset.card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : ∀ x ∈ insert j s, x ≤ j := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (h3 x hx).trans hij.le
    refine ⟨?_, Finset.mem_insert_self _ _, hle⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with hxj | hxs
    · subst hxj
      exact absurd (hle y hy) (not_le.2 hxy)
    · rcases Finset.mem_insert.1 hy with hyj | hys
      · subst hyj
        rcases (h3 x hxs).eq_or_lt with hxi | hlt
        · rw [hxi]; exact h
        · exact htr _ _ _ (h1 x hxs i h2 hlt) h
      · exact h1 x hxs y hys hxy
  rw [Finset.card_insert_of_notMem hj] at this
  omega

lemma L_pos {n : ℕ} (r : Fin n → Fin n → Prop) (i : Fin n) : 1 ≤ L r i := by
  obtain ⟨s, ⟨_, h2, _⟩, h4⟩ := L_ex r i
  rw [h4]; exact Finset.card_pos.2 ⟨i, h2⟩

lemma es {n : ℕ} (σ : Equiv.Perm (Fin n)) : n ≤ lis σ * lds σ := by
  classical
  let r : Fin n → Fin n → Prop := fun x y => σ x < σ y
  let q : Fin n → Fin n → Prop := fun x y => σ y < σ x
  have hr : ∀ i, L r i ≤ lis σ := by
    intro i
    obtain ⟨s, ⟨h1, _, _⟩, h4⟩ := L_ex r i
    rw [h4]; unfold lis
    apply Finset.le_sup (f := Finset.card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun x hx y hy hxy => h1 x hx y hy hxy
  have hq : ∀ i, L q i ≤ lds σ := by
    intro i
    obtain ⟨s, ⟨h1, _, _⟩, h4⟩ := L_ex q i
    rw [h4]; unfold lds
    apply Finset.le_sup (f := Finset.card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun x hx y hy hxy => h1 x hx y hy hxy
  have key : ∀ i j, i < j → (L r i, L q i) ≠ (L r j, L q j) := by
    intro i j hij he
    rw [Prod.mk.injEq] at he
    rcases lt_or_gt_of_ne (fun h => hij.ne (σ.injective h)) with h | h
    · exact (L_lt r (fun a b c h1 h2 => lt_trans h1 h2) hij h).ne he.1
    · exact (L_lt q (fun a b c h1 h2 => lt_trans h2 h1) hij h).ne he.2
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.Icc 1 (lis σ) ×ˢ Finset.Icc 1 (lds σ)) (fun i => (L r i, L q i))
    (fun i _ => by simp [L_pos, hr, hq]) (by
      intro i _ j _ h
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (key i j h')
      · exact h'
      · exact absurd h.symm (key j i h'))
  simpa using this

lemma det_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.prod_univ_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i, A.transpose (σ i) i|
      = ∏ i, |A i (σ i)| := by
    intro σ
    rw [← Finset.abs_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Matrix.transpose_apply]
  simp_rw [this]
  rw [← Finset.sum_image (s := Finset.univ) (g := fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m))
    (f := fun p : Fin m → Fin m => ∏ i, |A i (p i)|) (fun a _ b _ h => Equiv.coe_fn_injective h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p _; simp
  · intro p _ _; exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)

lemma det_sub {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ) (M d : ℝ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hP : RowSumBounded P M) (hQ : RowSumBounded Q M) (hPQ : RowSumBounded (P - Q) d) :
    |P.det - Q.det| ≤ m * M ^ (m - 1) * d := by
  let f : MultilinearMap ℝ (fun _ : Fin m => PiLp 1 (fun _ : Fin m => ℝ)) ℝ :=
    (Matrix.detRowAlternating (n := Fin m) (R := ℝ)).toMultilinearMap.compLinearMap
      (fun _ => (WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).toLinearMap)
  let e : Matrix (Fin m) (Fin m) ℝ → (Fin m → PiLp 1 (fun _ : Fin m => ℝ)) :=
    fun A i => WithLp.toLp 1 (A i)
  have hn : ∀ v : PiLp 1 (fun _ : Fin m => ℝ), ‖v‖ = ∑ j, |v j| := by
    intro v; simp [PiLp.norm_eq_of_L1]
  have hb : ∀ A B, 0 ≤ B → RowSumBounded A B → ‖e A‖ ≤ B := by
    intro A B hB h
    rw [pi_norm_le_iff_of_nonneg hB]
    intro i; rw [hn]; exact h i
  have H := f.norm_image_sub_le_of_bound (C := 1) zero_le_one (fun v => by
    rw [one_mul]; simp_rw [hn]; exact det_le (fun i j => v i j)) (e P) (e Q)
  have h1 : ‖e P - e Q‖ ≤ d := hb (P - Q) d hd hPQ
  have h2 : max ‖e P‖ ‖e Q‖ ≤ M := max_le (hb _ _ hM hP) (hb _ _ hM hQ)
  have h3 : |P.det - Q.det| ≤ 1 * (Fintype.card (Fin m)) * max ‖e P‖ ‖e Q‖ ^ (Fintype.card (Fin m) - 1) * ‖e P - e Q‖ := H
  rw [Fintype.card_fin, one_mul] at h3
  refine h3.trans ?_
  gcongr

section airy
variable {u u' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt u (u' x) x) (h2 : ∀ x, HasDerivAt u' (x * u x) x)
include h1 h2

lemma ksymm (x y : ℝ) : airyKernel u u' x y = airyKernel u u' y x := by
  unfold airyKernel
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), ← neg_sub y x, div_neg, ← neg_div]
    congr 1; ring

lemma kcont (x : ℝ) : Filter.Tendsto (fun y => airyKernel u u' x y) (nhds x)
        (nhds (airyKernel u u' x x)) := by
  have hg : HasDerivAt (fun y => u x * u' y - u' x * u y) (u x * (x * u x) - u' x * u' x) x :=
    ((h2 x).const_mul _).sub ((h1 x).const_mul _)
  have h := hg.tendsto_slope.neg
  change ContinuousAt (fun y => airyKernel u u' x y) x
  rw [continuousAt_iff_punctured_nhds]
  have e : airyKernel u u' x x = -(u x * (x * u x) - u' x * u' x) := by
    simp only [airyKernel, if_true]; ring
  rw [e]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : x ≠ y := Ne.symm hy
  rw [airyKernel, if_neg hy', slope_def_field, ← neg_sub y x, div_neg]
  congr 2; ring

lemma kderiv (x y s : ℝ) : HasDerivAt (fun s => airyKernel u u' (x + s) (y + s))
    (-(u (x + s) * u (y + s))) s := by
  have a1 := fun x : ℝ => (h1 (x + s)).comp_const_add x s
  have a2 := fun x : ℝ => (h2 (x + s)).comp_const_add x s
  by_cases h : x = y
  · subst h
    simp only [airyKernel, if_true]
    have := ((a2 x).pow 2).sub (((hasDerivAt_id s).const_add x).mul ((a1 x).pow 2))
    refine HasDerivAt.congr_deriv this ?_
    simp only [id, Pi.pow_apply]
    push_cast
    ring
  · simp only [airyKernel, add_left_inj, if_neg h, add_sub_add_right_eq_sub]
    have := (((a1 x).mul (a2 y)).sub ((a2 x).mul (a1 y))).div_const (x - y)
    refine HasDerivAt.congr_deriv this ?_
    have : x - y ≠ 0 := sub_ne_zero.2 h
    rw [div_eq_iff this]; ring

lemma kint (x y R : ℝ) : airyKernel u u' x y - airyKernel u u' (x + R) (y + R) =
          ∫ s in (0 : ℝ)..R, u (x + s) * u (y + s) := by
  have hc : Continuous u := continuous_iff_continuousAt.2 (fun x => (h1 x).continuousAt)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun s _ => kderiv h1 h2 x y s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_neg] at this
  simp only [add_zero] at this
  linarith

lemma kpsd (h0 : ∀ x y, Filter.Tendsto (fun R => airyKernel u u' (x + R) (y + R))
          Filter.atTop (nhds 0)) (m : ℕ) (xs c : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * airyKernel u u' (xs i) (xs j) := by
  have hc : Continuous u := continuous_iff_continuousAt.2 (fun x => (h1 x).continuousAt)
  have ht : Filter.Tendsto (fun R => ∑ i : Fin m, ∑ j : Fin m, c i * c j *
      (airyKernel u u' (xs i) (xs j) - airyKernel u u' (xs i + R) (xs j + R))) Filter.atTop
      (nhds (∑ i : Fin m, ∑ j : Fin m, c i * c j * (airyKernel u u' (xs i) (xs j) - 0))) :=
    tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ =>
      (tendsto_const_nhds.sub (h0 _ _)).const_mul _))
  simp only [sub_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [Filter.eventually_ge_atTop 0] with R hR
  have : ∑ i : Fin m, ∑ j : Fin m, c i * c j *
      (airyKernel u u' (xs i) (xs j) - airyKernel u u' (xs i + R) (xs j + R))
      = ∫ s in (0:ℝ)..R, (∑ i, c i * u (xs i + s)) ^ 2 := by
    simp_rw [kint h1 h2, ← intervalIntegral.integral_const_mul]
    have e : ∀ s, (∑ i, c i * u (xs i + s)) ^ 2
        = ∑ i, ∑ j, c i * c j * (u (xs i + s) * u (xs j + s)) := by
      intro s
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_finset_sum
      (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum
      (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [this]
  exact intervalIntegral.integral_nonneg hR (fun s _ => sq_nonneg _)

end airy
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_361376.main := by
  refine ⟨fun u u' h1 h2 => ⟨ksymm h1 h2, kcont h1 h2, kint h1 h2, ?_, kpsd h1 h2⟩, ?_,
    fun n σ => es σ, count⟩
  · intro x R hR
    have h := kint h1 h2 x x R
    have : 0 ≤ ∫ s in (0 : ℝ)..R, u (x + s) * u (x + s) :=
      intervalIntegral.integral_nonneg hR (fun s _ => mul_self_nonneg _)
    linarith
  · intro m A K M C hM hC hA hK hKA n hn
    have := det_sub (1 - K n) (1 - A) M (C * (n : ℝ) ^ (-(2 : ℝ) / 3)) hM (by positivity)
      (hK n) hA (by
        intro i
        have h := hKA n hn i
        refine le_trans (le_of_eq ?_) h
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← abs_neg]
        congr 1
        simp only [Matrix.sub_apply]; ring)
    rw [← mul_assoc] at this
    exact this
