import OMAReductions.R_Erdos1192_erdos_1192_R2

/-! A compactness and bounded-shift criterion for lifting additive basis order. -/

namespace OMA.R_Erdos1192_erdos_1192_R2_H2_R1

open Erdos1192 Filter Finset

/-- Even target order, with autoconvolutions of half-order counts.
The constants may depend on s but must be uniform across all depths J. -/
def H1 : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    (∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A (s + s - 1) n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A (s + s - 1) n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) →
    ∃ (D L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ J : ℕ, ∃ T : Finset ℕ,
      let M := fun m : ℕ ↦ ∑ i ∈ range (m + 1), f_r T s i * f_r T s (m - i)
      (∀ n, L ≤ n → n ≤ 2 ^ J → ∃ m, n ≤ m ∧ m ≤ n + D ∧ M m > 0) ∧
      (∀ j : ℕ, j ≤ J → L ≤ 2 ^ j →
        (∑ n ∈ range (2 ^ j + 1), (M n : ℝ) ^ 2) ≤ C * (2 : ℝ) ^ j)

/-- Odd target order, with crossconvolutions of adjacent-order counts.
The constants may depend on s but must be uniform across all depths J. -/
def H2 : Prop :=
  ∀ s : ℕ, 1 ≤ s →
    (∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A (s + s) n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A (s + s) n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) →
    ∃ (D L : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ J : ℕ, ∃ T : Finset ℕ,
      let M := fun m : ℕ ↦ ∑ i ∈ range (m + 1), f_r T s i * f_r T (s + 1) (m - i)
      (∀ n, L ≤ n → n ≤ 2 ^ J → ∃ m, n ≤ m ∧ m ≤ n + D ∧ M m > 0) ∧
      (∀ j : ℕ, j ≤ J → L ≤ 2 ^ j →
        (∑ n ∈ range (2 ^ j + 1), (M n : ℝ) ^ 2) ≤ C * (2 : ℝ) ^ j)

theorem reps_finite (A : Set ℕ) (k n : ℕ) :
    {v : Fin k → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n}.Finite := by
  apply (Set.finite_range (fun w : Fin k → Fin (n + 1) ↦ fun i ↦ (w i).val)).subset
  intro v hv
  have bound (i : Fin k) : v i ≤ n :=
    (single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq hv.2
  exact ⟨fun i ↦ ⟨v i, Nat.lt_succ_of_le (bound i)⟩, rfl⟩

theorem shifted_count (A : Set ℕ) (k n D : ℕ) :
    f_r {b | ∃ t : Fin (D + 1), b + t.val ∈ A} k n ≤
      ∑ d : Fin k → Fin (D + 1), f_r A k (n + ∑ i, (d i).val) := by
  classical
  let T := fun d : Fin k → Fin (D + 1) ↦
    {v : Fin k → ℕ | (∀ i, v i + (d i).val ∈ A) ∧ ∑ i, v i = n}
  have ht : {v : Fin k → ℕ | (∀ i, ∃ t : Fin (D + 1), v i + t.val ∈ A) ∧ ∑ i, v i = n} =
      ⋃ d, T d := by
    ext v
    constructor
    · rintro ⟨h, hs⟩
      choose d hd using h
      exact Set.mem_iUnion.mpr ⟨d, hd, hs⟩
    · intro h
      obtain ⟨d, hd, hs⟩ := Set.mem_iUnion.mp h
      exact ⟨fun i ↦ ⟨d i, hd i⟩, hs⟩
  unfold f_r
  simp only [Set.mem_ofPred_eq]
  rw [ht]
  refine (Set.ncard_iUnion_le_of_fintype T).trans (sum_le_sum ?_)
  intro d _
  refine Set.ncard_le_ncard_of_injOn (fun v i ↦ v i + (d i).val) ?_ ?_ (reps_finite A k _)
  · intro v hv
    exact ⟨hv.1, by rw [sum_add_distrib, hv.2]⟩
  · intro v _ w _ he
    exact funext fun i ↦ Nat.add_right_cancel (congrFun he i)

theorem shifted_energy (A : Set ℕ) (k x D : ℕ) :
    (∑ n ∈ range (x + 1),
        (f_r {b | ∃ t : Fin (D + 1), b + t.val ∈ A} k n : ℝ) ^ 2) ≤
      (Fintype.card (Fin k → Fin (D + 1)) : ℝ) ^ 2 *
        ∑ n ∈ range (x + k * D + 1), (f_r A k n : ℝ) ^ 2 := by
  classical
  let E := Fin k → Fin (D + 1)
  let s := fun d : E ↦ ∑ i, (d i).val
  let F := fun n : ℕ ↦ (f_r A k n : ℝ)
  have hrow (n : ℕ) :
      (f_r {b | ∃ t : Fin (D + 1), b + t.val ∈ A} k n : ℝ) ^ 2 ≤
        (Fintype.card E : ℝ) * ∑ d : E, F (n + s d) ^ 2 := by
    have hu : (f_r {b | ∃ t : Fin (D + 1), b + t.val ∈ A} k n : ℝ) ≤
        ∑ d : E, F (n + s d) := by
      unfold F s E
      exact_mod_cast shifted_count A k n D
    refine (pow_le_pow_left₀ (by positivity) hu 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset E) (fun _ ↦ (1 : ℝ))
      (fun d ↦ F (n + s d))
  have hcol (d : E) : (∑ n ∈ range (x + 1), F (n + s d) ^ 2) ≤
      ∑ n ∈ range (x + k * D + 1), F n ^ 2 := by
    have hd : s d ≤ k * D := by
      calc
        s d ≤ ∑ _i : Fin k, D := sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (d i).isLt
        _ = _ := by simp
    rw [← sum_image (f := fun n ↦ F n ^ 2) (g := fun n ↦ n + s d)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    rw [mem_range] at hm ⊢
    omega
  refine (sum_le_sum (fun n _ ↦ hrow n)).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [F, E] using sum_le_sum (s := univ) (fun d _ ↦ hcol d)

theorem shifted_cover (A : Set ℕ) (k n m D : ℕ)
    (hn : k * D < n) (hl : n ≤ m) (hu : m ≤ n + D) (hm : f_r A k m > 0) :
    0 < f_r {b | ∃ t : Fin (D + 1), b + t.val ∈ A} k n := by
  obtain ⟨v, hv, hs⟩ := (Set.ncard_pos (reps_finite A k m)).mp hm
  obtain ⟨j, hj⟩ : ∃ j, D ≤ v j := by
    by_contra! h
    have hsum : m ≤ k * D := by
      calc
        m = ∑ i, v i := hs.symm
        _ ≤ ∑ _i : Fin k, D := sum_le_sum fun i _ ↦ (h i).le
        _ = k * D := by simp
    omega
  let w := fun i ↦ v i - (if i = j then m - n else 0)
  have hw (i) : w i + (if i = j then m - n else 0) = v i := by
    apply Nat.sub_add_cancel
    split
    · subst i
      omega
    · omega
  refine (Set.ncard_pos (reps_finite _ k n)).mpr ⟨w, ?_, ?_⟩
  · intro i
    refine ⟨⟨if i = j then m - n else 0, by split <;> omega⟩, ?_⟩
    exact (hw i).symm ▸ hv i
  · have h := sum_congr (s₁ := univ) rfl fun i _ ↦ hw i
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ j), hs] at h
    omega

theorem local_count (A B : Set ℕ) (k n : ℕ)
    (h : ∀ i ≤ n, i ∈ A ↔ i ∈ B) : f_r A k n = f_r B k n := by
  unfold f_r
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  by_cases hs : ∑ i, v i = n
  · have bound (i : Fin k) : v i ≤ n :=
      (single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq hs
    exact and_congr (forall_congr' fun i ↦ h _ (bound i)) Iff.rfl
  · simp [hs]

theorem from_finite (k D L : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ N : ℕ, ∃ A : Finset ℕ,
      (∀ n, L ≤ n → n ≤ N → ∃ m, n ≤ m ∧ m ≤ n + D ∧ f_r A k m > 0) ∧
      (∀ x, L ≤ x → x ≤ N →
        (∑ n ∈ range (x + 1), (f_r A k n : ℝ) ^ 2) ≤ C * (x : ℝ))) :
    ∃ B : Set ℕ, (∀ᶠ n in atTop, f_r B k n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r B k n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  classical
  choose T hT he using h
  obtain ⟨g, hg⟩ := Finset.rado_selection (β := fun _ : ℕ ↦ Prop)
    (fun s i ↦ i ∈ T (s.sup id))
  let A := {i | g i}
  have agree (x : ℕ) : ∃ N, x ≤ N ∧ ∀ n ≤ x, f_r A k n = f_r (T N) k n := by
    obtain ⟨s, hs, ha⟩ := hg (range (x + 1))
    refine ⟨s.sup id, le_sup (f := id) (hs (mem_range.mpr (Nat.lt_succ_self x))), ?_⟩
    intro n hn
    apply local_count
    intro i hi
    exact Iff.of_eq (ha i (mem_range.mpr (by omega)))
  refine ⟨{b | ∃ t : Fin (D + 1), b + t.val ∈ A}, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop L, eventually_gt_atTop (k * D)] with n hn hd
    obtain ⟨N, hN, hf⟩ := agree (n + D)
    obtain ⟨m, hl, hu, hm⟩ := hT N n hn (by omega)
    rw [← hf m hu] at hm
    exact shifted_cover A k n m D hd hl hu hm
  · let R : ℝ := (Fintype.card (Fin k → Fin (D + 1)) : ℝ) ^ 2
    refine Asymptotics.IsBigO.of_bound (R * C * 2) ?_
    filter_upwards [eventually_ge_atTop L, eventually_ge_atTop (k * D)] with x hx hd
    obtain ⟨N, hN, hf⟩ := agree (x + k * D)
    have hb : (∑ n ∈ range (x + k * D + 1), (f_r A k n : ℝ) ^ 2) ≤
        C * ((x + k * D : ℕ) : ℝ) := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (he N _ (by omega) hN)
      intro n hn
      rw [hf n (Nat.le_of_lt_succ (mem_range.mp hn))]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
    rw [abs_of_nonneg (by positivity)]
    refine (shifted_energy A k x D).trans ?_
    calc
      _ ≤ R * (C * ((x + k * D : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ ≤ R * (C * ((x : ℝ) + x)) := by
        have heq : ((x + k * D : ℕ) : ℝ) ≤ (x : ℝ) + x := by exact_mod_cast Nat.add_le_add_left hd x
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heq hC) (sq_nonneg _)
      _ = _ := by ring

theorem convolution (A : Set ℕ) (a b n : ℕ) :
    f_r A (a + b) n = ∑ m ∈ range (n + 1), f_r A a m * f_r A b (n - m) := by
  classical
  let R := fun k m : ℕ ↦ {v : Fin k → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = m}
  let join := fun p : (Fin a → ℕ) × (Fin b → ℕ) ↦ Fin.append p.1 p.2
  let T := fun m : Fin (n + 1) ↦ join '' (R a m.val ×ˢ R b (n - m.val))
  have hjoin : Function.Injective join := by
    intro p q h
    exact Prod.ext (funext fun i ↦ by simpa [join] using congrFun h (Fin.castAdd b i))
      (funext fun i ↦ by simpa [join] using congrFun h (Fin.natAdd a i))
  have hfin (m) : (T m).Finite :=
    ((reps_finite A a m.val).prod (reps_finite A b (n - m.val))).image join
  have hc (m) : (T m).ncard = f_r A a m.val * f_r A b (n - m.val) := by
    unfold T
    rw [Set.InjOn.ncard_image hjoin.injOn, Set.ncard_prod]
    rfl
  have hu : R (a + b) n = ⋃ m, T m := by
    ext v
    constructor
    · rintro ⟨hv, hs⟩
      rw [Fin.sum_univ_add] at hs
      refine Set.mem_iUnion.mpr ⟨⟨∑ i, v (Fin.castAdd b i), by omega⟩,
        (fun i ↦ v (Fin.castAdd b i), fun i ↦ v (Fin.natAdd a i)), ?_,
        Fin.append_castAdd_natAdd⟩
      exact ⟨⟨fun _ ↦ hv _, rfl⟩, ⟨fun _ ↦ hv _, by dsimp; omega⟩⟩
    · intro hv
      obtain ⟨m, ⟨u, w⟩, ⟨⟨hu, hsu⟩, ⟨hw, hsw⟩⟩, rfl⟩ := Set.mem_iUnion.mp hv
      change (∀ i, Fin.append u w i ∈ A) ∧ ∑ i, Fin.append u w i = n
      constructor
      · intro i
        induction i using Fin.addCases with
        | left j => simpa using hu j
        | right j => simpa using hw j
      · rw [Fin.sum_univ_add]
        change ∑ i, u i = m.val at hsu
        change ∑ i, w i = n - m.val at hsw
        simp only [Fin.append_left, Fin.append_right, hsu, hsw]
        omega
  have hd : Pairwise (fun i j ↦ Disjoint (T i) (T j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro v ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    obtain rfl := hjoin he
    exact hij (Fin.ext (hp.1.2.symm.trans hq.1.2))
  change (R (a + b) n).ncard = _
  rw [hu, Set.ncard_iUnion_of_finite hfin hd, finsum_eq_sum_of_fintype]
  simp_rw [hc]
  exact Fin.sum_univ_eq_sum_range (fun m ↦ f_r A a m * f_r A b (n - m)) _

theorem from_dyadic (a b D L : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ J : ℕ, ∃ T : Finset ℕ,
      let M := fun m : ℕ ↦ ∑ i ∈ range (m + 1), f_r T a i * f_r T b (m - i)
      (∀ n, L ≤ n → n ≤ 2 ^ J → ∃ m, n ≤ m ∧ m ≤ n + D ∧ M m > 0) ∧
      (∀ j : ℕ, j ≤ J → L ≤ 2 ^ j →
        (∑ n ∈ range (2 ^ j + 1), (M n : ℝ) ^ 2) ≤ C * (2 : ℝ) ^ j)) :
    ∃ B : Set ℕ, (∀ᶠ n in atTop, f_r B (a + b) n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r B (a + b) n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  apply from_finite (a + b) D (L + 2) (C * 2) (by positivity)
  intro N
  obtain ⟨T, ht, he⟩ := h (Nat.clog 2 N)
  refine ⟨T, ?_, ?_⟩
  · intro n hn hnN
    obtain ⟨m, hl, hu, hm⟩ := ht n (by omega) (hnN.trans (Nat.le_pow_clog (by decide) N))
    exact ⟨m, hl, hu, by rw [convolution]; exact hm⟩
  · intro x hx hxN
    have hlo : x ≤ 2 ^ Nat.clog 2 x := Nat.le_pow_clog (by decide) x
    have hhi : 2 ^ Nat.clog 2 x ≤ 2 * x := by
      have hg : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) (by omega)
      have hp : 2 ^ (Nat.clog 2 x - 1) < x := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      calc
        _ = 2 * 2 ^ (Nat.clog 2 x - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hg]
        _ ≤ _ := Nat.mul_le_mul_left _ hp.le
    simp_rw [convolution]
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hlo))
      (fun _ _ _ ↦ sq_nonneg _)).trans ?_
    refine (he _ (Nat.clog_mono_right 2 hxN) (by omega)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) hC

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R2.H2 := by
  intro he ho r hr ha
  by_cases h : r % 2 = 0
  · have hpred : r = r / 2 + r / 2 := by omega
    have ht : r + 1 = r / 2 + (r / 2 + 1) := by omega
    rw [hpred] at ha
    rw [ht]
    obtain ⟨D, L, C, hC, H⟩ := ho (r / 2) (by omega) ha
    exact from_dyadic _ _ D L C hC H
  · let s := r / 2 + 1
    have hpred : r = s + s - 1 := by unfold s; omega
    have ht : r + 1 = s + s := by unfold s; omega
    rw [hpred] at ha
    rw [ht]
    obtain ⟨D, L, C, hC, H⟩ := he s (by unfold s; omega) ha
    exact from_dyadic _ _ D L C hC H

end OMA.R_Erdos1192_erdos_1192_R2_H2_R1

