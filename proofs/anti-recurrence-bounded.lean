import OMAStatements.S_anti_recurrence_bounded

theorem OMA.solution : type_of% @OMA.S_anti_recurrence_bounded.main := by
  intro k c hk hc A B hAB
  rcases hAB with ⟨hA0, hAstep, hBstep, hB0, hcomp, hrec⟩
  have hsum_eq : ∀ (n : ℕ) (f : ℕ → ℕ),
      OMA.S_anti_recurrence_bounded.sum n f = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih => rw [OMA.S_anti_recurrence_bounded.sum, ih, Finset.sum_range_succ]
  let τ : ℕ := OMA.S_anti_recurrence_bounded.sum k c
  let κ : ℕ := k * τ + 1
  let E : ℕ → ℤ := fun n => (A n : ℤ) - (κ : ℤ) * (n : ℤ)
  let g : ℕ → ℤ := fun m => ((k * τ : ℕ) : ℤ) * (B m : ℤ) - (κ : ℤ) * (m : ℤ)
  let M : ℕ := (k + 1) * κ
  have hA : StrictMono A := strictMono_nat_of_lt_succ hAstep
  have hB : StrictMono B := strictMono_nat_of_lt_succ hBstep
  have hA_ge : ∀ i, i ≤ A i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have := hAstep i
      omega
  have hB_ge : ∀ j, j ≤ B j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have := hBstep j
      omega
  have hτ_eq : τ = ∑ i ∈ Finset.range k, c i := hsum_eq k c
  have hτ_pos : 0 < τ := by
    have h0 : 0 < c 0 := hc 0 (by omega)
    have hle : c 0 ≤ ∑ i ∈ Finset.range k, c i :=
      Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  have hAB_ne : ∀ i j, 0 < i → 0 < j → A i ≠ B j := by
    intro i j hi hj heq
    have hpos : 0 < A i := by
      have := hA_ge i
      omega
    exact (hcomp (A i) hpos).mp ⟨i, hi, rfl⟩ ⟨j, hj, heq.symm⟩
  let F : ℕ → Finset ℕ := fun m => (Finset.Icc 1 (B m)).filter (fun i => A i < B m)
  let r : ℕ → ℕ := fun m => (F m).card
  have hmem_F : ∀ m i, i ∈ F m ↔ 0 < i ∧ A i < B m := by
    intro m i
    simp only [F, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi1, _⟩, hlt⟩
      exact ⟨by omega, hlt⟩
    · rintro ⟨hi, hlt⟩
      have := hA_ge i
      exact ⟨⟨by omega, by omega⟩, hlt⟩
  have h_count : ∀ m, B m = m + r m := by
    intro m
    let SB : Finset ℕ := (Finset.Icc 1 m).image B
    let SA : Finset ℕ := (F m).image A
    have hdisjS : Disjoint SB SA := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxB hxA
      rcases Finset.mem_image.mp hxB with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp hxA with ⟨i, hi, heq⟩
      rw [Finset.mem_Icc] at hj
      rw [hmem_F] at hi
      exact hAB_ne i j hi.1 (by omega) heq
    have hunion : Finset.Icc 1 (B m) = SB ∪ SA := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, hmem_F, SB, SA]
      constructor
      · rintro ⟨hx1, hxm⟩
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm' : m = 0 := by omega
          rw [hm', hB0] at hxm
          omega
        by_cases hBex : ∃ j, 0 < j ∧ B j = x
        · rcases hBex with ⟨j, hj, rfl⟩
          left
          have hjm : j ≤ m := hB.le_iff_le.mp hxm
          exact ⟨j, ⟨by omega, hjm⟩, rfl⟩
        · rcases (hcomp x (by omega)).mpr hBex with ⟨i, hi, rfl⟩
          right
          have hne := hAB_ne i m hi hm_pos
          exact ⟨i, ⟨hi, by omega⟩, rfl⟩
      · rintro (⟨j, ⟨hj1, hjm⟩, rfl⟩ | ⟨i, ⟨hi, hlt⟩, rfl⟩)
        · have hj := hB_ge j
          have hBm : B j ≤ B m := hB.monotone hjm
          omega
        · have hi' := hA_ge i
          omega
    have hcard_icc : (Finset.Icc 1 (B m)).card = B m := by simp
    have hcard_SB : SB.card = m := by
      simp [SB, Finset.card_image_of_injective _ hB.injective]
    have hcard_SA : SA.card = r m := by
      simp [SA, r, Finset.card_image_of_injective _ hA.injective]
    calc
      B m = (Finset.Icc 1 (B m)).card := hcard_icc.symm
      _ = (SB ∪ SA).card := by rw [hunion]
      _ = SB.card + SA.card := Finset.card_union_of_disjoint hdisjS
      _ = m + r m := by rw [hcard_SB, hcard_SA]
  have h_lt_A : ∀ m, 0 < m → B m < A (r m + 1) := by
    intro m hm
    by_contra hle
    push Not at hle
    have hlt : A (r m + 1) < B m := by
      have := hAB_ne (r m + 1) m (by omega) hm
      omega
    have hsub : Finset.Icc 1 (r m + 1) ⊆ F m := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [hmem_F]
      exact ⟨by omega, lt_of_le_of_lt (hA.monotone hi.2) hlt⟩
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hcard
    change r m + 1 + 1 - 1 ≤ r m at hcard
    omega
  have h_A_lt : ∀ m, 0 < m → A (r m) < B m := by
    intro m hm
    by_cases hr0 : r m = 0
    · rw [hr0, hA0]
      have := hB_ge m
      omega
    · by_contra hle
      push Not at hle
      have hsub : F m ⊆ Finset.Icc 1 (r m - 1) := by
        intro i hi
        rw [hmem_F] at hi
        rw [Finset.mem_Icc]
        have hlt : i < r m := hA.lt_iff_lt.mp (lt_of_lt_of_le hi.2 hle)
        omega
      have hcard := Finset.card_le_card hsub
      simp only [Nat.card_Icc] at hcard
      change r m ≤ r m - 1 + 1 - 1 at hcard
      omega
  have h_r_le : ∀ n i, i < k → r (n * k + i + 1) ≤ n := by
    intro n i hi
    let m := n * k + i + 1
    let i' : ℕ := if i = 0 then 1 else 0
    have hi'_lt : i' < k := by
      dsimp only [i']
      split_ifs <;> omega
    have hi_ne : i ≠ i' := by
      dsimp only [i']
      split_ifs <;> omega
    have hBm_lt : B m < A (n + 1) := by
      have hsub : ({i, i'} : Finset ℕ) ⊆ Finset.range k := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [Finset.mem_range]
        rcases ht with rfl | rfl <;> omega
      have hsum :
          ∑ j ∈ ({i, i'} : Finset ℕ), c j * B (n * k + j + 1) ≤
            ∑ j ∈ Finset.range k, c j * B (n * k + j + 1) :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_pair hi_ne, ← hsum_eq, ← hrec n] at hsum
      have hci : 0 < c i := hc i hi
      have hci' : 0 < c i' := hc i' hi'_lt
      have hBi' : 1 ≤ B (n * k + i' + 1) := by
        have := hB_ge (n * k + i' + 1)
        omega
      have h1 : B m ≤ c i * B m := Nat.le_mul_of_pos_left _ hci
      have h2 : 1 ≤ c i' * B (n * k + i' + 1) := Nat.mul_le_mul hci' hBi'
      dsimp only [m] at h1 ⊢
      omega
    have hsub : F m ⊆ Finset.Icc 1 n := by
      intro t ht
      rw [hmem_F] at ht
      rw [Finset.mem_Icc]
      have hlt : t < n + 1 := hA.lt_iff_lt.mp (lt_trans ht.2 hBm_lt)
      omega
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hcard
    change r m ≤ n + 1 - 1 at hcard
    dsimp only [m] at hcard
    omega
  have h_id : ∀ n,
      ((k * τ : ℕ) : ℤ) * E (n + 1) =
        (∑ i ∈ Finset.range k, (c i : ℤ) * g (n * k + i + 1)) +
          (κ : ℤ) * ((∑ i ∈ Finset.range k, (c i : ℤ) * ((i + 1 : ℕ) : ℤ)) - ((k * τ : ℕ) : ℤ)) := by
    intro n
    have hAn : (A (n + 1) : ℤ) = ∑ i ∈ Finset.range k, (c i : ℤ) * (B (n * k + i + 1) : ℤ) := by
      rw [hrec n, hsum_eq]
      push_cast
      rfl
    have hτz : (τ : ℤ) = ∑ i ∈ Finset.range k, (c i : ℤ) := by
      rw [hτ_eq]
      push_cast
      rfl
    have hcomb :
        (∑ i ∈ Finset.range k, (c i : ℤ) * g (n * k + i + 1)) +
            (κ : ℤ) * (∑ i ∈ Finset.range k, (c i : ℤ) * ((i + 1 : ℕ) : ℤ)) =
          ((k * τ : ℕ) : ℤ) * (A (n + 1) : ℤ) - (κ : ℤ) * (k : ℤ) * (n : ℤ) * (τ : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm :
          ∀ i ∈ Finset.range k,
            (c i : ℤ) * g (n * k + i + 1) + (κ : ℤ) * ((c i : ℤ) * ((i + 1 : ℕ) : ℤ)) =
              ((k * τ : ℕ) : ℤ) * ((c i : ℤ) * (B (n * k + i + 1) : ℤ)) -
                (κ : ℤ) * (k : ℤ) * (n : ℤ) * (c i : ℤ) := by
        intro i _
        dsimp only [g]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← hAn, ← hτz]
    have hlin :
        ((k * τ : ℕ) : ℤ) * E (n + 1) =
          (((k * τ : ℕ) : ℤ) * (A (n + 1) : ℤ) - (κ : ℤ) * (k : ℤ) * (n : ℤ) * (τ : ℤ)) -
            (κ : ℤ) * ((k * τ : ℕ) : ℤ) := by
      dsimp only [E]
      push_cast
      ring
    linarith
  have hmain : ∀ N, -(M : ℤ) ≤ E N ∧ E N ≤ (M : ℤ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      cases N with
      | zero =>
        have hM_nn : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
        dsimp only [E]
        rw [hA0]
        simp only [Nat.cast_zero, mul_zero, sub_self]
        exact ⟨by linarith, hM_nn⟩
      | succ n =>
        have hkt_pos : (0 : ℤ) < ((k * τ : ℕ) : ℤ) := by
          have : 0 < k * τ := Nat.mul_pos (by omega) hτ_pos
          exact_mod_cast this
        have hκ_eq : (κ : ℤ) = ((k * τ : ℕ) : ℤ) + 1 := by
          dsimp only [κ]
          push_cast
          rfl
        have hτz : (τ : ℤ) = ∑ i ∈ Finset.range k, (c i : ℤ) := by
          rw [hτ_eq]
          push_cast
          rfl
        have hτ_nn : (0 : ℤ) ≤ (τ : ℤ) := Nat.cast_nonneg τ
        have hκ_nn : (0 : ℤ) ≤ (κ : ℤ) := Nat.cast_nonneg κ
        have hM_nn : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
        have h_upper : E (n + 1) ≤ (M : ℤ) := by
          have hg_le : ∀ i ∈ Finset.range k, g (n * k + i + 1) ≤ (M : ℤ) := by
            intro i hi
            rw [Finset.mem_range] at hi
            let m := n * k + i + 1
            change g m ≤ (M : ℤ)
            have hrlt : r m < n + 1 := by
              have := h_r_le n i hi
              dsimp only [m]
              omega
            have hE_lo : -(M : ℤ) ≤ E (r m) := (ih (r m) hrlt).1
            have hAlt : (A (r m) : ℤ) < (B m : ℤ) := by
              exact_mod_cast h_A_lt m (by dsimp only [m]; omega)
            have hrm : (r m : ℤ) = (B m : ℤ) - (m : ℤ) := by
              have hc := h_count m
              omega
            have hlin : g m + E (r m) = (A (r m) : ℤ) - (B m : ℤ) := by
              dsimp only [g, E]
              rw [hrm, hκ_eq]
              ring
            linarith
          have hsum_g :
              ∑ i ∈ Finset.range k, (c i : ℤ) * g (n * k + i + 1) ≤ (τ : ℤ) * (M : ℤ) := by
            calc
              ∑ i ∈ Finset.range k, (c i : ℤ) * g (n * k + i + 1)
                  ≤ ∑ i ∈ Finset.range k, (c i : ℤ) * (M : ℤ) :=
                Finset.sum_le_sum fun i hi =>
                  mul_le_mul_of_nonneg_left (hg_le i hi) (Nat.cast_nonneg _)
              _ = (∑ i ∈ Finset.range k, (c i : ℤ)) * (M : ℤ) := by rw [← Finset.sum_mul]
              _ = (τ : ℤ) * (M : ℤ) := by rw [← hτz]
          have hsum_i :
              ∑ i ∈ Finset.range k, (c i : ℤ) * ((i + 1 : ℕ) : ℤ) ≤ ((k * τ : ℕ) : ℤ) := by
            calc
              ∑ i ∈ Finset.range k, (c i : ℤ) * ((i + 1 : ℕ) : ℤ)
                  ≤ ∑ i ∈ Finset.range k, (c i : ℤ) * (k : ℤ) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [Finset.mem_range] at hi
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show i + 1 ≤ k by omega))
                  (Nat.cast_nonneg _)
              _ = (∑ i ∈ Finset.range k, (c i : ℤ)) * (k : ℤ) := by rw [← Finset.sum_mul]
              _ = ((k * τ : ℕ) : ℤ) := by rw [← hτz]; push_cast; ring
          have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast (show 1 ≤ k by omega)
          have hτM : (τ : ℤ) * (M : ℤ) ≤ ((k * τ : ℕ) : ℤ) * (M : ℤ) := by
            have h1' : 1 * (τ : ℤ) ≤ (k : ℤ) * (τ : ℤ) := mul_le_mul_of_nonneg_right hk1 hτ_nn
            have h2' := mul_le_mul_of_nonneg_right h1' hM_nn
            have hcast : ((k * τ : ℕ) : ℤ) = (k : ℤ) * (τ : ℤ) := by push_cast; rfl
            rw [hcast]
            linarith
          have h2 : ((k * τ : ℕ) : ℤ) * E (n + 1) ≤ ((k * τ : ℕ) : ℤ) * (M : ℤ) := by
            rw [h_id n]
            have hneg : (κ : ℤ) * ((∑ i ∈ Finset.range k, (c i : ℤ) * ((i + 1 : ℕ) : ℤ)) -
                ((k * τ : ℕ) : ℤ)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hκ_nn (by linarith)
            linarith
          exact le_of_mul_le_mul_left h2 hkt_pos
        have h_lower : -(M : ℤ) ≤ E (n + 1) := by
          by_cases hEn : 0 ≤ E (n + 1)
          · linarith
          · have hEle : ∀ t ≤ n + 1, E t ≤ (M : ℤ) := by
              intro t ht
              rcases lt_or_eq_of_le ht with hlt | rfl
              · exact (ih t hlt).2
              · linarith
            have hg_ge : ∀ i ∈ Finset.range k, -((κ : ℤ) + (M : ℤ)) ≤ g (n * k + i + 1) := by
              intro i hi
              rw [Finset.mem_range] at hi
              let m := n * k + i + 1
              change -((κ : ℤ) + (M : ℤ)) ≤ g m
              have hrle : r m + 1 ≤ n + 1 := by
                have := h_r_le n i hi
                dsimp only [m]
                omega
              have hE_hi : E (r m + 1) ≤ (M : ℤ) := hEle (r m + 1) hrle
              have hBlt : (B m : ℤ) < (A (r m + 1) : ℤ) := by
                exact_mod_cast h_lt_A m (by dsimp only [m]; omega)
              have hrm : ((r m + 1 : ℕ) : ℤ) = (B m : ℤ) - (m : ℤ) + 1 := by
                have hc := h_count m
                omega
              have hlin : g m + E (r m + 1) = (A (r m + 1) : ℤ) - (B m : ℤ) - (κ : ℤ) := by
                dsimp only [g, E]
                rw [hrm, hκ_eq]
                ring
              linarith
            have hsum_g :
                -(τ : ℤ) * ((κ : ℤ) + (M : ℤ)) ≤
                  ∑ i ∈ Finset.range k, (c i : ℤ) * g (n * k + i + 1) := by
              calc
                -(τ : ℤ) * ((κ : ℤ) + (M : ℤ))
                    = (∑ i ∈ Finset.range k, (c i : ℤ)) * (-((κ : ℤ) + (M : ℤ))) := by
                  rw [← hτz]; ring
                _ = ∑ i ∈ Finset.range k, (c i : ℤ) * (-((κ : ℤ) + (M : ℤ))) := by
                  rw [Finset.sum_mul]
                _ ≤ ∑ i ∈ Finset.range k, (c i : ℤ) * g (n * k + i + 1) :=
                  Finset.sum_le_sum fun i hi =>
                    mul_le_mul_of_nonneg_left (hg_ge i hi) (Nat.cast_nonneg _)
            have hsum_i : 0 ≤ ∑ i ∈ Finset.range k, (c i : ℤ) * ((i + 1 : ℕ) : ℤ) :=
              Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have hk2 : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
            have hM_def : (M : ℤ) = ((k : ℤ) + 1) * (κ : ℤ) := by
              dsimp only [M]
              push_cast
              ring
            have hbound : ((k : ℤ) + 1) * (κ : ℤ) + (M : ℤ) ≤ (k : ℤ) * (M : ℤ) := by
              have hkM : 2 * (M : ℤ) ≤ (k : ℤ) * (M : ℤ) := mul_le_mul_of_nonneg_right hk2 hM_nn
              linarith
            have hmul :
                (τ : ℤ) * (((k : ℤ) + 1) * (κ : ℤ) + (M : ℤ)) ≤ (τ : ℤ) * ((k : ℤ) * (M : ℤ)) :=
              mul_le_mul_of_nonneg_left hbound hτ_nn
            have h2 : ((k * τ : ℕ) : ℤ) * (-(M : ℤ)) ≤ ((k * τ : ℕ) : ℤ) * E (n + 1) := by
              rw [h_id n]
              have hpos_i :
                  0 ≤ (κ : ℤ) * (∑ i ∈ Finset.range k, (c i : ℤ) * ((i + 1 : ℕ) : ℤ)) :=
                mul_nonneg hκ_nn hsum_i
              have hcast : ((k * τ : ℕ) : ℤ) = (k : ℤ) * (τ : ℤ) := by push_cast; rfl
              have heq1 :
                  -(τ : ℤ) * ((κ : ℤ) + (M : ℤ)) - (κ : ℤ) * ((k : ℤ) * (τ : ℤ)) =
                    -((τ : ℤ) * (((k : ℤ) + 1) * (κ : ℤ) + (M : ℤ))) := by ring
              have heq2 : (k : ℤ) * (τ : ℤ) * (-(M : ℤ)) = -((τ : ℤ) * ((k : ℤ) * (M : ℤ))) := by
                ring
              rw [hcast]
              linarith
            exact le_of_mul_le_mul_left h2 hkt_pos
        exact ⟨h_lower, h_upper⟩
  refine ⟨M, fun n => ?_⟩
  have hn := hmain n
  dsimp only [E, κ, τ] at hn
  omega
