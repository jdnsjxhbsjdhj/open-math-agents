import OMAStatements.S_anti_recurrence_automatic

private theorem anti_recurrence_props (k : ℕ) (c : ℕ → ℕ) (hk : 2 ≤ k)
    (hc : ∀ i < k, 0 < c i) (A B : ℕ → ℕ)
    (hAB : OMA.S_anti_recurrence_automatic.IsAnti k c A B) :
    let τ : ℕ := OMA.S_anti_recurrence_automatic.sum k c
    let κ : ℕ := k * τ + 1
    let M : ℕ := (k + 1) * κ
    (∀ n, -((M : ℤ)) ≤ (A n : ℤ) - (κ : ℤ) * (n : ℤ) ∧
      (A n : ℤ) - (κ : ℤ) * (n : ℤ) ≤ (M : ℤ)) ∧
    ∃ r : ℕ → ℕ,
      (∀ m, B m = m + r m) ∧
      (∀ m, 0 < m → A (r m) < B m) ∧
      (∀ m, 0 < m → B m < A (r m + 1)) := by
  rcases hAB with ⟨hA0, hAstep, hBstep, hB0, hcomp, hrec⟩
  have hsum_eq : ∀ (n : ℕ) (f : ℕ → ℕ),
      OMA.S_anti_recurrence_automatic.sum n f = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih => rw [OMA.S_anti_recurrence_automatic.sum, ih, Finset.sum_range_succ]
  let τ : ℕ := OMA.S_anti_recurrence_automatic.sum k c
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
  exact ⟨hmain, r, h_count, h_A_lt, h_lt_A⟩

theorem OMA.solution : type_of% @OMA.S_anti_recurrence_automatic.main := by
  intro k c hk hc A B hAB
  have hprops := anti_recurrence_props k c hk hc A B hAB
  dsimp only at hprops
  rcases hprops with ⟨hmain, r, h_count, h_A_lt, h_lt_A⟩
  rcases hAB with ⟨hA0, hAstep, _, _, _, hrec⟩
  have hsum_eq : ∀ (n : ℕ) (f : ℕ → ℕ),
      OMA.S_anti_recurrence_automatic.sum n f = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih => rw [OMA.S_anti_recurrence_automatic.sum, ih, Finset.sum_range_succ]
  let τ : ℕ := OMA.S_anti_recurrence_automatic.sum k c
  let κ : ℕ := k * τ + 1
  let M : ℕ := (k + 1) * κ
  let E : ℕ → ℤ := fun n => (A n : ℤ) - (κ : ℤ) * (n : ℤ)
  have hτ_eq : τ = ∑ i ∈ Finset.range k, c i := hsum_eq k c
  have hτ_ge2 : 2 ≤ τ := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range k := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_range]
      rcases ht with rfl | rfl <;> omega
    have hle : ∑ i ∈ ({0, 1} : Finset ℕ), c i ≤ ∑ i ∈ Finset.range k, c i :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)] at hle
    have h0 := hc 0 (by omega)
    have h1 := hc 1 (by omega)
    omega
  have hτ_pos : 0 < τ := by omega
  have hA_diff : ∀ s₁ s₂, s₁ ≤ s₂ → A s₁ + (s₂ - s₁) ≤ A s₂ := by
    intro s₁ s₂ hle
    induction s₂ with
    | zero =>
      have hs : s₁ = 0 := by omega
      subst hs
      simp
    | succ m ih =>
      by_cases h : s₁ ≤ m
      · have h1 := ih h
        have h2 := hAstep m
        omega
      · have heq : s₁ = m + 1 := by omega
        subst heq
        omega
  have h_unique_s : ∀ m s₁ s₂,
      A s₁ < m + s₁ → m + s₁ < A (s₁ + 1) →
      A s₂ < m + s₂ → m + s₂ < A (s₂ + 1) → s₁ = s₂ := by
    intro m s₁ s₂ h1l h1u h2l h2u
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hA_diff (s₁ + 1) s₂ (by omega)
      omega
    · have := hA_diff (s₂ + 1) s₁ (by omega)
      omega
  let D : ℕ := M + 2
  let L : ℕ := 2 * D + 6
  let BddInt : Type := Set.Icc (-(M : ℤ)) (M : ℤ)
  haveI : Finite BddInt := (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).to_subtype
  let BddWin : Type := Fin (2 * L + 1) → BddInt
  let W : ℕ → BddWin := fun m j => ⟨E (m - L + j.1), hmain _⟩
  let off : Fin τ → Fin (2 * L + 1) → ℕ := fun d j => (τ - 1) * L - 1 + d.1 + j.1
  let q0 : Fin τ → Fin (2 * L + 1) → ℕ := fun d j => off d j / τ
  let d' : Fin τ → Fin (2 * L + 1) → ℕ := fun d j => off d j % τ
  have hq0_lo : ∀ d j, D ≤ q0 d j := by
    intro d j
    dsimp only [q0, off]
    rw [Nat.le_div_iff_mul_le hτ_pos]
    have hmul : (τ - 1) * L = τ * L - L := by simpa using Nat.sub_mul τ 1 L
    have hL1 : L ≤ τ * L := Nat.le_mul_of_pos_left L hτ_pos
    have h1 : τ * D + 1 + L ≤ τ * L := by
      have hL : L = 2 * D + 6 := rfl
      have h2D : 2 * D ≤ τ * D := Nat.mul_le_mul_right D hτ_ge2
      have h12 : 12 ≤ 6 * τ := by omega
      have hcalc : τ * L = τ * (2 * D) + 6 * τ := by rw [hL]; ring
      have hcalc2 : τ * D + 1 + L = τ * D + 2 * D + 7 := by rw [hL]; ring
      have h3 : τ * D + τ * D = τ * (2 * D) := by ring
      omega
    have hcomm : D * τ = τ * D := Nat.mul_comm D τ
    omega
  have hq0_hi : ∀ d j, q0 d j + D + 1 ≤ 2 * L := by
    intro d j
    have hlt : q0 d j < 2 * L - D := by
      dsimp only [q0, off]
      rw [Nat.div_lt_iff_lt_mul hτ_pos]
      have hmul : (τ - 1) * L = τ * L - L := by simpa using Nat.sub_mul τ 1 L
      have hL1 : L ≤ τ * L := Nat.le_mul_of_pos_left L hτ_pos
      have hd_lt : d.1 < τ := d.2
      have hj_le : j.1 ≤ 2 * L := by omega
      have h2LD : D ≤ 2 * L := by omega
      have hmul2 : (2 * L - D) * τ = 2 * L * τ - D * τ := Nat.sub_mul (2 * L) D τ
      have hD_le : D * τ ≤ 2 * L * τ := Nat.mul_le_mul_right τ h2LD
      have hgap : τ * L + τ + L + D * τ < 2 * L * τ := by
        have hL : L = 2 * D + 6 := rfl
        have h2D : 2 * D ≤ D * τ := by
          have := Nat.mul_le_mul_left D hτ_ge2
          linarith
        have hcalc : 2 * L * τ = τ * L + 2 * (D * τ) + 6 * τ := by rw [hL]; ring
        have hcalc2 : τ * L + τ + L + D * τ = τ * L + D * τ + 2 * D + τ + 6 := by rw [hL]; ring
        omega
      omega
    omega
  let isGoodDelta (w : BddWin) (d : Fin τ) (j : Fin (2 * L + 1)) (i : Fin k)
      (t : Fin (2 * D + 1)) : Prop :=
    let idx1 : Fin (2 * L + 1) := ⟨q0 d j + t.1 - D, by
      have := hq0_lo d j; have := hq0_hi d j; omega⟩
    let idx2 : Fin (2 * L + 1) := ⟨q0 d j + t.1 - D + 1, by
      have := hq0_lo d j; have := hq0_hi d j; omega⟩
    ((k * τ : ℕ) : ℤ) * ((t.1 : ℤ) - (D : ℤ)) + (w idx1).1 < ((k * d' d j + i.1 + 1 : ℕ) : ℤ) ∧
    ((k * d' d j + i.1 + 1 : ℕ) : ℤ) ≤
      ((k * τ : ℕ) : ℤ) * ((t.1 : ℤ) - (D : ℤ) + 1) + (w idx2).1
  let pickDelta (w : BddWin) (d : Fin τ) (j : Fin (2 * L + 1)) (i : Fin k) : ℤ :=
    if h : ∃ t : Fin (2 * D + 1), isGoodDelta w d j i t then
      ((Classical.choose h).1 : ℤ) - (D : ℤ)
    else 0
  let stepVal (w : BddWin) (d : Fin τ) (j : Fin (2 * L + 1)) : ℤ :=
    (∑ i : Fin k, (c i.1 : ℤ) * (((k * d' d j + i.1 + 1 : ℕ) : ℤ) + pickDelta w d j i)) -
      (κ : ℤ) * ((d' d j + 1 : ℕ) : ℤ)
  let stepB (d : Fin τ) (w : BddWin) : BddWin :=
    fun j =>
      if h : -(M : ℤ) ≤ stepVal w d j ∧ stepVal w d j ≤ (M : ℤ) then
        ⟨stepVal w d j, h⟩
      else w j
  have h_pickDelta : ∀ (m : ℕ), L ≤ m → ∀ (d : Fin τ) (j : Fin (2 * L + 1)) (i : Fin k),
      let q := (m - L) + q0 d j
      let mi := (τ * q + d' d j) * k + i.1 + 1
      pickDelta (W m) d j i = (r mi : ℤ) - (q : ℤ) := by
    intro m hm d j i
    dsimp only
    let q : ℕ := (m - L) + q0 d j
    let mi : ℕ := (τ * q + d' d j) * k + i.1 + 1
    let s : ℕ := r mi
    change pickDelta (W m) d j i = (s : ℤ) - (q : ℤ)
    have hmi_pos : 0 < mi := by dsimp only [mi]; omega
    have hAs_lt_nat : A s < mi + s := by
      have h1 := h_A_lt mi hmi_pos
      have h2 := h_count mi
      dsimp only [s]
      omega
    have hlt_As1_nat : mi + s < A (s + 1) := by
      have h1 := h_lt_A mi hmi_pos
      have h2 := h_count mi
      dsimp only [s]
      omega
    have hAs_lt : (A s : ℤ) < (mi : ℤ) + (s : ℤ) := by exact_mod_cast hAs_lt_nat
    have hlt_As1 : (mi : ℤ) + (s : ℤ) < (A (s + 1) : ℤ) := by exact_mod_cast hlt_As1_nat
    have hmi_eq : (mi : ℤ) = ((k * τ : ℕ) : ℤ) * (q : ℤ) + ((k * d' d j + i.1 + 1 : ℕ) : ℤ) := by
      dsimp only [mi]
      push_cast
      ring
    have hκ_eq : (κ : ℤ) = ((k * τ : ℕ) : ℤ) + 1 := by
      dsimp only [κ]; push_cast; rfl
    have hA_eq : ∀ u : ℕ, (A u : ℤ) - (u : ℤ) = ((k * τ : ℕ) : ℤ) * (u : ℤ) + E u := by
      intro u
      dsimp only [E]
      rw [hκ_eq]
      ring
    have hlo_s : ((k * τ : ℕ) : ℤ) * ((s : ℤ) - (q : ℤ)) + E s <
        ((k * d' d j + i.1 + 1 : ℕ) : ℤ) := by
      have h1 := hA_eq s
      linarith
    have hhi_s : ((k * d' d j + i.1 + 1 : ℕ) : ℤ) ≤
        ((k * τ : ℕ) : ℤ) * ((s : ℤ) - (q : ℤ) + 1) + E (s + 1) := by
      have h1 := hA_eq (s + 1)
      rw [Nat.cast_add, Nat.cast_one] at h1
      have hmul_eq : ((k * τ : ℕ) : ℤ) * ((s : ℤ) - (q : ℤ) + 1) =
          ((k * τ : ℕ) : ℤ) * ((s : ℤ) + 1) - ((k * τ : ℕ) : ℤ) * (q : ℤ) := by ring
      linarith
    have hd'_lt : d' d j < τ := Nat.mod_lt _ hτ_pos
    have h_rhs_le : ((k * d' d j + i.1 + 1 : ℕ) : ℤ) ≤ ((k * τ : ℕ) : ℤ) := by
      have : k * d' d j + i.1 + 1 ≤ k * τ := by
        have hi_lt : i.1 < k := i.2
        have h1 : k * d' d j + k ≤ k * τ := by
          have : d' d j + 1 ≤ τ := by omega
          calc
            k * d' d j + k = k * (d' d j + 1) := by ring
            _ ≤ k * τ := Nat.mul_le_mul_left k this
        omega
      exact_mod_cast this
    have hkt_ge1 : (1 : ℤ) ≤ ((k * τ : ℕ) : ℤ) := by
      have : 1 ≤ k * τ := Nat.mul_pos (by omega) hτ_pos
      exact_mod_cast this
    have hEs := hmain s
    have hEs1 := hmain (s + 1)
    have hdelta_le : (s : ℤ) - (q : ℤ) ≤ (D : ℤ) := by
      by_contra hgt
      push Not at hgt
      have h1 : (M : ℤ) + 1 ≤ (s : ℤ) - (q : ℤ) - 1 := by
        have : (D : ℤ) = (M : ℤ) + 2 := by dsimp only [D]; push_cast; rfl
        omega
      have h2 : (M : ℤ) + 1 ≤ ((k * τ : ℕ) : ℤ) * ((s : ℤ) - (q : ℤ) - 1) := by
        calc
          (M : ℤ) + 1 = 1 * ((M : ℤ) + 1) := by ring
          _ ≤ ((k * τ : ℕ) : ℤ) * ((s : ℤ) - (q : ℤ) - 1) :=
            mul_le_mul hkt_ge1 h1 (by omega) (by omega)
      linarith
    have hdelta_ge : -(D : ℤ) ≤ (s : ℤ) - (q : ℤ) := by
      by_contra hlt
      push Not at hlt
      have h1 : (M : ℤ) + 1 ≤ -((s : ℤ) - (q : ℤ) + 1) := by
        have : (D : ℤ) = (M : ℤ) + 2 := by dsimp only [D]; push_cast; rfl
        omega
      have h2 : (M : ℤ) + 1 ≤ ((k * τ : ℕ) : ℤ) * (-((s : ℤ) - (q : ℤ) + 1)) := by
        calc
          (M : ℤ) + 1 = 1 * ((M : ℤ) + 1) := by ring
          _ ≤ ((k * τ : ℕ) : ℤ) * (-((s : ℤ) - (q : ℤ) + 1)) :=
            mul_le_mul hkt_ge1 h1 (by omega) (by omega)
      have hpos1 : (1 : ℤ) ≤ ((k * d' d j + i.1 + 1 : ℕ) : ℤ) := by omega
      linarith
    have hq_geD : D ≤ q := by
      have := hq0_lo d j
      dsimp only [q]
      omega
    have hex : ∃ t : Fin (2 * D + 1), isGoodDelta (W m) d j i t := by
      refine ⟨⟨s + D - q, by omega⟩, ?_⟩
      dsimp only [isGoodDelta, W]
      have hidx1 : m - L + (q0 d j + (s + D - q) - D) = s := by
        have := hq0_lo d j
        dsimp only [q] at *
        omega
      have hidx2 : m - L + (q0 d j + (s + D - q) - D + 1) = s + 1 := by omega
      have ht_eq : ((s + D - q : ℕ) : ℤ) - (D : ℤ) = (s : ℤ) - (q : ℤ) := by omega
      rw [hidx1, hidx2, ht_eq]
      exact ⟨hlo_s, hhi_s⟩
    dsimp only [pickDelta]
    rw [dif_pos hex]
    set t := Classical.choose hex
    have ht : isGoodDelta (W m) d j i t := Classical.choose_spec hex
    dsimp only [isGoodDelta, W] at ht
    set s' : ℕ := m - L + (q0 d j + t.1 - D)
    have hs'_eq : (s' : ℤ) - (q : ℤ) = (t.1 : ℤ) - (D : ℤ) := by
      have := hq0_lo d j
      dsimp only [s', q]
      omega
    have hs'1_eq : m - L + (q0 d j + t.1 - D + 1) = s' + 1 := by
      dsimp only [s']; omega
    rw [hs'1_eq] at ht
    have hAs'_lt : A s' < mi + s' := by
      have h1 := hA_eq s'
      have hmul_eq : ((k * τ : ℕ) : ℤ) * ((t.1 : ℤ) - (D : ℤ)) =
          ((k * τ : ℕ) : ℤ) * (s' : ℤ) - ((k * τ : ℕ) : ℤ) * (q : ℤ) := by
        rw [← hs'_eq]; ring
      have h2 : (A s' : ℤ) < (mi : ℤ) + (s' : ℤ) := by linarith [ht.1, h1, hmi_eq, hmul_eq]
      exact_mod_cast h2
    have hlt_As'1 : mi + s' < A (s' + 1) := by
      have h1 := hA_eq (s' + 1)
      rw [Nat.cast_add, Nat.cast_one] at h1
      have hmul_eq : ((k * τ : ℕ) : ℤ) * ((t.1 : ℤ) - (D : ℤ) + 1) =
          ((k * τ : ℕ) : ℤ) * ((s' : ℤ) + 1) - ((k * τ : ℕ) : ℤ) * (q : ℤ) := by
        rw [← hs'_eq]; ring
      have h2 : (mi : ℤ) + (s' : ℤ) < (A (s' + 1) : ℤ) := by linarith [ht.2, h1, hmi_eq, hmul_eq]
      exact_mod_cast h2
    have hs'_eq_s : s' = s := h_unique_s mi s' s hAs'_lt hlt_As'1 hAs_lt_nat hlt_As1_nat
    omega
  have h_stepB : ∀ (m : ℕ), L ≤ m → ∀ (d : Fin τ), stepB d (W m) = W (τ * m + d.1) := by
    intro m hm d
    funext j
    apply Subtype.ext
    have hval : stepVal (W m) d j = E (τ * m + d.1 - L + j.1) := by
      let q : ℕ := (m - L) + q0 d j
      have hu_eq : τ * m + d.1 - L + j.1 = τ * q + d' d j + 1 := by
        have hdiv : τ * q0 d j + d' d j = off d j := Nat.div_add_mod (off d j) τ
        have hmul : (τ - 1) * L = τ * L - L := by simpa using Nat.sub_mul τ 1 L
        have hL1 : L ≤ τ * L := Nat.le_mul_of_pos_left L hτ_pos
        have hL2 : 1 ≤ (τ - 1) * L := Nat.mul_pos (by omega) (by omega)
        have hτm : τ * L ≤ τ * m := Nat.mul_le_mul_left τ hm
        have hsub : τ * (m - L) = τ * m - τ * L := Nat.mul_sub τ m L
        have hq_mul : τ * q = τ * (m - L) + τ * q0 d j := Nat.mul_add τ (m - L) (q0 d j)
        dsimp only [off] at hdiv
        omega
      rw [hu_eq]
      dsimp only [E, stepVal]
      have hAn : (A (τ * q + d' d j + 1) : ℤ) =
          ∑ i : Fin k, (c i.1 : ℤ) * (B ((τ * q + d' d j) * k + i.1 + 1) : ℤ) := by
        rw [hrec (τ * q + d' d j), hsum_eq, ← Fin.sum_univ_eq_sum_range]
        push_cast
        rfl
      have hτz : (τ : ℤ) = ∑ i : Fin k, (c i.1 : ℤ) := by
        rw [hτ_eq, ← Fin.sum_univ_eq_sum_range]
        push_cast
        rfl
      rw [hAn]
      have hterm : ∀ i : Fin k,
          (c i.1 : ℤ) * (B ((τ * q + d' d j) * k + i.1 + 1) : ℤ) =
            (c i.1 : ℤ) * (((k * d' d j + i.1 + 1 : ℕ) : ℤ) + pickDelta (W m) d j i) +
              (c i.1 : ℤ) * ((κ : ℤ) * (q : ℤ)) := by
        intro i
        have hp := h_pickDelta m hm d j i
        change pickDelta (W m) d j i = (r ((τ * q + d' d j) * k + i.1 + 1) : ℤ) - (q : ℤ) at hp
        have hcnt := h_count ((τ * q + d' d j) * k + i.1 + 1)
        have hB_cast : (B ((τ * q + d' d j) * k + i.1 + 1) : ℤ) =
            (((τ * q + d' d j) * k + i.1 + 1 : ℕ) : ℤ) +
              (r ((τ * q + d' d j) * k + i.1 + 1) : ℤ) := by
          exact_mod_cast hcnt
        rw [hB_cast]
        have hκ_eq : (κ : ℤ) = (k : ℤ) * (τ : ℤ) + 1 := by dsimp only [κ]; push_cast; rfl
        rw [hp, hκ_eq]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_mul,
        ← hτz]
      push_cast
      ring
    dsimp only [stepB]
    have hbdd : -(M : ℤ) ≤ stepVal (W m) d j ∧ stepVal (W m) d j ≤ (M : ℤ) := by
      rw [hval]; exact hmain _
    rw [dif_pos hbdd]
    exact hval
  let iterB : ℕ → ℕ → BddWin → BddWin :=
    Nat.rec (fun _ w => w) (fun _ ih r0 w => stepB ⟨r0 % τ, Nat.mod_lt _ hτ_pos⟩ (ih (r0 / τ) w))
  have h_iterB : ∀ (e r0 m : ℕ), r0 < τ ^ e → L ≤ m → iterB e r0 (W m) = W (τ ^ e * m + r0) := by
    intro e
    induction e with
    | zero =>
      intro r0 m hr0 _
      have hr : r0 = 0 := by simpa using hr0
      subst hr
      simp [iterB]
    | succ e ih =>
      intro r0 m hr0 hm
      have hdiv_lt : r0 / τ < τ ^ e := by
        rw [Nat.div_lt_iff_lt_mul hτ_pos]
        simpa [Nat.pow_succ] using hr0
      have hm' : L ≤ τ ^ e * m + r0 / τ := by
        have hpow : 0 < τ ^ e := Nat.pos_of_ne_zero (by positivity)
        have hle1 : m ≤ τ ^ e * m := Nat.le_mul_of_pos_left m hpow
        exact le_trans hm (le_trans hle1 (Nat.le_add_right _ _))
      have hstep_eq : iterB (e + 1) r0 (W m) =
          stepB ⟨r0 % τ, Nat.mod_lt _ hτ_pos⟩ (iterB e (r0 / τ) (W m)) := rfl
      rw [hstep_eq, ih (r0 / τ) m hdiv_lt hm, h_stepB _ hm']
      congr 1
      have hdm : τ * (r0 / τ) + r0 % τ = r0 := Nat.div_add_mod r0 τ
      calc
        τ * (τ ^ e * m + r0 / τ) + r0 % τ = τ ^ e * τ * m + (τ * (r0 / τ) + r0 % τ) := by ring
        _ = τ ^ (e + 1) * m + r0 := by rw [Nat.pow_succ, hdm]
  let reconstruct : (Fin L → BddInt) × (BddWin → BddWin) → (ℕ → ℤ) :=
    fun p n =>
      if h : n < L then (p.1 ⟨n, h⟩).1
      else (p.2 (W n) ⟨L, by omega⟩).1
  have hsub :
      {v : ℕ → ℤ | ∃ e r0, r0 < (OMA.S_anti_recurrence_automatic.sum k c) ^ e ∧
        ∀ n, v n = (A ((OMA.S_anti_recurrence_automatic.sum k c) ^ e * n + r0) : ℤ) -
          (k * OMA.S_anti_recurrence_automatic.sum k c + 1) *
            ((OMA.S_anti_recurrence_automatic.sum k c) ^ e * n + r0)} ⊆
      Set.range reconstruct := by
    intro v hv
    rcases hv with ⟨e, r0, hr0, hv⟩
    refine ⟨(fun i : Fin L => ⟨E (τ ^ e * i.1 + r0), hmain _⟩, iterB e r0), ?_⟩
    funext n
    have hvn : v n = E (τ ^ e * n + r0) := by
      have h := hv n
      dsimp only [E, κ, τ] at h ⊢
      push_cast at h ⊢
      linarith
    rw [hvn]
    dsimp only [reconstruct]
    split_ifs with hn
    · rfl
    · have hm : L ≤ n := by omega
      rw [h_iterB e r0 n hr0 hm]
      dsimp only [W]
      have hleL : L ≤ τ ^ e * n + r0 := by
        have hpow : 0 < τ ^ e := Nat.pos_of_ne_zero (by positivity)
        have hle1 : n ≤ τ ^ e * n := Nat.le_mul_of_pos_left n hpow
        exact le_trans hm (le_trans hle1 (Nat.le_add_right _ _))
      congr 1
      exact Nat.sub_add_cancel hleL
  exact (Set.finite_range reconstruct).subset hsub
