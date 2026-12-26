import OMAReductions.R_oeis_a261725_R2_H2_R1

open OMA.S_oeis_a261725

private lemma exists_nonzero_digit : ∀ y : ℕ, 0 < y → ∃ k : ℕ, (y / 10 ^ k) % 10 ≠ 0 := by
  intro y hy
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h0 : y % 10 = 0
    · have hdiv_pos : 0 < y / 10 := by omega
      have hdiv_lt : y / 10 < y := Nat.div_lt_self hy (by decide)
      obtain ⟨k, hk⟩ := ih (y / 10) hdiv_lt hdiv_pos
      refine ⟨k + 1, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul]
    · exact ⟨0, by simpa using h0⟩

private lemma exists_smaller_neighbor (y : ℕ) (hy : 0 < y) :
    ∃ z < y, Adj y z := by
  obtain ⟨k, hk⟩ := exists_nonzero_digit y hy
  have hpow_pos : 0 < 10 ^ k := by positivity
  have hpow_le : 10 ^ k ≤ y := by
    by_contra hlt
    push Not at hlt
    have : y / 10 ^ k = 0 := Nat.div_eq_of_lt hlt
    rw [this] at hk
    exact hk rfl
  let z := y - 10 ^ k
  have hz_lt : z < y := by omega
  have hy_eq : y = z + 10 ^ k := by omega
  have hdiv : y / 10 ^ k = z / 10 ^ k + 1 := by
    rw [hy_eq, Nat.add_div_right _ hpow_pos]
  have hne9 : (z / 10 ^ k) % 10 ≠ 9 := by
    intro h9
    rw [hdiv] at hk
    omega
  exact ⟨z, hz_lt, k, Or.inr ⟨hy_eq, hne9⟩⟩

private lemma exists_child (y : ℕ) (hy : 0 < y) :
    ∃ x, x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z := by
  classical
  obtain ⟨z, hz_lt, hz_adj⟩ := exists_smaller_neighbor y hy
  have hex : ∃ w, Adj y w := ⟨z, hz_adj⟩
  exact ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hz_adj) hz_lt,
    Nat.find_spec hex, fun w hw => Nat.find_min' hex hw⟩

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R1.H1 := by
  classical
  intro B N ⟨A, h0A, hA⟩ C hBC u T ⟨hu_lt, hu_inj, hu_adj, hu_greedy⟩
  let child : ℕ → ℕ → Prop := fun x y => x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z
  -- Step 1: While u has not hit 0, every step goes to the unique smallest neighbor (parent).
  have descent : ∀ i ≤ T, (∀ j < i, u j ≠ 0) → ∀ r < i, child (u (r + 1)) (u r) := by
    intro i hi hne
    induction i with
    | zero => intro r hr; omega
    | succ i ih =>
      have hi_le : i ≤ T := Nat.le_of_succ_le hi
      have ih' := ih hi_le (fun j hj => hne j (Nat.lt_succ_of_lt hj))
      have hdec : ∀ d j, j + d ≤ i → u (j + d) ≤ u j := by
        intro d
        induction d with
        | zero => intro j _; exact le_rfl
        | succ d ihd =>
          intro j hjd
          have h1 : u (j + d + 1) ≤ u (j + d) := le_of_lt (ih' (j + d) (by omega)).1
          have h2 : u (j + d) ≤ u j := ihd j (by omega)
          exact le_trans (by simpa [Nat.add_assoc] using h1) h2
      have hui_pos : 0 < u i := Nat.pos_of_ne_zero (hne i (Nat.lt_succ_self i))
      obtain ⟨x, hx_lt, hx_adj, hx_min⟩ := exists_child (u i) hui_pos
      have hx_unvis : ∀ j ≤ i, u j ≠ x := by
        intro j hj heq
        have := hdec (i - j) j (by omega)
        rw [show j + (i - j) = i by omega] at this
        omega
      have hx_lt_C : x < C := lt_trans hx_lt (hu_lt i hi_le)
      obtain ⟨hi_lt_T, hstep_le⟩ := hu_greedy i hi_le x hx_lt_C hx_adj hx_unvis
      have hstep_ge : x ≤ u (i + 1) := hx_min (u (i + 1)) (hu_adj i hi_lt_T)
      have hstep_eq : u (i + 1) = x := le_antisymm hstep_le hstep_ge
      intro r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
      · exact ih' r hr'
      · exact hstep_eq ▸ ⟨hx_lt, hx_adj, hx_min⟩
  -- Step 2: u must visit 0 at some index ≤ T.
  have hex0 : ∃ i, i ≤ T ∧ u i = 0 := by
    by_contra hno
    push Not at hno
    have hdesc := descent T le_rfl (fun j hj => hno j (Nat.le_of_lt hj))
    have hdec : ∀ d j, j + d ≤ T → u (j + d) ≤ u j := by
      intro d
      induction d with
      | zero => intro j _; exact le_rfl
      | succ d ihd =>
        intro j hjd
        have h1 : u (j + d + 1) ≤ u (j + d) := le_of_lt (hdesc (j + d) (by omega)).1
        have h2 : u (j + d) ≤ u j := ihd j (by omega)
        exact le_trans (by simpa [Nat.add_assoc] using h1) h2
    have huT_pos : 0 < u T := Nat.pos_of_ne_zero (hno T le_rfl)
    obtain ⟨x, hx_lt, hx_adj, _⟩ := exists_child (u T) huT_pos
    have hx_unvis : ∀ j ≤ T, u j ≠ x := by
      intro j hj heq
      have := hdec (T - j) j (by omega)
      rw [show j + (T - j) = T by omega] at this
      omega
    obtain ⟨hT_lt_T, _⟩ := hu_greedy T le_rfl x (lt_trans hx_lt (hu_lt T le_rfl)) hx_adj hx_unvis
    omega
  let k0 := Nat.find hex0
  have hk0_le : k0 ≤ T := (Nat.find_spec hex0).1
  have hk0_eq : u k0 = 0 := (Nat.find_spec hex0).2
  have hk0_min : ∀ j < k0, u j ≠ 0 := by
    intro j hj heq
    exact Nat.find_min hex0 hj ⟨le_trans (Nat.le_of_lt hj) hk0_le, heq⟩
  -- Step 3: Let k ≤ k0 be the smallest index such that u k ∈ A.
  have hexA : ∃ k, k ≤ k0 ∧ u k ∈ A := ⟨k0, le_rfl, hk0_eq ▸ h0A⟩
  let k := Nat.find hexA
  have hk_le_k0 : k ≤ k0 := (Nat.find_spec hexA).1
  have hk_le_T : k ≤ T := le_trans hk_le_k0 hk0_le
  have hk_in_A : u k ∈ A := (Nat.find_spec hexA).2
  have hk_not_A : ∀ r < k, u r ∉ A := by
    intro r hr hmem
    exact Nat.find_min hexA hr ⟨le_trans (Nat.le_of_lt hr) hk_le_k0, hmem⟩
  have hchild_chain : ∀ r < k, child (u (r + 1)) (u r) :=
    descent k hk_le_T (fun j hj => hk0_min j (lt_of_lt_of_le hj hk_le_k0))
  -- Step 4: Take the certified greedy trail (f, b) starting from x := u k ∈ A.
  set x := u k
  obtain ⟨f, b, ⟨hf_lt, hf_inj, hf_adj, hf_greedy⟩, hf_0, hf_cov, hf_closed⟩ := hA x hk_in_A
  -- Helper: as long as f 0..j avoids {u r | r < k}, we have k + j ≤ T ∧ u (k + j) = f j.
  have follow : ∀ j, j ≤ b → (∀ i ≤ j, ∀ r < k, f i ≠ u r) →
      k + j ≤ T ∧ u (k + j) = f j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj_le havoid
      cases j with
      | zero => exact ⟨by simpa using hk_le_T, by simpa [hf_0, x]⟩
      | succ j =>
        have hj_lt_b : j < b := Nat.lt_of_succ_le hj_le
        have hprev : ∀ i ≤ j, k + i ≤ T ∧ u (k + i) = f i := fun i hi =>
          ih i (Nat.lt_succ_of_le hi) (le_trans hi (Nat.le_of_lt hj_lt_b))
            (fun i' hi' r hr => havoid i' (le_trans hi' (Nat.le_of_succ_le (Nat.succ_le_succ hi))) r hr)
        have hkj := hprev j le_rfl
        have hfj1_unvis : ∀ t ≤ k + j, u t ≠ f (j + 1) := by
          intro t ht heq
          by_cases htk : t < k
          · exact havoid (j + 1) le_rfl t htk heq.symm
          · have hsub_le : t - k ≤ j := by omega
            have hkt := (hprev (t - k) hsub_le).2
            rw [show k + (t - k) = t by omega] at hkt
            have := hf_inj (t - k) (by omega) (j + 1) hj_le (hkt.symm.trans heq)
            omega
        have hfj1_lt_C : f (j + 1) < C := lt_of_lt_of_le (hf_lt (j + 1) hj_le) hBC
        have hfj1_adj : Adj (u (k + j)) (f (j + 1)) := hkj.2.symm ▸ hf_adj j hj_lt_b
        obtain ⟨hkj_lt_T, hle⟩ := hu_greedy (k + j) hkj.1 (f (j + 1)) hfj1_lt_C hfj1_adj hfj1_unvis
        have hu_unvis : ∀ i ≤ j, f i ≠ u (k + j + 1) := by
          intro i hi heq
          have hki := hprev i hi
          have := hu_inj (k + i) (by omega) (k + j + 1) (by omega) (hki.2.trans heq)
          omega
        have hu_adj' : Adj (f j) (u (k + j + 1)) := hkj.2 ▸ hu_adj (k + j) hkj_lt_T
        have hge : f (j + 1) ≤ u (k + j + 1) := hf_greedy j hj_lt_b (u (k + j + 1)) hu_adj' hu_unvis
        exact ⟨by omega, le_antisymm hle hge⟩
  -- Step 5: Every value f j (j ≤ b) is visited by u at some index ≤ T.
  have all_visited : ∀ j ≤ b, ∃ t ≤ T, u t = f j := by
    by_cases hhit : ∃ j, j ≤ b ∧ ∃ r < k, f j = u r
    · let j0 := Nat.find hhit
      have hj0_le : j0 ≤ b := (Nat.find_spec hhit).1
      obtain ⟨r0, hr0_lt, hr0_eq⟩ := (Nat.find_spec hhit).2
      have hj0_min : ∀ i < j0, ∀ r < k, f i ≠ u r := by
        intro i hi r hr heq
        exact Nat.find_min hhit hi ⟨le_trans (Nat.le_of_lt hi) hj0_le, r, hr, heq⟩
      -- While descending from u r0 along the parent chain, f must follow it step by step.
      have desc_follow : ∀ d, r0 + d < k → j0 + d ≤ b → f (j0 + d) = u (r0 + d) := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro hr_lt hj_le
          cases d with
          | zero => simpa using hr0_eq
          | succ d =>
            have hprev : ∀ d' ≤ d, f (j0 + d') = u (r0 + d') := fun d' hd' =>
              ih d' (Nat.lt_succ_of_le hd') (by omega) (by omega)
            have hcur := hprev d le_rfl
            have hch : child (u (r0 + d + 1)) (u (r0 + d)) := hchild_chain (r0 + d) (by omega)
            have hunvis : ∀ i ≤ j0 + d, f i ≠ u (r0 + d + 1) := by
              intro i hi heq
              by_cases hij : i < j0
              · exact hj0_min i hij (r0 + d + 1) (by omega) heq
              · have hd'_le : i - j0 ≤ d := by omega
                have hfd := hprev (i - j0) hd'_le
                rw [show j0 + (i - j0) = i by omega] at hfd
                have := hu_inj (r0 + (i - j0)) (by omega) (r0 + d + 1) (by omega) (hfd.symm.trans heq)
                omega
            have hle : f (j0 + d + 1) ≤ u (r0 + d + 1) :=
              hf_greedy (j0 + d) (by omega) (u (r0 + d + 1)) (hcur.symm ▸ hch.2.1) hunvis
            have hge : u (r0 + d + 1) ≤ f (j0 + d + 1) :=
              hch.2.2 (f (j0 + d + 1)) (hcur ▸ hf_adj (j0 + d) (by omega))
            exact le_antisymm hle hge
      -- f cannot pass u (k - 1) before index b, else closure forces u (k - 1) ∈ A.
      have hb_le : b ≤ j0 + (k - 1 - r0) := by
        by_contra hgt
        push Not at hgt
        let d := k - 1 - r0
        have hd_lt_b : j0 + d < b := by omega
        have hr_eq : r0 + d = k - 1 := by omega
        have hfd : f (j0 + d) = u (k - 1) := by
          rw [desc_follow d (by omega) (Nat.le_of_lt hd_lt_b), hr_eq]
        have hch_x : child x (f (j0 + d)) := by
          rw [hfd]
          have := hchild_chain (k - 1) (by omega)
          rwa [show k - 1 + 1 = k by omega] at this
        have hmemA : f (j0 + d) ∈ A := hf_closed (j0 + d) hd_lt_b hch_x
        rw [hfd] at hmemA
        exact hk_not_A (k - 1) (by omega) hmemA
      intro j hj
      by_cases hij : j < j0
      · have hkj := follow j hj (fun i hi r hr => hj0_min i (lt_of_le_of_lt hi hij) r hr)
        exact ⟨k + j, hkj.1, hkj.2⟩
      · let d := j - j0
        have hjd : j0 + d = j := by omega
        have hrd_lt : r0 + d < k := by omega
        refine ⟨r0 + d, by omega, ?_⟩
        rw [← hjd]
        exact (desc_follow d hrd_lt (by omega)).symm
    · push Not at hhit
      intro j hj
      have hkj := follow j hj (fun i hi r hr => hhit i (le_trans hi hj) r hr)
      exact ⟨k + j, hkj.1, hkj.2⟩
  intro m hm
  obtain ⟨j, hj_le, hfj⟩ := hf_cov m hm
  obtain ⟨t, ht_le, htu⟩ := all_visited j hj_le
  exact ⟨t, ht_le, htu.trans hfj⟩
