import OMAReductions.R_oeis_a261725_R2_H2_R1_H3_R1

open OMA.S_oeis_a261725

namespace OMA_A261725_H3_R1_H2

private lemma adj_symm {x y : ℕ} (h : Adj x y) : Adj y x := by
  rcases h with ⟨k, h1 | h2⟩
  · exact ⟨k, Or.inr h1⟩
  · exact ⟨k, Or.inl h2⟩

private lemma adj_add_pow {d x : ℕ} (hx : x < 10 ^ d) : Adj x (10 ^ d + x) := by
  refine ⟨d, Or.inl ⟨by omega, ?_⟩⟩
  rw [Nat.div_eq_of_lt hx]
  omega

private lemma adj_sub_pow {d x : ℕ} (hx : x < 10 ^ d) : Adj (10 ^ d + x) x :=
  adj_symm (adj_add_pow hx)

private lemma add_pow_lt_of_digit_ne_nine {d x k : ℕ} (hx : x < 10 ^ d) (hk : k < d)
    (hne : (x / 10 ^ k) % 10 ≠ 9) : x + 10 ^ k < 10 ^ d := by
  have hd_pos : 0 < 10 ^ k := by positivity
  have h1 : 10 ^ (k + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by omega) hk
  have hq_lt : x / 10 ^ k + 1 ≤ 10 ^ (d - k) := by
    have hsplit : 10 ^ d = 10 ^ k * 10 ^ (d - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hx_q : x / 10 ^ k < 10 ^ (d - k) := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]
      rw [mul_comm, ← hsplit]; exact hx
    omega
  have hnot_dvd : ¬ 10 ∣ (x / 10 ^ k + 1) := by omega
  have hdiv_10 : 10 ∣ 10 ^ (d - k) := by
    have hdk : d - k = (d - k - 1) + 1 := by omega
    rw [hdk, Nat.pow_succ]
    exact dvd_mul_left 10 _
  have hlt_q : x / 10 ^ k + 1 < 10 ^ (d - k) := by
    rcases lt_or_eq_of_le hq_lt with hlt | heq
    · exact hlt
    · exfalso; exact hnot_dvd (heq ▸ hdiv_10)
  have hsplit : 10 ^ d = 10 ^ k * 10 ^ (d - k) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdm : x = 10 ^ k * (x / 10 ^ k) + x % 10 ^ k := (Nat.div_add_mod x (10 ^ k)).symm
  have hrem : x % 10 ^ k < 10 ^ k := Nat.mod_lt x hd_pos
  have hlhs : x + 10 ^ k = 10 ^ k * (x / 10 ^ k + 1) + x % 10 ^ k := by
    calc x + 10 ^ k = (10 ^ k * (x / 10 ^ k) + x % 10 ^ k) + 10 ^ k := by rw [← hdm]
      _ = 10 ^ k * (x / 10 ^ k + 1) + x % 10 ^ k := by ring
  calc x + 10 ^ k
      = 10 ^ k * (x / 10 ^ k + 1) + x % 10 ^ k := hlhs
    _ < 10 ^ k * (x / 10 ^ k + 1) + 10 ^ k := by omega
    _ = 10 ^ k * (x / 10 ^ k + 2) := by ring
    _ ≤ 10 ^ k * 10 ^ (d - k) := Nat.mul_le_mul_left _ (by omega)
    _ = 10 ^ d := hsplit.symm

private lemma digit_add_pow {d x k : ℕ} (hk : k < d) :
    ((10 ^ d + x) / 10 ^ k) % 10 = (x / 10 ^ k) % 10 := by
  have hd_pos : 0 < 10 ^ k := by positivity
  have hsplit : 10 ^ d = 10 ^ k * 10 ^ (d - k) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hsplit, Nat.mul_add_div hd_pos]
  have h10 : 10 ∣ 10 ^ (d - k) := by
    have hdk : d - k = (d - k - 1) + 1 := by omega
    rw [hdk, Nat.pow_succ]
    exact dvd_mul_left 10 _
  rcases h10 with ⟨q, hq⟩
  rw [hq]
  omega

private lemma adj_pow_lt_iff {d x y : ℕ} (hx : x < 10 ^ d) (hy : y < 10 ^ d) :
    Adj x (10 ^ d + y) ↔ y = x := by
  constructor
  · intro h
    rcases h with ⟨k, ⟨heq, hne⟩ | ⟨heq, _⟩⟩
    · rcases lt_trichotomy k d with hkd | rfl | hdk
      · have hlt := add_pow_lt_of_digit_ne_nine hx hkd hne
        omega
      · omega
      · have hbig : 10 ^ (d + 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) hdk
        have : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [Nat.pow_succ]; ring
        have hpos : 0 < 10 ^ d := by positivity
        omega
    · have hpos : 0 < 10 ^ k := by positivity
      omega
  · rintro rfl
    exact adj_add_pow hx

private lemma adj_pow_add_iff {d x y : ℕ} (hx : x < 10 ^ d) (hy : y < 10 ^ d) :
    Adj (10 ^ d + x) (10 ^ d + y) ↔ Adj x y := by
  constructor
  · rintro ⟨k, ⟨heq, hne⟩ | ⟨heq, hne⟩⟩
    · have hk : k < d := by
        by_contra hge
        have : 10 ^ d ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [digit_add_pow hk] at hne
      exact ⟨k, Or.inl ⟨by omega, hne⟩⟩
    · have hk : k < d := by
        by_contra hge
        have : 10 ^ d ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [digit_add_pow hk] at hne
      exact ⟨k, Or.inr ⟨by omega, hne⟩⟩
  · rintro ⟨k, ⟨heq, hne⟩ | ⟨heq, hne⟩⟩
    · have hk : k < d := by
        by_contra hge
        have : 10 ^ d ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      refine ⟨k, Or.inl ⟨by omega, ?_⟩⟩
      rw [digit_add_pow hk]; exact hne
    · have hk : k < d := by
        by_contra hge
        have : 10 ^ d ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      refine ⟨k, Or.inr ⟨by omega, ?_⟩⟩
      rw [digit_add_pow hk]; exact hne

private lemma exists_max_prefix (P : ℕ → Prop) (n : ℕ) (h0 : P 0) :
    ∃ L ≤ n, (∀ i ≤ L, P i) ∧ (L < n → ¬ P (L + 1)) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_, fun h => by omega⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact h0
  | succ n ih =>
    obtain ⟨L, hLn, hL_all, hL_stop⟩ := ih
    by_cases hLn' : L < n
    · exact ⟨L, by omega, hL_all, fun _ => hL_stop hLn'⟩
    · have hEq : L = n := by omega
      subst hEq
      by_cases hnext : P (L + 1)
      · exact ⟨L + 1, le_rfl, fun i hi => by
          rcases lt_or_eq_of_le hi with hlt | rfl
          · exact hL_all i (by omega)
          · exact hnext,
          fun h => by omega⟩
      · exact ⟨L, by omega, hL_all, fun _ => hnext⟩

end OMA_A261725_H3_R1_H2

theorem OMA.solution : OMA.R_oeis_a261725_R2_H2_R1_H3_R1.H2 := by
  intro d m hrec g M hg
  set B := 10 ^ d with hB_def
  obtain ⟨hg_lt, hg_inj, hg_adj, hg_max⟩ := hg
  -- Step 1: find k ∈ {0, 1} with k ≤ M, g k < B, and if k = 1 then g 0 = B + g 1.
  have hstart : ∃ k : ℕ, k ≤ 1 ∧ k ≤ M ∧ g k < B ∧ (k = 1 → g 0 = B + g 1) := by
    by_cases h0 : g 0 < B
    · exact ⟨0, by omega, Nat.zero_le M, h0, fun h => by omega⟩
    · have hg0_lt : g 0 < 2 * B := hg_lt 0 (Nat.zero_le M)
      set x := g 0 - B
      have hx_lt : x < B := by omega
      have hg0_eq : g 0 = B + x := by omega
      have hadj : Adj (g 0) x := by rw [hg0_eq]; exact OMA_A261725_H3_R1_H2.adj_sub_pow hx_lt
      have hne0 : ∀ j ≤ 0, g j ≠ x := by
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        omega
      obtain ⟨hM_pos, hg1_le⟩ := hg_max 0 (Nat.zero_le M) x (by omega) hadj hne0
      have hg1_lt : g 1 < B := by dsimp at hg1_le; omega
      have hg1_adj : Adj (B + x) (g 1) := by rw [← hg0_eq]; exact hg_adj 0 hM_pos
      have hg1_eq : g 1 = x :=
        ((OMA_A261725_H3_R1_H2.adj_pow_lt_iff hg1_lt hx_lt).mp (OMA_A261725_H3_R1_H2.adj_symm hg1_adj)).symm
      exact ⟨1, le_rfl, hM_pos, hg1_lt, fun _ => by rw [hg1_eq, hg0_eq]⟩
  obtain ⟨k, hk_le1, hk_leM, hgk_lt, hk_eq⟩ := hstart
  -- Step 2: let L be maximal such that k + L ≤ M and ∀ i ≤ L, g (k + i) < B.
  obtain ⟨L, hL_le, hL_all, hL_stop⟩ :=
    OMA_A261725_H3_R1_H2.exists_max_prefix (fun i => g (k + i) < B) (M - k) (by simpa using hgk_lt)
  set f : ℕ → ℕ := fun i => g (k + i)
  have hf_lt : ∀ i ≤ L, f i < B := hL_all
  have hL_M : k + L ≤ M := by omega
  have hf_scan :
      (∀ i ≤ L, f i < B) ∧
      (∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j) ∧
      (∀ i < L, Adj (f i) (f (i + 1))) ∧
      ∀ i ≤ L, ∀ y < B, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → i < L ∧ f (i + 1) ≤ y := by
    refine ⟨hf_lt, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      have := hg_inj (k + i) (by omega) (k + j) (by omega) hij
      omega
    · intro i hi
      exact hg_adj (k + i) (by omega)
    · intro i hi y hy hadj hfresh
      have hg_fresh : ∀ j ≤ k + i, g j ≠ y := by
        intro j hj
        by_cases hjk : j < k
        · have hk1 : k = 1 := by omega
          have hj0 : j = 0 := by omega
          subst hj0
          have := hk_eq hk1
          omega
        · have hsub : j = k + (j - k) := by omega
          rw [hsub]
          exact hfresh (j - k) (by omega)
      obtain ⟨hki_lt, hnext_le⟩ := hg_max (k + i) (by omega) y (by omega) hadj hg_fresh
      have hi_lt_L : i < L := by
        by_contra hge
        have hiL : i = L := by omega
        subst hiL
        have hLn : i < M - k := by omega
        have := hL_stop hLn
        change ¬ g (k + (i + 1)) < B at this
        have hidx : k + i + 1 = k + (i + 1) := by omega
        rw [hidx] at hnext_le
        omega
      refine ⟨hi_lt_L, ?_⟩
      simpa [f, Nat.add_assoc] using hnext_le
  by_cases hhit : ∃ j ≤ L, f j = m
  · obtain ⟨j, hj, hfj⟩ := hhit
    exact ⟨k + j, by omega, hfj⟩
  · -- Step 3: apply recover with R z := k = 1 ∧ z + B = g 0
    let R : ℕ → Prop := fun z => k = 1 ∧ z + B = g 0
    have hR : ∀ z, R z → z = f 0 := by
      intro z ⟨hk1, hzg⟩
      have := hk_eq hk1
      have hf0 : f 0 = g 1 := by simp [f, hk1]
      omega
    obtain ⟨u, v, T, U, hu, hu0, hu_hit, hv, hv0, hvU⟩ := hrec f L hf_scan hhit R hR
    obtain ⟨hu_lt, hu_notR, hu_inj, hu_adj, hu_max⟩ := hu
    obtain ⟨hv_lt, hv_notHit, hv_inj, hv_adj, hv_max⟩ := hv
    have h_notR_fL : ¬ R (f L) := by
      rw [← hu0]; exact hu_notR 0 (Nat.zero_le T)
    -- Forced lift: g (k + L + 1) = B + f L
    have hfresh_BfL : ∀ j ≤ k + L, g j ≠ B + f L := by
      intro j hj heq
      by_cases hjk : j < k
      · have hk1 : k = 1 := by omega
        have hj0 : j = 0 := by omega
        subst hj0
        exact h_notR_fL ⟨hk1, by omega⟩
      · have : f (j - k) < B := hf_lt (j - k) (by omega)
        have hsub : g j = f (j - k) := by simp [f]; congr 1; omega
        omega
    obtain ⟨hkL_lt, hstep_le⟩ :=
      hg_max (k + L) hL_M (B + f L) (by have := hf_lt L le_rfl; omega)
        (OMA_A261725_H3_R1_H2.adj_add_pow (hf_lt L le_rfl)) hfresh_BfL
    have hstep_ge : B ≤ g (k + L + 1) := by
      by_contra hlt
      have hLn : L < M - k := by omega
      have := hL_stop hLn
      have hidx : k + L + 1 = k + (L + 1) := by omega
      rw [hidx] at hlt
      exact this (Nat.lt_of_not_ge hlt)
    have hstep_eq : g (k + L + 1) = B + f L := by
      set y := g (k + L + 1) - B
      have hy_lt : y < B := by have := hf_lt L le_rfl; omega
      have hgy : g (k + L + 1) = B + y := by omega
      have hadj : Adj (f L) (B + y) := by rw [← hgy]; exact hg_adj (k + L) hkL_lt
      have hy_eq : y = f L := (OMA_A261725_H3_R1_H2.adj_pow_lt_iff (hf_lt L le_rfl) hy_lt).mp hadj
      omega
    -- Step 4: trace u in the upper box [B, 2B)
    have h_u_trace : ∀ i ≤ T, k + L + 1 + i ≤ M ∧ g (k + L + 1 + i) = B + u i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        cases i with
        | zero =>
          intro _
          exact ⟨hkL_lt, by simpa [hu0] using hstep_eq⟩
        | succ i =>
          intro hiT
          have ih_le : ∀ j ≤ i, k + L + 1 + j ≤ M ∧ g (k + L + 1 + j) = B + u j :=
            fun j hj => ih j (by omega) (by omega)
          obtain ⟨hpos_le, hpos_eq⟩ := ih_le i le_rfl
          have hi_lt_T : i < T := by omega
          have h_adj_u : Adj (B + u i) (B + u (i + 1)) :=
            (OMA_A261725_H3_R1_H2.adj_pow_add_iff (hu_lt i (by omega)) (hu_lt (i + 1) hiT)).mpr
              (hu_adj i hi_lt_T)
          have h_fresh_Bu : ∀ j ≤ k + L + 1 + i, g j ≠ B + u (i + 1) := by
            intro j hj heq
            by_cases hjk : j < k
            · have hk1 : k = 1 := by omega
              have hj0 : j = 0 := by omega
              subst hj0
              exact hu_notR (i + 1) hiT ⟨hk1, by omega⟩
            · by_cases hjl : j ≤ k + L
              · have : f (j - k) < B := hf_lt (j - k) (by omega)
                have hsub : g j = f (j - k) := by simp [f]; congr 1; omega
                omega
              · set i' := j - (k + L + 1)
                have hi'_le : i' ≤ i := by omega
                have hidx : j = k + L + 1 + i' := by omega
                rw [hidx, (ih_le i' hi'_le).2] at heq
                have : u i' = u (i + 1) := by omega
                have := hu_inj i' (by omega) (i + 1) hiT this
                omega
          have h_adj_g : Adj (g (k + L + 1 + i)) (B + u (i + 1)) := by
            rw [hpos_eq]; exact h_adj_u
          obtain ⟨hpos_lt, hnext_le⟩ :=
            hg_max (k + L + 1 + i) hpos_le (B + u (i + 1)) (by have := hu_lt (i + 1) hiT; omega)
              h_adj_g h_fresh_Bu
          refine ⟨hpos_lt, ?_⟩
          have hidx_s : k + L + 1 + (i + 1) = k + L + 1 + i + 1 := by omega
          rw [hidx_s]
          set z := g (k + L + 1 + i + 1)
          have hz_adj : Adj (B + u i) z := by
            rw [← hpos_eq]; exact hg_adj (k + L + 1 + i) hpos_lt
          by_cases hz_lt : z < B
          · have hz_eq : z = u i :=
              ((OMA_A261725_H3_R1_H2.adj_pow_lt_iff hz_lt (hu_lt i (by omega))).mp
                (OMA_A261725_H3_R1_H2.adj_symm hz_adj)).symm
            exfalso
            obtain ⟨j, hjL, hfj⟩ := hu_hit i hi_lt_T
            have heq_g : g (k + j) = z := by rw [hz_eq]; exact hfj
            have := hg_inj (k + j) (by omega) (k + L + 1 + i + 1) hpos_lt heq_g
            omega
          · set w := z - B
            have hw_lt : w < B := by have := hu_lt (i + 1) hiT; omega
            have hz_eq : z = B + w := by omega
            have hw_adj : Adj (u i) w := by
              rw [hz_eq] at hz_adj
              exact (OMA_A261725_H3_R1_H2.adj_pow_add_iff (hu_lt i (by omega)) hw_lt).mp hz_adj
            have hw_notR : ¬ R w := by
              intro ⟨hk1, hwg⟩
              have heq_g : g 0 = z := by omega
              have := hg_inj 0 (Nat.zero_le M) (k + L + 1 + i + 1) hpos_lt heq_g
              omega
            have hw_fresh : ∀ j ≤ i, u j ≠ w := by
              intro j hj heq_u
              have heq_g : g (k + L + 1 + j) = z := by
                rw [(ih_le j hj).2, heq_u, hz_eq]
              have := hg_inj (k + L + 1 + j) (by omega) (k + L + 1 + i + 1) hpos_lt heq_g
              omega
            have hu_le_w : u (i + 1) ≤ w := hu_max i hi_lt_T w hw_adj hw_notR hw_fresh
            omega
    -- Step 5: forced descent to u T = v 0
    obtain ⟨hT_le, hT_eq⟩ := h_u_trace T le_rfl
    have h_notHit_uT : ¬ (∃ j ≤ L, f j = u T) := by
      rw [← hv0]; exact hv_notHit 0 (Nat.zero_le U)
    have h_fresh_uT : ∀ j ≤ k + L + 1 + T, g j ≠ u T := by
      intro j hj heq
      by_cases hjk : j < k
      · have hk1 : k = 1 := by omega
        have hj0 : j = 0 := by omega
        subst hj0
        have := hk_eq hk1
        have := hu_lt T le_rfl
        omega
      · by_cases hjl : j ≤ k + L
        · exact h_notHit_uT ⟨j - k, by omega, by simpa [f, show k + (j - k) = j by omega] using heq⟩
        · set i' := j - (k + L + 1)
          have hi'_le : i' ≤ T := by omega
          have hidx : j = k + L + 1 + i' := by omega
          rw [hidx, (h_u_trace i' hi'_le).2] at heq
          have := hu_lt T le_rfl
          omega
    have h_adj_drop : Adj (g (k + L + 1 + T)) (u T) := by
      rw [hT_eq]; exact OMA_A261725_H3_R1_H2.adj_sub_pow (hu_lt T le_rfl)
    obtain ⟨hT_lt, hdrop_le⟩ :=
      hg_max (k + L + 1 + T) hT_le (u T) (by have := hu_lt T le_rfl; omega) h_adj_drop h_fresh_uT
    have hdrop_lt : g (k + L + 1 + T + 1) < B := by have := hu_lt T le_rfl; omega
    have hdrop_eq : g (k + L + 1 + T + 1) = v 0 := by
      have hadj : Adj (B + u T) (g (k + L + 1 + T + 1)) := by
        rw [← hT_eq]; exact hg_adj (k + L + 1 + T) hT_lt
      have heq := (OMA_A261725_H3_R1_H2.adj_pow_lt_iff hdrop_lt (hu_lt T le_rfl)).mp
        (OMA_A261725_H3_R1_H2.adj_symm hadj)
      rw [hv0]; exact heq.symm
    -- Step 6: trace v in the lower box [0, B)
    have h_v_trace : ∀ i ≤ U, k + L + 1 + T + 1 + i ≤ M ∧ g (k + L + 1 + T + 1 + i) = v i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        cases i with
        | zero =>
          intro _
          exact ⟨hT_lt, by simpa using hdrop_eq⟩
        | succ i =>
          intro hiU
          have ih_le : ∀ j ≤ i, k + L + 1 + T + 1 + j ≤ M ∧ g (k + L + 1 + T + 1 + j) = v j :=
            fun j hj => ih j (by omega) (by omega)
          obtain ⟨hpos_le, hpos_eq⟩ := ih_le i le_rfl
          have hi_lt_U : i < U := by omega
          have h_fresh_v : ∀ j ≤ k + L + 1 + T + 1 + i, g j ≠ v (i + 1) := by
            intro j hj heq
            by_cases hjk : j < k
            · have hk1 : k = 1 := by omega
              have hj0 : j = 0 := by omega
              subst hj0
              have := hk_eq hk1
              have := hv_lt (i + 1) hiU
              omega
            · by_cases hjl : j ≤ k + L
              · exact hv_notHit (i + 1) hiU
                  ⟨j - k, by omega, by simpa [f, show k + (j - k) = j by omega] using heq⟩
              · by_cases hju : j ≤ k + L + 1 + T
                · set i' := j - (k + L + 1)
                  have hidx : j = k + L + 1 + i' := by omega
                  rw [hidx, (h_u_trace i' (by omega)).2] at heq
                  have := hv_lt (i + 1) hiU
                  omega
                · set i' := j - (k + L + 1 + T + 1)
                  have hi'_le : i' ≤ i := by omega
                  have hidx : j = k + L + 1 + T + 1 + i' := by omega
                  rw [hidx, (ih_le i' hi'_le).2] at heq
                  have := hv_inj i' (by omega) (i + 1) hiU heq
                  omega
          have h_adj_g : Adj (g (k + L + 1 + T + 1 + i)) (v (i + 1)) := by
            rw [hpos_eq]; exact hv_adj i hi_lt_U
          obtain ⟨hpos_lt, hnext_le⟩ :=
            hg_max (k + L + 1 + T + 1 + i) hpos_le (v (i + 1)) (by have := hv_lt (i + 1) hiU; omega)
              h_adj_g h_fresh_v
          refine ⟨hpos_lt, ?_⟩
          have hidx_s : k + L + 1 + T + 1 + (i + 1) = k + L + 1 + T + 1 + i + 1 := by omega
          rw [hidx_s]
          set w := g (k + L + 1 + T + 1 + i + 1)
          have hw_adj : Adj (v i) w := by
            rw [← hpos_eq]; exact hg_adj (k + L + 1 + T + 1 + i) hpos_lt
          have hw_notHit : ¬ (∃ j ≤ L, f j = w) := by
            rintro ⟨j, hjL, hfj⟩
            have heq_g : g (k + j) = w := hfj
            have := hg_inj (k + j) (by omega) (k + L + 1 + T + 1 + i + 1) hpos_lt heq_g
            omega
          have hw_fresh : ∀ j ≤ i, v j ≠ w := by
            intro j hj heq_v
            have heq_g : g (k + L + 1 + T + 1 + j) = w := by
              rw [(ih_le j hj).2, heq_v]
            have := hg_inj (k + L + 1 + T + 1 + j) (by omega) (k + L + 1 + T + 1 + i + 1) hpos_lt heq_g
            omega
          have hv_le_w : v (i + 1) ≤ w := hv_max i hi_lt_U w hw_adj hw_notHit hw_fresh
          omega
    -- Step 7: conclude hit g M m at index k + L + 1 + T + 1 + U
    obtain ⟨hU_le, hU_eq⟩ := h_v_trace U le_rfl
    exact ⟨k + L + 1 + T + 1 + U, hU_le, by rw [hU_eq, hvU]⟩
