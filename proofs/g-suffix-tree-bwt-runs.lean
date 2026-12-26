import OMAStatements.S_g_suffix_tree_bwt_runs

namespace OMA.S_g_suffix_tree_bwt_runs

private def cyclicSucc {n : ℕ} (p : Fin n) : Fin n :=
  ⟨(p.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩

private lemma cyclicPred_cyclicSucc {n : ℕ} (p : Fin n) :
    cyclicPred (cyclicSucc p) = p := by
  ext
  simp only [cyclicPred, cyclicSucc]
  have hsucc : p.val + 1 ≤ n := p.isLt
  rcases lt_or_eq_of_le hsucc with h | h
  · rw [Nat.mod_eq_of_lt h, show p.val + 1 + n - 1 = p.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  · rw [h, Nat.mod_self, show 0 + n - 1 = p.val by omega, Nat.mod_eq_of_lt p.isLt]

private lemma cyclicSucc_cyclicPred {n : ℕ} (p : Fin n) :
    cyclicSucc (cyclicPred p) = p := by
  ext
  simp only [cyclicSucc, cyclicPred]
  by_cases h : p.val = 0
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
    have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h, show 0 + n - 1 = n - 1 by omega, hmod,
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · have hp : p.val < n := p.isLt
    have hmod : (p.val - 1) % n = p.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show p.val + n - 1 = (p.val - 1) + n by omega, Nat.add_mod_right,
      hmod, show p.val - 1 + 1 = p.val by omega,
      Nat.mod_eq_of_lt hp]

private lemma cyclicPred_val_pos {n : ℕ} (p : Fin n) (hp : 0 < p.val) :
    cyclicPred p = ⟨p.val - 1, by have := p.isLt; omega⟩ := by
  ext
  simp only [cyclicPred]
  have hlt : p.val < n := p.isLt
  rw [show p.val + n - 1 = (p.val - 1) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private lemma cyclicShift_cyclicPred_zero {n : ℕ} (p : Fin n) :
    cyclicShift (cyclicPred p) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt⟩ = cyclicPred p := by
  ext
  simp only [cyclicShift, Nat.add_zero, Nat.mod_eq_of_lt (cyclicPred p).isLt]

private lemma cyclicShift_cyclicPred_succ {n : ℕ} (p j : Fin n) (hj : j.val + 1 < n) :
    cyclicShift (cyclicPred p) ⟨j.val + 1, hj⟩ = cyclicShift p j := by
  ext
  simp only [cyclicShift]
  have hsp : ((cyclicPred p).val + 1) % n = p.val :=
    congrArg Fin.val (cyclicSucc_cyclicPred p)
  rw [show (cyclicPred p).val + (j.val + 1) = ((cyclicPred p).val + 1) + j.val by omega,
    Nat.add_mod, hsp, Nat.mod_eq_of_lt j.isLt]

private lemma cyclicShift_last {n : ℕ} (p : Fin n) :
    cyclicShift p ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt) Nat.zero_lt_one⟩ =
      cyclicPred p := by
  ext
  simp only [cyclicShift, cyclicPred]
  congr 1
  have := p.isLt
  omega

private def lfInv {n : ℕ} (SA : Equiv.Perm (Fin n)) (k : Fin n) : Fin n :=
  SA.symm (cyclicSucc (SA k))

private lemma lf_lfInv {n : ℕ} (SA : Equiv.Perm (Fin n)) (k : Fin n) :
    lf SA (lfInv SA k) = k := by
  simp only [lf, lfInv, Equiv.apply_symm_apply, cyclicPred_cyclicSucc, Equiv.symm_apply_apply]

private lemma rotLt_irrefl {n : ℕ} {α : Type*} [LinearOrder α]
    (T : Fin n → α) (p : Fin n) : ¬ rotLt T p p := by
  rintro ⟨k, -, hk⟩
  exact lt_irrefl _ hk

private lemma rotLt_asym {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {p q : Fin n} (h1 : rotLt T p q) (h2 : rotLt T q p) : False := by
  rcases h1 with ⟨k1, h1eq, h1lt⟩
  rcases h2 with ⟨k2, h2eq, h2lt⟩
  rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
  · exact ne_of_lt h1lt (h2eq k1 hlt).symm
  · exact lt_asymm h1lt h2lt
  · exact ne_of_lt h2lt (h1eq k2 hgt).symm

private lemma rotLt_iff_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    (i j : Fin n) : rotLt T (SA i) (SA j) ↔ i < j := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exact (rotLt_irrefl T (SA i) h).elim
    · exact (rotLt_asym h (hSA j i hgt)).elim
  · exact hSA i j

private lemma rotLt_cyclicPred_of_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {p q : Fin n} (hlt : T (cyclicPred p) < T (cyclicPred q)) :
    rotLt T (cyclicPred p) (cyclicPred q) := by
  refine ⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt⟩, ?_, ?_⟩
  · intro j hj
    exact absurd hj (by change ¬ (j.val < 0); omega)
  · rw [cyclicShift_cyclicPred_zero, cyclicShift_cyclicPred_zero]
    exact hlt

private lemma rotLt_cyclicPred_of_eq {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {p q : Fin n}
    (heq : T (cyclicPred p) = T (cyclicPred q)) (hrot : rotLt T p q) :
    rotLt T (cyclicPred p) (cyclicPred q) := by
  rcases hrot with ⟨k, hkeq, hklt⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hk_lt : k.val + 1 < n := by
    by_contra hge
    have hk_eq : k = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
      Fin.ext (by change k.val = n - 1; have := k.isLt; omega)
    subst hk_eq
    rw [cyclicShift_last, cyclicShift_last] at hklt
    exact ne_of_lt hklt heq
  refine ⟨⟨k.val + 1, hk_lt⟩, ?_, ?_⟩
  · intro j hj
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      rw [hj_eq, cyclicShift_cyclicPred_zero, cyclicShift_cyclicPred_zero]
      exact heq
    · let j' : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hj'_lt : j'.val + 1 < n := by change j.val - 1 + 1 < n; have := j.isLt; omega
      have hj_eq : j = ⟨j'.val + 1, hj'_lt⟩ := by
        ext; change j.val = j.val - 1 + 1; omega
      have hj'k : j' < k := by
        change j.val - 1 < k.val
        have : j.val < k.val + 1 := hj
        omega
      rw [hj_eq, cyclicShift_cyclicPred_succ, cyclicShift_cyclicPred_succ]
      exact hkeq j' hj'k
  · rw [cyclicShift_cyclicPred_succ, cyclicShift_cyclicPred_succ]
    exact hklt

private lemma lf_lt_of_bwt_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    {i j : Fin n} (h : bwt T SA i < bwt T SA j) : lf SA i < lf SA j := by
  rw [← rotLt_iff_lt hSA]
  simp only [lf, Equiv.apply_symm_apply]
  exact rotLt_cyclicPred_of_lt h

private lemma lf_lt_of_bwt_eq {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    {i j : Fin n} (heq : bwt T SA i = bwt T SA j) (hij : i < j) : lf SA i < lf SA j := by
  rw [← rotLt_iff_lt hSA]
  simp only [lf, Equiv.apply_symm_apply]
  exact rotLt_cyclicPred_of_eq heq (hSA i j hij)

private lemma bwt_le_of_lf_le {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    {i j : Fin n} (h : lf SA i ≤ lf SA j) : bwt T SA i ≤ bwt T SA j :=
  le_of_not_gt fun hgt => not_lt_of_ge h (lf_lt_of_bwt_lt hSA hgt)

private lemma le_of_bwt_eq_of_lf_le {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    {i j : Fin n} (heq : bwt T SA i = bwt T SA j) (h : lf SA i ≤ lf SA j) : i ≤ j :=
  le_of_not_gt fun hgt => not_lt_of_ge h (lf_lt_of_bwt_eq hSA heq.symm hgt)

private lemma lt_of_bwt_eq_of_lf_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    {i j : Fin n} (heq : bwt T SA i = bwt T SA j) (h : lf SA i < lf SA j) : i < j := by
  refine lt_of_not_ge fun hge => ?_
  rcases eq_or_lt_of_le hge with rfl | hlt
  · exact lt_irrefl _ h
  · exact lt_asymm h (lf_lt_of_bwt_eq hSA heq.symm hlt)

private lemma unit_slope {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    (i : Fin n) (h : i.val + 1 < n)
    (hbwt : bwt T SA i = bwt T SA ⟨i.val + 1, h⟩) :
    (lf SA ⟨i.val + 1, h⟩).val = (lf SA i).val + 1 := by
  let i1 : Fin n := ⟨i.val + 1, h⟩
  have hlt : lf SA i < lf SA i1 :=
    lf_lt_of_bwt_eq hSA hbwt (by show i.val < i.val + 1; omega)
  have hle : (lf SA i).val + 1 ≤ (lf SA i1).val := hlt
  by_contra hne
  change (lf SA i1).val ≠ (lf SA i).val + 1 at hne
  have hgap : (lf SA i).val + 1 < (lf SA i1).val := by omega
  let m : Fin n := ⟨(lf SA i).val + 1, by have := (lf SA i1).isLt; omega⟩
  let j : Fin n := lfInv SA m
  have hj : lf SA j = m := lf_lfInv SA m
  have h1 : lf SA i < lf SA j := by rw [hj]; show (lf SA i).val < (lf SA i).val + 1; omega
  have h2 : lf SA j < lf SA i1 := by rw [hj]; exact hgap
  have hb1 : bwt T SA i ≤ bwt T SA j := bwt_le_of_lf_le hSA (le_of_lt h1)
  have hb2 : bwt T SA j ≤ bwt T SA i := by
    rw [hbwt]; exact bwt_le_of_lf_le hSA (le_of_lt h2)
  have hbj : bwt T SA i = bwt T SA j := le_antisymm hb1 hb2
  have hij : i < j := lt_of_bwt_eq_of_lf_lt hSA hbj h1
  have hji1 : j < i1 := lt_of_bwt_eq_of_lf_lt hSA (hbj.symm.trans hbwt) h2
  have : i.val < j.val := hij
  have : j.val < i.val + 1 := hji1
  omega

private lemma run_head_recovery {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    (i : Fin n) :
    ∃ s : Fin n,
      (s, lf SA s) ∈ lfRunTable T SA ∧ s ≤ i ∧
      (∀ t : Fin n, s < t → t ≤ i → isRunStart T SA t = false) ∧
      (lf SA i).val = (lf SA s).val + (i.val - s.val) := by
  suffices h : ∀ (k : ℕ) (hk : k < n),
      ∃ s : Fin n,
        (s, lf SA s) ∈ lfRunTable T SA ∧ s ≤ ⟨k, hk⟩ ∧
        (∀ t : Fin n, s < t → t ≤ ⟨k, hk⟩ → isRunStart T SA t = false) ∧
        (lf SA ⟨k, hk⟩).val = (lf SA s).val + (k - s.val) by
    exact h i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨⟨0, hk⟩, ?_, le_rfl, ?_, by simp⟩
    · exact Finset.mem_image.mpr
        ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isRunStart]⟩, rfl⟩
    · intro t h1 h2
      exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  | succ k ih =>
    intro hk1
    let i1 : Fin n := ⟨k + 1, hk1⟩
    cases hr : isRunStart T SA i1
    · have hk : k < n := by omega
      let i0 : Fin n := ⟨k, hk⟩
      have hbwt : bwt T SA i0 = bwt T SA i1 := by
        have hpos : 0 < i1.val := by simp [i1]
        have h1 : decide (bwt T SA i0 ≠ bwt T SA i1) = false := by
          simpa [isRunStart, hpos, i0, i1] using hr
        exact of_not_not (decide_eq_false_iff_not.mp h1)
      rcases ih hk with ⟨s, hs_mem, hs_le, hs_false, hs_lf⟩
      have hslope : (lf SA i1).val = (lf SA i0).val + 1 := unit_slope hSA i0 hk1 hbwt
      have hs_le1 : s ≤ i1 := le_trans hs_le (by show k ≤ k + 1; omega)
      refine ⟨s, hs_mem, hs_le1, ?_, ?_⟩
      · intro t hst hti1
        rcases eq_or_lt_of_le hti1 with rfl | hlt
        · exact hr
        · exact hs_false t hst (by show t.val ≤ k; have : t.val < k + 1 := hlt; omega)
      · have hs_val : s.val ≤ k := hs_le
        rw [hslope, hs_lf]
        omega
    · refine ⟨i1, ?_, le_rfl, ?_, by simp [i1]⟩
      · exact Finset.mem_image.mpr
          ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      · intro t h1 h2
        exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

private lemma phi_discontinuity_bound {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA) :
    (Finset.univ.filter (fun p : Fin n =>
      phi SA (cyclicPred p) ≠ cyclicPred (phi SA p))).card ≤ bwtRuns T SA := by
  have hsub :
      Finset.univ.filter (fun p : Fin n => phi SA (cyclicPred p) ≠ cyclicPred (phi SA p)) ⊆
      (Finset.univ.filter (fun i : Fin n => isRunStart T SA i = true)).image SA := by
    intro p hp
    have hne : phi SA (cyclicPred p) ≠ cyclicPred (phi SA p) := (Finset.mem_filter.mp hp).2
    let i : Fin n := SA.symm p
    have hSAi : SA i = p := Equiv.apply_symm_apply SA p
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hSAi⟩
    cases hr : isRunStart T SA i
    · exfalso
      have hpos : 0 < i.val := by
        by_contra h0
        have : isRunStart T SA i = true := by simp [isRunStart, h0]
        rw [this] at hr
        exact Bool.noConfusion hr
      let iPrev : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hiPrev_lt : iPrev.val + 1 < n := by change i.val - 1 + 1 < n; have := i.isLt; omega
      have hi_eq : i = ⟨iPrev.val + 1, hiPrev_lt⟩ := by
        ext; change i.val = i.val - 1 + 1; omega
      have hbwt : bwt T SA iPrev = bwt T SA ⟨iPrev.val + 1, hiPrev_lt⟩ := by
        have h1 : decide (bwt T SA iPrev ≠ bwt T SA i) = false := by
          simpa [isRunStart, hpos, iPrev] using hr
        rw [← hi_eq]
        exact of_not_not (decide_eq_false_iff_not.mp h1)
      have hslope : (lf SA i).val = (lf SA iPrev).val + 1 := by
        have h := unit_slope hSA iPrev hiPrev_lt hbwt
        rwa [← hi_eq] at h
      have hpred_lf : cyclicPred (lf SA i) = lf SA iPrev := by
        rw [cyclicPred_val_pos (lf SA i) (by omega)]
        ext; simp [hslope]
      have hpred_i : cyclicPred i = iPrev := cyclicPred_val_pos i hpos
      have heq : phi SA (cyclicPred p) = cyclicPred (phi SA p) := by
        calc phi SA (cyclicPred p)
            = phi SA (cyclicPred (SA i)) := by rw [hSAi]
          _ = phi SA (SA (lf SA i)) := by simp only [lf, Equiv.apply_symm_apply]
          _ = SA (cyclicPred (lf SA i)) := by simp only [phi, Equiv.symm_apply_apply]
          _ = SA (lf SA iPrev) := by rw [hpred_lf]
          _ = cyclicPred (SA iPrev) := by simp only [lf, Equiv.apply_symm_apply]
          _ = cyclicPred (SA (cyclicPred i)) := by rw [hpred_i]
          _ = cyclicPred (phi SA p) := by simp only [phi, i]
      exact hne heq
    · rfl
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma lcp_step {n : ℕ} {α : Type*} [LinearOrder α]
    {T : Fin n → α} {SA : Equiv.Perm (Fin n)} (hSA : IsSuffixArray T SA)
    (i : Fin n) (h : i.val + 1 < n)
    (hbwt : bwt T SA i = bwt T SA ⟨i.val + 1, h⟩) :
    lcp T (SA (lf SA i)) (SA (lf SA ⟨i.val + 1, h⟩)) =
      lcp T (SA i) (SA ⟨i.val + 1, h⟩) + 1 := by
  let i1 : Fin n := ⟨i.val + 1, h⟩
  let p : Fin n := SA i
  let q : Fin n := SA i1
  have hn : 0 < n := by omega
  let z : Fin n := ⟨0, hn⟩
  have hrot : rotLt T p q := hSA i i1 (by show i.val < i.val + 1; omega)
  rcases hrot with ⟨k0, -, hk0lt⟩
  let F_orig : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n =>
      ∀ j : Fin n, j ≤ k → T (cyclicShift p j) = T (cyclicShift q j))
  let F_new : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n =>
      ∀ j : Fin n, j ≤ k →
        T (cyclicShift (cyclicPred p) j) = T (cyclicShift (cyclicPred q) j))
  have hlt_n : ∀ k ∈ F_orig, k.val + 1 < n := by
    intro k hk
    have hkeq := (Finset.mem_filter.mp hk).2
    have hkk0 : k.val < k0.val := by
      by_contra hge
      have hle : k0 ≤ k := by change k0.val ≤ k.val; omega
      exact ne_of_lt hk0lt (hkeq k0 hle)
    have := k0.isLt
    omega
  let f : Fin n → Fin n := fun k => if hk : k.val + 1 < n then ⟨k.val + 1, hk⟩ else z
  have hF_eq : F_new = insert z (F_orig.image f) := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_image, F_new, F_orig, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hm
      by_cases hm0 : m = z
      · exact Or.inl hm0
      · right
        have hmpos : 0 < m.val := by
          by_contra h0
          exact hm0 (Fin.ext (by change m.val = 0; omega))
        let k : Fin n := ⟨m.val - 1, by have := m.isLt; omega⟩
        refine ⟨k, ?_, ?_⟩
        · intro j hj
          have hj1 : j.val + 1 < n := by
            have : j.val ≤ m.val - 1 := hj
            have := m.isLt
            omega
          let j1 : Fin n := ⟨j.val + 1, hj1⟩
          have hj1m : j1 ≤ m := by
            change j.val + 1 ≤ m.val
            have : j.val ≤ m.val - 1 := hj
            omega
          have hstep := hm j1 hj1m
          rwa [cyclicShift_cyclicPred_succ, cyclicShift_cyclicPred_succ] at hstep
        · have hk1 : k.val + 1 < n := by
            change m.val - 1 + 1 < n; have := m.isLt; omega
          simp only [f, hk1, ↓reduceDIte]
          ext; change m.val - 1 + 1 = m.val; omega
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · intro j hj
        have hjz : j = z := by
          ext; change j.val = 0; have : j.val ≤ 0 := hj; omega
        rw [hjz, cyclicShift_cyclicPred_zero, cyclicShift_cyclicPred_zero]
        exact hbwt
      · have hk1 : k.val + 1 < n := hlt_n k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
        simp only [f, hk1, ↓reduceDIte]
        intro j hj
        by_cases hj0 : j.val = 0
        · have hjz : j = z := Fin.ext hj0
          rw [hjz, cyclicShift_cyclicPred_zero, cyclicShift_cyclicPred_zero]
          exact hbwt
        · let j' : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
          have hj'_lt : j'.val + 1 < n := by change j.val - 1 + 1 < n; have := j.isLt; omega
          have hj_eq : j = ⟨j'.val + 1, hj'_lt⟩ := by
            ext; change j.val = j.val - 1 + 1; omega
          have hj'k : j' ≤ k := by
            change j.val - 1 ≤ k.val
            have : j.val ≤ k.val + 1 := hj
            omega
          rw [hj_eq, cyclicShift_cyclicPred_succ, cyclicShift_cyclicPred_succ]
          exact hk j' hj'k
  have hz_not_mem : z ∉ F_orig.image f := by
    rintro hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, hfk⟩
    have hk1 : k.val + 1 < n := hlt_n k hk
    have hval : (f k).val = z.val := congrArg Fin.val hfk
    simp only [f, hk1, ↓reduceDIte, z] at hval
    omega
  have hinj : Set.InjOn f (F_orig : Set (Fin n)) := by
    intro k1 hk1 k2 hk2 hEq
    have h1 : k1.val + 1 < n := hlt_n k1 hk1
    have h2 : k2.val + 1 < n := hlt_n k2 hk2
    have hval : (f k1).val = (f k2).val := congrArg Fin.val hEq
    simp only [f, h1, h2, ↓reduceDIte] at hval
    exact Fin.ext (by omega)
  simp only [lcp, lf, Equiv.apply_symm_apply]
  change F_new.card = F_orig.card + 1
  rw [hF_eq, Finset.card_insert_eq_ite, if_neg hz_not_mem, Finset.card_image_of_injOn hinj]

end OMA.S_g_suffix_tree_bwt_runs

theorem OMA.solution : type_of% @OMA.S_g_suffix_tree_bwt_runs.main := by
  intro n α _ T SA hSA
  open OMA.S_g_suffix_tree_bwt_runs in
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [lfRunTable, bwtRuns]
    exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
  · exact unit_slope hSA
  · exact run_head_recovery hSA
  · exact phi_discontinuity_bound hSA
  · exact lcp_step hSA
  · intro l u i₁ i₂ k c hl1 hu1 hl2 hu2 hc1 hc2 hk1 hk2
    let i := lfInv SA k
    have hlf : lf SA i = k := lf_lfInv SA k
    have hb1 : bwt T SA i₁ ≤ bwt T SA i := bwt_le_of_lf_le hSA (hlf.symm ▸ hk1)
    have hb2 : bwt T SA i ≤ bwt T SA i₂ := bwt_le_of_lf_le hSA (hlf.symm ▸ hk2)
    have hbi : bwt T SA i = c := le_antisymm (hc2 ▸ hb2) (hc1 ▸ hb1)
    exact ⟨i,
      le_trans hl1 (le_of_bwt_eq_of_lf_le hSA (hc1.trans hbi.symm) (hlf.symm ▸ hk1)),
      le_trans (le_of_bwt_eq_of_lf_le hSA (hbi.trans hc2.symm) (hlf.symm ▸ hk2)) hu2,
      hbi, hlf⟩
