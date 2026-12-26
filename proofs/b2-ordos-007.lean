import OMAStatements.S_b2_ordos_007
import Mathlib

namespace OMA.S_b2_ordos_007

open scoped BigOperators

/-! ### Section 1: Basic Properties of `retainedVal` -/

private lemma retainedVal_nonneg {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (assign : Fin m → Option (Fin n)) (u : Fin n) :
    0 ≤ retainedVal w assign u := by
  classical
  unfold retainedVal
  exact Finset.le_max' _ 0 (by simp)

private lemma le_retainedVal_of_assign {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (assign : Fin m → Option (Fin n)) {u : Fin n} {v : Fin m}
    (h : assign v = some u) :
    w u v ≤ retainedVal w assign u := by
  classical
  unfold retainedVal
  refine Finset.le_max' _ (w u v) ?_
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  exact Or.inl ⟨v, h, rfl⟩

private lemma retainedVal_le_iff {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (assign : Fin m → Option (Fin n)) (u : Fin n) (B : ℝ) :
    retainedVal w assign u ≤ B ↔ (0 ≤ B ∧ ∀ v : Fin m, assign v = some u → w u v ≤ B) := by
  classical
  unfold retainedVal
  rw [Finset.max'_le_iff]
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun v hv => h (w u v) ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl ⟨v, hv, rfl⟩
  · rintro ⟨h0, hv⟩ x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with ⟨v, hassign, rfl⟩ | rfl
    · exact hv v hassign
    · exact h0

private lemma retainedVal_eq_of_le_and_mem {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (assign : Fin m → Option (Fin n)) (u : Fin n) (B : ℝ)
    (h0 : 0 ≤ B) (hle : ∀ v : Fin m, assign v = some u → w u v ≤ B)
    (hach : B = 0 ∨ ∃ v : Fin m, assign v = some u ∧ w u v = B) :
    retainedVal w assign u = B := by
  apply le_antisymm
  · exact (retainedVal_le_iff w assign u B).mpr ⟨h0, hle⟩
  · rcases hach with rfl | ⟨v, hv, hval⟩
    · exact retainedVal_nonneg w assign u
    · rw [← hval]; exact le_retainedVal_of_assign w assign hv

/-! ### Section 2: `1/2`-Competitive Deterministic Marginal-Gain Greedy Algorithm -/

private noncomputable def argmaxGain {n : ℕ} (wCol cur : Fin n → ℝ) : Option (Fin n) := by
  classical
  by_cases hn : n = 0
  · exact none
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let uStar := Classical.choose (Finset.exists_max_image Finset.univ (fun u => wCol u - cur u) hne)
    exact if 0 < wCol uStar - cur uStar then some uStar else none

private lemma argmaxGain_spec {n : ℕ} (wCol cur : Fin n → ℝ) :
    match argmaxGain wCol cur with
    | none => ∀ u : Fin n, wCol u - cur u ≤ 0
    | some uStar => 0 < wCol uStar - cur uStar ∧ ∀ u : Fin n, wCol u - cur u ≤ wCol uStar - cur uStar := by
  classical
  unfold argmaxGain
  by_cases hn : n = 0
  · simp only [hn, ↓reduceDIte]
    intro u
    exact absurd u.2 (by omega)
  · simp only [hn, ↓reduceDIte]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    set hEx := Finset.exists_max_image Finset.univ (fun u => wCol u - cur u) hne
    set uStar := Classical.choose hEx
    have huStar : ∀ u : Fin n, wCol u - cur u ≤ wCol uStar - cur uStar :=
      fun u => (Classical.choose_spec hEx).2 u (Finset.mem_univ u)
    split_ifs with hpos
    · exact ⟨hpos, huStar⟩
    · intro u
      have h1 := huStar u
      linarith

private noncomputable def greedyRun {n : ℕ} :
    (k : ℕ) → (Fin n → Fin k → ℝ) → (Fin n → ℝ) × Option (Fin n)
  | 0, _ => (fun _ => 0, none)
  | k + 1, p =>
    let prevCur := (greedyRun k (fun u s => p u ⟨s.1, by omega⟩)).1
    let wCol : Fin n → ℝ := fun u => p u ⟨k, by omega⟩
    let dec := argmaxGain wCol prevCur
    let nextCur : Fin n → ℝ :=
      match dec with
      | none => prevCur
      | some uStar => Function.update prevCur uStar (wCol uStar)
    (nextCur, dec)

private noncomputable def greedyAlg (n m : ℕ) : OnlineAlg n m where
  decide t p := (greedyRun (t.1 + 1) p).2

private def restrictPrefix {n m : ℕ} (w : Fin n → Fin m → ℝ) (k : ℕ) (hk : k ≤ m) :
    Fin n → Fin k → ℝ :=
  fun u s => w u ⟨s.1, by omega⟩

private lemma greedyRun_prefix_cur {n m : ℕ} (w : Fin n → Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let cur := (greedyRun k (restrictPrefix w k hk)).1
      (∀ u : Fin n, 0 ≤ cur u) ∧
      (∀ u : Fin n, ∀ v : Fin m, v.1 < k → runOnline (greedyAlg n m) w v = some u → w u v ≤ cur u) ∧
      (∀ u : Fin n, cur u = 0 ∨ ∃ v : Fin m, v.1 < k ∧ runOnline (greedyAlg n m) w v = some u ∧ w u v = cur u) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun _ => le_rfl, fun _ _ hv => absurd hv (Nat.not_lt_zero _), fun _ => Or.inl rfl⟩
  | succ k ih =>
    intro hk
    have hk_le : k ≤ m := by omega
    obtain ⟨hnonneg, hle, hach⟩ := ih hk_le
    set prevCur := (greedyRun k (restrictPrefix w k hk_le)).1
    set wCol : Fin n → ℝ := fun u => w u ⟨k, by omega⟩
    set dec := argmaxGain wCol prevCur
    have hcur_eq : (greedyRun (k + 1) (restrictPrefix w (k + 1) hk)).1 =
        match dec with
        | none => prevCur
        | some uStar => Function.update prevCur uStar (wCol uStar) := rfl
    have hdec_eq : runOnline (greedyAlg n m) w ⟨k, by omega⟩ = dec := rfl
    have hspec := argmaxGain_spec wCol prevCur
    cases hdec : dec with
    | none =>
      have hcur : (greedyRun (k + 1) (restrictPrefix w (k + 1) hk)).1 = prevCur := by
        rw [hcur_eq, hdec]
      rw [hcur]
      refine ⟨hnonneg, ?_, ?_⟩
      · intro u v hv hassign
        by_cases hvk : v.1 = k
        · have hv_eq : v = ⟨k, by omega⟩ := Fin.ext hvk
          rw [hv_eq, hdec_eq, hdec] at hassign
          exact absurd hassign (by simp)
        · exact hle u v (by omega) hassign
      · intro u
        rcases hach u with h0 | ⟨v, hv, h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr ⟨v, by omega, h1, h2⟩
    | some uStar =>
      have hspec' : 0 < wCol uStar - prevCur uStar ∧ ∀ u : Fin n, wCol u - prevCur u ≤ wCol uStar - prevCur uStar := by
        simpa [dec, hdec] using hspec
      have hcur : (greedyRun (k + 1) (restrictPrefix w (k + 1) hk)).1 =
          Function.update prevCur uStar (wCol uStar) := by
        rw [hcur_eq, hdec]
      rw [hcur]
      refine ⟨?_, ?_, ?_⟩
      · intro u
        by_cases hu : u = uStar
        · subst hu; simp only [Function.update_self]; linarith [hnonneg u, hspec'.1]
        · simp only [Function.update_of_ne hu]; exact hnonneg u
      · intro u v hv hassign
        by_cases hvk : v.1 = k
        · have hv_eq : v = ⟨k, by omega⟩ := Fin.ext hvk
          rw [hv_eq, hdec_eq, hdec] at hassign
          have hu : u = uStar := Option.some.inj hassign.symm
          subst hu
          simp only [Function.update_self, hv_eq, wCol, le_refl]
        · have hprev := hle u v (by omega) hassign
          by_cases hu : u = uStar
          · subst hu; simp only [Function.update_self]; linarith [hspec'.1]
          · simp only [Function.update_of_ne hu]; exact hprev
      · intro u
        by_cases hu : u = uStar
        · subst hu
          right
          refine ⟨⟨k, by omega⟩, Nat.lt_succ_self k, ?_, by simp [wCol]⟩
          rw [hdec_eq, hdec]
        · simp only [Function.update_of_ne hu]
          rcases hach u with h0 | ⟨v, hv, h1, h2⟩
          · exact Or.inl h0
          · exact Or.inr ⟨v, by omega, h1, h2⟩

private lemma greedy_half_competitive (n m : ℕ) :
    ∀ (w : Fin n → Fin m → ℝ), (∀ u v, 0 ≤ w u v) →
    ∀ (M : Fin m → Option (Fin n)), IsMatching M →
      matchingVal w M ≤ 2 * algVal w (runOnline (greedyAlg n m) w) := by
  intro w _ M hM
  let curAt : (k : ℕ) → k ≤ m → Fin n → ℝ :=
    fun k hk => (greedyRun k (restrictPrefix w k hk)).1
  let delta : Fin m → ℝ := fun v =>
    (∑ u : Fin n, curAt (v.1 + 1) (by omega) u) - (∑ u : Fin n, curAt v.1 (by omega) u)
  have hcur_mono : ∀ (k : ℕ) (hk : k + 1 ≤ m) (u : Fin n),
      curAt k (by omega) u ≤ curAt (k + 1) hk u := by
    intro k hk u
    set prevCur := curAt k (by omega)
    set wCol : Fin n → ℝ := fun x => w x ⟨k, by omega⟩
    have hspec := argmaxGain_spec wCol prevCur
    have hnext : curAt (k + 1) hk =
        match argmaxGain wCol prevCur with
        | none => prevCur
        | some uStar => Function.update prevCur uStar (wCol uStar) := rfl
    cases hdec : argmaxGain wCol prevCur with
    | none => rw [hnext, hdec]
    | some uStar =>
      rw [hdec] at hspec
      rw [hnext, hdec]
      by_cases hu : u = uStar
      · subst hu; simp only [Function.update_self]; linarith [hspec.1]
      · simp only [Function.update_of_ne hu]; exact le_rfl
  have hdelta_nonneg : ∀ v : Fin m, 0 ≤ delta v := by
    intro v
    simp only [delta, sub_nonneg]
    exact Finset.sum_le_sum fun u _ => hcur_mono v.1 (by omega) u
  have hstep_ineq : ∀ (v : Fin m) (u : Fin n),
      w u v ≤ delta v + curAt v.1 (by omega) u := by
    intro v u
    set prevCur := curAt v.1 (by omega)
    set wCol : Fin n → ℝ := fun x => w x v
    have hspec := argmaxGain_spec wCol prevCur
    have hnext : curAt (v.1 + 1) (by omega) =
        match argmaxGain wCol prevCur with
        | none => prevCur
        | some uStar => Function.update prevCur uStar (wCol uStar) := rfl
    cases hdec : argmaxGain wCol prevCur with
    | none =>
      rw [hdec] at hspec hnext
      have hdelta : delta v = 0 := by simp [delta, hnext, prevCur]
      rw [hdelta]
      linarith [hspec u]
    | some uStar =>
      rw [hdec] at hspec hnext
      have hdelta : delta v = wCol uStar - prevCur uStar := by
        simp only [delta, hnext]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uStar),
            ← Finset.add_sum_erase _ (fun x => prevCur x) (Finset.mem_univ uStar)]
        simp only [Function.update_self]
        have hrest : ∑ x ∈ Finset.univ.erase uStar, Function.update prevCur uStar (wCol uStar) x =
            ∑ x ∈ Finset.univ.erase uStar, prevCur x :=
          Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        rw [hrest]
        ring
      rw [hdelta]
      linarith [hspec.2 u]
  have hcur_le_final : ∀ (k : ℕ) (hk : k ≤ m) (u : Fin n),
      curAt k hk u ≤ curAt m le_rfl u := by
    intro k hk u
    have hgen : ∀ d : ℕ, ∀ (hd : k + d ≤ m), curAt k hk u ≤ curAt (k + d) hd u := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact le_trans (ih (by omega)) (hcur_mono (k + d) hd u)
    have heq : k + (m - k) = m := by omega
    simpa [heq] using hgen (m - k) (by omega)
  have hcur_eq_ret : ∀ u : Fin n, curAt m le_rfl u = retainedVal w (runOnline (greedyAlg n m) w) u := by
    intro u
    obtain ⟨h0, hle, hach⟩ := greedyRun_prefix_cur w m le_rfl
    exact (retainedVal_eq_of_le_and_mem w (runOnline (greedyAlg n m) w) u (curAt m le_rfl u)
      (h0 u) (fun v hv => hle u v v.2 hv)
      (match hach u with
       | Or.inl h => Or.inl h
       | Or.inr ⟨v, _, h1, h2⟩ => Or.inr ⟨v, h1, h2⟩)).symm
  have hsum_delta : ∑ v : Fin m, delta v = algVal w (runOnline (greedyAlg n m) w) := by
    have htele : ∀ (k : ℕ) (hk : k ≤ m),
        ∑ v ∈ (Finset.univ : Finset (Fin m)).filter (fun v => v.1 < k), delta v =
        ∑ u : Fin n, curAt k hk u := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hempty : (Finset.univ : Finset (Fin m)).filter (fun v => v.1 < 0) = ∅ := by
          ext v; simp
        rw [hempty, Finset.sum_empty]
        simp [curAt, greedyRun]
      | succ k ih =>
        intro hk
        let vk : Fin m := ⟨k, by omega⟩
        have hsplit : (Finset.univ : Finset (Fin m)).filter (fun v => v.1 < k + 1) =
            insert vk ((Finset.univ : Finset (Fin m)).filter (fun v => v.1 < k)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, vk]
          omega
        have hnotmem : vk ∉ (Finset.univ : Finset (Fin m)).filter (fun v => v.1 < k) := by
          simp [vk]
        rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
        simp only [delta, vk]
        ring
    have hall : (Finset.univ : Finset (Fin m)) =
        (Finset.univ : Finset (Fin m)).filter (fun v => v.1 < m) := by
      ext v; simp
    rw [hall, htele m le_rfl]
    unfold algVal
    exact Finset.sum_congr rfl fun u _ => hcur_eq_ret u
  let ret : Fin n → ℝ := retainedVal w (runOnline (greedyAlg n m) w)
  have hterm : ∀ v : Fin m,
      (match M v with | none => 0 | some u => w u v) ≤
      delta v + (match M v with | none => 0 | some u => ret u) := by
    intro v
    cases hMv : M v with
    | none =>
      simp only [add_zero]
      exact hdelta_nonneg v
    | some u =>
      have h1 := hstep_ineq v u
      have h2 := hcur_le_final v.1 (by omega) u
      rw [hcur_eq_ret u] at h2
      linarith
  have hsum_M : ∑ v : Fin m, (match M v with | none => 0 | some u => ret u) ≤
      algVal w (runOnline (greedyAlg n m) w) := by
    have hsplit : ∀ v : Fin m,
        (match M v with | none => 0 | some u => ret u) =
        ∑ u : Fin n, if M v = some u then ret u else 0 := by
      intro v
      cases hMv : M v with
      | none => simp
      | some u₀ => simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    unfold algVal
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Fin m)).filter (fun v => M v = some u)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro v₁ hv₁ v₂ hv₂
      exact hM v₁ v₂ u (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    have hret_nn : 0 ≤ ret u := retainedVal_nonneg w _ u
    have hcard_real :
        (((Finset.univ : Finset (Fin m)).filter (fun v => M v = some u)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    nlinarith
  have htot : matchingVal w M ≤
      (∑ v : Fin m, delta v) + ∑ v : Fin m, (match M v with | none => 0 | some u => ret u) := by
    unfold matchingVal
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => hterm v
  linarith

/-! ### Section 3: Exact `1/2` Tightness for Deterministic Online Algorithms -/

private lemma det_half_upper_bound (A : OnlineAlg 2 2) :
    ∃ (w : Fin 2 → Fin 2 → ℝ) (M : Fin 2 → Option (Fin 2)),
      (∀ u v, 0 ≤ w u v) ∧ IsMatching M ∧ 0 < matchingVal w M ∧
      2 * algVal w (runOnline A w) ≤ matchingVal w M := by
  let col0 : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
  cases hdec : A.decide ⟨0, by omega⟩ col0 with
  | none =>
    let w : Fin 2 → Fin 2 → ℝ := fun _ v => if v.1 = 0 then 1 else 0
    let M : Fin 2 → Option (Fin 2) := fun v => if v.1 = 0 then some 0 else none
    have hpref : prefixWeights w ⟨0, by omega⟩ = col0 := by
      funext u s
      have hs0 : s.1 = 0 := Nat.lt_one_iff.mp s.2
      simp only [prefixWeights, col0, w, hs0, ↓reduceIte]
    have hrun0 : runOnline A w 0 = none := by
      change A.decide ⟨0, by omega⟩ (prefixWeights w ⟨0, by omega⟩) = none
      rw [hpref, hdec]
    have halg : algVal w (runOnline A w) ≤ 0 := by
      unfold algVal
      have hzero : ∀ u : Fin 2, retainedVal w (runOnline A w) u ≤ 0 := by
        intro u
        rw [retainedVal_le_iff]
        refine ⟨le_rfl, fun v hv => ?_⟩
        fin_cases v
        · change runOnline A w 0 = some u at hv
          rw [hrun0] at hv; exact absurd hv (by simp)
        · simp [w]
      calc
        ∑ u : Fin 2, retainedVal w (runOnline A w) u ≤ ∑ _u : Fin 2, (0 : ℝ) :=
          Finset.sum_le_sum fun u _ => hzero u
        _ = 0 := by simp
    refine ⟨w, M, ?_, ?_, ?_, ?_⟩
    · intro u v; simp only [w]; split_ifs <;> norm_num
    · intro v₁ v₂ u h1 h2
      fin_cases v₁ <;> fin_cases v₂ <;> simp [M] at h1 h2 ⊢
    · simp [matchingVal, M, w, Fin.sum_univ_two]
    · have hMval : matchingVal w M = 1 := by simp [matchingVal, M, w, Fin.sum_univ_two]
      linarith
  | some u₀ =>
    let u₁ : Fin 2 := ⟨1 - u₀.1, by omega⟩
    have hu_ne : u₁ ≠ u₀ := by
      intro h; have := congrArg Fin.val h; dsimp [u₁] at this; omega
    let w : Fin 2 → Fin 2 → ℝ := fun u v => if v.1 = 0 then 1 else if u = u₀ then 1 else 0
    let M : Fin 2 → Option (Fin 2) := fun v => if v.1 = 0 then some u₁ else some u₀
    have hpref : prefixWeights w ⟨0, by omega⟩ = col0 := by
      funext u s
      have hs0 : s.1 = 0 := Nat.lt_one_iff.mp s.2
      simp only [prefixWeights, col0, w, hs0, ↓reduceIte]
    have hrun0 : runOnline A w 0 = some u₀ := by
      change A.decide ⟨0, by omega⟩ (prefixWeights w ⟨0, by omega⟩) = some u₀
      rw [hpref, hdec]
    have hret0 : retainedVal w (runOnline A w) u₀ ≤ 1 := by
      rw [retainedVal_le_iff]
      refine ⟨by norm_num, fun v _ => ?_⟩
      simp only [w]; split_ifs <;> norm_num
    have hret1 : retainedVal w (runOnline A w) u₁ ≤ 0 := by
      rw [retainedVal_le_iff]
      refine ⟨le_rfl, fun v hv => ?_⟩
      fin_cases v
      · change runOnline A w 0 = some u₁ at hv
        rw [hrun0] at hv
        exact absurd (Option.some.inj hv.symm) hu_ne
      · simp [w, hu_ne]
    have halg : algVal w (runOnline A w) ≤ 1 := by
      unfold algVal
      have hpair : ({u₀, u₁} : Finset (Fin 2)) = Finset.univ := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        fin_cases u₀ <;> fin_cases x <;> simp [u₁]
      rw [← hpair, Finset.sum_pair hu_ne.symm]
      linarith
    have hMval : matchingVal w M = 2 := by
      simp [matchingVal, M, w, Fin.sum_univ_two]
      norm_num
    refine ⟨w, M, ?_, ?_, ?_, ?_⟩
    · intro u v; simp only [w]; split_ifs <;> norm_num
    · intro v₁ v₂ u h1 h2
      fin_cases v₁ <;> fin_cases v₂ <;> simp [M] at h1 h2 ⊢
      · exact absurd (h1.trans h2.symm) hu_ne
      · exact absurd (h2.trans h1.symm) hu_ne
    · linarith
    · linarith

/-! ### Section 4: Yao's Minimax `1 - 1/e` Upper Bound for All Randomized Online Algorithms -/

private def kvvWeights {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) : ℝ :=
  if v.1 ≤ (π.symm u).1 then 1 else 0

private lemma kvvWeights_nonneg {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    0 ≤ kvvWeights π u v := by
  unfold kvvWeights; split_ifs <;> norm_num

private lemma kvv_matching {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsMatching (fun v : Fin n => some (π v)) ∧
    matchingVal (kvvWeights π) (fun v : Fin n => some (π v)) = (n : ℝ) := by
  refine ⟨?_, ?_⟩
  · intro v₁ v₂ u h1 h2
    exact π.injective ((Option.some.inj h1).trans (Option.some.inj h2).symm)
  · simp [matchingVal, kvvWeights]

private lemma kvv_prefix_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (s i j : Fin n)
    (hi : s.1 ≤ i.1) (hj : s.1 ≤ j.1) :
    prefixWeights (kvvWeights (π * Equiv.swap i j)) s = prefixWeights (kvvWeights π) s := by
  funext u r
  simp only [prefixWeights, kvvWeights]
  have hsymm : (π * Equiv.swap i j).symm u = Equiv.swap i j (π.symm u) := by
    simp [Equiv.Perm.mul_def]
  rw [hsymm]
  set k := π.symm u
  by_cases hki : k = i
  · subst hki
    rw [Equiv.swap_apply_left]
    have h1 : r.1 ≤ j.1 := by omega
    have h2 : r.1 ≤ k.1 := by omega
    simp [h1, h2]
  · by_cases hkj : k = j
    · subst hkj
      rw [Equiv.swap_apply_right]
      have h1 : r.1 ≤ i.1 := by omega
      have h2 : r.1 ≤ k.1 := by omega
      simp [h1, h2]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

private lemma kvv_hit_prob_bound {n : ℕ} (A : OnlineAlg n n) (s t : Fin n) (hst : s.1 ≤ t.1) :
    (∑ π : Equiv.Perm (Fin n),
      if runOnline A (kvvWeights π) s = some (π t) then (1 : ℝ) else 0) ≤
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((n : ℝ) - (s.1 : ℝ)) := by
  let S : Fin n → ℝ := fun t' =>
    ∑ π : Equiv.Perm (Fin n),
      if runOnline A (kvvWeights π) s = some (π t') then (1 : ℝ) else 0
  have hsymm : ∀ t' : Fin n, s.1 ≤ t'.1 → S t = S t' := by
    intro t' ht'
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight (Equiv.swap t t')
    refine Finset.sum_equiv e (by simp) fun π _ => ?_
    have hpref := kvv_prefix_swap π s t t' hst ht'
    have hrun : runOnline A (kvvWeights (e π)) s = runOnline A (kvvWeights π) s := by
      change A.decide s (prefixWeights (kvvWeights (π * Equiv.swap t t')) s) =
        A.decide s (prefixWeights (kvvWeights π) s)
      rw [hpref]
    have hval : (e π) t' = π t := by
      simp [e, Equiv.Perm.mul_def]
    rw [hrun, hval]
  let tail : Finset (Fin n) := Finset.univ.filter (fun t' : Fin n => s.1 ≤ t'.1)
  have htail_card : tail.card = n - s.1 := by
    have hbij : tail.card = (Finset.Ico s.1 n).card := by
      refine Finset.card_bij (fun (t' : Fin n) _ => t'.1) ?_ ?_ ?_
      · intro t' ht'
        simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
        exact Finset.mem_Ico.mpr ⟨ht', t'.2⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hsum_tail : (tail.card : ℝ) * S t ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    calc
      (tail.card : ℝ) * S t = ∑ _t' ∈ tail, S t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ t' ∈ tail, S t' := Finset.sum_congr rfl fun t' ht' => hsymm t' (Finset.mem_filter.mp ht').2
      _ = ∑ π : Equiv.Perm (Fin n), ∑ t' ∈ tail,
            if runOnline A (kvvWeights π) s = some (π t') then (1 : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) := by
        refine Finset.sum_le_sum fun π _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hle1 : (tail.filter (fun t' => runOnline A (kvvWeights π) s = some (π t'))).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact π.injective (Option.some.inj (ha'.symm.trans hb'))
        exact_mod_cast hle1
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by simp
  have hpos : (0 : ℝ) < (n : ℝ) - (s.1 : ℝ) := by
    have : s.1 < n := s.2
    have : (s.1 : ℝ) < (n : ℝ) := by exact_mod_cast this
    linarith
  have hcard_real : (tail.card : ℝ) = (n : ℝ) - (s.1 : ℝ) := by
    rw [htail_card, Nat.cast_sub (le_of_lt s.2)]
  rw [hcard_real] at hsum_tail
  exact (le_div_iff₀ hpos).mpr (by linarith)

private lemma harmonic_tail_ge_log {n m : ℕ} (hm : m ≤ n) :
    Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) ≤
    ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 < n - m),
      (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) := by
  have hrew :
      ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 < n - m),
        (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) =
      ∑ j ∈ Finset.Ico (m + 1) (n + 1), (1 : ℝ) / (j : ℝ) := by
    refine Finset.sum_bij (fun (s : Fin n) _ => n - s.1) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨⟨n - j, by omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · dsimp only; omega
    · intro s _
      rw [Nat.cast_sub (le_of_lt s.2)]
  rw [hrew]
  have hterm : ∀ j ∈ Finset.Ico (m + 1) (n + 1),
      Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h1 : Real.log (((j : ℝ) + 1) / (j : ℝ)) ≤ ((j : ℝ) + 1) / (j : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) hj_pos.ne'] at h1
    have h2 : ((j : ℝ) + 1) / (j : ℝ) - 1 = 1 / (j : ℝ) := by field_simp; ring
    linarith
  have htele : ∑ j ∈ Finset.Ico (m + 1) (n + 1), (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) =
      Real.log ((n : ℝ) + 1) - Real.log ((m : ℝ) + 1) := by
    have hgen : ∀ k : ℕ,
        ∑ j ∈ Finset.Ico (m + 1) (m + 1 + k), (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) =
        Real.log (((m + 1 + k : ℕ) : ℝ)) - Real.log (((m + 1 : ℕ) : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ico (m + 1) (m + 1 + (k + 1)) =
            insert (m + 1 + k) (Finset.Ico (m + 1) (m + 1 + k)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : m + 1 + k ∉ Finset.Ico (m + 1) (m + 1 + k) := by simp
        rw [hsplit, Finset.sum_insert hnotmem, ih]
        have hcast : ((m + 1 + (k + 1) : ℕ) : ℝ) = ((m + 1 + k : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [hcast]
        push_cast
        ring
    have heq : m + 1 + (n - m) = n + 1 := by omega
    have hres := hgen (n - m)
    rw [heq] at hres
    push_cast at hres
    exact hres
  have hlog_div : Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) =
      Real.log ((n : ℝ) + 1) - Real.log ((m : ℝ) + 1) :=
    Real.log_div (by positivity) (by positivity)
  rw [hlog_div, ← htele]
  exact Finset.sum_le_sum hterm

private lemma kvv_det_avg_bound {n m : ℕ} (hm : m ≤ n) (A : OnlineAlg n n) :
    (∑ π : Equiv.Perm (Fin n), algVal (kvvWeights π) (runOnline A (kvvWeights π))) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
    (n : ℝ) - (m : ℝ) * Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) := by
  set P : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  -- Rewrite algVal via bijection π
  have halg_perm : ∀ π : Equiv.Perm (Fin n),
      algVal (kvvWeights π) (runOnline A (kvvWeights π)) =
      ∑ t : Fin n, retainedVal (kvvWeights π) (runOnline A (kvvWeights π)) (π t) := by
    intro π
    unfold algVal
    exact (Equiv.sum_comp π (fun u => retainedVal (kvvWeights π) (runOnline A (kvvWeights π)) u)).symm
  -- Pointwise bounds on retainedVal at π t
  have hret_le_one : ∀ (π : Equiv.Perm (Fin n)) (t : Fin n),
      retainedVal (kvvWeights π) (runOnline A (kvvWeights π)) (π t) ≤ 1 := by
    intro π t
    rw [retainedVal_le_iff]
    refine ⟨by norm_num, fun s _ => ?_⟩
    unfold kvvWeights; split_ifs <;> norm_num
  have hret_le_hits : ∀ (π : Equiv.Perm (Fin n)) (t : Fin n),
      retainedVal (kvvWeights π) (runOnline A (kvvWeights π)) (π t) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1),
        if runOnline A (kvvWeights π) s = some (π t) then (1 : ℝ) else 0 := by
    intro π t
    rw [retainedVal_le_iff]
    refine ⟨Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num, fun s hs => ?_⟩
    unfold kvvWeights
    simp only [Equiv.symm_apply_apply]
    split_ifs with hst
    · have hs_mem : s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩
      have hsingle := Finset.single_le_sum
        (f := fun s' : Fin n => if runOnline A (kvvWeights π) s' = some (π t) then (1 : ℝ) else 0)
        (fun s' _ => by split_ifs <;> norm_num) hs_mem
      rwa [if_pos hs] at hsingle
    · exact Finset.sum_nonneg fun s' _ => by split_ifs <;> norm_num
  let avg : Fin n → ℝ := fun t =>
    (∑ π : Equiv.Perm (Fin n),
      retainedVal (kvvWeights π) (runOnline A (kvvWeights π)) (π t)) / P
  have havg_le_one : ∀ t : Fin n, avg t ≤ 1 := by
    intro t
    rw [div_le_one hP_pos]
    calc
      ∑ π : Equiv.Perm (Fin n), retainedVal (kvvWeights π) (runOnline A (kvvWeights π)) (π t)
          ≤ ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) := Finset.sum_le_sum fun π _ => hret_le_one π t
      _ = P := by simp [P]
  have havg_le_harm : ∀ t : Fin n,
      avg t ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1),
        (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) := by
    intro t
    have hsum1 : ∑ π : Equiv.Perm (Fin n),
        retainedVal (kvvWeights π) (runOnline A (kvvWeights π)) (π t) ≤
        ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1),
          ∑ π : Equiv.Perm (Fin n),
            if runOnline A (kvvWeights π) s = some (π t) then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun π _ => hret_le_hits π t
    have hsum2 : (∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1),
        ∑ π : Equiv.Perm (Fin n),
          if runOnline A (kvvWeights π) s = some (π t) then (1 : ℝ) else 0) ≤
        ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1),
          P / ((n : ℝ) - (s.1 : ℝ)) :=
      Finset.sum_le_sum fun s hs => kvv_hit_prob_bound A s t (Finset.mem_filter.mp hs).2
    have hcomb := le_trans hsum1 hsum2
    rw [div_le_iff₀ hP_pos]
    have hmul : (∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1),
        (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ))) * P =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1),
          P / ((n : ℝ) - (s.1 : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  have hLHS : (∑ π : Equiv.Perm (Fin n), algVal (kvvWeights π) (runOnline A (kvvWeights π))) / P =
      ∑ t : Fin n, avg t := by
    simp_rw [halg_perm]
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hLHS]
  let low : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => t.1 < n - m)
  let high : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => ¬ (t.1 < n - m))
  have hsplit : ∑ t : Fin n, avg t = (∑ t ∈ low, avg t) + (∑ t ∈ high, avg t) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hhigh_card : high.card = m := by
    have hbij : high.card = (Finset.Ico (n - m) n).card := by
      refine Finset.card_bij (fun (t : Fin n) _ => t.1) ?_ ?_ ?_
      · intro t ht
        simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_Ico.mpr ⟨by omega, t.2⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, by simp [high]; omega, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hhigh_bound : ∑ t ∈ high, avg t ≤ (m : ℝ) := by
    calc
      ∑ t ∈ high, avg t ≤ ∑ _t ∈ high, (1 : ℝ) := Finset.sum_le_sum fun t _ => havg_le_one t
      _ = (high.card : ℝ) := by simp
      _ = (m : ℝ) := by rw [hhigh_card]
  have hlow_bound : ∑ t ∈ low, avg t ≤
      ((n - m : ℕ) : ℝ) - (m : ℝ) * ∑ s ∈ low, (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) := by
    calc
      ∑ t ∈ low, avg t
          ≤ ∑ t ∈ low, ∑ s ∈ (Finset.univ : Finset (Fin n)).filter (fun s : Fin n => s.1 ≤ t.1),
              (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) := Finset.sum_le_sum fun t _ => havg_le_harm t
      _ = ∑ t ∈ low, ∑ s ∈ low, if s.1 ≤ t.1 then (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_lt : t.1 < n - m := (Finset.mem_filter.mp ht).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, low]
        omega
      _ = ∑ s ∈ low, ∑ t ∈ low, if s.1 ≤ t.1 then (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) else 0 :=
        Finset.sum_comm
      _ = ∑ s ∈ low, (1 - (m : ℝ) / ((n : ℝ) - (s.1 : ℝ))) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_lt : s.1 < n - m := (Finset.mem_filter.mp hs).2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcnt : (low.filter (fun t : Fin n => s.1 ≤ t.1)).card = n - m - s.1 := by
          have hbij : (low.filter (fun t : Fin n => s.1 ≤ t.1)).card =
              (Finset.Ico s.1 (n - m)).card := by
            refine Finset.card_bij (fun (t : Fin n) _ => t.1) ?_ ?_ ?_
            · intro t ht
              simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              exact Finset.mem_Ico.mpr ⟨ht.2, ht.1⟩
            · intro a _ b _ hab; exact Fin.ext hab
            · intro k hk
              rw [Finset.mem_Ico] at hk
              exact ⟨⟨k, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, hk.1⟩, rfl⟩
          rw [hbij, Nat.card_Ico]
        rw [hcnt, Nat.cast_sub (by omega : s.1 ≤ n - m), Nat.cast_sub hm]
        have hden : (n : ℝ) - (s.1 : ℝ) ≠ 0 := by
          have : (s.1 : ℝ) < (n : ℝ) := by exact_mod_cast s.2
          linarith
        field_simp
        ring
      _ = (low.card : ℝ) - (m : ℝ) * ∑ s ∈ low, (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by ring
      _ = ((n - m : ℕ) : ℝ) - (m : ℝ) * ∑ s ∈ low, (1 : ℝ) / ((n : ℝ) - (s.1 : ℝ)) := by
        have hlow_card : low.card = n - m := by
          have hbij : low.card = (Finset.range (n - m)).card := by
            refine Finset.card_bij (fun (t : Fin n) _ => t.1) ?_ ?_ ?_
            · intro t ht
              simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              exact Finset.mem_range.mpr ht
            · intro a _ b _ hab; exact Fin.ext hab
            · intro k hk
              rw [Finset.mem_range] at hk
              exact ⟨⟨k, by omega⟩, by simp [low, hk], rfl⟩
          rw [hbij, Finset.card_range]
        rw [hlow_card]
  have hlog := harmonic_tail_ge_log hm
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsub_cast : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sub hm]; ring
  nlinarith

private lemma yao_finite_bound (n m : ℕ) (_hn : 0 < n) (hm : m ≤ n) (R : RandOnlineAlg n n) :
    ∃ (w : Fin n → Fin n → ℝ) (M : Fin n → Option (Fin n)),
      (∀ u v, 0 ≤ w u v) ∧ IsMatching M ∧ matchingVal w M = (n : ℝ) ∧
      expAlgVal R w ≤ (n : ℝ) - (m : ℝ) * Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) := by
  set B : ℝ := (n : ℝ) - (m : ℝ) * Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))
  set P : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  have havg : (∑ π : Equiv.Perm (Fin n), expAlgVal R (kvvWeights π)) / P ≤ B := by
    unfold expAlgVal
    rw [Finset.sum_comm, Finset.sum_div]
    calc
      ∑ i : Fin R.support, (∑ π : Equiv.Perm (Fin n), R.prob i * algVal (kvvWeights π) (runOnline (R.alg i) (kvvWeights π))) / P
          = ∑ i : Fin R.support, R.prob i *
              ((∑ π : Equiv.Perm (Fin n), algVal (kvvWeights π) (runOnline (R.alg i) (kvvWeights π))) / P) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ ∑ i : Fin R.support, R.prob i * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (kvv_det_avg_bound hm (R.alg i)) (R.prob_nonneg i)
      _ = (∑ i : Fin R.support, R.prob i) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [R.prob_sum, one_mul]
  have hex : ∃ π : Equiv.Perm (Fin n), expAlgVal R (kvvWeights π) ≤ B := by
    by_contra hno
    push Not at hno
    have hgt : P * B < ∑ π : Equiv.Perm (Fin n), expAlgVal R (kvvWeights π) := by
      have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := Finset.univ_nonempty
      calc
        P * B = ∑ _π : Equiv.Perm (Fin n), B := by simp [P]
        _ < ∑ π : Equiv.Perm (Fin n), expAlgVal R (kvvWeights π) :=
          Finset.sum_lt_sum_of_nonempty hne fun π _ => hno π
    have hgt' : B < (∑ π : Equiv.Perm (Fin n), expAlgVal R (kvvWeights π)) / P :=
      (lt_div_iff₀ hP_pos).mpr (by linarith)
    linarith
  rcases hex with ⟨π, hπ⟩
  obtain ⟨hM, hMval⟩ := kvv_matching π
  exact ⟨kvvWeights π, fun v => some (π v), kvvWeights_nonneg π, hM, hMval, hπ⟩

private lemma randomized_upper_bound_one_minus_inv_e (α : ℝ)
    (hα : ∀ n : ℕ, 0 < n → ∃ R : RandOnlineAlg n n,
      ∀ (w : Fin n → Fin n → ℝ), (∀ u v, 0 ≤ w u v) →
      ∀ (M : Fin n → Option (Fin n)), IsMatching M →
        α * matchingVal w M ≤ expAlgVal R w) :
    α ≤ 1 - Real.exp (-1) := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := α - (1 - Real.exp (-1))
  have hε : 0 < ε := by linarith
  set N : ℕ := max 3 (Nat.ceil (2 / ε) + 1)
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN_pos : 0 < N := by omega
  have hN_eps : 2 < ε * (N : ℝ) := by
    have h1 : 2 / ε < (N : ℝ) := by
      have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (2 / ε) + 1 ≤ N := le_max_right _ _
      have hle' : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he_lt3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  set q : ℕ := Nat.floor (((N : ℝ) + 1) / Real.exp 1)
  have hq_ge1 : 1 ≤ q := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hlt1 : ((N : ℝ) + 1) / Real.exp 1 < 1 := by
      have h : ((N : ℝ) + 1) / Real.exp 1 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [h0] at h; simpa using h
    have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have h4 : (4 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have : (1 : ℝ) < ((N : ℝ) + 1) / Real.exp 1 := (one_lt_div he_pos).mpr (by linarith)
    linarith
  set m : ℕ := q - 1
  have hm_succ : m + 1 = q := by omega
  have hq_le_div : (q : ℝ) ≤ ((N : ℝ) + 1) / Real.exp 1 :=
    Nat.floor_le (by positivity)
  have hdiv_lt_q1 : ((N : ℝ) + 1) / Real.exp 1 < (q : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hm_le_N : m ≤ N := by
    have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by
      have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have hdiv_le : ((N : ℝ) + 1) / Real.exp 1 ≤ (N : ℝ) := by
        rw [div_le_iff₀ he_pos]
        nlinarith
      linarith
    have hq_le_N_nat : q ≤ N := by exact_mod_cast hq_le_N
    omega
  obtain ⟨R, hR⟩ := hα N hN_pos
  obtain ⟨w, M, hw, hM, hMval, hB⟩ := yao_finite_bound N m hN_pos hm_le_N R
  have hlow := hR w hw M hM
  rw [hMval] at hlow
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_eq : (m : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hm_succ
  have hratio_ge_e : Real.exp 1 ≤ ((N : ℝ) + 1) / ((m : ℝ) + 1) := by
    rw [hm1_eq, le_div_iff₀ (by rw [← hm1_eq]; exact hm1_pos)]
    have := (le_div_iff₀ he_pos).mp hq_le_div
    linarith
  have hlog_ge_1 : (1 : ℝ) ≤ Real.log (((N : ℝ) + 1) / ((m : ℝ) + 1)) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (((N : ℝ) + 1) / ((m : ℝ) + 1)) :=
        Real.log_le_log he_pos hratio_ge_e
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hB_le : (N : ℝ) - (m : ℝ) * Real.log (((N : ℝ) + 1) / ((m : ℝ) + 1)) ≤ (N : ℝ) - (m : ℝ) := by
    nlinarith
  have hm_lb : ((N : ℝ) + 1) / Real.exp 1 - 2 < (m : ℝ) := by
    linarith
  have hinv_e : (N : ℝ) * Real.exp (-1) = (N : ℝ) / Real.exp 1 := by
    rw [Real.exp_neg, div_eq_mul_inv]
  have hN_div : (N : ℝ) / Real.exp 1 < ((N : ℝ) + 1) / Real.exp 1 := by
    exact div_lt_div_of_pos_right (by linarith) he_pos
  have hcomb : α * (N : ℝ) < (N : ℝ) - ((N : ℝ) * Real.exp (-1) - 2) := by
    linarith
  have hcomb2 : ε * (N : ℝ) < 2 := by
    simp only [ε]
    linarith
  linarith

theorem main_proof :
    (∀ n m : ℕ, ∃ A : OnlineAlg n m,
      ∀ (w : Fin n → Fin m → ℝ), (∀ u v, 0 ≤ w u v) →
      ∀ (M : Fin m → Option (Fin n)), IsMatching M →
        matchingVal w M ≤ 2 * algVal w (runOnline A w)) ∧
    (∀ A : OnlineAlg 2 2,
      ∃ (w : Fin 2 → Fin 2 → ℝ) (M : Fin 2 → Option (Fin 2)),
        (∀ u v, 0 ≤ w u v) ∧ IsMatching M ∧ 0 < matchingVal w M ∧
        2 * algVal w (runOnline A w) ≤ matchingVal w M) ∧
    (∀ (n m : ℕ), 0 < n → m ≤ n → ∀ R : RandOnlineAlg n n,
      ∃ (w : Fin n → Fin n → ℝ) (M : Fin n → Option (Fin n)),
        (∀ u v, 0 ≤ w u v) ∧ IsMatching M ∧ matchingVal w M = (n : ℝ) ∧
        expAlgVal R w ≤ (n : ℝ) - (m : ℝ) * Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))) ∧
    (∀ α : ℝ,
      (∀ n : ℕ, 0 < n → ∃ R : RandOnlineAlg n n,
        ∀ (w : Fin n → Fin n → ℝ), (∀ u v, 0 ≤ w u v) →
        ∀ (M : Fin n → Option (Fin n)), IsMatching M →
          α * matchingVal w M ≤ expAlgVal R w) →
      α ≤ 1 - Real.exp (-1)) :=
  ⟨fun n m => ⟨greedyAlg n m, greedy_half_competitive n m⟩,
    det_half_upper_bound,
    yao_finite_bound,
    randomized_upper_bound_one_minus_inv_e⟩

end OMA.S_b2_ordos_007

theorem OMA.solution :
    type_of% @OMA.S_b2_ordos_007.main :=
  OMA.S_b2_ordos_007.main_proof
