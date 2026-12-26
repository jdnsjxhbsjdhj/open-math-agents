import OMAStatements.S_g_slow_server_threshold

namespace OMA_g_slow_server_threshold_proof

open OMA.S_g_slow_server_threshold

private structure StructProps {k : ℕ} (hk : 0 < k) (V : ℕ → (Fin k → Bool) → ℚ) : Prop where
  hQ : ∀ q b, V q b ≤ V (q + 1) b
  hB : ∀ q b₁ b₂, (∀ i, b₁ i = true → b₂ i = true) → V q b₁ ≤ V q b₂
  hF : ∀ q b i j, i < j → b i = false → b j = false →
    V q (Function.update b i true) ≤ V q (Function.update b j true)
  hN : ∀ q b, b ⟨0, hk⟩ = false →
    V q (Function.update b ⟨0, hk⟩ true) ≤ V (q + 1) b

private lemma update_comm_ne {k : ℕ} (b : Fin k → Bool) {x y : Fin k} (h : x ≠ y)
    (vx vy : Bool) :
    Function.update (Function.update b x vx) y vy =
    Function.update (Function.update b y vy) x vx := by
  funext i
  by_cases hiy : i = y
  · subst hiy
    simp [h.symm]
  · simp [Function.update_apply, hiy]

private lemma update_false_of_false {k : ℕ} (b : Fin k → Bool) (x : Fin k) (hx : b x = false) :
    Function.update b x false = b := by
  funext i
  by_cases hix : i = x
  · subst hix
    simp [hx]
  · simp [hix]

private lemma update_true_false {k : ℕ} (b : Fin k → Bool) (x : Fin k) (hx : b x = false) :
    Function.update (Function.update b x true) x false = b := by
  funext i
  by_cases hix : i = x
  · subst hix
    simp [hx]
  · simp [hix]

private lemma holdingCost_mono_q {k : ℕ} (q : ℕ) (b : Fin k → Bool) :
    holdingCost q b ≤ holdingCost (q + 1) b := by
  unfold holdingCost
  push_cast
  linarith

private lemma holdingCost_mono_b {k : ℕ} (q : ℕ) {b₁ b₂ : Fin k → Bool}
    (hb : ∀ i, b₁ i = true → b₂ i = true) :
    holdingCost q b₁ ≤ holdingCost q b₂ := by
  unfold holdingCost
  gcongr with i _
  cases h1 : b₁ i
  · cases b₂ i <;> norm_num
  · rw [hb i h1]

private lemma holdingCost_update_true {k : ℕ} (q : ℕ) (b : Fin k → Bool) (x : Fin k)
    (hx : b x = false) :
    holdingCost q (Function.update b x true) = holdingCost q b + 1 := by
  unfold holdingCost
  have hsum :
      (∑ i : Fin k, if Function.update b x true i then (1 : ℚ) else 0) =
      (∑ i : Fin k, if b i then (1 : ℚ) else 0) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have heq :
        ∑ i ∈ Finset.univ.erase x, (if Function.update b x true i then (1 : ℚ) else 0) =
        ∑ i ∈ Finset.univ.erase x, (if b i then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
    rw [heq]
    simp [hx]
    ring
  linarith

private lemma bellmanW_preserves {k : ℕ} (hk : 0 < k) {lam beta : ℚ} {mu : Fin k → ℚ}
    (hmu : StrictAnti mu) (hpos : ∀ i, 0 < mu i) (hl : 0 < lam) (hbeta : 0 ≤ beta)
    {V : ℕ → (Fin k → Bool) → ℚ} (hV : StructProps hk V) :
    StructProps hk (bellmanW lam mu beta V) := by
  have hden : 0 < lam + ∑ i : Fin k, mu i := by
    have hsum : 0 ≤ ∑ i : Fin k, mu i := Finset.sum_nonneg fun i _ => le_of_lt (hpos i)
    linarith
  have hc : 0 ≤ beta / (lam + ∑ i : Fin k, mu i) := div_nonneg hbeta (le_of_lt hden)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q b
    unfold bellmanW
    have h1 := holdingCost_mono_q q b
    have h2 : lam * V (q + 1) b ≤ lam * V (q + 2) b :=
      mul_le_mul_of_nonneg_left (hV.hQ (q + 1) b) (le_of_lt hl)
    have h3 : ∑ i : Fin k, mu i * V q (Function.update b i false) ≤
        ∑ i : Fin k, mu i * V (q + 1) (Function.update b i false) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV.hQ q _) (le_of_lt (hpos i))
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hc
    linarith
  · intro q b₁ b₂ hb
    unfold bellmanW
    have h1 := holdingCost_mono_b q hb
    have h2 : lam * V (q + 1) b₁ ≤ lam * V (q + 1) b₂ :=
      mul_le_mul_of_nonneg_left (hV.hB (q + 1) b₁ b₂ hb) (le_of_lt hl)
    have h3 : ∑ i : Fin k, mu i * V q (Function.update b₁ i false) ≤
        ∑ i : Fin k, mu i * V q (Function.update b₂ i false) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_left (hV.hB q _ _ ?_) (le_of_lt (hpos i))
      intro m hm
      by_cases hmi : m = i
      · subst hmi
        simp at hm
      · simp only [Function.update_apply, hmi, ite_false] at hm ⊢
        exact hb m hm
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hc
    linarith
  · intro q b i j hij hi hj
    unfold bellmanW
    set b₁ := Function.update b i true
    set b₂ := Function.update b j true
    have h1 : holdingCost q b₁ = holdingCost q b₂ := by
      rw [holdingCost_update_true q b i hi, holdingCost_update_true q b j hj]
    have h2 : lam * V (q + 1) b₁ ≤ lam * V (q + 1) b₂ :=
      mul_le_mul_of_nonneg_left (hV.hF (q + 1) b i j hij hi hj) (le_of_lt hl)
    have hsplit : ∀ f : Fin k → ℚ,
        ∑ m : Fin k, f m = f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
      intro f
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)]
      congr 1
      rw [← Finset.add_sum_erase _ f
        (Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, Finset.mem_univ j⟩)]
    have hrest :
        ∑ m ∈ (Finset.univ.erase i).erase j, mu m * V q (Function.update b₁ m false) ≤
        ∑ m ∈ (Finset.univ.erase i).erase j, mu m * V q (Function.update b₂ m false) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmj : m ≠ j := Finset.ne_of_mem_erase hm
      have hmi : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hpos m))
      rw [update_comm_ne b hmi.symm true false, update_comm_ne b hmj.symm true false]
      refine hV.hF q (Function.update b m false) i j hij ?_ ?_
      · simp [hmi.symm, hi]
      · simp [hmj.symm, hj]
    have hpair :
        mu i * V q (Function.update b₁ i false) + mu j * V q (Function.update b₁ j false) ≤
        mu i * V q (Function.update b₂ i false) + mu j * V q (Function.update b₂ j false) := by
      have hb1i : Function.update b₁ i false = b := update_true_false b i hi
      have hb2j : Function.update b₂ j false = b := update_true_false b j hj
      have hb1j : Function.update b₁ j false = b₁ :=
        update_false_of_false b₁ j (by simp [b₁, (ne_of_lt hij).symm, hj])
      have hb2i : Function.update b₂ i false = b₂ :=
        update_false_of_false b₂ i (by simp [b₂, ne_of_lt hij, hi])
      rw [hb1i, hb2j, hb1j, hb2i]
      have hmu_lt : mu j < mu i := hmu hij
      have hmu_j_pos : 0 < mu j := hpos j
      have hVb_b1 : V q b ≤ V q b₁ := by
        refine hV.hB q b b₁ fun m hm => ?_
        by_cases hmi : m = i
        · subst hmi
          simp [hi] at hm
        · simp [b₁, hmi, hm]
      have hVb1_b2 : V q b₁ ≤ V q b₂ := hV.hF q b i j hij hi hj
      nlinarith
    have h3 : ∑ m : Fin k, mu m * V q (Function.update b₁ m false) ≤
        ∑ m : Fin k, mu m * V q (Function.update b₂ m false) := by
      rw [hsplit (fun m => mu m * V q (Function.update b₁ m false)),
          hsplit (fun m => mu m * V q (Function.update b₂ m false))]
      linarith
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hc
    linarith
  · intro q b hz
    unfold bellmanW
    set z : Fin k := ⟨0, hk⟩
    set b₁ := Function.update b z true
    have h1 : holdingCost q b₁ = holdingCost (q + 1) b := by
      rw [holdingCost_update_true q b z hz]
      unfold holdingCost
      push_cast
      ring
    have h2 : lam * V (q + 1) b₁ ≤ lam * V (q + 2) b :=
      mul_le_mul_of_nonneg_left (hV.hN (q + 1) b hz) (le_of_lt hl)
    have h3 : ∑ m : Fin k, mu m * V q (Function.update b₁ m false) ≤
        ∑ m : Fin k, mu m * V (q + 1) (Function.update b m false) := by
      refine Finset.sum_le_sum fun m _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hpos m))
      by_cases hmz : m = z
      · rw [hmz, update_true_false b z hz, update_false_of_false b z hz]
        exact hV.hQ q b
      · have hzm : z ≠ m := Ne.symm hmz
        rw [update_comm_ne b hzm true false]
        refine hV.hN q (Function.update b m false) ?_
        have hzm' : (⟨0, hk⟩ : Fin k) ≠ m := hzm
        simp [hzm']
        exact hz
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hc
    linarith

private lemma activate_insert {k : ℕ} (b : Fin k → Bool) (x : Fin k) (S : Finset (Fin k)) :
    activate b (insert x S) = Function.update (activate b S) x true := by
  funext i
  by_cases hix : i = x
  · subst hix
    simp [activate]
  · simp [activate, hix]

private lemma activate_update_true {k : ℕ} (b : Fin k → Bool) (x : Fin k) (S : Finset (Fin k)) :
    activate (Function.update b x true) S = Function.update (activate b S) x true := by
  funext i
  by_cases hix : i = x
  · subst hix
    simp [activate]
  · simp [activate, hix]

private lemma activate_mono_b {k : ℕ} {b₁ b₂ : Fin k → Bool} (S : Finset (Fin k))
    (hb : ∀ i, b₁ i = true → b₂ i = true) :
    ∀ i, activate b₁ S i = true → activate b₂ S i = true := by
  intro i hi
  simp only [activate, Bool.or_eq_true, decide_eq_true_eq] at hi ⊢
  rcases hi with h | h
  · exact Or.inl (hb i h)
  · exact Or.inr h

private lemma activate_mono_S {k : ℕ} (b : Fin k → Bool) {S₁ S₂ : Finset (Fin k)}
    (hS : S₁ ⊆ S₂) :
    ∀ i, activate b S₁ i = true → activate b S₂ i = true := by
  intro i hi
  simp only [activate, Bool.or_eq_true, decide_eq_true_eq] at hi ⊢
  rcases hi with h | h
  · exact Or.inl h
  · exact Or.inr (hS h)

private lemma mem_validActs {k : ℕ} {q : ℕ} {b : Fin k → Bool} {S : Finset (Fin k)} :
    S ∈ validActs q b ↔ S.card ≤ q ∧ ∀ i ∈ S, b i = false := by
  simp [validActs]

private lemma bellmanV_preserves {k : ℕ} (hk : 0 < k) {lam beta : ℚ} {mu : Fin k → ℚ}
    {V : ℕ → (Fin k → Bool) → ℚ} (hW : StructProps hk (bellmanW lam mu beta V)) :
    StructProps hk (bellmanV lam mu beta V) := by
  set W := bellmanW lam mu beta V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q b
    unfold bellmanV
    refine Finset.le_inf' _ _ fun S hS => ?_
    rcases mem_validActs.mp hS with ⟨hcard, hfree⟩
    by_cases hle : S.card ≤ q
    · have hS' : S ∈ validActs q b := mem_validActs.mpr ⟨hle, hfree⟩
      refine le_trans (Finset.inf'_le _ hS') ?_
      have hqeq : q + 1 - S.card = (q - S.card) + 1 := by omega
      rw [hqeq]
      exact hW.hQ (q - S.card) (activate b S)
    · have hposS : 0 < S.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hposS
      set S' := S.erase x
      have hcard' : S'.card = S.card - 1 := Finset.card_erase_of_mem hx
      have hS' : S' ∈ validActs q b :=
        mem_validActs.mpr ⟨by omega, fun m hm => hfree m (Finset.mem_of_mem_erase hm)⟩
      refine le_trans (Finset.inf'_le _ hS') ?_
      have hqeq : q - S'.card = q + 1 - S.card := by omega
      rw [hqeq]
      exact hW.hB _ _ _ (activate_mono_S b (Finset.erase_subset x S))
  · intro q b₁ b₂ hb
    unfold bellmanV
    refine Finset.le_inf' _ _ fun S hS => ?_
    rcases mem_validActs.mp hS with ⟨hcard, hfree⟩
    have hS' : S ∈ validActs q b₁ := by
      refine mem_validActs.mpr ⟨hcard, fun i hi => ?_⟩
      cases h1 : b₁ i
      · rfl
      · exact absurd (hb i h1) (by rw [hfree i hi]; decide)
    refine le_trans (Finset.inf'_le _ hS') ?_
    exact hW.hB (q - S.card) _ _ (activate_mono_b S hb)
  · intro q b i j hij hi hj
    unfold bellmanV
    set b₁ := Function.update b i true
    set b₂ := Function.update b j true
    refine Finset.le_inf' _ _ fun S hS => ?_
    rcases mem_validActs.mp hS with ⟨hcard, hfree⟩
    have hjS : j ∉ S := fun hjmem => by
      have h := hfree j hjmem
      simp [b₂] at h
    by_cases hiS : i ∈ S
    · set S' := insert j (S.erase i)
      have hj_erase : j ∉ S.erase i := fun h => hjS (Finset.mem_of_mem_erase h)
      have hcard' : S'.card = S.card := by
        have h1 : S'.card = (S.erase i).card + 1 := Finset.card_insert_of_notMem hj_erase
        have h2 : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hiS
        have h3 : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
        omega
      have hS' : S' ∈ validActs q b₁ := by
        refine mem_validActs.mpr ⟨by omega, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · simp [b₁, (ne_of_lt hij).symm, hj]
        · have hmi : m ≠ i := Finset.ne_of_mem_erase hm'
          have hmS : m ∈ S := Finset.mem_of_mem_erase hm'
          have hmj : m ≠ j := fun h => hjS (h ▸ hmS)
          have hbm := hfree m hmS
          simp [b₂, hmj] at hbm
          simp [b₁, hmi, hbm]
      refine le_trans (Finset.inf'_le _ hS') ?_
      have hact : activate b₁ S' = activate b₂ S := by
        funext m
        by_cases hmi : m = i
        · subst hmi
          simp [activate, b₁, hiS]
        · by_cases hmj : m = j
          · subst hmj
            simp [activate, b₂, S']
          · simp [activate, b₁, b₂, S', hmi, hmj]
      rw [hcard', hact]
    · have hS' : S ∈ validActs q b₁ := by
        refine mem_validActs.mpr ⟨hcard, fun m hm => ?_⟩
        have hmi : m ≠ i := fun h => hiS (h ▸ hm)
        have hmj : m ≠ j := fun h => hjS (h ▸ hm)
        have hbm := hfree m hm
        simp [b₂, hmj] at hbm
        simp [b₁, hmi, hbm]
      refine le_trans (Finset.inf'_le _ hS') ?_
      rw [activate_update_true, activate_update_true]
      refine hW.hF (q - S.card) (activate b S) i j hij ?_ ?_
      · simp [activate, hi, hiS]
      · simp [activate, hj, hjS]
  · intro q b hz
    unfold bellmanV
    set z : Fin k := ⟨0, hk⟩
    set b₁ := Function.update b z true
    refine Finset.le_inf' _ _ fun S hS => ?_
    rcases mem_validActs.mp hS with ⟨hcard, hfree⟩
    by_cases hzS : z ∈ S
    · set S' := S.erase z
      have hcard' : S'.card = S.card - 1 := Finset.card_erase_of_mem hzS
      have hposS : 0 < S.card := Finset.card_pos.mpr ⟨z, hzS⟩
      have hS' : S' ∈ validActs q b₁ := by
        refine mem_validActs.mpr ⟨by omega, fun m hm => ?_⟩
        have hmz : m ≠ z := Finset.ne_of_mem_erase hm
        have hmS : m ∈ S := Finset.mem_of_mem_erase hm
        simp [b₁, hmz, hfree m hmS]
      refine le_trans (Finset.inf'_le _ hS') ?_
      have hqeq : q - S'.card = q + 1 - S.card := by omega
      have hact : activate b₁ S' = activate b S := by
        funext m
        by_cases hmz : m = z
        · subst hmz
          simp [activate, b₁, hzS]
        · simp [activate, b₁, S', hmz]
      rw [hqeq, hact]
    · by_cases hle : S.card ≤ q
      · have hS' : S ∈ validActs q b₁ := by
          refine mem_validActs.mpr ⟨hle, fun m hm => ?_⟩
          have hmz : m ≠ z := fun h => hzS (h ▸ hm)
          simp [b₁, hmz, hfree m hm]
        refine le_trans (Finset.inf'_le _ hS') ?_
        have hqeq : q + 1 - S.card = (q - S.card) + 1 := by omega
        rw [hqeq, activate_update_true]
        refine hW.hN (q - S.card) (activate b S) ?_
        simp [activate]
        exact ⟨hz, hzS⟩
      · have hposS : 0 < S.card := by omega
        obtain ⟨j, hjS⟩ := Finset.card_pos.mp hposS
        have hzj : z < j := by
          have hjne : j ≠ z := fun h => hzS (h ▸ hjS)
          rw [Fin.lt_def]
          exact Nat.pos_of_ne_zero (fun h0 => hjne (Fin.ext h0))
        set S' := S.erase j
        have hcard' : S'.card = S.card - 1 := Finset.card_erase_of_mem hjS
        have hS' : S' ∈ validActs q b₁ := by
          refine mem_validActs.mpr ⟨by omega, fun m hm => ?_⟩
          have hmS : m ∈ S := Finset.mem_of_mem_erase hm
          have hmz : m ≠ z := fun h => hzS (h ▸ hmS)
          simp [b₁, hmz, hfree m hmS]
        refine le_trans (Finset.inf'_le _ hS') ?_
        have hqeq : q - S'.card = q + 1 - S.card := by omega
        have hactS : activate b S = Function.update (activate b S') j true := by
          conv_lhs => rw [← Finset.insert_erase hjS]
          exact activate_insert b j S'
        rw [hqeq, activate_update_true, hactS]
        refine hW.hF _ (activate b S') z j hzj ?_ ?_
        · have hzS' : z ∉ S' := fun h => hzS (Finset.mem_of_mem_erase h)
          simp [activate, hz, hzS']
        · simp [activate, S', hfree j hjS]

private lemma optVal_struct {k : ℕ} (hk : 0 < k) {lam beta : ℚ} {mu : Fin k → ℚ}
    (hmu : StrictAnti mu) (hpos : ∀ i, 0 < mu i) (hl : 0 < lam) (hbeta : 0 ≤ beta) :
    ∀ n, StructProps hk (optVal lam mu beta n)
  | 0 => ⟨fun _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  | n + 1 =>
    bellmanV_preserves hk
      (bellmanW_preserves hk hmu hpos hl hbeta (optVal_struct hk hmu hpos hl hbeta n))

private lemma optVal_succ_le {k : ℕ} {lam beta : ℚ} {mu : Fin k → ℚ}
    (n q : ℕ) (b : Fin k → Bool) {S : Finset (Fin k)} (hS : S ∈ validActs q b) :
    optVal lam mu beta (n + 1) q b ≤
      bellmanW lam mu beta (optVal lam mu beta n) (q - S.card) (activate b S) := by
  change bellmanV lam mu beta (optVal lam mu beta n) q b ≤ _
  unfold bellmanV
  exact Finset.inf'_le _ hS

private lemma exists_structured_optAct {k : ℕ} (hk : 0 < k) {lam beta : ℚ} {mu : Fin k → ℚ}
    (hmu : StrictAnti mu) (hpos : ∀ i, 0 < mu i) (hl : 0 < lam) (hbeta : 0 ≤ beta)
    (n q : ℕ) (b : Fin k → Bool) :
    ∃ S : Finset (Fin k),
      IsOptimalAct lam mu beta n q b S ∧
      UsesFastestFreeAct b S ∧
      NeverIdlesFastestAct hk q b S := by
  set W := bellmanW lam mu beta (optVal lam mu beta n)
  have hW : StructProps hk W :=
    bellmanW_preserves hk hmu hpos hl hbeta (optVal_struct hk hmu hpos hl hbeta n)
  have hne_valid : (validActs q b).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, fun _ h => absurd h (by simp)⟩⟩
  set optActs := (validActs q b).filter
    (fun S => W (q - S.card) (activate b S) = optVal lam mu beta (n + 1) q b)
  have hne_opt : optActs.Nonempty := by
    have hVeq : optVal lam mu beta (n + 1) q b =
        (validActs q b).inf' hne_valid (fun T => W (q - T.card) (activate b T)) := rfl
    obtain ⟨S₀, hS₀, hEq₀⟩ :=
      Finset.exists_mem_eq_inf' hne_valid (fun T => W (q - T.card) (activate b T))
    exact ⟨S₀, Finset.mem_filter.mpr ⟨hS₀, hEq₀.symm.trans hVeq.symm⟩⟩
  let obj : Finset (Fin k) → ℕ := fun S => (q - S.card) + ∑ m ∈ S, m.val
  obtain ⟨S, hS_opt, hS_min⟩ := Finset.exists_min_image optActs obj hne_opt
  have hS_valid : S ∈ validActs q b := (Finset.mem_filter.mp hS_opt).1
  have hS_val : W (q - S.card) (activate b S) = optVal lam mu beta (n + 1) q b :=
    (Finset.mem_filter.mp hS_opt).2
  rcases mem_validActs.mp hS_valid with ⟨hScard, hSfree⟩
  have hOpt : IsOptimalAct lam mu beta n q b S := ⟨⟨hScard, hSfree⟩, hS_val⟩
  have hUses : UsesFastestFreeAct b S := by
    intro i j hi hjS hij
    by_contra hiS
    set S' := insert i (S.erase j)
    have hi_erase : i ∉ S.erase j := fun h => hiS (Finset.mem_of_mem_erase h)
    have hcard' : S'.card = S.card := by
      have h1 : S'.card = (S.erase j).card + 1 := Finset.card_insert_of_notMem hi_erase
      have h2 : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hjS
      have h3 : 0 < S.card := Finset.card_pos.mpr ⟨j, hjS⟩
      omega
    have hS'_valid : S' ∈ validActs q b := by
      refine mem_validActs.mpr ⟨by omega, fun m hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hi
      · exact hSfree m (Finset.mem_of_mem_erase hm')
    have hle1 : W (q - S'.card) (activate b S') ≤ optVal lam mu beta (n + 1) q b := by
      rw [← hS_val, hcard']
      have hact' : activate b S' = Function.update (activate b (S.erase j)) i true :=
        activate_insert b i (S.erase j)
      have hact : activate b S = Function.update (activate b (S.erase j)) j true := by
        conv_lhs => rw [← Finset.insert_erase hjS]
        exact activate_insert b j (S.erase j)
      rw [hact', hact]
      refine hW.hF (q - S.card) (activate b (S.erase j)) i j hij ?_ ?_
      · simp [activate, hi, hi_erase]
      · simp [activate, hSfree j hjS]
    have hle2 : optVal lam mu beta (n + 1) q b ≤ W (q - S'.card) (activate b S') :=
      optVal_succ_le n q b hS'_valid
    have hS'_opt : S' ∈ optActs :=
      Finset.mem_filter.mpr ⟨hS'_valid, le_antisymm hle1 hle2⟩
    have hmin := hS_min S' hS'_opt
    have hsum' : ∑ m ∈ S', m.val = i.val + ∑ m ∈ S.erase j, m.val :=
      Finset.sum_insert hi_erase
    have hsum : ∑ m ∈ S, m.val = j.val + ∑ m ∈ S.erase j, m.val :=
      (Finset.add_sum_erase S (fun m : Fin k => m.val) hjS).symm
    have hlt : i.val < j.val := hij
    dsimp only [obj] at hmin
    omega
  have hNever : NeverIdlesFastestAct hk q b S := by
    intro hq hz
    set z : Fin k := ⟨0, hk⟩
    by_contra hzS
    by_cases hlt : S.card < q
    · set S' := insert z S
      have hcard' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hzS
      have hS'_valid : S' ∈ validActs q b := by
        refine mem_validActs.mpr ⟨by omega, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact hz
        · exact hSfree m hm'
      have hle1 : W (q - S'.card) (activate b S') ≤ optVal lam mu beta (n + 1) q b := by
        rw [← hS_val]
        have hqeq : q - S.card = (q - S'.card) + 1 := by omega
        rw [hqeq, activate_insert]
        refine hW.hN (q - S'.card) (activate b S) ?_
        simp [activate]
        exact ⟨hz, hzS⟩
      have hle2 : optVal lam mu beta (n + 1) q b ≤ W (q - S'.card) (activate b S') :=
        optVal_succ_le n q b hS'_valid
      have hS'_opt : S' ∈ optActs :=
        Finset.mem_filter.mpr ⟨hS'_valid, le_antisymm hle1 hle2⟩
      have hmin := hS_min S' hS'_opt
      have hsum' : ∑ m ∈ S', m.val = z.val + ∑ m ∈ S, m.val := Finset.sum_insert hzS
      have hzval : z.val = 0 := rfl
      dsimp only [obj] at hmin
      omega
    · have hposS : 0 < S.card := by omega
      obtain ⟨j, hjS⟩ := Finset.card_pos.mp hposS
      have hzj : z < j := by
        have hjne : j ≠ z := fun h => hzS (h ▸ hjS)
        rw [Fin.lt_def]
        exact Nat.pos_of_ne_zero (fun h0 => hjne (Fin.ext h0))
      exact hzS (hUses z j hz hjS hzj)
  exact ⟨S, hOpt, hUses, hNever⟩

end OMA_g_slow_server_threshold_proof

theorem OMA.solution : type_of% @OMA.S_g_slow_server_threshold.main := by
  intro k hk lam beta mu hmu hpos hl hbeta n
  have hS := OMA_g_slow_server_threshold_proof.optVal_struct hk hmu hpos hl hbeta n
  exact ⟨hS.hQ, hS.hB, hS.hF, hS.hN,
    OMA_g_slow_server_threshold_proof.exists_structured_optAct hk hmu hpos hl hbeta n⟩
