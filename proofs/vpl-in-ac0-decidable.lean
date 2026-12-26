import OMAStatements.S_vpl_in_ac0_decidable

open OMA.S_vpl_in_ac0_decidable

namespace OMA.P_vpl_in_ac0_decidable

/-! ### Part 1: Simplified stack semantics for `dyckDVPA` -/

private def dyckStep {k m : ℕ} (h : ℕ) (st : Option (List (Fin k))) (a : DyckSym k m) :
    Option (List (Fin k)) :=
  match st with
  | none => none
  | some stk =>
      match a with
      | .call c => if stk.length < h then some (c :: stk) else none
      | .ret c =>
          match stk with
          | c' :: rest => if c = c' then some rest else none
          | [] => none
      | .internal _ => some stk

private def dyckRun {k m : ℕ} (h : ℕ) (st : Option (List (Fin k))) (w : List (DyckSym k m)) :
    Option (List (Fin k)) :=
  w.foldl (dyckStep h) st

private lemma dyckRun_nil {k m : ℕ} (h : ℕ) (st : Option (List (Fin k))) :
    dyckRun h st ([] : List (DyckSym k m)) = st := rfl

private lemma dyckRun_cons {k m : ℕ} (h : ℕ) (st : Option (List (Fin k)))
    (a : DyckSym k m) (t : List (DyckSym k m)) :
    dyckRun h st (a :: t) = dyckRun h (dyckStep h st a) t := rfl

private lemma dyckRun_none {k m : ℕ} (h : ℕ) (w : List (DyckSym k m)) :
    dyckRun h none w = none := by
  induction w with
  | nil => rfl
  | cons a t ih => exact ih

private lemma dyckRun_append {k m : ℕ} (h : ℕ) (st : Option (List (Fin k)))
    (u v : List (DyckSym k m)) :
    dyckRun h st (u ++ v) = dyckRun h (dyckRun h st u) v := by
  simp [dyckRun, List.foldl_append]

private def cfgRel {k h : ℕ} (cfg : Option (Fin (h + 1)) × List (Option (Fin k)))
    (st : Option (List (Fin k))) : Prop :=
  match st with
  | none => cfg.1 = none
  | some stk =>
      ∃ (hd : stk.length ≤ h),
        cfg = (some ⟨stk.length, Nat.lt_succ_of_le hd⟩, stk.map some)

private lemma step_cfgRel {k m h : ℕ}
    {cfg : Option (Fin (h + 1)) × List (Option (Fin k))}
    {st : Option (List (Fin k))} (hr : cfgRel cfg st) (a : DyckSym k m) :
    cfgRel ((dyckDVPA k m h).step cfg a) (dyckStep h st a) := by
  cases st with
  | none =>
      simp only [cfgRel] at hr
      cases a with
      | call c => simp [DVPA.step, dyckDVPA, DyckSym.kind, dyckStep, cfgRel, hr]
      | ret c =>
          rcases cfg with ⟨q, stk⟩
          simp only at hr
          subst hr
          cases stk <;> simp [DVPA.step, dyckDVPA, DyckSym.kind, dyckStep, cfgRel]
      | internal x => simp [DVPA.step, dyckDVPA, DyckSym.kind, dyckStep, cfgRel, hr]
  | some stk =>
      rcases hr with ⟨hd, rfl⟩
      cases a with
      | call c =>
          by_cases hlt : stk.length < h
          · simp only [DVPA.step, dyckDVPA, DyckSym.kind, dyckStep, hlt, ↓reduceDIte, ↓reduceIte,
              cfgRel]
            exact ⟨hlt, by simp⟩
          · simp [DVPA.step, dyckDVPA, DyckSym.kind, dyckStep, hlt, cfgRel]
      | ret c =>
          cases stk with
          | nil =>
              simp [DVPA.step, dyckDVPA, DyckSym.kind, dyckStep, cfgRel]
          | cons c' rest =>
              by_cases hcc : c = c'
              · subst hcc
                have hle : rest.length ≤ h := by
                  simp only [List.length_cons] at hd
                  omega
                simp only [DVPA.step, dyckDVPA, DyckSym.kind, dyckStep, List.map_cons,
                  List.length_cons, Nat.zero_lt_succ, and_self, ↓reduceIte, cfgRel]
                exact ⟨hle, by simp⟩
              · simp [DVPA.step, dyckDVPA, DyckSym.kind, dyckStep, hcc, cfgRel]
      | internal x =>
          refine ⟨hd, ?_⟩
          rfl

private lemma foldl_cfgRel {k m h : ℕ} (w : List (DyckSym k m))
    {cfg : Option (Fin (h + 1)) × List (Option (Fin k))}
    {st : Option (List (Fin k))} (hr : cfgRel cfg st) :
    cfgRel (w.foldl (dyckDVPA k m h).step cfg) (dyckRun h st w) := by
  induction w generalizing cfg st with
  | nil => exact hr
  | cons a t ih => exact ih (step_cfgRel hr a)

private lemma language_iff_dyckRun {k m h : ℕ} (w : List (DyckSym k m)) :
    (dyckDVPA k m h).language w ↔ dyckRun h (some []) w = some [] := by
  have hr : cfgRel ((dyckDVPA k m h).run w) (dyckRun h (some []) w) :=
    foldl_cfgRel w ⟨Nat.zero_le h, rfl⟩
  cases hrun : dyckRun h (some []) w with
  | none =>
      rw [hrun] at hr
      simp only [cfgRel] at hr
      rw [DVPA.language, hr]
      simp [dyckDVPA]
  | some stk =>
      rw [hrun] at hr
      rcases hr with ⟨_, heq⟩
      rw [DVPA.language, heq]
      simp [dyckDVPA]

/-! ### Part 2: Structural lemmas on `dyckRun` -/

private lemma dyckRun_mono {k m : ℕ} {h h' : ℕ} (hh : h ≤ h')
    {stk stk' : List (Fin k)} {w : List (DyckSym k m)}
    (hw : dyckRun h (some stk) w = some stk') :
    dyckRun h' (some stk) w = some stk' := by
  induction w generalizing stk with
  | nil => exact hw
  | cons a t ih =>
      rw [dyckRun_cons] at hw ⊢
      cases a with
      | call c =>
          simp only [dyckStep] at hw ⊢
          split_ifs at hw with h1
          · rw [if_pos (lt_of_lt_of_le h1 hh)]
            exact ih hw
          · rw [dyckRun_none] at hw; cases hw
      | ret c =>
          cases stk with
          | nil =>
              simp only [dyckStep] at hw
              rw [dyckRun_none] at hw; cases hw
          | cons c' rest =>
              simp only [dyckStep] at hw ⊢
              split_ifs at hw with hcc
              · rw [if_pos hcc]; exact ih hw
              · rw [dyckRun_none] at hw; cases hw
      | internal x =>
          simp only [dyckStep] at hw ⊢
          exact ih hw

private lemma dyckRun_stack_append {k m : ℕ} {h h' : ℕ} {base stk stk' : List (Fin k)}
    (hb : base.length + h ≤ h') {w : List (DyckSym k m)}
    (hw : dyckRun h (some stk) w = some stk') :
    dyckRun h' (some (stk ++ base)) w = some (stk' ++ base) := by
  induction w generalizing stk with
  | nil =>
      rw [dyckRun_nil] at hw ⊢
      injection hw with h; subst h; rfl
  | cons a t ih =>
      rw [dyckRun_cons] at hw ⊢
      cases a with
      | call c =>
          simp only [dyckStep] at hw ⊢
          split_ifs at hw with h1
          · have h2 : (stk ++ base).length < h' := by rw [List.length_append]; omega
            rw [if_pos h2]
            exact ih hw
          · rw [dyckRun_none] at hw; cases hw
      | ret c =>
          cases stk with
          | nil =>
              simp only [dyckStep] at hw
              rw [dyckRun_none] at hw; cases hw
          | cons c' rest =>
              simp only [List.cons_append, dyckStep] at hw ⊢
              split_ifs at hw with hcc
              · rw [if_pos hcc]; exact ih hw
              · rw [dyckRun_none] at hw; cases hw
      | internal x =>
          simp only [dyckStep] at hw ⊢
          exact ih hw

private def netCalls {k m : ℕ} : List (DyckSym k m) → ℤ
  | [] => 0
  | .call _ :: t => 1 + netCalls t
  | .ret _ :: t => -1 + netCalls t
  | .internal _ :: t => netCalls t

private lemma netCalls_append {k m : ℕ} (u v : List (DyckSym k m)) :
    netCalls (u ++ v) = netCalls u + netCalls v := by
  induction u with
  | nil => simp [netCalls]
  | cons a t ih =>
      cases a <;> simp [netCalls, ih] <;> omega

private lemma dyckRun_netCalls {k m h : ℕ} {stk stk' : List (Fin k)} {w : List (DyckSym k m)}
    (hw : dyckRun h (some stk) w = some stk') :
    (stk'.length : ℤ) = (stk.length : ℤ) + netCalls w := by
  induction w generalizing stk with
  | nil =>
      rw [dyckRun_nil] at hw
      injection hw with h; subst h; simp [netCalls]
  | cons a t ih =>
      rw [dyckRun_cons] at hw
      cases a with
      | call c =>
          simp only [dyckStep] at hw
          split_ifs at hw with h1
          · have hih := ih hw
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hih
            simp only [netCalls]
            omega
          · rw [dyckRun_none] at hw; cases hw
      | ret c =>
          cases stk with
          | nil =>
              simp only [dyckStep] at hw
              rw [dyckRun_none] at hw; cases hw
          | cons c' rest =>
              simp only [dyckStep] at hw
              split_ifs at hw with hcc
              · have hih := ih hw
                simp only [List.length_cons, Nat.cast_add, Nat.cast_one, netCalls]
                omega
              · rw [dyckRun_none] at hw; cases hw
      | internal x =>
          simp only [dyckStep] at hw
          have hih := ih hw
          simp only [netCalls]
          exact hih

private lemma dyckRun_prefix_some {k m h : ℕ} {stk stk' : List (Fin k)}
    {u v : List (DyckSym k m)} (hw : dyckRun h (some stk) (u ++ v) = some stk') :
    ∃ stk'', dyckRun h (some stk) u = some stk'' := by
  rw [dyckRun_append] at hw
  cases hu : dyckRun h (some stk) u with
  | none =>
      rw [hu, dyckRun_none] at hw
      cases hw
  | some stk'' => exact ⟨stk'', rfl⟩

private lemma dyckRun_prefix_nonneg {k m h : ℕ} {u v : List (DyckSym k m)}
    (hw : dyckRun h (some []) (u ++ v) = some []) :
    0 ≤ netCalls u := by
  obtain ⟨stk'', hu⟩ := dyckRun_prefix_some hw
  have hnc := dyckRun_netCalls hu
  simp only [List.length_nil, Nat.cast_zero, zero_add] at hnc
  omega

private lemma dyckRun_zero_iff {k m : ℕ} (w : List (DyckSym k m)) :
    dyckRun 0 (some []) w = some [] ↔ ∀ a ∈ w, ∃ x, a = .internal x := by
  induction w with
  | nil => simp [dyckRun]
  | cons a t ih =>
      rw [dyckRun_cons]
      cases a with
      | call c =>
          simp only [dyckStep, List.length_nil, Nat.not_lt_zero, ↓reduceIte, dyckRun_none,
            reduceCtorEq, false_iff, not_forall]
          exact ⟨.call c, by simp, fun ⟨_, h⟩ => by cases h⟩
      | ret c =>
          simp only [dyckStep, dyckRun_none, reduceCtorEq, false_iff, not_forall]
          exact ⟨.ret c, by simp, fun ⟨_, h⟩ => by cases h⟩
      | internal x =>
          simp only [dyckStep, List.mem_cons, forall_eq_or_imp]
          constructor
          · intro ht
            exact ⟨⟨x, rfl⟩, ih.mp ht⟩
          · rintro ⟨_, ht⟩
            exact ih.mpr ht

private lemma dyckRun_all_internal {k m h : ℕ} {stk : List (Fin k)} {w : List (DyckSym k m)}
    (hw : ∀ a ∈ w, ∃ x, a = .internal x) :
    dyckRun h (some stk) w = some stk := by
  induction w with
  | nil => rfl
  | cons a t ih =>
      obtain ⟨x, rfl⟩ := hw a (by simp)
      rw [dyckRun_cons]
      exact ih (fun b hb => hw b (by simp [hb]))

private lemma dyckRun_strip_bottom {k m h : ℕ} {c : Fin k}
    {w : List (DyckSym k m)} {s0 stk_end : List (Fin k)}
    (hnever : ∀ u v, w = u ++ v → dyckRun (h + 1) (some (s0 ++ [c])) u ≠ some [])
    (hw : dyckRun (h + 1) (some (s0 ++ [c])) w = some stk_end) :
    ∃ stk', stk_end = stk' ++ [c] ∧ dyckRun h (some s0) w = some stk' := by
  induction w generalizing s0 with
  | nil =>
      rw [dyckRun_nil] at hw
      injection hw with heq
      exact ⟨s0, heq.symm, rfl⟩
  | cons a t ih =>
      rw [dyckRun_cons] at hw
      cases a with
      | call c' =>
          simp only [dyckStep] at hw
          split_ifs at hw with h1
          · have hs0 : s0.length < h := by
              rw [List.length_append] at h1
              simp at h1
              omega
            have hnev' : ∀ u v, t = u ++ v →
                dyckRun (h + 1) (some ((c' :: s0) ++ [c])) u ≠ some [] := by
              intro u v huv
              have h0 := hnever (.call c' :: u) v (by simp [huv])
              rw [dyckRun_cons] at h0
              simpa [dyckStep, h1, hs0] using h0
            obtain ⟨stk', hstk, hrun⟩ := ih hnev' hw
            refine ⟨stk', hstk, ?_⟩
            rw [dyckRun_cons]
            simp only [dyckStep, hs0, ↓reduceIte]
            exact hrun
          · rw [dyckRun_none] at hw; cases hw
      | ret c' =>
          cases s0 with
          | nil =>
              simp only [List.nil_append, dyckStep] at hw
              split_ifs at hw with hcc
              · exfalso
                have h0 := hnever [DyckSym.ret c'] t rfl
                simp [dyckRun_cons, dyckRun_nil, dyckStep, hcc] at h0
              · rw [dyckRun_none] at hw; cases hw
          | cons c'' rest =>
              simp only [List.cons_append, dyckStep] at hw
              split_ifs at hw with hcc
              · have hnev' : ∀ u v, t = u ++ v →
                    dyckRun (h + 1) (some (rest ++ [c])) u ≠ some [] := by
                  intro u v huv
                  have h0 := hnever (.ret c' :: u) v (by simp [huv])
                  rw [dyckRun_cons] at h0
                  simpa [dyckStep, hcc] using h0
                obtain ⟨stk', hstk, hrun⟩ := ih hnev' hw
                refine ⟨stk', hstk, ?_⟩
                rw [dyckRun_cons]
                simp only [dyckStep, hcc, ↓reduceIte]
                exact hrun
              · rw [dyckRun_none] at hw; cases hw
      | internal x =>
          simp only [dyckStep] at hw
          have hnev' : ∀ u v, t = u ++ v →
              dyckRun (h + 1) (some (s0 ++ [c])) u ≠ some [] := by
            intro u v huv
            have h0 := hnever (.internal x :: u) v (by simp [huv])
            rw [dyckRun_cons] at h0
            simpa [dyckStep] using h0
          obtain ⟨stk', hstk, hrun⟩ := ih hnev' hw
          refine ⟨stk', hstk, ?_⟩
          rw [dyckRun_cons]
          exact hrun

private lemma first_empty_split {k m h : ℕ} {c : Fin k} {t : List (DyckSym k m)}
    (ht : dyckRun (h + 1) (some [c]) t = some []) :
    ∃ t₁ t₂, t = t₁ ++ .ret c :: t₂ ∧
      dyckRun h (some []) t₁ = some [] ∧
      dyckRun (h + 1) (some []) t₂ = some [] := by
  classical
  have hex : ∃ n, n ≤ t.length ∧ dyckRun (h + 1) (some [c]) (t.take n) = some [] :=
    ⟨t.length, le_rfl, by simpa using ht⟩
  let n₀ := Nat.find hex
  have hn₀ : n₀ ≤ t.length ∧ dyckRun (h + 1) (some [c]) (t.take n₀) = some [] :=
    Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have hz : n₀ = 0 := by omega
    have hrun := hn₀.2
    rw [hz] at hrun
    simp [dyckRun] at hrun
  let n₁ := n₀ - 1
  have hn₁_lt : n₁ < t.length := by omega
  let t₁ := t.take n₁
  let t₂ := t.drop (n₁ + 1)
  generalize ha_eq : t[n₁]'hn₁_lt = a
  have ht_eq : t = t₁ ++ a :: t₂ := by
    have h1 : t.take n₁ ++ t.drop n₁ = t := List.take_append_drop n₁ t
    have h2 : t.drop n₁ = t[n₁]'hn₁_lt :: t.drop (n₁ + 1) := List.drop_eq_getElem_cons hn₁_lt
    rw [ha_eq] at h2
    rw [h2] at h1
    exact h1.symm
  have htake_n₀ : t.take n₀ = t₁ ++ [a] := by
    have hsub : n₀ = n₁ + 1 := by omega
    rw [hsub, List.take_succ_eq_append_getElem hn₁_lt, ha_eq]
  have hrun_n₀ : dyckRun (h + 1) (some [c]) (t₁ ++ [a]) = some [] := by
    rw [← htake_n₀]
    exact hn₀.2
  obtain ⟨stk₁, hstk₁⟩ := dyckRun_prefix_some hrun_n₀
  have hnever : ∀ u v, t₁ = u ++ v → dyckRun (h + 1) (some ([] ++ [c])) u ≠ some [] := by
    intro u v huv
    have hu_len : u.length ≤ n₁ := by
      have hlen : t₁.length = n₁ := by simp [t₁]; omega
      rw [huv, List.length_append] at hlen
      omega
    have hu_eq : u = t.take u.length :=
      calc u = t₁.take u.length := by rw [huv, List.take_left]
        _ = t.take u.length := by simp [t₁, List.take_take, Nat.min_eq_left hu_len]
    rw [List.nil_append, hu_eq]
    intro heq
    have hmin := Nat.find_min hex (show u.length < n₀ by omega)
    exact hmin ⟨by omega, heq⟩
  obtain ⟨stk', hstk'_eq, hrun_t₁⟩ := dyckRun_strip_bottom hnever (by simpa using hstk₁)
  have ha_step : dyckStep (h + 1) (some (stk' ++ [c])) a = some [] := by
    have h1 := hrun_n₀
    rw [dyckRun_append, hstk₁, hstk'_eq] at h1
    simpa [dyckRun_cons, dyckRun_nil] using h1
  cases a with
  | call c' =>
      simp only [dyckStep] at ha_step
      split_ifs at ha_step <;> cases ha_step
  | internal x =>
      simp only [dyckStep] at ha_step
      injection ha_step with heq
      have hlen := congrArg List.length heq
      simp at hlen
  | ret c' =>
      cases stk' with
      | cons x xs =>
          simp only [List.cons_append, dyckStep] at ha_step
          split_ifs at ha_step with hcc
          injection ha_step with heq
          have hlen := congrArg List.length heq
          simp at hlen
      | nil =>
          simp only [List.nil_append, dyckStep] at ha_step
          split_ifs at ha_step with hcc
          subst hcc
          refine ⟨t₁, t₂, ht_eq, hrun_t₁, ?_⟩
          have htot : t = (t₁ ++ [DyckSym.ret c']) ++ t₂ := by simpa [List.append_assoc] using ht_eq
          rw [htot, dyckRun_append, hrun_n₀] at ht
          exact ht

private lemma list_split_first_noninternal {k m : ℕ} (w : List (DyckSym k m)) :
    (∀ a ∈ w, ∃ x, a = .internal x) ∨
    ∃ u a v, w = u ++ a :: v ∧ (∀ b ∈ u, ∃ x, b = .internal x) ∧ (∀ x, a ≠ .internal x) := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons a t ih =>
      cases a with
      | call c =>
          exact Or.inr ⟨[], .call c, t, rfl, by simp, fun _ h => by cases h⟩
      | ret c =>
          exact Or.inr ⟨[], .ret c, t, rfl, by simp, fun _ h => by cases h⟩
      | internal x =>
          rcases ih with hall | ⟨u, b, v, ht, hu, hb⟩
          · refine Or.inl ?_
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact ⟨x, rfl⟩
            · exact hall y hy
          · refine Or.inr ⟨.internal x :: u, b, v, by simp [ht], ?_, hb⟩
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact ⟨x, rfl⟩
            · exact hu y hy

/-! ### Part 3: Slice helpers and exact first-order characterization -/

private def slice {α : Type} (w : List α) (l r : ℕ) : List α :=
  (w.take r).drop l

private lemma slice_length {α : Type} (w : List α) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ w.length) :
    (slice w l r).length = r - l := by
  simp [slice, List.length_drop, List.length_take]
  omega

private lemma slice_getElem? {α : Type} (w : List α) (l r t : ℕ) :
    (slice w l r)[t]? = if l + t < r then w[l + t]? else none := by
  simp only [slice, List.getElem?_drop, List.getElem?_take]

private lemma slice_slice {α : Type} (w : List α) {l r a b : ℕ}
    (hb : l + b ≤ r) :
    slice (slice w l r) a b = slice w (l + a) (l + b) := by
  simp only [slice]
  rw [List.take_drop, List.take_take, Nat.min_eq_left hb, List.drop_drop]

private lemma slice_full {α : Type} (w : List α) :
    slice w 0 w.length = w := by
  simp [slice]

private lemma slice_append_left {α : Type} (u v : List α) {a b : ℕ} (hb : b ≤ u.length) :
    slice (u ++ v) a b = slice u a b := by
  simp [slice, List.take_append_of_le_length hb]

private lemma slice_append_right {α : Type} (u v : List α) {a b : ℕ} (ha : u.length ≤ a) :
    slice (u ++ v) a b = slice v (a - u.length) (b - u.length) := by
  simp only [slice]
  by_cases hbu : b ≤ u.length
  · have h1 : (u ++ v).take b = u.take b := List.take_append_of_le_length hbu
    rw [h1]
    have h2 : (u.take b).drop a = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]
      omega
    have h3 : b - u.length = 0 := by omega
    rw [h2, h3]
    simp
  · have hbu' : u.length ≤ b := by omega
    rw [List.take_append, List.take_of_length_le hbu', List.drop_append]
    have hnil : u.drop a = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hnil, List.nil_append]

private lemma slice_append_split {α : Type} (w : List α) {l m r : ℕ}
    (hlm : l ≤ m) (hmr : m ≤ r) :
    slice w l m ++ slice w m r = slice w l r := by
  simp only [slice]
  have h1 : (w.take r).take m = w.take m := by
    rw [List.take_take, Nat.min_eq_left hmr]
  have h2 : (w.take r).drop l =
      ((w.take r).drop l).take (m - l) ++ ((w.take r).drop l).drop (m - l) :=
    (List.take_append_drop (m - l) ((w.take r).drop l)).symm
  rw [h2]
  congr 1
  · rw [List.take_drop, show l + (m - l) = m by omega, h1]
  · rw [List.drop_drop, show l + (m - l) = m by omega]

private lemma slice_singleton_of_getElem? {α : Type} {w : List α} {i : ℕ} {a : α}
    (h : w[i]? = some a) :
    slice w i (i + 1) = [a] := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp h
  simp only [slice]
  rw [List.take_succ_eq_append_getElem hi, List.drop_append]
  have hlen : (w.take i).length = i := List.length_take_of_le (by omega)
  rw [show (w.take i).drop i = [] by rw [List.drop_eq_nil_iff]; omega, hlen, Nat.sub_self, hget]
  simp

private def dyckMatchCond {k m : ℕ} (h : ℕ) (w : List (DyckSym k m)) : Prop :=
  (∀ (i : ℕ) (c : Fin k), w[i]? = some (.call c) →
    ∃ (j : ℕ), i < j ∧ w[j]? = some (.ret c) ∧
      dyckRun h (some []) (slice w (i + 1) j) = some []) ∧
  (∀ (j : ℕ) (c : Fin k), w[j]? = some (.ret c) →
    ∃ (i : ℕ), i < j ∧ w[i]? = some (.call c) ∧
      dyckRun h (some []) (slice w (i + 1) j) = some [])

private lemma dyckMatchCond_mono {k m : ℕ} {h h' : ℕ} (hh : h ≤ h') {w : List (DyckSym k m)}
    (hc : dyckMatchCond h w) : dyckMatchCond h' w := by
  refine ⟨fun i c hi => ?_, fun j c hj => ?_⟩
  · obtain ⟨j, hij, hj, hrun⟩ := hc.1 i c hi
    exact ⟨j, hij, hj, dyckRun_mono hh hrun⟩
  · obtain ⟨i, hij, hi, hrun⟩ := hc.2 j c hj
    exact ⟨i, hij, hi, dyckRun_mono hh hrun⟩

private lemma dyckMatchCond_of_all_internal {k m : ℕ} (h : ℕ) {w : List (DyckSym k m)}
    (hall : ∀ a ∈ w, ∃ x, a = .internal x) : dyckMatchCond h w := by
  constructor
  · intro i c hi
    obtain ⟨hi', hget⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨x, hx⟩ := hall (w[i]'hi') (List.getElem_mem hi')
    rw [hget] at hx; cases hx
  · intro j c hj
    obtain ⟨hj', hget⟩ := List.getElem?_eq_some_iff.mp hj
    obtain ⟨x, hx⟩ := hall (w[j]'hj') (List.getElem_mem hj')
    rw [hget] at hx; cases hx

private lemma dyckRun_succ_forward {k m : ℕ} (h : ℕ) :
    ∀ (n : ℕ) (w : List (DyckSym k m)), w.length ≤ n →
      dyckRun (h + 1) (some []) w = some [] → dyckMatchCond h w := by
  induction h with
  | zero =>
      intro n
      induction n with
      | zero =>
          intro w hlen _
          have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hw
          exact dyckMatchCond_of_all_internal 0 (by simp)
      | succ n ihn =>
          intro w hlen hrun
          rcases list_split_first_noninternal w with hall | ⟨u, a, v, hw_eq, hu, ha⟩
          · exact dyckMatchCond_of_all_internal 0 hall
          · subst hw_eq
            have hru : dyckRun 1 (some []) u = some [] := dyckRun_all_internal hu
            rw [dyckRun_append, hru] at hrun
            cases a with
            | internal x => exact absurd rfl (ha x)
            | ret c => simp [dyckRun_cons, dyckStep, dyckRun_none] at hrun
            | call c =>
                have hrun_v : dyckRun 1 (some [c]) v = some [] := by
                  simpa [dyckRun_cons, dyckStep] using hrun
                obtain ⟨t₁, t₂, hv_eq, ht₁, ht₂⟩ := first_empty_split hrun_v
                subst hv_eq
                have ht₁_cond : dyckMatchCond 0 t₁ :=
                  dyckMatchCond_of_all_internal 0 ((dyckRun_zero_iff t₁).mp ht₁)
                have ht₂_cond : dyckMatchCond 0 t₂ := ihn t₂ (by simp at hlen; omega) ht₂
                let L := u.length
                let Q := L + 1 + t₁.length
                have hsplit1 : u ++ .call c :: (t₁ ++ .ret c :: t₂) =
                    (u ++ [DyckSym.call c]) ++ (t₁ ++ [DyckSym.ret c]) ++ t₂ := by
                  simp [List.append_assoc]
                have hlen1 : (u ++ [DyckSym.call c]).length = L + 1 := by simp [L]
                have hlen2 : ((u ++ [DyckSym.call c]) ++ (t₁ ++ [DyckSym.ret c])).length = Q + 1 := by
                  simp [Q, L]; omega
                have hgetL : (u ++ .call c :: (t₁ ++ .ret c :: t₂))[L]? = some (.call c) := by
                  simp [L]
                have hgetQ : (u ++ .call c :: (t₁ ++ .ret c :: t₂))[Q]? = some (.ret c) := by
                  rw [hsplit1, List.getElem?_append_left (by simp [Q, L]; omega),
                    List.getElem?_append_right (by simp [Q, L])]
                  simp [Q, L]
                have hslLQ : slice (u ++ .call c :: (t₁ ++ .ret c :: t₂)) (L + 1) Q = t₁ := by
                  rw [show u ++ .call c :: (t₁ ++ .ret c :: t₂) =
                    (u ++ [DyckSym.call c]) ++ (t₁ ++ .ret c :: t₂) by simp [List.append_assoc]]
                  rw [slice_append_right (u ++ [DyckSym.call c]) (t₁ ++ .ret c :: t₂) (by rw [hlen1]),
                    hlen1, Nat.sub_self, show Q - (L + 1) = t₁.length by omega,
                    slice_append_left t₁ (.ret c :: t₂) le_rfl, slice_full]
                have hget_mid : ∀ idx, L + 1 ≤ idx → idx < Q →
                    (u ++ .call c :: (t₁ ++ .ret c :: t₂))[idx]? = t₁[idx - (L + 1)]? := by
                  intro idx h1 h2
                  rw [hsplit1, List.getElem?_append_left (by simp [Q, L]; omega),
                    List.getElem?_append_right (by simp [L]; omega),
                    List.getElem?_append_left (by simp [Q, L]; omega)]
                  simp [L]
                have hget_right : ∀ idx, Q + 1 ≤ idx →
                    (u ++ .call c :: (t₁ ++ .ret c :: t₂))[idx]? = t₂[idx - (Q + 1)]? := by
                  intro idx h1
                  rw [hsplit1, List.getElem?_append_right (by rw [hlen2]; omega), hlen2]
                constructor
                · intro i c' hi
                  by_cases hiL : i < L
                  · rw [List.getElem?_append_left hiL] at hi
                    obtain ⟨hi', hget⟩ := List.getElem?_eq_some_iff.mp hi
                    obtain ⟨x, hx⟩ := hu (u[i]'hi') (List.getElem_mem hi')
                    rw [hget] at hx; cases hx
                  · by_cases hiEq : i = L
                    · subst hiEq
                      rw [hgetL] at hi
                      injection hi with h1; injection h1 with hcc; subst hcc
                      exact ⟨Q, by omega, hgetQ, by rw [hslLQ]; exact ht₁⟩
                    · by_cases hiQ : i < Q
                      · rw [hget_mid i (by omega) hiQ] at hi
                        obtain ⟨j', hij', hj'ret, hj'run⟩ := ht₁_cond.1 (i - (L + 1)) c' hi
                        obtain ⟨hj'lt, _⟩ := List.getElem?_eq_some_iff.mp hj'ret
                        refine ⟨L + 1 + j', by omega, ?_, ?_⟩
                        · rw [hget_mid (L + 1 + j') (by omega) (by omega)]
                          simpa using hj'ret
                        · rw [show u ++ .call c :: (t₁ ++ .ret c :: t₂) =
                            (u ++ [DyckSym.call c]) ++ (t₁ ++ .ret c :: t₂) by simp [List.append_assoc]]
                          rw [slice_append_right (u ++ [DyckSym.call c]) _ (by rw [hlen1]; omega),
                            hlen1, show i + 1 - (L + 1) = i - (L + 1) + 1 by omega,
                            show L + 1 + j' - (L + 1) = j' by omega,
                            slice_append_left t₁ (.ret c :: t₂) (by omega)]
                          exact hj'run
                      · by_cases hiQeq : i = Q
                        · subst hiQeq; rw [hgetQ] at hi; cases hi
                        · rw [hget_right i (by omega)] at hi
                          obtain ⟨j', hij', hj'ret, hj'run⟩ := ht₂_cond.1 (i - (Q + 1)) c' hi
                          refine ⟨Q + 1 + j', by omega, ?_, ?_⟩
                          · rw [hget_right (Q + 1 + j') (by omega)]
                            simpa using hj'ret
                          · rw [hsplit1, slice_append_right _ t₂ (by rw [hlen2]; omega), hlen2]
                            rw [show i + 1 - (Q + 1) = i - (Q + 1) + 1 by omega,
                              show Q + 1 + j' - (Q + 1) = j' by omega]
                            exact hj'run
                · intro j c' hj
                  by_cases hjL : j < L
                  · rw [List.getElem?_append_left hjL] at hj
                    obtain ⟨hj', hget⟩ := List.getElem?_eq_some_iff.mp hj
                    obtain ⟨x, hx⟩ := hu (u[j]'hj') (List.getElem_mem hj')
                    rw [hget] at hx; cases hx
                  · by_cases hjEq : j = L
                    · subst hjEq; rw [hgetL] at hj; cases hj
                    · by_cases hjQ : j < Q
                      · rw [hget_mid j (by omega) hjQ] at hj
                        obtain ⟨i', hij', hi'call, hi'run⟩ := ht₁_cond.2 (j - (L + 1)) c' hj
                        refine ⟨L + 1 + i', by omega, ?_, ?_⟩
                        · rw [hget_mid (L + 1 + i') (by omega) (by omega)]
                          simpa using hi'call
                        · rw [show u ++ .call c :: (t₁ ++ .ret c :: t₂) =
                            (u ++ [DyckSym.call c]) ++ (t₁ ++ .ret c :: t₂) by simp [List.append_assoc]]
                          rw [slice_append_right (u ++ [DyckSym.call c]) _ (by rw [hlen1]; omega),
                            hlen1, show L + 1 + i' + 1 - (L + 1) = i' + 1 by omega,
                            slice_append_left t₁ (.ret c :: t₂) (by omega)]
                          exact hi'run
                      · by_cases hjQeq : j = Q
                        · subst hjQeq
                          rw [hgetQ] at hj
                          injection hj with h1; injection h1 with hcc; subst hcc
                          exact ⟨L, by omega, hgetL, by rw [hslLQ]; exact ht₁⟩
                        · rw [hget_right j (by omega)] at hj
                          obtain ⟨i', hij', hi'call, hi'run⟩ := ht₂_cond.2 (j - (Q + 1)) c' hj
                          refine ⟨Q + 1 + i', by omega, ?_, ?_⟩
                          · rw [hget_right (Q + 1 + i') (by omega)]
                            simpa using hi'call
                          · rw [hsplit1, slice_append_right _ t₂ (by rw [hlen2]; omega), hlen2]
                            rw [show Q + 1 + i' + 1 - (Q + 1) = i' + 1 by omega]
                            exact hi'run
  | succ h ihh =>
      intro n
      induction n with
      | zero =>
          intro w hlen _
          have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hw
          exact dyckMatchCond_of_all_internal (h + 1) (by simp)
      | succ n ihn =>
          intro w hlen hrun
          rcases list_split_first_noninternal w with hall | ⟨u, a, v, hw_eq, hu, ha⟩
          · exact dyckMatchCond_of_all_internal (h + 1) hall
          · subst hw_eq
            have hru : dyckRun (h + 2) (some []) u = some [] := dyckRun_all_internal hu
            rw [dyckRun_append, hru] at hrun
            cases a with
            | internal x => exact absurd rfl (ha x)
            | ret c => simp [dyckRun_cons, dyckStep, dyckRun_none] at hrun
            | call c =>
                have hrun_v : dyckRun (h + 2) (some [c]) v = some [] := by
                  simpa [dyckRun_cons, dyckStep] using hrun
                obtain ⟨t₁, t₂, hv_eq, ht₁, ht₂⟩ := first_empty_split hrun_v
                subst hv_eq
                have ht₁_cond : dyckMatchCond (h + 1) t₁ :=
                  dyckMatchCond_mono (Nat.le_succ h) (ihh t₁.length t₁ le_rfl ht₁)
                have ht₂_cond : dyckMatchCond (h + 1) t₂ := ihn t₂ (by simp at hlen; omega) ht₂
                let L := u.length
                let Q := L + 1 + t₁.length
                have hsplit1 : u ++ .call c :: (t₁ ++ .ret c :: t₂) =
                    (u ++ [DyckSym.call c]) ++ (t₁ ++ [DyckSym.ret c]) ++ t₂ := by
                  simp [List.append_assoc]
                have hlen1 : (u ++ [DyckSym.call c]).length = L + 1 := by simp [L]
                have hlen2 : ((u ++ [DyckSym.call c]) ++ (t₁ ++ [DyckSym.ret c])).length = Q + 1 := by
                  simp [Q, L]; omega
                have hgetL : (u ++ .call c :: (t₁ ++ .ret c :: t₂))[L]? = some (.call c) := by
                  simp [L]
                have hgetQ : (u ++ .call c :: (t₁ ++ .ret c :: t₂))[Q]? = some (.ret c) := by
                  rw [hsplit1, List.getElem?_append_left (by simp [Q, L]; omega),
                    List.getElem?_append_right (by simp [Q, L])]
                  simp [Q, L]
                have hslLQ : slice (u ++ .call c :: (t₁ ++ .ret c :: t₂)) (L + 1) Q = t₁ := by
                  rw [show u ++ .call c :: (t₁ ++ .ret c :: t₂) =
                    (u ++ [DyckSym.call c]) ++ (t₁ ++ .ret c :: t₂) by simp [List.append_assoc]]
                  rw [slice_append_right (u ++ [DyckSym.call c]) (t₁ ++ .ret c :: t₂) (by rw [hlen1]),
                    hlen1, Nat.sub_self, show Q - (L + 1) = t₁.length by omega,
                    slice_append_left t₁ (.ret c :: t₂) le_rfl, slice_full]
                have hget_mid : ∀ idx, L + 1 ≤ idx → idx < Q →
                    (u ++ .call c :: (t₁ ++ .ret c :: t₂))[idx]? = t₁[idx - (L + 1)]? := by
                  intro idx h1 h2
                  rw [hsplit1, List.getElem?_append_left (by simp [Q, L]; omega),
                    List.getElem?_append_right (by simp [L]; omega),
                    List.getElem?_append_left (by simp [Q, L]; omega)]
                  simp [L]
                have hget_right : ∀ idx, Q + 1 ≤ idx →
                    (u ++ .call c :: (t₁ ++ .ret c :: t₂))[idx]? = t₂[idx - (Q + 1)]? := by
                  intro idx h1
                  rw [hsplit1, List.getElem?_append_right (by rw [hlen2]; omega), hlen2]
                constructor
                · intro i c' hi
                  by_cases hiL : i < L
                  · rw [List.getElem?_append_left hiL] at hi
                    obtain ⟨hi', hget⟩ := List.getElem?_eq_some_iff.mp hi
                    obtain ⟨x, hx⟩ := hu (u[i]'hi') (List.getElem_mem hi')
                    rw [hget] at hx; cases hx
                  · by_cases hiEq : i = L
                    · subst hiEq
                      rw [hgetL] at hi
                      injection hi with h1; injection h1 with hcc; subst hcc
                      exact ⟨Q, by omega, hgetQ, by rw [hslLQ]; exact ht₁⟩
                    · by_cases hiQ : i < Q
                      · rw [hget_mid i (by omega) hiQ] at hi
                        obtain ⟨j', hij', hj'ret, hj'run⟩ := ht₁_cond.1 (i - (L + 1)) c' hi
                        obtain ⟨hj'lt, _⟩ := List.getElem?_eq_some_iff.mp hj'ret
                        refine ⟨L + 1 + j', by omega, ?_, ?_⟩
                        · rw [hget_mid (L + 1 + j') (by omega) (by omega)]
                          simpa using hj'ret
                        · rw [show u ++ .call c :: (t₁ ++ .ret c :: t₂) =
                            (u ++ [DyckSym.call c]) ++ (t₁ ++ .ret c :: t₂) by simp [List.append_assoc]]
                          rw [slice_append_right (u ++ [DyckSym.call c]) _ (by rw [hlen1]; omega),
                            hlen1, show i + 1 - (L + 1) = i - (L + 1) + 1 by omega,
                            show L + 1 + j' - (L + 1) = j' by omega,
                            slice_append_left t₁ (.ret c :: t₂) (by omega)]
                          exact hj'run
                      · by_cases hiQeq : i = Q
                        · subst hiQeq; rw [hgetQ] at hi; cases hi
                        · rw [hget_right i (by omega)] at hi
                          obtain ⟨j', hij', hj'ret, hj'run⟩ := ht₂_cond.1 (i - (Q + 1)) c' hi
                          refine ⟨Q + 1 + j', by omega, ?_, ?_⟩
                          · rw [hget_right (Q + 1 + j') (by omega)]
                            simpa using hj'ret
                          · rw [hsplit1, slice_append_right _ t₂ (by rw [hlen2]; omega), hlen2]
                            rw [show i + 1 - (Q + 1) = i - (Q + 1) + 1 by omega,
                              show Q + 1 + j' - (Q + 1) = j' by omega]
                            exact hj'run
                · intro j c' hj
                  by_cases hjL : j < L
                  · rw [List.getElem?_append_left hjL] at hj
                    obtain ⟨hj', hget⟩ := List.getElem?_eq_some_iff.mp hj
                    obtain ⟨x, hx⟩ := hu (u[j]'hj') (List.getElem_mem hj')
                    rw [hget] at hx; cases hx
                  · by_cases hjEq : j = L
                    · subst hjEq; rw [hgetL] at hj; cases hj
                    · by_cases hjQ : j < Q
                      · rw [hget_mid j (by omega) hjQ] at hj
                        obtain ⟨i', hij', hi'call, hi'run⟩ := ht₁_cond.2 (j - (L + 1)) c' hj
                        refine ⟨L + 1 + i', by omega, ?_, ?_⟩
                        · rw [hget_mid (L + 1 + i') (by omega) (by omega)]
                          simpa using hi'call
                        · rw [show u ++ .call c :: (t₁ ++ .ret c :: t₂) =
                            (u ++ [DyckSym.call c]) ++ (t₁ ++ .ret c :: t₂) by simp [List.append_assoc]]
                          rw [slice_append_right (u ++ [DyckSym.call c]) _ (by rw [hlen1]; omega),
                            hlen1, show L + 1 + i' + 1 - (L + 1) = i' + 1 by omega,
                            slice_append_left t₁ (.ret c :: t₂) (by omega)]
                          exact hi'run
                      · by_cases hjQeq : j = Q
                        · subst hjQeq
                          rw [hgetQ] at hj
                          injection hj with h1; injection h1 with hcc; subst hcc
                          exact ⟨L, by omega, hgetL, by rw [hslLQ]; exact ht₁⟩
                        · rw [hget_right j (by omega)] at hj
                          obtain ⟨i', hij', hi'call, hi'run⟩ := ht₂_cond.2 (j - (Q + 1)) c' hj
                          refine ⟨Q + 1 + i', by omega, ?_, ?_⟩
                          · rw [hget_right (Q + 1 + i') (by omega)]
                            simpa using hi'call
                          · rw [hsplit1, slice_append_right _ t₂ (by rw [hlen2]; omega), hlen2]
                            rw [show Q + 1 + i' + 1 - (Q + 1) = i' + 1 by omega]
                            exact hi'run

private lemma dyckRun_succ_backward {k m : ℕ} (h : ℕ) :
    ∀ (n : ℕ) (w : List (DyckSym k m)), w.length ≤ n →
      dyckMatchCond h w → dyckRun (h + 1) (some []) w = some [] := by
  intro n
  induction n with
  | zero =>
      intro w hlen _
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw; rfl
  | succ n ihn =>
      intro w hlen hcond
      rcases list_split_first_noninternal w with hall | ⟨u, a, v, hw_eq, hu, ha⟩
      · exact dyckRun_all_internal hall
      · subst hw_eq
        let L := u.length
        cases a with
        | internal x => exact absurd rfl (ha x)
        | ret c =>
            exfalso
            have hget : (u ++ .ret c :: v)[L]? = some (.ret c) := by simp [L]
            obtain ⟨i, hiL, hicall, _⟩ := hcond.2 L c hget
            rw [List.getElem?_append_left hiL] at hicall
            obtain ⟨hi', hget_i⟩ := List.getElem?_eq_some_iff.mp hicall
            obtain ⟨x, hx⟩ := hu (u[i]'hi') (List.getElem_mem hi')
            rw [hget_i] at hx; cases hx
        | call c =>
            let w0 := u ++ .call c :: v
            have hw0_len : w0.length = (u ++ .call c :: v).length := rfl
            have hget : w0[L]? = some (.call c) := by simp [w0, L]
            obtain ⟨Q, hLQ, hQret, hQrun⟩ := hcond.1 L c hget
            obtain ⟨hQ_lt, _⟩ := List.getElem?_eq_some_iff.mp hQret
            have hw0_split : w0 = slice w0 0 L ++ [DyckSym.call c] ++ slice w0 (L + 1) Q ++
                [DyckSym.ret c] ++ slice w0 (Q + 1) w0.length := by
              have h1 := slice_append_split w0 (Nat.zero_le L) (by omega : L ≤ L + 1)
              have h2 := slice_append_split w0 (Nat.zero_le (L + 1)) (by omega : L + 1 ≤ Q)
              have h3 := slice_append_split w0 (Nat.zero_le Q) (by omega : Q ≤ Q + 1)
              have h4 := slice_append_split w0 (Nat.zero_le (Q + 1)) (by omega : Q + 1 ≤ w0.length)
              calc w0 = slice w0 0 w0.length := (slice_full w0).symm
                _ = slice w0 0 (Q + 1) ++ slice w0 (Q + 1) w0.length := h4.symm
                _ = slice w0 0 Q ++ slice w0 Q (Q + 1) ++ slice w0 (Q + 1) w0.length := by rw [h3]
                _ = slice w0 0 (L + 1) ++ slice w0 (L + 1) Q ++ slice w0 Q (Q + 1) ++ slice w0 (Q + 1) w0.length := by rw [h2]
                _ = slice w0 0 L ++ slice w0 L (L + 1) ++ slice w0 (L + 1) Q ++ slice w0 Q (Q + 1) ++ slice w0 (Q + 1) w0.length := by rw [h1]
                _ = slice w0 0 L ++ [DyckSym.call c] ++ slice w0 (L + 1) Q ++ [DyckSym.ret c] ++ slice w0 (Q + 1) w0.length := by
                    rw [slice_singleton_of_getElem? hget, slice_singleton_of_getElem? hQret]
            have hpre_u : slice w0 0 L = u := by
              simp [w0, L, slice_append_left u (.call c :: v) le_rfl, slice_full]
            have hrun_mid : dyckRun (h + 1) (some [])
                (slice w0 0 L ++ [DyckSym.call c] ++ slice w0 (L + 1) Q ++ [DyckSym.ret c]) = some [] := by
              rw [dyckRun_append, dyckRun_append, dyckRun_append, hpre_u, dyckRun_all_internal hu]
              have hpush : dyckRun (h + 1) (some []) ([DyckSym.call c] : List (DyckSym k m)) = some [c] := by
                simp [dyckRun_cons, dyckRun_nil, dyckStep]
              rw [hpush]
              have hshift := dyckRun_stack_append (base := [c]) (h := h) (h' := h + 1)
                (by simp; omega) hQrun
              rw [List.nil_append] at hshift
              rw [hshift]
              simp [dyckRun_cons, dyckRun_nil, dyckStep]
            let w2 := slice w0 (Q + 1) w0.length
            have hw2_len : w2.length = w0.length - (Q + 1) :=
              slice_length w0 (by omega) le_rfl
            have hw2_cond : dyckMatchCond h w2 := by
              constructor
              · intro i' c' hwi'
                rw [slice_getElem?] at hwi'
                split_ifs at hwi' with hlt
                obtain ⟨j, hij, hjret, hjrun⟩ := hcond.1 (Q + 1 + i') c' hwi'
                obtain ⟨hj_lt, _⟩ := List.getElem?_eq_some_iff.mp hjret
                refine ⟨j - (Q + 1), by omega, ?_, ?_⟩
                · rw [slice_getElem?, if_pos (by omega), show Q + 1 + (j - (Q + 1)) = j by omega]
                  exact hjret
                · dsimp [w2]
                  rw [slice_slice w0 (by omega)]
                  rw [show Q + 1 + (i' + 1) = Q + 1 + i' + 1 by omega,
                    show Q + 1 + (j - (Q + 1)) = j by omega]
                  exact hjrun
              · intro j' c' hwj'
                rw [slice_getElem?] at hwj'
                split_ifs at hwj' with hlt
                obtain ⟨i, hij, hicall, hirun⟩ := hcond.2 (Q + 1 + j') c' hwj'
                have hi_ge : Q + 1 ≤ i := by
                  by_contra hlti
                  by_cases hiL : i < L
                  · rw [List.getElem?_append_left hiL] at hicall
                    obtain ⟨hi', hget_i⟩ := List.getElem?_eq_some_iff.mp hicall
                    obtain ⟨x, hx⟩ := hu (u[i]'hi') (List.getElem_mem hi')
                    rw [hget_i] at hx; cases hx
                  · by_cases hiEqL : i = L
                    · subst hiEqL
                      have hsp : slice w0 (L + 1) (Q + 1 + j') =
                          (slice w0 (L + 1) Q ++ [DyckSym.ret c]) ++ slice w0 (Q + 1) (Q + 1 + j') := by
                        have ha' := slice_append_split w0 (by omega : L + 1 ≤ Q) (by omega : Q ≤ Q + 1)
                        have hb' := slice_append_split w0 (by omega : L + 1 ≤ Q + 1) (by omega : Q + 1 ≤ Q + 1 + j')
                        rw [← hb', ← ha', slice_singleton_of_getElem? hQret]
                      rw [hsp] at hirun
                      have hnn := dyckRun_prefix_nonneg hirun
                      have hncQ := dyckRun_netCalls hQrun
                      change (([] : List (Fin k)).length : ℤ) =
                        (([] : List (Fin k)).length : ℤ) + netCalls (slice w0 (L + 1) Q) at hncQ
                      simp only [List.length_nil, Nat.cast_zero, zero_add] at hncQ
                      rw [netCalls_append] at hnn
                      simp [netCalls] at hnn
                      omega
                    · by_cases hiEqQ : i = Q
                      · subst hiEqQ
                        rw [hQret] at hicall; cases hicall
                      · have hsp1 : slice w0 (L + 1) Q =
                            slice w0 (L + 1) i ++ ([DyckSym.call c'] ++ slice w0 (i + 1) Q) := by
                          have ha' := slice_append_split w0 (by omega : L + 1 ≤ i) (by omega : i ≤ i + 1)
                          have hb' := slice_append_split w0 (by omega : L + 1 ≤ i + 1) (by omega : i + 1 ≤ Q)
                          rw [← hb', ← ha', slice_singleton_of_getElem? hicall, List.append_assoc]
                        have hsp2 : slice w0 (i + 1) (Q + 1 + j') =
                            slice w0 (i + 1) Q ++ slice w0 Q (Q + 1 + j') :=
                          (slice_append_split w0 (by omega : i + 1 ≤ Q) (by omega : Q ≤ Q + 1 + j')).symm
                        rw [hsp1] at hQrun
                        have hnn1 := dyckRun_prefix_nonneg hQrun
                        have htot := dyckRun_netCalls hQrun
                        simp only [List.length_nil, Nat.cast_zero, zero_add] at htot
                        rw [netCalls_append, netCalls_append] at htot
                        simp only [netCalls] at htot
                        rw [hsp2] at hirun
                        have hnn2 := dyckRun_prefix_nonneg hirun
                        omega
                refine ⟨i - (Q + 1), by omega, ?_, ?_⟩
                · rw [slice_getElem?, if_pos (by omega), show Q + 1 + (i - (Q + 1)) = i by omega]
                  exact hicall
                · dsimp [w2]
                  rw [slice_slice w0 (by omega)]
                  rw [show Q + 1 + (i - (Q + 1) + 1) = i + 1 by omega]
                  exact hirun
            have hw2_le_n : w2.length ≤ n := by omega
            have hrun_w2 : dyckRun (h + 1) (some []) w2 = some [] :=
              ihn w2 hw2_le_n hw2_cond
            change dyckRun (h + 1) (some []) w0 = some []
            rw [hw0_split, dyckRun_append, hrun_mid]
            exact hrun_w2

private lemma dyckRun_succ_iff {k m : ℕ} (h : ℕ) (w : List (DyckSym k m)) :
    dyckRun (h + 1) (some []) w = some [] ↔ dyckMatchCond h w :=
  ⟨dyckRun_succ_forward h w.length w le_rfl, dyckRun_succ_backward h w.length w le_rfl⟩

/-! ### Part 4: Circuit evaluation, depth, and size helpers -/

private lemma eval_and_iff {ι : Type} (x : ι → Bool) (cs : List (Circuit ι)) :
    (Circuit.and cs).eval x = true ↔ ∀ c ∈ cs, c.eval x = true := by
  induction cs with
  | nil => simp [Circuit.eval, Circuit.eval.evalAnd]
  | cons c cs ih =>
      simp only [Circuit.eval, Circuit.eval.evalAnd, Bool.and_eq_true, List.mem_cons,
        forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

private lemma eval_or_iff {ι : Type} (x : ι → Bool) (cs : List (Circuit ι)) :
    (Circuit.or cs).eval x = true ↔ ∃ c ∈ cs, c.eval x = true := by
  induction cs with
  | nil => simp [Circuit.eval, Circuit.eval.evalOr]
  | cons c cs ih =>
      simp only [Circuit.eval, Circuit.eval.evalOr, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro (h1 | h2)
        · exact ⟨c, Or.inl rfl, h1⟩
        · obtain ⟨c', hc', hev⟩ := ih.mp h2
          exact ⟨c', Or.inr hc', hev⟩
      · rintro ⟨c', rfl | hc', hev⟩
        · exact Or.inl hev
        · exact Or.inr (ih.mpr ⟨c', hc', hev⟩)

private lemma maxDepth_le {ι : Type} (cs : List (Circuit ι)) (d : ℕ)
    (h : ∀ c ∈ cs, c.depth ≤ d) : Circuit.depth.maxDepth cs ≤ d := by
  induction cs with
  | nil => simp [Circuit.depth.maxDepth]
  | cons c cs ih =>
      simp only [Circuit.depth.maxDepth, Nat.max_le]
      exact ⟨h c (by simp), ih (fun c' hc' => h c' (by simp [hc']))⟩

private lemma depth_and_le {ι : Type} (cs : List (Circuit ι)) (d : ℕ)
    (h : ∀ c ∈ cs, c.depth ≤ d) : (Circuit.and cs).depth ≤ d + 1 :=
  Nat.succ_le_succ (maxDepth_le cs d h)

private lemma depth_or_le {ι : Type} (cs : List (Circuit ι)) (d : ℕ)
    (h : ∀ c ∈ cs, c.depth ≤ d) : (Circuit.or cs).depth ≤ d + 1 :=
  Nat.succ_le_succ (maxDepth_le cs d h)

private lemma sumSize_le {ι : Type} (cs : List (Circuit ι)) (s : ℕ)
    (h : ∀ c ∈ cs, c.size ≤ s) : Circuit.size.sumSize cs ≤ cs.length * s := by
  induction cs with
  | nil => simp [Circuit.size.sumSize]
  | cons c cs ih =>
      simp only [Circuit.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h c (by simp)
      have h2 := ih (fun c' hc' => h c' (by simp [hc']))
      omega

private lemma size_and_le {ι : Type} (cs : List (Circuit ι)) (s : ℕ)
    (h : ∀ c ∈ cs, c.size ≤ s) : (Circuit.and cs).size ≤ cs.length * s + 1 :=
  Nat.succ_le_succ (sumSize_le cs s h)

private lemma size_or_le {ι : Type} (cs : List (Circuit ι)) (s : ℕ)
    (h : ∀ c ∈ cs, c.size ≤ s) : (Circuit.or cs).size ≤ cs.length * s + 1 :=
  Nat.succ_le_succ (sumSize_le cs s h)

/-! ### Part 5: Inductive AC⁰ circuit construction for `dyckDVPA k m h` -/

private def intervalFins (n l r : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (l ≤ i.1 ∧ i.1 < r))

private lemma length_intervalFins_le (n l r : ℕ) :
    (intervalFins n l r).length ≤ n := by
  unfold intervalFins
  calc ((List.finRange n).filter (fun i => decide (l ≤ i.1 ∧ i.1 < r))).length
      ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

private lemma mem_intervalFins {n l r : ℕ} {i : Fin n} :
    i ∈ intervalFins n l r ↔ l ≤ i.1 ∧ i.1 < r := by
  simp [intervalFins]

private def subCircuit (k m n : ℕ) : ℕ → ℕ → ℕ → Circuit (Fin n × DyckSym k m)
  | 0, l, r =>
      Circuit.and ((intervalFins n l r).map fun i =>
        Circuit.or ((List.finRange m).map fun a => Circuit.var (i, DyckSym.internal a)))
  | h + 1, l, r =>
      let callChecks :=
        (intervalFins n l r).flatMap fun i =>
          (List.finRange k).map fun c =>
            Circuit.or (Circuit.not (Circuit.var (i, DyckSym.call c)) ::
              (intervalFins n (i.1 + 1) r).map fun j =>
                Circuit.and [Circuit.var (j, DyckSym.ret c), subCircuit k m n h (i.1 + 1) j.1])
      let retChecks :=
        (intervalFins n l r).flatMap fun j =>
          (List.finRange k).map fun c =>
            Circuit.or (Circuit.not (Circuit.var (j, DyckSym.ret c)) ::
              (intervalFins n l j.1).map fun i =>
                Circuit.and [Circuit.var (i, DyckSym.call c), subCircuit k m n h (i.1 + 1) j.1])
      Circuit.and (callChecks ++ retChecks)

private lemma subCircuit_depth (k m n : ℕ) :
    ∀ h l r, (subCircuit k m n h l r).depth ≤ 2 + 3 * h := by
  intro h
  induction h with
  | zero =>
      intro l r
      simp only [subCircuit, Nat.mul_zero, Nat.add_zero]
      apply depth_and_le
      intro c hc
      simp only [List.mem_map] at hc
      rcases hc with ⟨i, _, rfl⟩
      apply depth_or_le
      intro c' hc'
      simp only [List.mem_map] at hc'
      rcases hc' with ⟨a, _, rfl⟩
      simp [Circuit.depth]
  | succ h ih =>
      intro l r
      simp only [subCircuit]
      have htarget : 2 + 3 * (h + 1) = (2 + 3 * h + 2) + 1 := by omega
      rw [htarget]
      apply depth_and_le
      intro g hg
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hg
      rcases hg with ⟨i, _, c, _, rfl⟩ | ⟨j, _, c, _, rfl⟩
      · apply depth_or_le
        intro g' hg'
        simp only [List.mem_cons, List.mem_map] at hg'
        rcases hg' with rfl | ⟨j, _, rfl⟩
        · simp [Circuit.depth]
        · apply depth_and_le
          intro g'' hg''
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg''
          rcases hg'' with rfl | rfl
          · simp [Circuit.depth]
          · exact ih (i.1 + 1) j.1
      · apply depth_or_le
        intro g' hg'
        simp only [List.mem_cons, List.mem_map] at hg'
        rcases hg' with rfl | ⟨i, _, rfl⟩
        · simp [Circuit.depth]
        · apply depth_and_le
          intro g'' hg''
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg''
          rcases hg'' with rfl | rfl
          · simp [Circuit.depth]
          · exact ih (i.1 + 1) j.1

private lemma length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (M : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ M) : (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h x (by simp)
      have h2 := ih (fun y hy => h y (by simp [hy]))
      omega

private lemma subCircuit_size (k m : ℕ) :
    ∀ h : ℕ, ∃ A p : ℕ, 1 ≤ A ∧ ∀ n l r, (subCircuit k m n h l r).size ≤ A * (n + 1) ^ p := by
  intro h
  induction h with
  | zero =>
      refine ⟨m + 2, 1, by omega, ?_⟩
      intro n l r
      simp only [subCircuit, pow_one]
      have h1 : (Circuit.and ((intervalFins n l r).map fun i =>
          Circuit.or ((List.finRange m).map fun a =>
            Circuit.var (i, (DyckSym.internal a : DyckSym k m))))).size ≤
          ((intervalFins n l r).map fun i =>
            Circuit.or ((List.finRange m).map fun a =>
              Circuit.var (i, (DyckSym.internal a : DyckSym k m)))).length * (m + 1) + 1 := by
        apply size_and_le
        intro c hc
        simp only [List.mem_map] at hc
        rcases hc with ⟨i, _, rfl⟩
        have h2 : (Circuit.or ((List.finRange m).map fun a =>
            Circuit.var (i, (DyckSym.internal a : DyckSym k m)))).size ≤
            ((List.finRange m).map fun a =>
              Circuit.var (i, (DyckSym.internal a : DyckSym k m))).length * 1 + 1 := by
          apply size_or_le
          intro c' hc'
          simp only [List.mem_map] at hc'
          rcases hc' with ⟨a, _, rfl⟩
          simp [Circuit.size]
        simpa using h2
      have hlen : (intervalFins n l r).length ≤ n := length_intervalFins_le n l r
      rw [List.length_map] at h1
      have hmul : (intervalFins n l r).length * (m + 1) ≤ n * (m + 1) :=
        Nat.mul_le_mul_right _ hlen
      nlinarith
  | succ h ih =>
      rcases ih with ⟨A, p, hA, hsize⟩
      refine ⟨2 * k * (3 * A + 1) + 1, p + 2, by omega, ?_⟩
      intro n l r
      simp only [subCircuit]
      set S := A * (n + 1) ^ p
      have hS1 : 1 ≤ S := by
        have hp1 : 1 ≤ (n + 1) ^ p := Nat.one_le_pow p (n + 1) (Nat.succ_pos n)
        exact Nat.mul_pos hA hp1
      have hbranch : ∀ (xs : List (Fin n))
          (makeInner : Fin n → Circuit (Fin n × DyckSym k m))
          (varTop : Circuit (Fin n × DyckSym k m)),
          varTop.size = 1 →
          xs.length ≤ n →
          (∀ y ∈ xs, (makeInner y).size ≤ S + 2) →
          (Circuit.or (Circuit.not varTop :: xs.map makeInner)).size ≤ (n + 1) * (S + 2) + 1 := by
        intro xs makeInner varTop hvt hxs hmi
        have hle := size_or_le (Circuit.not varTop :: xs.map makeInner) (S + 2) (by
          intro g hg
          simp only [List.mem_cons, List.mem_map] at hg
          rcases hg with rfl | ⟨y, hy, rfl⟩
          · simp [Circuit.size, hvt]
          · exact hmi y hy)
        have hlen : (Circuit.not varTop :: xs.map makeInner).length ≤ n + 1 := by
          simp; omega
        have hmul := Nat.mul_le_mul_right (S + 2) hlen
        omega
      have hinner : ∀ (x : Fin n × DyckSym k m) (a b : ℕ),
          (Circuit.and [Circuit.var x, subCircuit k m n h a b]).size ≤ S + 2 := by
        intro x a b
        have hs := hsize n a b
        simp only [Circuit.size, Circuit.size.sumSize]
        omega
      let callChecks :=
        (intervalFins n l r).flatMap fun i =>
          (List.finRange k).map fun c =>
            Circuit.or (Circuit.not (Circuit.var (i, DyckSym.call c)) ::
              (intervalFins n (i.1 + 1) r).map fun j =>
                Circuit.and [Circuit.var (j, DyckSym.ret c), subCircuit k m n h (i.1 + 1) j.1])
      let retChecks :=
        (intervalFins n l r).flatMap fun j =>
          (List.finRange k).map fun c =>
            Circuit.or (Circuit.not (Circuit.var (j, DyckSym.ret c)) ::
              (intervalFins n l j.1).map fun i =>
                Circuit.and [Circuit.var (i, DyckSym.call c), subCircuit k m n h (i.1 + 1) j.1])
      have hall : ∀ g ∈ callChecks ++ retChecks, g.size ≤ (n + 1) * (S + 2) + 1 := by
        intro g hg
        simp only [List.mem_append, callChecks, retChecks, List.mem_flatMap, List.mem_map] at hg
        rcases hg with ⟨i, _, c, _, rfl⟩ | ⟨j, _, c, _, rfl⟩
        · exact hbranch (intervalFins n (i.1 + 1) r)
            (fun j => Circuit.and [Circuit.var (j, DyckSym.ret c), subCircuit k m n h (i.1 + 1) j.1])
            (Circuit.var (i, DyckSym.call c)) rfl (length_intervalFins_le n (i.1 + 1) r)
            (fun j _ => hinner (j, DyckSym.ret c) (i.1 + 1) j.1)
        · exact hbranch (intervalFins n l j.1)
            (fun i => Circuit.and [Circuit.var (i, DyckSym.call c), subCircuit k m n h (i.1 + 1) j.1])
            (Circuit.var (j, DyckSym.ret c)) rfl (length_intervalFins_le n l j.1)
            (fun i _ => hinner (i, DyckSym.call c) (i.1 + 1) j.1)
      have hlen_call : callChecks.length ≤ n * k := by
        have h1 := length_flatMap_le (intervalFins n l r)
          (fun i => (List.finRange k).map fun c =>
            Circuit.or (Circuit.not (Circuit.var (i, DyckSym.call c)) ::
              (intervalFins n (i.1 + 1) r).map fun j =>
                Circuit.and [Circuit.var (j, DyckSym.ret c), subCircuit k m n h (i.1 + 1) j.1]))
          k (fun _ _ => by simp)
        exact le_trans h1 (Nat.mul_le_mul_right k (length_intervalFins_le n l r))
      have hlen_ret : retChecks.length ≤ n * k := by
        have h1 := length_flatMap_le (intervalFins n l r)
          (fun j => (List.finRange k).map fun c =>
            Circuit.or (Circuit.not (Circuit.var (j, DyckSym.ret c)) ::
              (intervalFins n l j.1).map fun i =>
                Circuit.and [Circuit.var (i, DyckSym.call c), subCircuit k m n h (i.1 + 1) j.1]))
          k (fun _ _ => by simp)
        exact le_trans h1 (Nat.mul_le_mul_right k (length_intervalFins_le n l r))
      have hmain := size_and_le (callChecks ++ retChecks) ((n + 1) * (S + 2) + 1) hall
      have hlen_tot : (callChecks ++ retChecks).length ≤ 2 * k * (n + 1) := by
        rw [List.length_append]
        nlinarith
      have hS2 : S + 2 ≤ 3 * S := by omega
      have hpow1 : 1 ≤ (n + 1) ^ (p + 1) := Nat.one_le_pow (p + 1) (n + 1) (Nat.succ_pos n)
      have hpow2 : 1 ≤ (n + 1) ^ (p + 2) := Nat.one_le_pow (p + 2) (n + 1) (Nat.succ_pos n)
      have hstep1 : (n + 1) * (S + 2) + 1 ≤ (3 * A + 1) * (n + 1) ^ (p + 1) := by
        have h3 : (n + 1) * (S + 2) ≤ (n + 1) * (3 * S) := Nat.mul_le_mul_left _ hS2
        have h4 : (n + 1) * (3 * S) = 3 * A * (n + 1) ^ (p + 1) := by
          dsimp [S]; rw [pow_succ]; ring
        nlinarith
      have hstep2 : (callChecks ++ retChecks).length * ((n + 1) * (S + 2) + 1) + 1 ≤
          (2 * k * (n + 1)) * ((3 * A + 1) * (n + 1) ^ (p + 1)) + 1 := by
        have hm := Nat.mul_le_mul hlen_tot hstep1
        omega
      have hstep3 : (2 * k * (n + 1)) * ((3 * A + 1) * (n + 1) ^ (p + 1)) =
          (2 * k * (3 * A + 1)) * (n + 1) ^ (p + 2) := by
        rw [pow_succ]; ring
      nlinarith

private lemma wordEncoding_eq_true_iff {α : Type} [DecidableEq α] {n : ℕ}
    (w : List α) (hw : w.length = n) (i : Fin n) (a : α) :
    wordEncoding w hw (i, a) = true ↔ w[i.1]? = some a := by
  simp only [wordEncoding, decide_eq_true_eq, List.getElem?_eq_some_iff]
  exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩

private lemma subCircuit_eval_iff {k m n : ℕ} (w : List (DyckSym k m)) (hw : w.length = n) :
    ∀ (h l r : ℕ), l ≤ r → r ≤ n →
      ((subCircuit k m n h l r).eval (wordEncoding w hw) = true ↔
        dyckRun h (some []) (slice w l r) = some []) := by
  intro h
  induction h with
  | zero =>
      intro l r hlr hr
      simp only [subCircuit, eval_and_iff, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, eval_or_iff]
      rw [dyckRun_zero_iff]
      constructor
      · intro hcirc a ha
        obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp ha
        have ht' : t < r - l := by rw [slice_length w hlr (by omega)] at ht; exact ht
        let idx : Fin n := ⟨l + t, by omega⟩
        have hidx : idx ∈ intervalFins n l r := by
          rw [mem_intervalFins]; dsimp [idx]; omega
        obtain ⟨g, ⟨x, _, rfl⟩, hev⟩ := hcirc idx hidx
        simp only [Circuit.eval] at hev
        rw [wordEncoding_eq_true_iff] at hev
        have h1 : (slice w l r)[t]? = some a := List.getElem?_eq_some_iff.mpr ⟨ht, hget⟩
        rw [slice_getElem?, if_pos (by omega)] at h1
        dsimp [idx] at hev
        rw [hev] at h1
        injection h1 with hax
        exact ⟨x, hax.symm⟩
      · intro hall i hi
        rw [mem_intervalFins] at hi
        have ht : i.1 - l < (slice w l r).length := by
          rw [slice_length w hlr (by omega)]; omega
        obtain ⟨x, hx⟩ := hall _ (List.getElem_mem ht)
        have h1 : (slice w l r)[i.1 - l]? = some (.internal x) :=
          List.getElem?_eq_some_iff.mpr ⟨ht, hx⟩
        rw [slice_getElem?, if_pos (by omega), show l + (i.1 - l) = i.1 by omega] at h1
        refine ⟨Circuit.var (i, DyckSym.internal x), ⟨x, List.mem_finRange x, rfl⟩, ?_⟩
        simp only [Circuit.eval]
        exact (wordEncoding_eq_true_iff w hw i (.internal x)).mpr h1
  | succ h ih =>
      intro l r hlr hr
      simp only [subCircuit, eval_and_iff, List.mem_append]
      rw [dyckRun_succ_iff]
      constructor
      · intro hcirc
        constructor
        · intro i' c hwi'
          rw [slice_getElem?] at hwi'
          split_ifs at hwi' with hilt
          let idx : Fin n := ⟨l + i', by omega⟩
          have hidx : idx ∈ intervalFins n l r := by
            rw [mem_intervalFins]; dsimp [idx]; omega
          have hg := hcirc _ (Or.inl (List.mem_flatMap.mpr ⟨idx, hidx,
            List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩))
          rw [eval_or_iff] at hg
          rcases hg with ⟨g, hgmem, hgev⟩
          simp only [List.mem_cons, List.mem_map] at hgmem
          rcases hgmem with rfl | ⟨j, hjmem, rfl⟩
          · simp only [Circuit.eval, Bool.not_eq_true'] at hgev
            have htrue := (wordEncoding_eq_true_iff w hw idx (.call c)).mpr hwi'
            rw [htrue] at hgev; cases hgev
          · rw [mem_intervalFins] at hjmem
            dsimp [idx] at hjmem
            rw [eval_and_iff] at hgev
            have hjret : w[j.1]? = some (.ret c) := by
              have h1 := hgev (Circuit.var (j, DyckSym.ret c)) (by simp)
              exact (wordEncoding_eq_true_iff w hw j (.ret c)).mp h1
            have hjrun : dyckRun h (some []) (slice w (l + i' + 1) j.1) = some [] := by
              have h2 := hgev (subCircuit k m n h (idx.1 + 1) j.1) (by simp)
              exact (ih (l + i' + 1) j.1 (by omega) (by omega)).mp h2
            refine ⟨j.1 - l, by omega, ?_, ?_⟩
            · rw [slice_getElem?, if_pos (by omega), show l + (j.1 - l) = j.1 by omega]
              exact hjret
            · rw [slice_slice w (by omega), show l + (i' + 1) = l + i' + 1 by omega,
                show l + (j.1 - l) = j.1 by omega]
              exact hjrun
        · intro j' c hwj'
          rw [slice_getElem?] at hwj'
          split_ifs at hwj' with hjlt
          let jdx : Fin n := ⟨l + j', by omega⟩
          have hjdx : jdx ∈ intervalFins n l r := by
            rw [mem_intervalFins]; dsimp [jdx]; omega
          have hg := hcirc _ (Or.inr (List.mem_flatMap.mpr ⟨jdx, hjdx,
            List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩))
          rw [eval_or_iff] at hg
          rcases hg with ⟨g, hgmem, hgev⟩
          simp only [List.mem_cons, List.mem_map] at hgmem
          rcases hgmem with rfl | ⟨i, himem, rfl⟩
          · simp only [Circuit.eval, Bool.not_eq_true'] at hgev
            have htrue := (wordEncoding_eq_true_iff w hw jdx (.ret c)).mpr hwj'
            rw [htrue] at hgev; cases hgev
          · rw [mem_intervalFins] at himem
            dsimp [jdx] at himem
            rw [eval_and_iff] at hgev
            have hicall : w[i.1]? = some (.call c) := by
              have h1 := hgev (Circuit.var (i, DyckSym.call c)) (by simp)
              exact (wordEncoding_eq_true_iff w hw i (.call c)).mp h1
            have hirun : dyckRun h (some []) (slice w (i.1 + 1) (l + j')) = some [] := by
              have h2 := hgev (subCircuit k m n h (i.1 + 1) jdx.1) (by simp)
              exact (ih (i.1 + 1) (l + j') (by omega) (by omega)).mp h2
            refine ⟨i.1 - l, by omega, ?_, ?_⟩
            · rw [slice_getElem?, if_pos (by omega), show l + (i.1 - l) = i.1 by omega]
              exact hicall
            · rw [slice_slice w (by omega), show l + (i.1 - l + 1) = i.1 + 1 by omega]
              exact hirun
      · intro hcond g hg
        rcases hg with hg | hg
        · simp only [List.mem_flatMap, List.mem_map] at hg
          rcases hg with ⟨i, hi, c, _, rfl⟩
          rw [mem_intervalFins] at hi
          rw [eval_or_iff]
          by_cases hwi : w[i.1]? = some (.call c)
          · have hget : (slice w l r)[i.1 - l]? = some (.call c) := by
              rw [slice_getElem?, if_pos (by omega), show l + (i.1 - l) = i.1 by omega]
              exact hwi
            obtain ⟨j', hij', hj'ret, hj'run⟩ := hcond.1 (i.1 - l) c hget
            rw [slice_getElem?] at hj'ret
            split_ifs at hj'ret with hjlt
            let jdx : Fin n := ⟨l + j', by omega⟩
            have hjdx : jdx ∈ intervalFins n (i.1 + 1) r := by
              rw [mem_intervalFins]; dsimp [jdx]; omega
            refine ⟨Circuit.and [Circuit.var (jdx, DyckSym.ret c),
              subCircuit k m n h (i.1 + 1) jdx.1],
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨jdx, hjdx, rfl⟩), ?_⟩
            rw [eval_and_iff]
            intro g' hg'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
            rcases hg' with rfl | rfl
            · exact (wordEncoding_eq_true_iff w hw jdx (.ret c)).mpr hj'ret
            · rw [ih (i.1 + 1) jdx.1 (by dsimp [jdx]; omega) (by dsimp [jdx]; omega)]
              rw [slice_slice w (by omega), show l + (i.1 - l + 1) = i.1 + 1 by omega] at hj'run
              exact hj'run
          · refine ⟨Circuit.not (Circuit.var (i, DyckSym.call c)), by simp, ?_⟩
            simp only [Circuit.eval, Bool.not_eq_true']
            cases hev : wordEncoding w hw (i, DyckSym.call c)
            · rfl
            · exact absurd ((wordEncoding_eq_true_iff w hw i (.call c)).mp hev) hwi
        · simp only [List.mem_flatMap, List.mem_map] at hg
          rcases hg with ⟨j, hj, c, _, rfl⟩
          rw [mem_intervalFins] at hj
          rw [eval_or_iff]
          by_cases hwj : w[j.1]? = some (.ret c)
          · have hget : (slice w l r)[j.1 - l]? = some (.ret c) := by
              rw [slice_getElem?, if_pos (by omega), show l + (j.1 - l) = j.1 by omega]
              exact hwj
            obtain ⟨i', hij', hi'call, hi'run⟩ := hcond.2 (j.1 - l) c hget
            rw [slice_getElem?] at hi'call
            split_ifs at hi'call with hilt
            let idx : Fin n := ⟨l + i', by omega⟩
            have hidx : idx ∈ intervalFins n l j.1 := by
              rw [mem_intervalFins]; dsimp [idx]; omega
            refine ⟨Circuit.and [Circuit.var (idx, DyckSym.call c),
              subCircuit k m n h (idx.1 + 1) j.1],
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨idx, hidx, rfl⟩), ?_⟩
            rw [eval_and_iff]
            intro g' hg'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
            rcases hg' with rfl | rfl
            · exact (wordEncoding_eq_true_iff w hw idx (.call c)).mpr hi'call
            · rw [ih (idx.1 + 1) j.1 (by dsimp [idx]; omega) (by omega)]
              rw [slice_slice w (by omega), show l + (j.1 - l) = j.1 by omega] at hi'run
              exact hi'run
          · refine ⟨Circuit.not (Circuit.var (j, DyckSym.ret c)), by simp, ?_⟩
            simp only [Circuit.eval, Bool.not_eq_true']
            cases hev : wordEncoding w hw (j, DyckSym.ret c)
            · rfl
            · exact absurd ((wordEncoding_eq_true_iff w hw j (.ret c)).mp hev) hwj

end OMA.P_vpl_in_ac0_decidable

theorem OMA.solution : type_of% @OMA.S_vpl_in_ac0_decidable.main := by
  intro k m h
  obtain ⟨A, p, _, hsize⟩ := OMA.P_vpl_in_ac0_decidable.subCircuit_size k m h
  refine ⟨2 + 3 * h, A, p, fun n => OMA.P_vpl_in_ac0_decidable.subCircuit k m n h 0 n,
    fun n => OMA.P_vpl_in_ac0_decidable.subCircuit_depth k m n h 0 n,
    fun n => hsize n 0 n, ?_⟩
  intro n w hw
  rw [OMA.P_vpl_in_ac0_decidable.subCircuit_eval_iff w hw h 0 n (Nat.zero_le n) le_rfl]
  rw [OMA.P_vpl_in_ac0_decidable.language_iff_dyckRun]
  subst hw
  rw [OMA.P_vpl_in_ac0_decidable.slice_full]
