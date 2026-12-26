import OMAStatements.S_mo_231864
-- Earlier partial proof by: gemini-4-neon-xhigh
open OMA.S_mo_231864
namespace ProofMO231864
abbrev Atom := ℕ × ℕ × ℕ × ℕ
abbrev Conj := List Atom
abbrev DNF := List Conj
def atomHolds (a : Atom) (v : ℕ → ℕ) : Prop :=
  match a with
  | (0, i, j, k) => v i + k ≤ v j
  | (1, i, j, k) => v i ≤ v j + k
  | (2, i, k, _) => k ≤ v i
  | (3, i, k, _) => v i ≤ k
  | (4, _, _, _) => False
  | _ => True
def conjHolds (c : Conj) (v : ℕ → ℕ) : Prop :=
  ∀ a ∈ c, atomHolds a v
def dnfHolds (d : DNF) (v : ℕ → ℕ) : Prop :=
  ∃ c ∈ d, conjHolds c v
def negAtom (a : Atom) : Atom :=
  match a with
  | (0, i, j, 0) => (0, j, i, 1)
  | (0, i, j, k + 1) => (1, j, i, k)
  | (1, i, j, k) => (0, j, i, k + 1)
  | (2, _, 0, _) => (4, 0, 0, 0)
  | (2, i, k + 1, _) => (3, i, k, 0)
  | (3, i, k, _) => (2, i, k + 1, 0)
  | (4, _, _, _) => (5, 0, 0, 0)
  | _ => (4, 0, 0, 0)
theorem negAtom_holds (a : Atom) (v : ℕ → ℕ) :
    atomHolds (negAtom a) v ↔ ¬ atomHolds a v := by
  rcases a with ⟨tag, i, j, k⟩
  match tag with
  | 0 =>
    cases k with
    | zero => simp [negAtom, atomHolds]
    | succ k' => simp [negAtom, atomHolds]; omega
  | 1 =>
    simp [negAtom, atomHolds]; omega
  | 2 =>
    cases j with
    | zero => simp [negAtom, atomHolds]
    | succ j' => simp [negAtom, atomHolds]
  | 3 =>
    simp [negAtom, atomHolds]
  | 4 =>
    simp [negAtom, atomHolds]
  | n + 5 =>
    simp [negAtom, atomHolds]
def conjCross (acc : DNF) (c : Conj) : DNF :=
  acc.flatMap fun d => c.map fun a => negAtom a :: d
theorem conjCross_holds (acc : DNF) (c : Conj) (v : ℕ → ℕ) :
    dnfHolds (conjCross acc c) v ↔ dnfHolds acc v ∧ ¬ conjHolds c v := by
  simp only [dnfHolds, conjCross, List.mem_flatMap, List.mem_map, conjHolds]
  constructor
  · rintro ⟨_, ⟨d, hd, a, ha, rfl⟩, h⟩
    refine ⟨⟨d, hd, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩, fun hc => ?_⟩
    exact (negAtom_holds a v).mp (h (negAtom a) List.mem_cons_self) (hc a ha)
  · rintro ⟨⟨d, hd, hdv⟩, hnc⟩
    have : ∃ a ∈ c, ¬ atomHolds a v := by
      by_contra h
      push Not at h
      exact hnc h
    rcases this with ⟨a, ha, hna⟩
    refine ⟨negAtom a :: d, ⟨d, hd, a, ha, rfl⟩, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact (negAtom_holds a v).mpr hna
    · exact hdv b hb'
def negDNF (d : DNF) : DNF :=
  d.foldl conjCross [[]]
theorem negDNF_holds (d : DNF) (v : ℕ → ℕ) :
    dnfHolds (negDNF d) v ↔ ¬ dnfHolds d v := by
  have aux : ∀ (l : DNF) (acc : DNF),
      dnfHolds (l.foldl conjCross acc) v ↔ dnfHolds acc v ∧ ∀ c ∈ l, ¬ conjHolds c v := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp
    | cons c cs ih =>
      intro acc
      simp only [List.foldl_cons, ih, conjCross_holds, List.mem_cons, forall_eq_or_imp]
      tauto
  rw [negDNF, aux]
  simp only [dnfHolds, List.mem_singleton, exists_eq_left, conjHolds, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, true_and, not_exists, not_and]
def combineBound (lb ub : Atom) : Atom :=
  match lb, ub with
  | (2, _, k1, _), (3, _, k2, _) =>
    if k1 ≤ k2 then (5, 0, 0, 0) else (4, 0, 0, 0)
  | (2, _, k1, _), (0, _, j, k2) =>
    (2, j, k1 + k2, 0)
  | (2, _, k1, _), (1, _, j, k2) =>
    (2, j, k1 - k2, 0)
  | (0, i, _, k1), (3, _, k2, _) =>
    if k1 ≤ k2 then (3, i, k2 - k1, 0) else (4, 0, 0, 0)
  | (0, i, _, k1), (0, _, j, k2) =>
    (0, i, j, k1 + k2)
  | (0, i, _, k1), (1, _, j, k2) =>
    if k2 ≤ k1 then (0, i, j, k1 - k2) else (1, i, j, k2 - k1)
  | (1, i, _, k1), (3, _, k2, _) =>
    (3, i, k1 + k2, 0)
  | (1, i, _, k1), (0, _, j, k2) =>
    if k1 ≤ k2 then (0, i, j, k2 - k1) else (1, i, j, k1 - k2)
  | (1, i, _, k1), (1, _, j, k2) =>
    (1, i, j, k1 + k2)
  | _, _ => (5, 0, 0, 0)
def isLB (x : ℕ) (a : Atom) : Bool :=
  match a with
  | (0, i, j, _) => decide (i ≠ x ∧ j = x)
  | (1, i, j, _) => decide (i ≠ x ∧ j = x)
  | (2, i, _, _) => decide (i = x)
  | _ => false
def isUB (x : ℕ) (a : Atom) : Bool :=
  match a with
  | (0, i, j, _) => decide (i = x ∧ j ≠ x)
  | (1, i, j, _) => decide (i = x ∧ j ≠ x)
  | (3, i, _, _) => decide (i = x)
  | _ => false
def isKeep (x : ℕ) (a : Atom) : Bool :=
  match a with
  | (0, i, j, _) => decide (i ≠ x ∧ j ≠ x)
  | (1, i, j, _) => decide (i ≠ x ∧ j ≠ x)
  | (2, i, _, _) => decide (i ≠ x)
  | (3, i, _, _) => decide (i ≠ x)
  | _ => true
def isBadSelf (x : ℕ) (a : Atom) : Bool :=
  match a with
  | (0, i, j, k) => decide (i = x ∧ j = x ∧ k ≠ 0)
  | _ => false
def elimExistsConj (x : ℕ) (c : Conj) : Conj :=
  let keep := c.filter (isKeep x)
  let bad := if c.any (isBadSelf x) then [(4, 0, 0, 0)] else []
  let lbs := (2, x, 0, 0) :: c.filter (isLB x)
  let ubs := c.filter (isUB x)
  let pairs := lbs.flatMap fun lb => ubs.map fun ub => combineBound lb ub
  bad ++ keep ++ pairs
def elimExistsDNF (x : ℕ) (d : DNF) : DNF :=
  d.map (elimExistsConj x)
def lbVal (a : Atom) (v : ℕ → ℕ) : ℤ :=
  match a with
  | (0, i, _, k) => (v i : ℤ) + (k : ℤ)
  | (1, i, _, k) => (v i : ℤ) - (k : ℤ)
  | (2, _, k, _) => (k : ℤ)
  | _ => 0
def ubVal (a : Atom) (v : ℕ → ℕ) : ℤ :=
  match a with
  | (0, _, j, k) => (v j : ℤ) - (k : ℤ)
  | (1, _, j, k) => (v j : ℤ) + (k : ℤ)
  | (3, _, k, _) => (k : ℤ)
  | _ => 0
theorem lb_holds_iff (x : ℕ) (a : Atom) (ha : isLB x a = true) (v : ℕ → ℕ) (m : ℕ) :
    atomHolds a (Function.update v x m) ↔ lbVal a v ≤ (m : ℤ) := by
  rcases a with ⟨tag, i, j, k⟩
  match tag with
  | 0 =>
    simp only [isLB, decide_eq_true_eq] at ha
    rcases ha with ⟨hi, rfl⟩
    simp [atomHolds, lbVal, Function.update_of_ne hi]
    omega
  | 1 =>
    simp only [isLB, decide_eq_true_eq] at ha
    rcases ha with ⟨hi, rfl⟩
    simp [atomHolds, lbVal, Function.update_of_ne hi]
    omega
  | 2 =>
    simp only [isLB, decide_eq_true_eq] at ha
    subst ha
    simp [atomHolds, lbVal]
  | 3 => simp [isLB] at ha
  | 4 => simp [isLB] at ha
  | n + 5 => simp [isLB] at ha
theorem ub_holds_iff (x : ℕ) (a : Atom) (ha : isUB x a = true) (v : ℕ → ℕ) (m : ℕ) :
    atomHolds a (Function.update v x m) ↔ (m : ℤ) ≤ ubVal a v := by
  rcases a with ⟨tag, i, j, k⟩
  match tag with
  | 0 =>
    simp only [isUB, decide_eq_true_eq] at ha
    rcases ha with ⟨rfl, hj⟩
    simp [atomHolds, ubVal, Function.update_of_ne hj]
    omega
  | 1 =>
    simp only [isUB, decide_eq_true_eq] at ha
    rcases ha with ⟨rfl, hj⟩
    simp [atomHolds, ubVal, Function.update_of_ne hj]
    omega
  | 2 => simp [isUB] at ha
  | 3 =>
    simp only [isUB, decide_eq_true_eq] at ha
    subst ha
    simp [atomHolds, ubVal]
  | 4 => simp [isUB] at ha
  | n + 5 => simp [isUB] at ha
theorem combineBound_holds (x : ℕ) (lb ub : Atom) (hlb : isLB x lb = true)
    (hub : isUB x ub = true) (v : ℕ → ℕ) :
    atomHolds (combineBound lb ub) v ↔ lbVal lb v ≤ ubVal ub v := by
  rcases lb with ⟨tl, i1, j1, k1⟩
  rcases ub with ⟨tu, i2, j2, k2⟩
  match tl, tu with
  | 2, 3 =>
    simp only [combineBound, lbVal, ubVal]
    split_ifs <;> simp [atomHolds] <;> omega
  | 2, 0 =>
    simp [combineBound, atomHolds, lbVal, ubVal]; omega
  | 2, 1 =>
    simp [combineBound, atomHolds, lbVal, ubVal]; omega
  | 0, 3 =>
    simp only [combineBound, lbVal, ubVal]
    split_ifs <;> simp [atomHolds] <;> omega
  | 0, 0 =>
    simp [combineBound, atomHolds, lbVal, ubVal]; omega
  | 0, 1 =>
    simp only [combineBound, lbVal, ubVal]
    split_ifs <;> simp [atomHolds] <;> omega
  | 1, 3 =>
    simp [combineBound, atomHolds, lbVal, ubVal]; omega
  | 1, 0 =>
    simp only [combineBound, lbVal, ubVal]
    split_ifs <;> simp [atomHolds] <;> omega
  | 1, 1 =>
    simp [combineBound, atomHolds, lbVal, ubVal]; omega
  | 3, _ | 4, _ | _ + 5, _ => simp [isLB] at hlb
  | 0, 2 | 1, 2 | 2, 2 | 0, 4 | 1, 4 | 2, 4 | 0, _ + 5 | 1, _ + 5 | 2, _ + 5 => simp [isUB] at hub
theorem keep_holds_iff (x : ℕ) (a : Atom) (ha : isKeep x a = true) (v : ℕ → ℕ) (m : ℕ) :
    atomHolds a (Function.update v x m) ↔ atomHolds a v := by
  rcases a with ⟨tag, i, j, k⟩
  match tag with
  | 0 =>
    simp only [isKeep, decide_eq_true_eq] at ha
    simp [atomHolds, Function.update_of_ne ha.1, Function.update_of_ne ha.2]
  | 1 =>
    simp only [isKeep, decide_eq_true_eq] at ha
    simp [atomHolds, Function.update_of_ne ha.1, Function.update_of_ne ha.2]
  | 2 =>
    simp only [isKeep, decide_eq_true_eq] at ha
    simp [atomHolds, Function.update_of_ne ha]
  | 3 =>
    simp only [isKeep, decide_eq_true_eq] at ha
    simp [atomHolds, Function.update_of_ne ha]
  | 4 => simp [atomHolds]
  | n + 5 => simp [atomHolds]
theorem elimExistsConj_holds (x : ℕ) (c : Conj) (v : ℕ → ℕ) :
    conjHolds (elimExistsConj x c) v ↔ ∃ m : ℕ, conjHolds c (Function.update v x m) := by
  constructor
  · intro h
    have hnotbad : c.any (isBadSelf x) = false := by
      cases hb : c.any (isBadSelf x) with
      | false => rfl
      | true =>
        exfalso
        have : (4, 0, 0, 0) ∈ elimExistsConj x c := by
          simp [elimExistsConj, hb]
        exact h _ this
    let lbs := (2, x, 0, 0) :: c.filter (isLB x)
    let ubs := c.filter (isUB x)
    have hlb_is : ∀ a ∈ lbs, isLB x a = true := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp [isLB]
      · exact (List.mem_filter.mp ha').2
    have hub_is : ∀ a ∈ ubs, isUB x a = true := fun a ha => (List.mem_filter.mp ha).2
    have hmax_exists : ∃ L : ℤ, (∀ a ∈ lbs, lbVal a v ≤ L) ∧ (∃ a ∈ lbs, lbVal a v = L) := by
      have aux : ∀ (l : List Atom), l ≠ [] →
          ∃ L : ℤ, (∀ a ∈ l, lbVal a v ≤ L) ∧ (∃ a ∈ l, lbVal a v = L) := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons a as ih =>
          intro _
          cases as with
          | nil => exact ⟨lbVal a v, by simp, a, List.mem_cons_self, rfl⟩
          | cons b bs =>
            obtain ⟨L', hL'1, c', hc', rfl⟩ := ih (List.cons_ne_nil _ _)
            by_cases hle : lbVal a v ≤ lbVal c' v
            · refine ⟨lbVal c' v, ?_, c', List.mem_cons_of_mem _ hc', rfl⟩
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hle
              · exact hL'1 z hz'
            · refine ⟨lbVal a v, ?_, a, List.mem_cons_self, rfl⟩
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact le_rfl
              · exact le_trans (hL'1 z hz') (le_of_not_ge hle)
      exact aux lbs (List.cons_ne_nil _ _)
    obtain ⟨L, hL_ge, lb0, hlb0_mem, hlb0_eq⟩ := hmax_exists
    have hL_nonneg : 0 ≤ L := by
      have := hL_ge (2, x, 0, 0) List.mem_cons_self
      simpa [lbVal] using this
    refine ⟨L.toNat, fun a ha => ?_⟩
    have hm_eq : (L.toNat : ℤ) = L := Int.toNat_of_nonneg hL_nonneg
    rcases a with ⟨tag, i, j, k⟩
    match tag with
    | 0 =>
      by_cases hi : i = x <;> by_cases hj : j = x
      · subst hi hj
        by_cases hk : k = 0
        · subst hk; simp [atomHolds]
        · exfalso
          have hbad : c.any (isBadSelf j) = true :=
            List.any_eq_true.mpr ⟨(0, j, j, k), ha, by simp [isBadSelf, hk]⟩
          rw [hnotbad] at hbad; cases hbad
      · have hub : (0, i, j, k) ∈ ubs := List.mem_filter.mpr ⟨ha, by simp [isUB, hi, hj]⟩
        rw [ub_holds_iff x _ (hub_is _ hub) v L.toNat, hm_eq, ← hlb0_eq]
        have hmem : combineBound lb0 (0, i, j, k) ∈ elimExistsConj x c := by
          simp only [elimExistsConj, List.mem_append, List.mem_flatMap, List.mem_map]
          right; exact ⟨lb0, hlb0_mem, (0, i, j, k), hub, rfl⟩
        exact (combineBound_holds x _ _ (hlb_is _ hlb0_mem) (hub_is _ hub) v).mp (h _ hmem)
      · have hlb : (0, i, j, k) ∈ lbs :=
          List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, by simp [isLB, hi, hj]⟩)
        rw [lb_holds_iff x _ (hlb_is _ hlb) v L.toNat, hm_eq]
        exact hL_ge _ hlb
      · have hkeep : isKeep x (0, i, j, k) = true := by simp [isKeep, hi, hj]
        rw [keep_holds_iff x _ hkeep]
        have hmem : (0, i, j, k) ∈ elimExistsConj x c := by
          simp only [elimExistsConj, List.mem_append, List.mem_filter]
          left; right; exact ⟨ha, hkeep⟩
        exact h _ hmem
    | 1 =>
      by_cases hi : i = x <;> by_cases hj : j = x
      · subst hi hj; simp [atomHolds]
      · have hub : (1, i, j, k) ∈ ubs := List.mem_filter.mpr ⟨ha, by simp [isUB, hi, hj]⟩
        rw [ub_holds_iff x _ (hub_is _ hub) v L.toNat, hm_eq, ← hlb0_eq]
        have hmem : combineBound lb0 (1, i, j, k) ∈ elimExistsConj x c := by
          simp only [elimExistsConj, List.mem_append, List.mem_flatMap, List.mem_map]
          right; exact ⟨lb0, hlb0_mem, (1, i, j, k), hub, rfl⟩
        exact (combineBound_holds x _ _ (hlb_is _ hlb0_mem) (hub_is _ hub) v).mp (h _ hmem)
      · have hlb : (1, i, j, k) ∈ lbs :=
          List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, by simp [isLB, hi, hj]⟩)
        rw [lb_holds_iff x _ (hlb_is _ hlb) v L.toNat, hm_eq]
        exact hL_ge _ hlb
      · have hkeep : isKeep x (1, i, j, k) = true := by simp [isKeep, hi, hj]
        rw [keep_holds_iff x _ hkeep]
        have hmem : (1, i, j, k) ∈ elimExistsConj x c := by
          simp only [elimExistsConj, List.mem_append, List.mem_filter]
          left; right; exact ⟨ha, hkeep⟩
        exact h _ hmem
    | 2 =>
      by_cases hi : i = x
      · have hlb : (2, i, j, k) ∈ lbs :=
          List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, by simp [isLB, hi]⟩)
        rw [lb_holds_iff x _ (hlb_is _ hlb) v L.toNat, hm_eq]
        exact hL_ge _ hlb
      · have hkeep : isKeep x (2, i, j, k) = true := by simp [isKeep, hi]
        rw [keep_holds_iff x _ hkeep]
        have hmem : (2, i, j, k) ∈ elimExistsConj x c := by
          simp only [elimExistsConj, List.mem_append, List.mem_filter]
          left; right; exact ⟨ha, hkeep⟩
        exact h _ hmem
    | 3 =>
      by_cases hi : i = x
      · have hub : (3, i, j, k) ∈ ubs := List.mem_filter.mpr ⟨ha, by simp [isUB, hi]⟩
        rw [ub_holds_iff x _ (hub_is _ hub) v L.toNat, hm_eq, ← hlb0_eq]
        have hmem : combineBound lb0 (3, i, j, k) ∈ elimExistsConj x c := by
          simp only [elimExistsConj, List.mem_append, List.mem_flatMap, List.mem_map]
          right; exact ⟨lb0, hlb0_mem, (3, i, j, k), hub, rfl⟩
        exact (combineBound_holds x _ _ (hlb_is _ hlb0_mem) (hub_is _ hub) v).mp (h _ hmem)
      · have hkeep : isKeep x (3, i, j, k) = true := by simp [isKeep, hi]
        rw [keep_holds_iff x _ hkeep]
        have hmem : (3, i, j, k) ∈ elimExistsConj x c := by
          simp only [elimExistsConj, List.mem_append, List.mem_filter]
          left; right; exact ⟨ha, hkeep⟩
        exact h _ hmem
    | 4 =>
      have hkeep : isKeep x (4, i, j, k) = true := by simp [isKeep]
      have hmem : (4, i, j, k) ∈ elimExistsConj x c := by
        simp only [elimExistsConj, List.mem_append, List.mem_filter]
        left; right; exact ⟨ha, hkeep⟩
      exact h _ hmem
    | n + 5 =>
      simp [atomHolds]
  · rintro ⟨m, hm⟩ a ha
    simp only [elimExistsConj, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at ha
    rcases ha with (hbad | ⟨ha_mem, hkeep⟩) | ⟨lb, hlb_mem, ub, hub_mem, rfl⟩
    · split_ifs at hbad with hany
      · obtain ⟨b, hb_mem, hbad_b⟩ := List.any_eq_true.mp hany
        have hbm := hm b hb_mem
        rcases b with ⟨tag, i, j, k⟩
        match tag with
        | 0 =>
          simp only [isBadSelf, decide_eq_true_eq] at hbad_b
          rcases hbad_b with ⟨rfl, rfl, hk⟩
          simp [atomHolds] at hbm
          omega
        | 1 | 2 | 3 | 4 | _ + 5 => simp [isBadSelf] at hbad_b
      · cases hbad
    · exact (keep_holds_iff x a hkeep v m).mp (hm a ha_mem)
    · have hlb_is : isLB x lb = true := by
        rcases List.mem_cons.mp hlb_mem with rfl | h'
        · simp [isLB]
        · exact (List.mem_filter.mp h').2
      have hub_is : isUB x ub = true := hub_mem.2
      rw [combineBound_holds x lb ub hlb_is hub_is v]
      have h1 : lbVal lb v ≤ (m : ℤ) := by
        rw [← lb_holds_iff x lb hlb_is v m]
        rcases List.mem_cons.mp hlb_mem with rfl | h'
        · simp [atomHolds]
        · exact hm lb (List.mem_filter.mp h').1
      have h2 : (m : ℤ) ≤ ubVal ub v := by
        rw [← ub_holds_iff x ub hub_is v m]
        exact hm ub hub_mem.1
      exact le_trans h1 h2
theorem elimExistsDNF_holds (x : ℕ) (d : DNF) (v : ℕ → ℕ) :
    dnfHolds (elimExistsDNF x d) v ↔ ∃ m : ℕ, dnfHolds d (Function.update v x m) := by
  simp only [dnfHolds, elimExistsDNF, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
    obtain ⟨m, hm⟩ := (elimExistsConj_holds x c v).mp h
    exact ⟨m, c, hc, hm⟩
  · rintro ⟨m, c, hc, hcm⟩
    exact ⟨elimExistsConj x c, ⟨c, hc, rfl⟩, (elimExistsConj_holds x c v).mpr ⟨m, hcm⟩⟩
def elimAllDNF (x : ℕ) (d : DNF) : DNF :=
  negDNF (elimExistsDNF x (negDNF d))
theorem elimAllDNF_holds (x : ℕ) (d : DNF) (v : ℕ → ℕ) :
    dnfHolds (elimAllDNF x d) v ↔ ∀ m : ℕ, dnfHolds d (Function.update v x m) := by
  simp only [elimAllDNF, negDNF_holds, elimExistsDNF_holds, not_exists, not_not]
def impDNF (d1 d2 : DNF) : DNF :=
  negDNF d1 ++ d2
theorem impDNF_holds (d1 d2 : DNF) (v : ℕ → ℕ) :
    dnfHolds (impDNF d1 d2) v ↔ (dnfHolds d1 v → dnfHolds d2 v) := by
  simp only [dnfHolds, impDNF, List.mem_append]
  constructor
  · rintro ⟨c, hc | hc, hcv⟩ h1
    · exact absurd h1 ((negDNF_holds d1 v).mp ⟨c, hc, hcv⟩)
    · exact ⟨c, hc, hcv⟩
  · intro h
    by_cases h1 : dnfHolds d1 v
    · obtain ⟨c, hc, hcv⟩ := h h1
      exact ⟨c, Or.inr hc, hcv⟩
    · obtain ⟨c, hc, hcv⟩ := (negDNF_holds d1 v).mpr h1
      exact ⟨c, Or.inl hc, hcv⟩
def evalAtom0 (a : Atom) : Bool :=
  match a with
  | (0, _, _, k) => decide (k = 0)
  | (1, _, _, _) => true
  | (2, _, k, _) => decide (k = 0)
  | (3, _, _, _) => true
  | (4, _, _, _) => false
  | _ => true
def evalDNF0 (d : DNF) : Bool :=
  d.any fun c => c.all evalAtom0
theorem evalAtom0_iff (a : Atom) :
    evalAtom0 a = true ↔ atomHolds a (fun _ => 0) := by
  rcases a with ⟨tag, i, j, k⟩
  match tag with
  | 0 => simp [evalAtom0, atomHolds]
  | 1 => simp [evalAtom0, atomHolds]
  | 2 => simp [evalAtom0, atomHolds]
  | 3 => simp [evalAtom0, atomHolds]
  | 4 => simp [evalAtom0, atomHolds]
  | n + 5 => simp [evalAtom0, atomHolds]
theorem evalDNF0_iff (d : DNF) :
    evalDNF0 d = true ↔ dnfHolds d (fun _ => 0) := by
  simp only [evalDNF0, List.any_eq_true, List.all_eq_true, evalAtom0_iff, dnfHolds, conjHolds]
def andDNF (d1 d2 : DNF) : DNF :=
  d1.flatMap fun c1 => d2.map fun c2 => c1 ++ c2
theorem andDNF_holds (d1 d2 : DNF) (v : ℕ → ℕ) :
    dnfHolds (andDNF d1 d2) v ↔ dnfHolds d1 v ∧ dnfHolds d2 v := by
  simp only [dnfHolds, andDNF, List.mem_flatMap, List.mem_map, conjHolds]
  constructor
  · rintro ⟨_, ⟨c1, hc1, c2, hc2, rfl⟩, h⟩
    exact ⟨⟨c1, hc1, fun a ha => h a (List.mem_append_left _ ha)⟩,
           ⟨c2, hc2, fun a ha => h a (List.mem_append_right _ ha)⟩⟩
  · rintro ⟨⟨c1, hc1, h1⟩, ⟨c2, hc2, h2⟩⟩
    refine ⟨c1 ++ c2, ⟨c1, hc1, c2, hc2, rfl⟩, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact h1 a ha
    · exact h2 a ha
abbrev OInstr := ℕ × ℕ × ℕ
def stepO (st : List DNF) (ins : OInstr) : List DNF :=
  match ins with
  | (0, _, _) => [] :: st
  | (1, i, j) => [[(0, i, j, 0), (0, j, i, 0)]] :: st
  | (2, i, j) => [[(0, i, j, 1)]] :: st
  | (3, i, k) => [[(2, i, k, 0), (3, i, k, 0)]] :: st
  | (4, _, _) =>
    match st with
    | d2 :: d1 :: rest => impDNF d1 d2 :: rest
    | _ => []
  | (5, x, _) =>
    match st with
    | d :: rest => elimAllDNF x d :: rest
    | _ => []
  | (6, x, _) =>
    match st with
    | d :: rest => elimExistsDNF x d :: rest
    | _ => []
  | (7, _, _) =>
    match st with
    | d :: rest => negDNF d :: rest
    | _ => []
  | (8, _, _) =>
    match st with
    | d2 :: d1 :: rest => (d1 ++ d2) :: rest
    | _ => []
  | (9, _, _) =>
    match st with
    | d2 :: d1 :: rest => andDNF d1 d2 :: rest
    | _ => []
  | _ => [[]] :: st
def runO (prog : List OInstr) : List DNF :=
  prog.foldl stepO []
def evalO (prog : List OInstr) : Bool :=
  match runO prog with
  | d :: _ => evalDNF0 d
  | [] => false
theorem primrec_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → List γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).flatMap (g a) := by
  have h1 : Primrec fun a => (f a).foldl (fun acc b => acc ++ g a b) ([] : List γ) :=
    Primrec.list_foldl (h := fun a sb => sb.1 ++ g a sb.2) hf (Primrec.const [])
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  refine h1.of_eq fun a => ?_
  have aux : ∀ (l : List β) (acc : List γ),
      l.foldl (fun s b => s ++ g a b) acc = acc ++ l.flatMap (g a) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp [ih, List.append_assoc]
  simpa using aux (f a) []
theorem primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have h1 : Primrec fun a =>
      (f a).foldl (fun acc b => bif p a b then acc ++ [b] else acc) ([] : List β) :=
    Primrec.list_foldl (h := fun a sb => bif p a sb.2 then sb.1 ++ [sb.2] else sb.1)
      hf (Primrec.const [])
      (Primrec.cond (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
        (Primrec.fst.comp Primrec.snd))
  refine h1.of_eq fun a => ?_
  have aux : ∀ (l : List β) (acc : List β),
      l.foldl (fun s b => bif p a b then s ++ [b] else s) acc = acc ++ l.filter (p a) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      cases hpb : p a b <;> simp [ih, hpb, List.append_assoc]
  simpa using aux (f a) []
theorem primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  have h1 : Primrec fun a => (f a).foldl (fun acc b => acc || p a b) false :=
    Primrec.list_foldl (h := fun a sb => sb.1 || p a sb.2) hf (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
        (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  refine h1.of_eq fun a => ?_
  have aux : ∀ (l : List β) (acc : Bool),
      l.foldl (fun s b => s || p a b) acc = (acc || l.any (p a)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      cases acc <;> cases hpb : p a b <;> simp [ih, hpb]
  simpa using aux (f a) false
theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have h1 : Primrec fun a => (f a).foldl (fun acc b => acc && p a b) true :=
    Primrec.list_foldl (h := fun a sb => sb.1 && p a sb.2) hf (Primrec.const true)
      (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
        (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  refine h1.of_eq fun a => ?_
  have aux : ∀ (l : List β) (acc : Bool),
      l.foldl (fun s b => s && p a b) acc = (acc && l.all (p a)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      cases acc <;> cases hpb : p a b <;> simp [ih, hpb]
  simpa using aux (f a) true
theorem primrec_decide {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun a => decide (p a)) := by
  refine (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun a => ?_
  by_cases h : p a <;> simp [h]
theorem primrec_negAtom : Primrec negAtom := by
  have htag : Primrec fun a : Atom => a.1 := Primrec.fst
  have hi : Primrec fun a : Atom => a.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun a : Atom => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun a : Atom => a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h0 : Primrec fun a : Atom =>
      if a.2.2.2 = 0 then ((0, a.2.2.1, a.2.1, 1) : Atom)
      else (1, a.2.2.1, a.2.1, a.2.2.2 - 1) :=
    Primrec.ite (Primrec.eq.comp hk (Primrec.const 0))
      (Primrec.pair (Primrec.const 0) (Primrec.pair hj (Primrec.pair hi (Primrec.const 1))))
      (Primrec.pair (Primrec.const 1)
        (Primrec.pair hj (Primrec.pair hi (Primrec.nat_sub.comp hk (Primrec.const 1)))))
  have h1 : Primrec fun a : Atom => ((0, a.2.2.1, a.2.1, a.2.2.2 + 1) : Atom) :=
    Primrec.pair (Primrec.const 0)
      (Primrec.pair hj (Primrec.pair hi (Primrec.nat_add.comp hk (Primrec.const 1))))
  have h2 : Primrec fun a : Atom =>
      if a.2.2.1 = 0 then ((4, 0, 0, 0) : Atom)
      else (3, a.2.1, a.2.2.1 - 1, 0) :=
    Primrec.ite (Primrec.eq.comp hj (Primrec.const 0))
      (Primrec.const (4, 0, 0, 0))
      (Primrec.pair (Primrec.const 3)
        (Primrec.pair hi (Primrec.pair (Primrec.nat_sub.comp hj (Primrec.const 1)) (Primrec.const 0))))
  have h3 : Primrec fun a : Atom => ((2, a.2.1, a.2.2.1 + 1, 0) : Atom) :=
    Primrec.pair (Primrec.const 2)
      (Primrec.pair hi (Primrec.pair (Primrec.nat_add.comp hj (Primrec.const 1)) (Primrec.const 0)))
  have hfull : Primrec fun a : Atom =>
      if a.1 = 0 then (if a.2.2.2 = 0 then (0, a.2.2.1, a.2.1, 1) else (1, a.2.2.1, a.2.1, a.2.2.2 - 1))
      else if a.1 = 1 then (0, a.2.2.1, a.2.1, a.2.2.2 + 1)
      else if a.1 = 2 then (if a.2.2.1 = 0 then (4, 0, 0, 0) else (3, a.2.1, a.2.2.1 - 1, 0))
      else if a.1 = 3 then (2, a.2.1, a.2.2.1 + 1, 0)
      else if a.1 = 4 then (5, 0, 0, 0)
      else (4, 0, 0, 0) :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) h0 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) h1 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) h2 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) h3 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) (Primrec.const (5, 0, 0, 0))
      (Primrec.const (4, 0, 0, 0))
  refine hfull.of_eq fun ⟨tag, i, j, k⟩ => ?_
  match tag with
  | 0 => cases k <;> simp [negAtom]
  | 1 => simp [negAtom]
  | 2 => cases j <;> simp [negAtom]
  | 3 => simp [negAtom]
  | 4 => simp [negAtom]
  | n + 5 => simp [negAtom]
theorem primrec_conjCross : Primrec₂ conjCross :=
  primrec_list_flatMap Primrec.fst <|
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp (primrec_negAtom.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
theorem primrec_negDNF : Primrec negDNF :=
  Primrec.list_foldl (h := fun _ sb => conjCross sb.1 sb.2) Primrec.id (Primrec.const [[]])
    (primrec_conjCross.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
theorem primrec_combineBound : Primrec₂ combineBound := by
  have tl : Primrec fun p : Atom × Atom => p.1.1 := Primrec.fst.comp Primrec.fst
  have i1 : Primrec fun p : Atom × Atom => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have j1 : Primrec fun p : Atom × Atom => p.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have k1 : Primrec fun p : Atom × Atom => p.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have tu : Primrec fun p : Atom × Atom => p.2.1 := Primrec.fst.comp Primrec.snd
  have j2 : Primrec fun p : Atom × Atom => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have k2 : Primrec fun p : Atom × Atom => p.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have c23 := Primrec.ite (Primrec.nat_le.comp j1 j2) (Primrec.const ((5, 0, 0, 0) : Atom)) (Primrec.const (4, 0, 0, 0))
  have c20 := Primrec.pair (Primrec.const 2) (Primrec.pair j2 (Primrec.pair (Primrec.nat_add.comp j1 k2) (Primrec.const 0)))
  have c21 := Primrec.pair (Primrec.const 2) (Primrec.pair j2 (Primrec.pair (Primrec.nat_sub.comp j1 k2) (Primrec.const 0)))
  have c03 := Primrec.ite (Primrec.nat_le.comp k1 j2)
    (Primrec.pair (Primrec.const 3) (Primrec.pair i1 (Primrec.pair (Primrec.nat_sub.comp j2 k1) (Primrec.const 0))))
    (Primrec.const (4, 0, 0, 0))
  have c00 := Primrec.pair (Primrec.const 0) (Primrec.pair i1 (Primrec.pair j2 (Primrec.nat_add.comp k1 k2)))
  have c01 := Primrec.ite (Primrec.nat_le.comp k2 k1)
    (Primrec.pair (Primrec.const 0) (Primrec.pair i1 (Primrec.pair j2 (Primrec.nat_sub.comp k1 k2))))
    (Primrec.pair (Primrec.const 1) (Primrec.pair i1 (Primrec.pair j2 (Primrec.nat_sub.comp k2 k1))))
  have c13 := Primrec.pair (Primrec.const 3) (Primrec.pair i1 (Primrec.pair (Primrec.nat_add.comp k1 j2) (Primrec.const 0)))
  have c10 := Primrec.ite (Primrec.nat_le.comp k1 k2)
    (Primrec.pair (Primrec.const 0) (Primrec.pair i1 (Primrec.pair j2 (Primrec.nat_sub.comp k2 k1))))
    (Primrec.pair (Primrec.const 1) (Primrec.pair i1 (Primrec.pair j2 (Primrec.nat_sub.comp k1 k2))))
  have c11 := Primrec.pair (Primrec.const 1) (Primrec.pair i1 (Primrec.pair j2 (Primrec.nat_add.comp k1 k2)))
  have h2 := Primrec.ite (Primrec.eq.comp tu (Primrec.const 3)) c23 <|
             Primrec.ite (Primrec.eq.comp tu (Primrec.const 0)) c20 <|
             Primrec.ite (Primrec.eq.comp tu (Primrec.const 1)) c21 (Primrec.const (5, 0, 0, 0))
  have h0 := Primrec.ite (Primrec.eq.comp tu (Primrec.const 3)) c03 <|
             Primrec.ite (Primrec.eq.comp tu (Primrec.const 0)) c00 <|
             Primrec.ite (Primrec.eq.comp tu (Primrec.const 1)) c01 (Primrec.const (5, 0, 0, 0))
  have h1 := Primrec.ite (Primrec.eq.comp tu (Primrec.const 3)) c13 <|
             Primrec.ite (Primrec.eq.comp tu (Primrec.const 0)) c10 <|
             Primrec.ite (Primrec.eq.comp tu (Primrec.const 1)) c11 (Primrec.const (5, 0, 0, 0))
  have hfull := Primrec.ite (Primrec.eq.comp tl (Primrec.const 2)) h2 <|
                Primrec.ite (Primrec.eq.comp tl (Primrec.const 0)) h0 <|
                Primrec.ite (Primrec.eq.comp tl (Primrec.const 1)) h1 (Primrec.const (5, 0, 0, 0))
  refine hfull.of_eq fun ⟨⟨t1, a1, b1, d1⟩, ⟨t2, a2, b2, d2⟩⟩ => ?_
  match t1, t2 with
  | 2, 3 | 2, 0 | 2, 1 | 0, 3 | 0, 0 | 0, 1 | 1, 3 | 1, 0 | 1, 1 => simp [combineBound]
  | 0, 2 | 0, 4 | 0, _ + 5 | 1, 2 | 1, 4 | 1, _ + 5 | 2, 2 | 2, 4 | 2, _ + 5
  | 3, _ | 4, _ | _ + 5, _ => simp [combineBound]
theorem primrec_isLB : Primrec₂ isLB := by
  have hx : Primrec fun p : ℕ × Atom => p.1 := Primrec.fst
  have ht : Primrec fun p : ℕ × Atom => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : ℕ × Atom => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : ℕ × Atom => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h01 := primrec_decide ((Primrec.eq.comp hi hx).not.and (Primrec.eq.comp hj hx))
  have h2 := primrec_decide (Primrec.eq.comp hi hx)
  have hfull := Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h01 <|
                Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h01 <|
                Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h2 (Primrec.const false)
  refine hfull.of_eq fun ⟨x, ⟨t, i, j, k⟩⟩ => ?_
  match t with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [isLB]
theorem primrec_isUB : Primrec₂ isUB := by
  have hx : Primrec fun p : ℕ × Atom => p.1 := Primrec.fst
  have ht : Primrec fun p : ℕ × Atom => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : ℕ × Atom => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : ℕ × Atom => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h01 := primrec_decide ((Primrec.eq.comp hi hx).and (Primrec.eq.comp hj hx).not)
  have h3 := primrec_decide (Primrec.eq.comp hi hx)
  have hfull := Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h01 <|
                Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h01 <|
                Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h3 (Primrec.const false)
  refine hfull.of_eq fun ⟨x, ⟨t, i, j, k⟩⟩ => ?_
  match t with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [isUB]
theorem primrec_isKeep : Primrec₂ isKeep := by
  have hx : Primrec fun p : ℕ × Atom => p.1 := Primrec.fst
  have ht : Primrec fun p : ℕ × Atom => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : ℕ × Atom => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : ℕ × Atom => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h01 := primrec_decide ((Primrec.eq.comp hi hx).not.and (Primrec.eq.comp hj hx).not)
  have h23 := primrec_decide (Primrec.eq.comp hi hx).not
  have hfull := Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h01 <|
                Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h01 <|
                Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h23 <|
                Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h23 (Primrec.const true)
  refine hfull.of_eq fun ⟨x, ⟨t, i, j, k⟩⟩ => ?_
  match t with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [isKeep]
theorem primrec_isBadSelf : Primrec₂ isBadSelf := by
  have hx : Primrec fun p : ℕ × Atom => p.1 := Primrec.fst
  have ht : Primrec fun p : ℕ × Atom => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : ℕ × Atom => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : ℕ × Atom => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hk : Primrec fun p : ℕ × Atom => p.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h0 := primrec_decide ((Primrec.eq.comp hi hx).and ((Primrec.eq.comp hj hx).and (Primrec.eq.comp hk (Primrec.const 0)).not))
  have hfull := Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h0 (Primrec.const false)
  refine hfull.of_eq fun ⟨x, ⟨t, i, j, k⟩⟩ => ?_
  match t with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [isBadSelf]
theorem primrec_elimExistsConj : Primrec₂ elimExistsConj := by
  have hkeep : Primrec fun p : ℕ × Conj => p.2.filter (isKeep p.1) :=
    primrec_list_filter (p := fun (p : ℕ × Conj) a => isKeep p.1 a) Primrec.snd
      (primrec_isKeep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hbad : Primrec fun p : ℕ × Conj => if p.2.any (isBadSelf p.1) then [(4, 0, 0, 0)] else ([] : Conj) :=
    (Primrec.cond
      (primrec_list_any (p := fun (p : ℕ × Conj) a => isBadSelf p.1 a) Primrec.snd
        (primrec_isBadSelf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (Primrec.const [(4, 0, 0, 0)]) (Primrec.const [])).of_eq fun p => by
        cases p.2.any (isBadSelf p.1) <;> rfl
  have hlbs : Primrec fun p : ℕ × Conj => ((2, p.1, 0, 0) : Atom) :: p.2.filter (isLB p.1) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 2) (Primrec.pair Primrec.fst (Primrec.const (0, 0))))
      (primrec_list_filter (p := fun (p : ℕ × Conj) a => isLB p.1 a) Primrec.snd
        (primrec_isLB.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hubs : Primrec fun p : ℕ × Conj => p.2.filter (isUB p.1) :=
    primrec_list_filter (p := fun (p : ℕ × Conj) a => isUB p.1 a) Primrec.snd
      (primrec_isUB.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hpairs : Primrec fun p : ℕ × Conj =>
      (((2, p.1, 0, 0) : Atom) :: p.2.filter (isLB p.1)).flatMap
        fun lb => (p.2.filter (isUB p.1)).map fun ub => combineBound lb ub :=
    primrec_list_flatMap (g := fun (p : ℕ × Conj) lb => (p.2.filter (isUB p.1)).map fun ub => combineBound lb ub) hlbs <|
      Primrec.list_map (g := fun (p : (ℕ × Conj) × Atom) ub => combineBound p.2 ub) (hubs.comp Primrec.fst)
        (primrec_combineBound.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_append.comp (Primrec.list_append.comp hbad hkeep) hpairs).of_eq fun ⟨x, c⟩ => by
    simp [elimExistsConj]
theorem primrec_elimExistsDNF : Primrec₂ elimExistsDNF :=
  Primrec.list_map Primrec.snd (primrec_elimExistsConj.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
theorem primrec_elimAllDNF : Primrec₂ elimAllDNF :=
  primrec_negDNF.comp (primrec_elimExistsDNF.comp Primrec.fst (primrec_negDNF.comp Primrec.snd))
theorem primrec_impDNF : Primrec₂ impDNF :=
  Primrec.list_append.comp (primrec_negDNF.comp Primrec.fst) Primrec.snd
theorem primrec_andDNF : Primrec₂ andDNF :=
  primrec_list_flatMap Primrec.fst <|
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
theorem primrec_evalAtom0 : Primrec evalAtom0 := by
  have ht : Primrec fun a : Atom => a.1 := Primrec.fst
  have hj : Primrec fun a : Atom => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun a : Atom => a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hfull :=
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (primrec_decide (Primrec.eq.comp hk (Primrec.const 0))) <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.const true) <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (primrec_decide (Primrec.eq.comp hj (Primrec.const 0))) <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (Primrec.const true) <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) (Primrec.const false) (Primrec.const true)
  refine hfull.of_eq fun ⟨t, i, j, k⟩ => ?_
  match t with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [evalAtom0]
theorem primrec_evalDNF0 : Primrec evalDNF0 :=
  primrec_list_any Primrec.id (primrec_list_all Primrec.snd (primrec_evalAtom0.comp Primrec.snd))
theorem primrec_stepO : Primrec₂ stepO := by
  have hst : Primrec fun p : List DNF × OInstr => p.1 := Primrec.fst
  have ht : Primrec fun p : List DNF × OInstr => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : List DNF × OInstr => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : List DNF × OInstr => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have on1 (g : (List DNF × OInstr) → DNF → DNF) (hg : Primrec₂ g) :
      Primrec fun p : List DNF × OInstr => match p.1 with | d :: rest => g p d :: rest | [] => [] :=
    (Primrec.list_casesOn (h := fun p dr => g p dr.1 :: dr.2) hst (Primrec.const [])
      (Primrec.list_cons.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))).of_eq fun p => by
          cases p.1 <;> rfl
  have on2 (g : DNF → DNF → DNF) (hg : Primrec₂ g) :
      Primrec fun p : List DNF × OInstr =>
        match p.1 with | d2 :: d1 :: rest => g d1 d2 :: rest | _ => [] :=
    have hinner : Primrec₂ fun (_ : List DNF × OInstr) (dr : DNF × List DNF) =>
        match dr.2 with | d1 :: rest => g d1 dr.1 :: rest | [] => [] :=
      (Primrec.list_casesOn (h := fun (q : (List DNF × OInstr) × (DNF × List DNF)) (dr2 : DNF × List DNF) =>
          g dr2.1 q.2.1 :: dr2.2) (Primrec.snd.comp Primrec.snd) (Primrec.const [])
        (Primrec.list_cons.comp
          (hg.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd))).of_eq fun ⟨p, ⟨d2, r⟩⟩ => by
            cases r <;> rfl
    (Primrec.list_casesOn hst (Primrec.const []) hinner).of_eq fun p => by
      cases p.1 with
      | nil => rfl
      | cons d2 r => cases r <;> rfl
  have h0 := Primrec.list_cons.comp (Primrec.const ([] : DNF)) hst
  have h1 := Primrec.list_cons.comp
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) (Primrec.pair hi (Primrec.pair hj (Primrec.const 0))))
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) (Primrec.pair hj (Primrec.pair hi (Primrec.const 0))))
          (Primrec.const [])))
      (Primrec.const [])) hst
  have h2 := Primrec.list_cons.comp
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) (Primrec.pair hi (Primrec.pair hj (Primrec.const 1))))
        (Primrec.const []))
      (Primrec.const [])) hst
  have h3 := Primrec.list_cons.comp
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 2) (Primrec.pair hi (Primrec.pair hj (Primrec.const 0))))
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 3) (Primrec.pair hi (Primrec.pair hj (Primrec.const 0))))
          (Primrec.const [])))
      (Primrec.const [])) hst
  have h4 := on2 impDNF primrec_impDNF
  have h5 := on1 (fun p d => elimAllDNF p.2.2.1 d) (primrec_elimAllDNF.comp (hi.comp Primrec.fst) Primrec.snd)
  have h6 := on1 (fun p d => elimExistsDNF p.2.2.1 d) (primrec_elimExistsDNF.comp (hi.comp Primrec.fst) Primrec.snd)
  have h7 := on1 (fun _ d => negDNF d) (primrec_negDNF.comp Primrec.snd)
  have h8 := on2 (fun d1 d2 => d1 ++ d2) Primrec.list_append
  have h9 := on2 andDNF primrec_andDNF
  have h10 := Primrec.list_cons.comp (Primrec.const ([[]] : DNF)) hst
  have hfull :=
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h0 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h1 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h2 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h3 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) h4 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) h5 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 6)) h6 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 7)) h7 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 8)) h8 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 9)) h9 h10
  refine hfull.of_eq fun ⟨st, ⟨t, i, j⟩⟩ => ?_
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 =>
    cases st with
    | nil => simp [stepO]
    | cons d2 r =>
      cases r <;> simp [stepO]
theorem primrec_runO : Primrec runO :=
  Primrec.list_foldl (h := fun _ sb => stepO sb.1 sb.2) Primrec.id (Primrec.const [])
    (primrec_stepO.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
theorem primrec_evalO : Primrec evalO :=
  (Primrec.list_casesOn (h := fun _ dr => evalDNF0 dr.1) primrec_runO (Primrec.const false)
    (primrec_evalDNF0.comp (Primrec.fst.comp Primrec.snd))).of_eq fun p => by
      simp only [evalO]
      cases runO p <;> rfl
def mapVar (base : ℕ) (remap : List ℕ) (v : ℕ) : ℕ :=
  if v < remap.length then (remap[v]?).getD 0 else base + (v - remap.length)
def flushStep (st : Bool × ℕ × List (ℕ × ℕ) × List OInstr) (op : ℕ × ℕ) :
    Bool × ℕ × List (ℕ × ℕ) × List OInstr :=
  let (act, bd, remRev, out) := st
  if act then
    match op with
    | (0, _) => (false, bd, (1, 0) :: remRev, out)
    | (1, _) => (true, bd, remRev, out ++ [(4, 0, 0)])
    | (2, x) => (true, bd - 1, remRev, out ++ [(5, x, 0)])
    | _ => (false, bd, op :: remRev, out)
  else
    (false, bd, op :: remRev, out)
def flushOps (bd : ℕ) (ops : List (ℕ × ℕ)) (out : List OInstr) :
    ℕ × List (ℕ × ℕ) × List OInstr :=
  let (_, bd', remRev, out') := ops.foldl flushStep (true, bd, [], out)
  (bd', remRev.reverse, out')
abbrev PState := ℕ × ℕ × ℕ × List (ℕ × ℕ) × List OInstr
def parseStep (base : ℕ) (remap : List ℕ) (st : PState) (tok : ℕ) : PState :=
  let (mode, arg1, bd, ops, out) := st
  match mode with
  | 0 =>
    match tok with
    | 0 =>
      let (bd', ops', out') := flushOps bd ops (out ++ [(0, 0, 0)])
      (0, 0, bd', ops', out')
    | 1 => (1, 0, bd, ops, out)
    | 2 => (0, 0, bd, (0, 0) :: ops, out)
    | 3 => (0, 0, bd + 1, (2, base + bd) :: ops, out)
    | _ => st
  | 1 => (2, tok, bd, ops, out)
  | _ =>
    let a := mapVar base remap arg1
    let b := mapVar base remap tok
    let (bd', ops', out') := flushOps bd ops (out ++ [(1, a, b)])
    (0, 0, bd', ops', out')
def compileFormulaCode (base : ℕ) (remap : List ℕ) (code : List ℕ) : List OInstr :=
  (code.foldl (parseStep base remap) (0, 0, 0, [], [])).2.2.2.2
theorem flushOps_nil (bd : ℕ) (out : List OInstr) :
    flushOps bd [] out = (bd, [], out) := rfl
theorem flushOps_zero (bd : ℕ) (ops : List (ℕ × ℕ)) (out : List OInstr) :
    flushOps bd ((0, 0) :: ops) out = (bd, (1, 0) :: ops, out) := by
  have aux : ∀ (l : List (ℕ × ℕ)) (bd : ℕ) (remRev : List (ℕ × ℕ)) (out : List OInstr),
      l.foldl flushStep (false, bd, remRev, out) = (false, bd, l.reverse ++ remRev, out) := by
    intro l
    induction l with
    | nil => intro _ _ _; simp
    | cons op rest ih =>
      intro bd remRev out
      simp [flushStep, ih, List.append_assoc]
  simp [flushOps, flushStep, aux]
theorem flushOps_one (bd : ℕ) (ops : List (ℕ × ℕ)) (out : List OInstr) :
    flushOps bd ((1, 0) :: ops) out = flushOps bd ops (out ++ [(4, 0, 0)]) := by
  simp [flushOps, flushStep]
theorem flushOps_two (bd x : ℕ) (ops : List (ℕ × ℕ)) (out : List OInstr) :
    flushOps (bd + 1) ((2, x) :: ops) out = flushOps bd ops (out ++ [(5, x, 0)]) := by
  simp [flushOps, flushStep]
def compileBF {d n : ℕ} (base : ℕ) (remap : List ℕ) :
    FirstOrder.Language.empty.BoundedFormula (Fin d) n → List OInstr
  | .falsum => [(0, 0, 0)]
  | .equal t u => [(1, mapVar base remap (variableCode t), mapVar base remap (variableCode u))]
  | .rel R _ => isEmptyElim R
  | .imp φ ψ => compileBF base remap φ ++ compileBF base remap ψ ++ [(4, 0, 0)]
  | .all φ => compileBF base remap φ ++ [(5, base + n, 0)]
theorem parseStep_formulaCode {d : ℕ} (base : ℕ) (remap : List ℕ) :
    ∀ {n : ℕ} (φ : FirstOrder.Language.empty.BoundedFormula (Fin d) n)
      (ops : List (ℕ × ℕ)) (out : List OInstr),
      (formulaCode φ).foldl (parseStep base remap) (0, 0, n, ops, out) =
        let (bd', ops', out') := flushOps n ops (out ++ compileBF base remap φ)
        (0, 0, bd', ops', out') := by
  intro n φ
  induction φ with
  | falsum =>
    intro ops out
    simp [formulaCode, parseStep, compileBF]
  | equal t u =>
    intro ops out
    simp [formulaCode, parseStep, compileBF]
  | rel R _ => exact isEmptyElim R
  | imp φ ψ ihφ ihψ =>
    intro ops out
    simp only [formulaCode, List.foldl_cons, List.foldl_append, parseStep, compileBF]
    rw [ihφ ((0, 0) :: ops) out, flushOps_zero]
    rw [ihψ ((1, 0) :: ops) (out ++ compileBF base remap φ), flushOps_one]
    simp only [List.append_assoc]
  | all φ ih =>
    intro ops out
    simp only [formulaCode, List.foldl_cons, parseStep, compileBF]
    rw [ih ((2, base + _) :: ops) out, flushOps_two, List.append_assoc]
theorem compileFormulaCode_eq {d : ℕ} (base : ℕ) (remap : List ℕ)
    (φ : FirstOrder.Language.empty.Formula (Fin d)) :
    compileFormulaCode base remap (formulaCode φ) = compileBF base remap φ := by
  simp only [compileFormulaCode]
  rw [parseStep_formulaCode base remap φ [] [], flushOps_nil]
  simp
theorem compileBF_correct {d : ℕ} (base : ℕ) (remap : List ℕ)
    (hremap : remap.length = d)
    (hdisj : ∀ i : Fin d, remap[i.val]'(by omega) < base) :
    ∀ {n : ℕ} (φ : FirstOrder.Language.empty.BoundedFormula (Fin d) n) (st : List DNF),
      ∃ d0 : DNF, (compileBF base remap φ).foldl stepO st = d0 :: st ∧
        ∀ (v : ℕ → ℕ),
          (dnfHolds d0 v ↔
            letI : FirstOrder.Language.empty.Structure ℕ := FirstOrder.Language.emptyStructure
            φ.Realize (fun i : Fin d => v (remap[i.val]'(by omega)))
                      (fun j : Fin n => v (base + j.val))) := by
  intro n φ
  induction φ with
  | falsum =>
    intro st
    refine ⟨[], rfl, fun v => ?_⟩
    simp [dnfHolds, FirstOrder.Language.BoundedFormula.Realize]
  | equal t u =>
    intro st
    refine ⟨[[(0, mapVar base remap (variableCode t), mapVar base remap (variableCode u), 0),
              (0, mapVar base remap (variableCode u), mapVar base remap (variableCode t), 0)]],
      rfl, fun v => ?_⟩
    have hterm : ∀ (m : ℕ) (x : FirstOrder.Language.empty.Term (Fin d ⊕ Fin m)),
        letI : FirstOrder.Language.empty.Structure ℕ := FirstOrder.Language.emptyStructure
        x.realize (Sum.elim (fun i : Fin d => v (remap[i.val]'(by omega)))
                            (fun j : Fin m => v (base + j.val))) =
        v (mapVar base remap (variableCode x)) := by
      intro m x
      cases x with
      | var s =>
        cases s with
        | inl i =>
          have hi : i.val < remap.length := by omega
          simp [variableCode, mapVar, hi]
        | inr j =>
          have hj : ¬ (d + j.val < remap.length) := by omega
          simp [variableCode, mapVar, hremap]
      | func f _ => exact isEmptyElim f
    simp only [dnfHolds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
      conjHolds, forall_eq_or_imp, forall_eq, atomHolds,
      FirstOrder.Language.BoundedFormula.Realize]
    rw [hterm _ t, hterm _ u]
    omega
  | rel R _ => exact isEmptyElim R
  | imp φ ψ ihφ ihψ =>
    intro st
    obtain ⟨d1, hd1, h1⟩ := ihφ st
    obtain ⟨d2, hd2, h2⟩ := ihψ (d1 :: st)
    refine ⟨impDNF d1 d2, ?_, fun v => ?_⟩
    · simp only [compileBF, List.foldl_append, hd1, hd2, List.foldl_cons, List.foldl_nil, stepO]
    · simp only [impDNF_holds, h1 v, h2 v, FirstOrder.Language.BoundedFormula.realize_imp]
  | @all n φ ih =>
    intro st
    obtain ⟨d1, hd1, h1⟩ := ih st
    refine ⟨elimAllDNF (base + n) d1, ?_, fun v => ?_⟩
    · simp only [compileBF, List.foldl_append, hd1, List.foldl_cons, List.foldl_nil, stepO]
    · simp only [elimAllDNF_holds, h1, FirstOrder.Language.BoundedFormula.realize_all]
      constructor
      · intro h a
        have ha := h a
        have heq1 : (fun i : Fin d => Function.update v (base + n) a (remap[i.val]'(by omega))) =
            (fun i : Fin d => v (remap[i.val]'(by omega))) := by
          funext i
          exact Function.update_of_ne (by have := hdisj i; omega) _ _
        have heq2 : (fun j : Fin (n + 1) => Function.update v (base + n) a (base + j.val)) =
            Fin.snoc (fun j : Fin n => v (base + j.val)) a := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro j'
            simp [Fin.snoc_castSucc, Function.update_of_ne (by omega : base + j'.val ≠ base + n)]
        rwa [heq1, heq2] at ha
      · intro h a
        have ha := h a
        have heq1 : (fun i : Fin d => Function.update v (base + n) a (remap[i.val]'(by omega))) =
            (fun i : Fin d => v (remap[i.val]'(by omega))) := by
          funext i
          exact Function.update_of_ne (by have := hdisj i; omega) _ _
        have heq2 : (fun j : Fin (n + 1) => Function.update v (base + n) a (base + j.val)) =
            Fin.snoc (fun j : Fin n => v (base + j.val)) a := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro j'
            simp [Fin.snoc_castSucc, Function.update_of_ne (by omega : base + j'.val ≠ base + n)]
        rwa [heq1, heq2]
theorem compileBF_realizes {d : ℕ} (base : ℕ) (remap : List ℕ)
    (hremap : remap.length = d)
    (hdisj : ∀ i : Fin d, remap[i.val]'(by omega) < base)
    (φ : FirstOrder.Language.empty.Formula (Fin d)) (st : List DNF) :
    ∃ d0 : DNF, (compileBF base remap φ).foldl stepO st = d0 :: st ∧
      ∀ (v : ℕ → ℕ),
        (dnfHolds d0 v ↔ realizes φ (fun i : Fin d => v (remap[i.val]'(by omega)))) := by
  obtain ⟨d0, hd0, hiff⟩ := compileBF_correct base remap hremap hdisj φ st
  refine ⟨d0, hd0, fun v => ?_⟩
  rw [hiff v]
  unfold realizes FirstOrder.Language.Formula.Realize
  have h0 : (fun j : Fin 0 => v (base + j.val)) = @default (Fin 0 → ℕ) Unique.instInhabited :=
    Subsingleton.elim _ _
  rw [h0]
theorem primrec_mapVar : Primrec fun p : ℕ × List ℕ × ℕ => mapVar p.1 p.2.1 p.2.2 := by
  have hb : Primrec fun p : ℕ × List ℕ × ℕ => p.1 := Primrec.fst
  have hr : Primrec fun p : ℕ × List ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hv : Primrec fun p : ℕ × List ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hlen : Primrec fun p : ℕ × List ℕ × ℕ => p.2.1.length := Primrec.list_length.comp hr
  have hget : Primrec fun p : ℕ × List ℕ × ℕ => (p.2.1[p.2.2]?).getD 0 :=
    (Primrec.option_casesOn (g := fun _ x => x) (Primrec.list_getElem?.comp hr hv) (Primrec.const 0) Primrec.snd).of_eq fun p => by
      cases p.2.1[p.2.2]? <;> rfl
  have hlt : PrimrecPred fun p : ℕ × List ℕ × ℕ => p.2.2 < p.2.1.length :=
    Primrec.nat_le.comp (Primrec.nat_add.comp hv (Primrec.const 1)) hlen
  exact Primrec.ite hlt hget (Primrec.nat_add.comp hb (Primrec.nat_sub.comp hv hlen))
theorem primrec_flushStep : Primrec₂ flushStep := by
  have hact : Primrec fun p : (Bool × ℕ × List (ℕ × ℕ) × List OInstr) × (ℕ × ℕ) => p.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hbd : Primrec fun p : (Bool × ℕ × List (ℕ × ℕ) × List OInstr) × (ℕ × ℕ) => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hrem : Primrec fun p : (Bool × ℕ × List (ℕ × ℕ) × List OInstr) × (ℕ × ℕ) => p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hout : Primrec fun p : (Bool × ℕ × List (ℕ × ℕ) × List OInstr) × (ℕ × ℕ) => p.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hop : Primrec fun p : (Bool × ℕ × List (ℕ × ℕ) × List OInstr) × (ℕ × ℕ) => p.2 := Primrec.snd
  have hot : Primrec fun p : (Bool × ℕ × List (ℕ × ℕ) × List OInstr) × (ℕ × ℕ) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hox : Primrec fun p : (Bool × ℕ × List (ℕ × ℕ) × List OInstr) × (ℕ × ℕ) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hfalse := Primrec.pair (Primrec.const false) (Primrec.pair hbd (Primrec.pair (Primrec.list_cons.comp hop hrem) hout))
  have hc0 := Primrec.pair (Primrec.const false) (Primrec.pair hbd (Primrec.pair (Primrec.list_cons.comp (Primrec.const (1, 0)) hrem) hout))
  have hc1 := Primrec.pair (Primrec.const true) (Primrec.pair hbd (Primrec.pair hrem (Primrec.list_append.comp hout (Primrec.const [(4, 0, 0)]))))
  have hc2 := Primrec.pair (Primrec.const true) (Primrec.pair (Primrec.nat_sub.comp hbd (Primrec.const 1))
    (Primrec.pair hrem (Primrec.list_append.comp hout (Primrec.list_cons.comp (Primrec.pair (Primrec.const 5) (Primrec.pair hox (Primrec.const 0))) (Primrec.const [])))))
  have htrue := Primrec.ite (Primrec.eq.comp hot (Primrec.const 0)) hc0 <|
                Primrec.ite (Primrec.eq.comp hot (Primrec.const 1)) hc1 <|
                Primrec.ite (Primrec.eq.comp hot (Primrec.const 2)) hc2 hfalse
  refine (Primrec.cond hact htrue hfalse).of_eq fun ⟨⟨act, bd, rem, out⟩, ⟨t, x⟩⟩ => ?_
  cases act
  · simp [flushStep]
  · match t with
    | 0 | 1 | 2 | _ + 3 => simp [flushStep]
theorem primrec_flushOps : Primrec fun p : ℕ × List (ℕ × ℕ) × List OInstr => flushOps p.1 p.2.1 p.2.2 := by
  have hfold : Primrec fun p : ℕ × List (ℕ × ℕ) × List OInstr =>
      p.2.1.foldl flushStep (true, p.1, [], p.2.2) :=
    Primrec.list_foldl (h := fun _ sb => flushStep sb.1 sb.2)
      (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.const true) (Primrec.pair Primrec.fst (Primrec.pair (Primrec.const []) (Primrec.snd.comp Primrec.snd))))
      (primrec_flushStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hfold))
    (Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hfold))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hfold))))
theorem primrec_parseStep : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => parseStep p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hbase : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hrem : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hst : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have htok : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hmode : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.2.1.1 := Primrec.fst.comp hst
  have harg1 : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp hst)
  have hbd : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.2.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hst))
  have hops : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.2.1.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst)))
  have hout : Primrec fun p : (ℕ × List ℕ) × PState × ℕ => p.2.1.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hst)))
  have hfl0 := primrec_flushOps.comp (Primrec.pair hbd (Primrec.pair hops (Primrec.list_append.comp hout (Primrec.const [(0, 0, 0)]))))
  have hm0t0 := Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0) hfl0)
  have hm0t1 := Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const 0) (Primrec.pair hbd (Primrec.pair hops hout)))
  have hm0t2 := Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0) (Primrec.pair hbd (Primrec.pair (Primrec.list_cons.comp (Primrec.const (0, 0)) hops) hout)))
  have hm0t3 := Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0)
    (Primrec.pair (Primrec.nat_add.comp hbd (Primrec.const 1))
      (Primrec.pair (Primrec.list_cons.comp (Primrec.pair (Primrec.const 2) (Primrec.nat_add.comp hbase hbd)) hops) hout)))
  have hm0 := Primrec.ite (Primrec.eq.comp htok (Primrec.const 0)) hm0t0 <|
              Primrec.ite (Primrec.eq.comp htok (Primrec.const 1)) hm0t1 <|
              Primrec.ite (Primrec.eq.comp htok (Primrec.const 2)) hm0t2 <|
              Primrec.ite (Primrec.eq.comp htok (Primrec.const 3)) hm0t3 hst
  have hm1 := Primrec.pair (Primrec.const 2) (Primrec.pair htok (Primrec.pair hbd (Primrec.pair hops hout)))
  have ha := primrec_mapVar.comp (Primrec.pair hbase (Primrec.pair hrem harg1))
  have hb := primrec_mapVar.comp (Primrec.pair hbase (Primrec.pair hrem htok))
  have hfl2 := primrec_flushOps.comp (Primrec.pair hbd (Primrec.pair hops
    (Primrec.list_append.comp hout (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1) (Primrec.pair ha hb)) (Primrec.const [])))))
  have hm2 := Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0) hfl2)
  have hfull := Primrec.ite (Primrec.eq.comp hmode (Primrec.const 0)) hm0 <|
                Primrec.ite (Primrec.eq.comp hmode (Primrec.const 1)) hm1 hm2
  refine hfull.of_eq fun ⟨⟨base, rem⟩, ⟨⟨mode, arg1, bd, ops, out⟩, tok⟩⟩ => ?_
  match mode with
  | 0 =>
    match tok with
    | 0 | 1 | 2 | 3 | _ + 4 => simp [parseStep]
  | 1 | _ + 2 => simp [parseStep]
theorem primrec_compileFormulaCode :
    Primrec fun p : ℕ × List ℕ × List ℕ => compileFormulaCode p.1 p.2.1 p.2.2 := by
  have hfold : Primrec fun p : ℕ × List ℕ × List ℕ =>
      p.2.2.foldl (parseStep p.1 p.2.1) (0, 0, 0, [], []) :=
    Primrec.list_foldl (h := fun (p : ℕ × List ℕ × List ℕ) (sb : PState × ℕ) => parseStep p.1 p.2.1 sb.1 sb.2)
      (Primrec.snd.comp Primrec.snd) (Primrec.const (0, 0, 0, [], []))
      (primrec_parseStep.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd))
  exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hfold)))
abbrev GInstr := ℕ × ℕ × ℕ
def rangeBlock (d i : ℕ) : List ℕ :=
  (List.range d).map fun r => i * d + r
def maxGVar (gprog : List GInstr) : ℕ :=
  gprog.foldl (fun m ins => max m (max ins.2.1 ins.2.2 + 1)) 0
def translateGInstr (D : Description.Code) (base : ℕ) (ins : GInstr) : List OInstr :=
  let (d, domC, idC, edgeC) := D
  match ins with
  | (0, _, _) => [(0, 0, 0)]
  | (1, i, j) => compileFormulaCode base (rangeBlock d i ++ rangeBlock d j) idC
  | (2, i, j) => compileFormulaCode base (rangeBlock d i ++ rangeBlock d j) edgeC
  | (3, _, _) => [(4, 0, 0)]
  | (4, i, _) =>
    compileFormulaCode base (rangeBlock d i) domC ++ [(7, 0, 0), (8, 0, 0)] ++
      (List.range d).map fun r => (5, i * d + r, 0)
  | _ => [(0, 0, 0)]
def translateGProg (D : Description.Code) (gprog : List GInstr) : List OInstr :=
  let base := maxGVar gprog * D.1
  gprog.flatMap (translateGInstr D base)
def validGStep (st : Bool × List (List ℕ)) (ins : GInstr) : Bool × List (List ℕ) :=
  let (ok, fvStack) := st
  if !ok then (false, [])
  else
    match ins with
    | (0, _, _) => (true, [] :: fvStack)
    | (1, i, j) => (true, [i, j] :: fvStack)
    | (2, i, j) => (true, [i, j] :: fvStack)
    | (3, _, _) =>
      match fvStack with
      | f2 :: f1 :: rest => (true, (f1 ++ f2) :: rest)
      | _ => (false, [])
    | (4, i, _) =>
      match fvStack with
      | f1 :: rest => (true, (f1.filter (fun x => decide (x ≠ i))) :: rest)
      | _ => (false, [])
    | _ => (false, [])
def validGProg (gprog : List GInstr) : Bool :=
  match gprog.foldl validGStep (true, []) with
  | (true, [[]]) => true
  | _ => false
def checkNonIso (cG cH : Description.Code) (gprog : List GInstr) : Bool :=
  validGProg gprog && (evalO (translateGProg cG gprog) != evalO (translateGProg cH gprog))
theorem primrec_rangeBlock : Primrec₂ rangeBlock :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)) Primrec.snd)
theorem primrec_maxGVar : Primrec maxGVar := by
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    (Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst).of_eq fun ⟨a, b⟩ => by
      by_cases h : a ≤ b <;> simp [h, le_of_not_ge]
  have hm : Primrec fun p : List GInstr × ℕ × GInstr =>
      max p.2.1 (max p.2.2.2.1 p.2.2.2.2 + 1) :=
    hmax.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp
        (hmax.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
                   (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.const 1))
  exact Primrec.list_foldl (h := fun (_ : List GInstr) (sb : ℕ × GInstr) => max sb.1 (max sb.2.2.1 sb.2.2.2 + 1))
    Primrec.id (Primrec.const 0) hm
theorem primrec_translateGInstr :
    Primrec fun p : Description.Code × ℕ × GInstr => translateGInstr p.1 p.2.1 p.2.2 := by
  have hd : Primrec fun p : Description.Code × ℕ × GInstr => p.1.1 := Primrec.fst.comp Primrec.fst
  have hdom : Primrec fun p : Description.Code × ℕ × GInstr => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hid : Primrec fun p : Description.Code × ℕ × GInstr => p.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hedge : Primrec fun p : Description.Code × ℕ × GInstr => p.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hbase : Primrec fun p : Description.Code × ℕ × GInstr => p.2.1 := Primrec.fst.comp Primrec.snd
  have ht : Primrec fun p : Description.Code × ℕ × GInstr => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hi : Primrec fun p : Description.Code × ℕ × GInstr => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec fun p : Description.Code × ℕ × GInstr => p.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hri := primrec_rangeBlock.comp hd hi
  have hrj := primrec_rangeBlock.comp hd hj
  have h1 := primrec_compileFormulaCode.comp (Primrec.pair hbase (Primrec.pair (Primrec.list_append.comp hri hrj) hid))
  have h2 := primrec_compileFormulaCode.comp (Primrec.pair hbase (Primrec.pair (Primrec.list_append.comp hri hrj) hedge))
  have hdomC := primrec_compileFormulaCode.comp (Primrec.pair hbase (Primrec.pair hri hdom))
  have halls : Primrec fun p : Description.Code × ℕ × GInstr =>
      (List.range p.1.1).map fun r => (5, p.2.2.2.1 * p.1.1 + r, 0) :=
    Primrec.list_map (Primrec.list_range.comp hd)
      (Primrec.pair (Primrec.const 5)
        (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (hi.comp Primrec.fst) (hd.comp Primrec.fst)) Primrec.snd)
          (Primrec.const 0)))
  have h4 := Primrec.list_append.comp (Primrec.list_append.comp hdomC (Primrec.const [(7, 0, 0), (8, 0, 0)])) halls
  have hfull :=
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const [(0, 0, 0)]) <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h1 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h2 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (Primrec.const [(4, 0, 0)]) <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) h4 (Primrec.const [(0, 0, 0)])
  refine hfull.of_eq fun ⟨⟨d, domC, idC, edgeC⟩, base, ⟨t, i, j⟩⟩ => ?_
  match t with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [translateGInstr]
theorem primrec_translateGProg : Primrec₂ translateGProg :=
  primrec_list_flatMap Primrec.snd
    (primrec_translateGInstr.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.nat_mul.comp (primrec_maxGVar.comp (Primrec.snd.comp Primrec.fst))
                        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd)))
theorem primrec_validGStep : Primrec₂ validGStep := by
  have hok : Primrec fun p : (Bool × List (List ℕ)) × GInstr => p.1.1 := Primrec.fst.comp Primrec.fst
  have hst : Primrec fun p : (Bool × List (List ℕ)) × GInstr => p.1.2 := Primrec.snd.comp Primrec.fst
  have ht : Primrec fun p : (Bool × List (List ℕ)) × GInstr => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : (Bool × List (List ℕ)) × GInstr => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : (Bool × List (List ℕ)) × GInstr => p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h0 := Primrec.pair (Primrec.const true) (Primrec.list_cons.comp (Primrec.const []) hst)
  have h12 := Primrec.pair (Primrec.const true)
    (Primrec.list_cons.comp (Primrec.list_cons.comp hi (Primrec.list_cons.comp hj (Primrec.const []))) hst)
  have h3_inner : Primrec₂ fun (_ : (Bool × List (List ℕ)) × GInstr) (dr : List ℕ × List (List ℕ)) =>
      match dr.2 with | f1 :: rest => (true, (f1 ++ dr.1) :: rest) | [] => (false, []) :=
    (Primrec.list_casesOn (h := fun (q : ((Bool × List (List ℕ)) × GInstr) × (List ℕ × List (List ℕ))) (dr2 : List ℕ × List (List ℕ)) =>
        (true, (dr2.1 ++ q.2.1) :: dr2.2)) (Primrec.snd.comp Primrec.snd) (Primrec.const (false, []))
      (Primrec.pair (Primrec.const true)
        (Primrec.list_cons.comp
          (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd)))).of_eq fun ⟨_, ⟨_, r⟩⟩ => by cases r <;> rfl
  have h3 : Primrec fun p : (Bool × List (List ℕ)) × GInstr =>
      match p.1.2 with | f2 :: f1 :: rest => (true, (f1 ++ f2) :: rest) | _ => (false, []) :=
    (Primrec.list_casesOn hst (Primrec.const (false, [])) h3_inner).of_eq fun p => by
      cases p.1.2 with
      | nil => rfl
      | cons f2 r => cases r <;> rfl
  have h4 : Primrec fun p : (Bool × List (List ℕ)) × GInstr =>
      match p.1.2 with | f1 :: rest => (true, (f1.filter fun x => decide (x ≠ p.2.2.1)) :: rest) | [] => (false, []) :=
    (Primrec.list_casesOn (h := fun (p : (Bool × List (List ℕ)) × GInstr) (dr : List ℕ × List (List ℕ)) =>
        (true, (dr.1.filter fun x => decide (x ≠ p.2.2.1)) :: dr.2)) hst (Primrec.const (false, []))
      (Primrec.pair (Primrec.const true)
        (Primrec.list_cons.comp
          (primrec_list_filter (p := fun (q : ((Bool × List (List ℕ)) × GInstr) × (List ℕ × List (List ℕ))) x => decide (x ≠ q.1.2.2.1))
            (Primrec.fst.comp Primrec.snd)
            (primrec_decide (Primrec.eq.comp Primrec.snd (hi.comp (Primrec.fst.comp Primrec.fst))).not))
          (Primrec.snd.comp Primrec.snd)))).of_eq fun p => by cases p.1.2 <;> rfl
  have htrue :=
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h0 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h12 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h12 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h3 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) h4 (Primrec.const (false, []))
  refine (Primrec.cond hok htrue (Primrec.const (false, []))).of_eq fun ⟨⟨ok, st⟩, ⟨t, i, j⟩⟩ => ?_
  cases ok
  · simp [validGStep]
  · match t with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
      cases st with
      | nil => simp [validGStep]
      | cons f2 r => cases r <;> simp [validGStep]
theorem primrec_validGProg : Primrec validGProg := by
  have hfold : Primrec fun g : List GInstr => g.foldl validGStep (true, []) :=
    Primrec.list_foldl (h := fun _ sb => validGStep sb.1 sb.2) Primrec.id (Primrec.const (true, []))
      (primrec_validGStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact (primrec_decide (Primrec.eq.comp hfold (Primrec.const ((true, [[]]) : Bool × List (List ℕ))))).of_eq fun g => by
    simp only [validGProg]
    cases h : g.foldl validGStep (true, []) with
    | mk ok st =>
      cases ok <;> cases st with
      | nil => simp
      | cons a r => cases a <;> cases r <;> simp
theorem primrec_checkNonIso :
    Primrec fun p : (Description.Code × Description.Code) × List GInstr =>
      checkNonIso p.1.1 p.1.2 p.2 := by
  have hv : Primrec fun p : (Description.Code × Description.Code) × List GInstr => validGProg p.2 :=
    primrec_validGProg.comp Primrec.snd
  have heG : Primrec fun p : (Description.Code × Description.Code) × List GInstr => evalO (translateGProg p.1.1 p.2) :=
    primrec_evalO.comp (primrec_translateGProg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have heH : Primrec fun p : (Description.Code × Description.Code) × List GInstr => evalO (translateGProg p.1.2 p.2) :=
    primrec_evalO.comp (primrec_translateGProg.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact (Primrec.and.comp hv (Primrec.not.comp (primrec_decide (Primrec.eq.comp heG heH)))).of_eq fun p => by
    simp only [checkNonIso]
    cases validGProg p.2 <;> cases evalO (translateGProg p.1.1 p.2) <;> cases evalO (translateGProg p.1.2 p.2) <;> rfl
def evalGStep {V : Type*} (R : V → V → Prop) (st : List ((ℕ → V) → Prop)) (ins : GInstr) :
    List ((ℕ → V) → Prop) :=
  match ins with
  | (0, _, _) => (fun _ => False) :: st
  | (1, i, j) => (fun ρ => ρ i = ρ j) :: st
  | (2, i, j) => (fun ρ => R (ρ i) (ρ j)) :: st
  | (3, _, _) =>
    match st with
    | P2 :: P1 :: rest => (fun ρ => P1 ρ → P2 ρ) :: rest
    | _ => []
  | (4, i, _) =>
    match st with
    | P1 :: rest => (fun ρ => ∀ x : V, P1 (Function.update ρ i x)) :: rest
    | _ => []
  | _ => []
theorem rangeBlock_length (d i : ℕ) : (rangeBlock d i).length = d := by
  simp [rangeBlock]
theorem rangeBlock_getElem (d i r : ℕ) (hr : r < d) :
    (rangeBlock d i)[r]'(by simp [rangeBlock, hr]) = i * d + r := by
  simp [rangeBlock]
theorem foldl_all_holds (d i : ℕ) (d0 : DNF) (st : List DNF) :
    ∃ d1 : DNF,
      ((List.range d).map fun r => (5, i * d + r, 0)).foldl stepO (d0 :: st) = d1 :: st ∧
      ∀ v : ℕ → ℕ,
        dnfHolds d1 v ↔
          ∀ (t : Fin d → ℕ),
            dnfHolds d0 (fun k => if h : i * d ≤ k ∧ k < i * d + d then t ⟨k - i * d, by omega⟩ else v k) := by
  have aux : ∀ (m : ℕ) (hm : m ≤ d),
      ∃ dm : DNF,
        ((List.range m).map fun r => (5, i * d + r, 0)).foldl stepO (d0 :: st) = dm :: st ∧
        ∀ v : ℕ → ℕ,
          dnfHolds dm v ↔
            ∀ (t : Fin m → ℕ),
              dnfHolds d0 (fun k => if h : i * d ≤ k ∧ k < i * d + m then t ⟨k - i * d, by omega⟩ else v k) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨d0, rfl, fun v => ?_⟩
      constructor
      · intro h _
        convert h using 2
        split_ifs with hk
        · omega
        · rfl
      · intro h
        have h0 := h (fun j => Fin.elim0 j)
        convert h0 using 2
        split_ifs with hk
        · omega
        · rfl
    | succ m ih =>
      intro hm
      obtain ⟨dm, hdm_eq, hdm_iff⟩ := ih (by omega)
      refine ⟨elimAllDNF (i * d + m) dm, ?_, fun v => ?_⟩
      · rw [List.range_succ, List.map_append, List.foldl_append, hdm_eq]
        simp [stepO]
      · rw [elimAllDNF_holds]
        constructor
        · intro h t
          have hm' := (hdm_iff (Function.update v (i * d + m) (t ⟨m, Nat.lt_succ_self m⟩))).mp
            (h (t ⟨m, Nat.lt_succ_self m⟩)) (fun j => t ⟨j.val, by omega⟩)
          convert hm' using 2 with k
          by_cases hk : k = i * d + m
          · subst hk
            simp only [Nat.le_add_right, Nat.add_lt_add_iff_left, Nat.lt_succ_self, and_self,
              ↓reduceDIte, Nat.add_sub_cancel_left, lt_self_iff_false, and_false, Function.update_self]
          · rw [Function.update_of_ne hk]
            split_ifs with h1 h2
            · rfl
            · omega
            · omega
            · rfl
        · intro h a
          rw [hdm_iff]
          intro t
          have ht := h (fun j => if hj : j.val < m then t ⟨j.val, hj⟩ else a)
          convert ht using 2 with k
          by_cases hk : k = i * d + m
          · subst hk
            simp only [Nat.le_add_right, lt_self_iff_false, and_false, ↓reduceDIte,
              Function.update_self, Nat.add_lt_add_iff_left, Nat.lt_succ_self, and_self,
              Nat.add_sub_cancel_left]
          · rw [Function.update_of_ne hk]
            by_cases h1 : i * d ≤ k ∧ k < i * d + m
            · have h2 : i * d ≤ k ∧ k < i * d + (m + 1) := ⟨h1.1, by omega⟩
              have h3 : k - i * d < m := by omega
              simp only [h1, h2, h3, ↓reduceDIte]
            · have h2 : ¬ (i * d ≤ k ∧ k < i * d + (m + 1)) := by omega
              simp only [h1, h2, ↓reduceDIte]
  exact aux d le_rfl
def StackRel (D : Description) (hD : D.Valid) :
    List (List ℕ) → List DNF → List ((ℕ → Quotient (D.vertexSetoid hD)) → Prop) → Prop
  | [], [], [] => True
  | fv :: fvs, d :: ds, P :: Ps =>
    (∀ ρ1 ρ2, (∀ x ∈ fv, ρ1 x = ρ2 x) → (P ρ1 ↔ P ρ2)) ∧
    (∀ v ρ, (∀ x ∈ fv, ∃ u : D.Vertex, Quotient.mk (D.vertexSetoid hD) u = ρ x ∧
        ∀ r : Fin D.arity, v (x * D.arity + r.val) = u.val r) →
      (dnfHolds d v ↔ P ρ)) ∧
    StackRel D hD fvs ds Ps
  | _, _, _ => False
def StackRelIso {V1 V2 : Type*} {R1 : V1 → V1 → Prop} {R2 : V2 → V2 → Prop}
    (e : RelIso R1 R2) : List ((ℕ → V1) → Prop) → List ((ℕ → V2) → Prop) → Prop
  | [], [] => True
  | P1 :: Ps1, P2 :: Ps2 => (∀ ρ, P1 ρ ↔ P2 (e ∘ ρ)) ∧ StackRelIso e Ps1 Ps2
  | _, _ => False
def StackRelEmpty : List (List ℕ) → List DNF → List DNF → Prop
  | [], [], [] => True
  | fv :: fvs, dG :: dGs, dH :: dHs =>
    (fv = [] → ∀ vG vH, dnfHolds dG vG ↔ dnfHolds dH vH) ∧ StackRelEmpty fvs dGs dHs
  | _, _, _ => False
theorem maxGVar_bound (gprog : List GInstr) :
    ∀ ins ∈ gprog, ins.2.1 < maxGVar gprog ∧ ins.2.2 < maxGVar gprog := by
  have aux : ∀ (l : List GInstr) (init : ℕ),
      (init ≤ l.foldl (fun m ins => max m (max ins.2.1 ins.2.2 + 1)) init) ∧
      (∀ ins ∈ l, ins.2.1 < l.foldl (fun m ins => max m (max ins.2.1 ins.2.2 + 1)) init ∧
                  ins.2.2 < l.foldl (fun m ins => max m (max ins.2.1 ins.2.2 + 1)) init) := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, by simp⟩
    | cons a as ih =>
      intro init
      have ⟨h1, h2⟩ := ih (max init (max a.2.1 a.2.2 + 1))
      simp only [List.foldl_cons]
      constructor
      · exact le_trans (le_max_left _ _) h1
      · intro ins hins
        rcases List.mem_cons.mp hins with rfl | hins'
        · have : max ins.2.1 ins.2.2 + 1 ≤ _ := le_trans (le_max_right _ _) h1
          omega
        · exact h2 ins hins'
  exact (aux gprog 0).2
theorem disj_pair_lt (d i j M : ℕ) (hi : i < M) (hj : j < M) :
    ∀ k : Fin (d + d), (rangeBlock d i ++ rangeBlock d j)[k.val]'(by simp [rangeBlock_length]) < M * d := by
  intro k
  by_cases hk : k.val < d
  · rw [List.getElem_append_left (by simp [rangeBlock_length, hk]), rangeBlock_getElem _ _ _ hk]
    have : (i + 1) * d ≤ M * d := Nat.mul_le_mul_right d hi
    nlinarith [k.isLt]
  · rw [List.getElem_append_right (by simp [rangeBlock_length]; omega)]
    simp only [rangeBlock_length]
    rw [rangeBlock_getElem _ _ _ (by omega)]
    have : (j + 1) * d ≤ M * d := Nat.mul_le_mul_right d hj
    have hk' : k.val - d < d := by omega
    nlinarith
theorem disj_single_lt (d i M : ℕ) (hi : i < M) :
    ∀ k : Fin d, (rangeBlock d i)[k.val]'(by simp [rangeBlock_length]) < M * d := by
  intro k
  rw [rangeBlock_getElem _ _ _ k.isLt]
  have : (i + 1) * d ≤ M * d := Nat.mul_le_mul_right d hi
  nlinarith [k.isLt]
theorem translateGProg_correct (D : Description) (hD : D.Valid) (gprog : List GInstr)
    (hval : validGProg gprog = true) :
    ∃ (d0 : DNF) (P0 : (ℕ → Quotient (D.vertexSetoid hD)) → Prop),
      runO (translateGProg D.code gprog) = [d0] ∧
      gprog.foldl (evalGStep (D.quotientAdj hD)) [] = [P0] ∧
      (∀ ρ : ℕ → Quotient (D.vertexSetoid hD), P0 ρ ↔ P0 (fun _ => ρ 0)) ∧
      (Nonempty (Quotient (D.vertexSetoid hD)) →
        ∀ ρ : ℕ → Quotient (D.vertexSetoid hD), evalDNF0 d0 = true ↔ P0 ρ) := by
  let M := maxGVar gprog
  let base := M * D.arity
  have hstep : ∀ (fvs : List (List ℕ)) (stO : List DNF)
      (stP : List ((ℕ → Quotient (D.vertexSetoid hD)) → Prop))
      (ins : GInstr) (hi : ins.2.1 < M) (hj : ins.2.2 < M),
      StackRel D hD fvs stO stP →
      (validGStep (true, fvs) ins).1 = true →
      StackRel D hD (validGStep (true, fvs) ins).2
        ((translateGInstr D.code base ins).foldl stepO stO)
        (evalGStep (D.quotientAdj hD) stP ins) := by
    intro fvs stO stP ⟨t, i, j⟩ hi hj hrel hok
    simp only at hi hj
    match t with
    | 0 =>
      simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, translateGInstr,
        List.foldl_cons, List.foldl_nil, stepO, evalGStep]
      exact ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => by simp [dnfHolds], hrel⟩
    | 1 =>
      simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, translateGInstr,
        evalGStep, Description.code]
      rw [compileFormulaCode_eq]
      obtain ⟨d0, hd0_eq, hd0_iff⟩ := compileBF_realizes base _ (by simp [rangeBlock_length])
        (disj_pair_lt D.arity i j M hi hj) D.identification stO
      rw [hd0_eq]
      refine ⟨fun ρ1 ρ2 hagree => ?_, fun v ρ hrep => ?_, hrel⟩
      · simp [hagree i (by simp), hagree j (by simp)]
      · obtain ⟨u1, hu1_q, hu1_v⟩ := hrep i (by simp)
        obtain ⟨u2, hu2_q, hu2_v⟩ := hrep j (by simp)
        rw [hd0_iff v]
        have hfun : (fun k : Fin (D.arity + D.arity) =>
            v ((rangeBlock D.arity i ++ rangeBlock D.arity j)[k.val]'(by simp [rangeBlock_length]))) =
            (fun k => Fin.addCases (motive := fun _ => ℕ) u1.val u2.val k) := by
          funext k
          refine Fin.addCases ?_ ?_ k
          · intro r
            rw [List.getElem_append_left (by simp [rangeBlock_length, r.isLt])]
            simp only [Fin.val_castAdd, rangeBlock_getElem _ _ _ r.isLt, hu1_v r, Fin.addCases_left]
          · intro r
            rw [List.getElem_append_right (by simp [rangeBlock_length])]
            simp only [rangeBlock_length, Fin.val_natAdd, Nat.add_sub_cancel_left,
              rangeBlock_getElem _ _ _ r.isLt, hu2_v r, Fin.addCases_right]
        rw [hfun]
        change D.identified u1 u2 ↔ ρ i = ρ j
        rw [← hu1_q, ← hu2_q, Quotient.eq]
        rfl
    | 2 =>
      simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, translateGInstr,
        evalGStep, Description.code]
      rw [compileFormulaCode_eq]
      obtain ⟨d0, hd0_eq, hd0_iff⟩ := compileBF_realizes base _ (by simp [rangeBlock_length])
        (disj_pair_lt D.arity i j M hi hj) D.edge stO
      rw [hd0_eq]
      refine ⟨fun ρ1 ρ2 hagree => ?_, fun v ρ hrep => ?_, hrel⟩
      · simp [hagree i (by simp), hagree j (by simp)]
      · obtain ⟨u1, hu1_q, hu1_v⟩ := hrep i (by simp)
        obtain ⟨u2, hu2_q, hu2_v⟩ := hrep j (by simp)
        rw [hd0_iff v]
        have hfun : (fun k : Fin (D.arity + D.arity) =>
            v ((rangeBlock D.arity i ++ rangeBlock D.arity j)[k.val]'(by simp [rangeBlock_length]))) =
            (fun k => Fin.addCases (motive := fun _ => ℕ) u1.val u2.val k) := by
          funext k
          refine Fin.addCases ?_ ?_ k
          · intro r
            rw [List.getElem_append_left (by simp [rangeBlock_length, r.isLt])]
            simp only [Fin.val_castAdd, rangeBlock_getElem _ _ _ r.isLt, hu1_v r, Fin.addCases_left]
          · intro r
            rw [List.getElem_append_right (by simp [rangeBlock_length])]
            simp only [rangeBlock_length, Fin.val_natAdd, Nat.add_sub_cancel_left,
              rangeBlock_getElem _ _ _ r.isLt, hu2_v r, Fin.addCases_right]
        rw [hfun]
        change D.adjacent u1 u2 ↔ D.quotientAdj hD (ρ i) (ρ j)
        constructor
        · intro hadj; exact ⟨u1, u2, hu1_q, hu2_q, hadj⟩
        · rintro ⟨w1, w2, hw1, hw2, hadj⟩
          exact (hD.2.2.2 u1 w1 u2 w2 (Quotient.exact (hu1_q.trans hw1.symm))
            (Quotient.exact (hu2_q.trans hw2.symm))).mpr hadj
    | 3 =>
      cases fvs with
      | nil => simp [validGStep] at hok
      | cons f2 r1 =>
        cases r1 with
        | nil => simp [validGStep] at hok
        | cons f1 rest =>
          cases stO with
          | nil => exact False.elim hrel
          | cons d2 rO1 =>
            cases stP with
            | nil => exact False.elim hrel
            | cons P2 rP1 =>
              obtain ⟨ha2, hi2, hrel1⟩ := hrel
              cases rO1 with
              | nil => exact False.elim hrel1
              | cons d1 rO =>
                cases rP1 with
                | nil => exact False.elim hrel1
                | cons P1 rP =>
                  obtain ⟨ha1, hi1, hrel2⟩ := hrel1
                  simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    translateGInstr, List.foldl_cons, List.foldl_nil, stepO, evalGStep, StackRel]
                  refine ⟨fun ρ1 ρ2 hagree => ?_, fun v ρ hrep => ?_, hrel2⟩
                  · rw [ha1 ρ1 ρ2 (fun x hx => hagree x (List.mem_append_left _ hx)),
                        ha2 ρ1 ρ2 (fun x hx => hagree x (List.mem_append_right _ hx))]
                  · rw [impDNF_holds,
                        hi1 v ρ (fun x hx => hrep x (List.mem_append_left _ hx)),
                        hi2 v ρ (fun x hx => hrep x (List.mem_append_right _ hx))]
    | 4 =>
      cases fvs with
      | nil => simp [validGStep] at hok
      | cons f1 rest =>
        cases stO with
        | nil => exact False.elim hrel
        | cons d1 rO =>
          cases stP with
          | nil => exact False.elim hrel
          | cons P1 rP =>
            obtain ⟨ha1, hi1, hrel1⟩ := hrel
            simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              translateGInstr, evalGStep, Description.code, List.foldl_append]
            rw [compileFormulaCode_eq]
            obtain ⟨ddom, hddom_eq, hddom_iff⟩ := compileBF_realizes base _ (rangeBlock_length D.arity i)
              (disj_single_lt D.arity i M hi) D.domain (d1 :: rO)
            rw [hddom_eq]
            simp only [List.foldl_cons, List.foldl_nil, stepO]
            obtain ⟨dall, hdall_eq, hdall_iff⟩ := foldl_all_holds D.arity i (d1 ++ negDNF ddom) rO
            rw [hdall_eq]
            refine ⟨fun ρ1 ρ2 hagree => ?_, fun v ρ hrep => ?_, hrel1⟩
            · constructor <;> intro h x
              · rw [← ha1 (Function.update ρ1 i x) (Function.update ρ2 i x)]
                · exact h x
                · intro y hy
                  by_cases hyi : y = i
                  · subst hyi; simp
                  · rw [Function.update_of_ne hyi, Function.update_of_ne hyi]
                    exact hagree y (List.mem_filter.mpr ⟨hy, by simp [hyi]⟩)
              · rw [ha1 (Function.update ρ1 i x) (Function.update ρ2 i x)]
                · exact h x
                · intro y hy
                  by_cases hyi : y = i
                  · subst hyi; simp
                  · rw [Function.update_of_ne hyi, Function.update_of_ne hyi]
                    exact hagree y (List.mem_filter.mpr ⟨hy, by simp [hyi]⟩)
            · rw [hdall_iff v]
              constructor
              · intro h q
                refine Quotient.inductionOn q fun u => ?_
                have hu := h u.val
                simp only [dnfHolds, List.mem_append] at hu
                let v' : ℕ → ℕ := fun k =>
                  if h : i * D.arity ≤ k ∧ k < i * D.arity + D.arity
                  then u.val ⟨k - i * D.arity, by omega⟩ else v k
                have hdom_v' : dnfHolds ddom v' := by
                  rw [hddom_iff v']
                  have hfun : (fun r : Fin D.arity => v' ((rangeBlock D.arity i)[r.val]'(by simp [rangeBlock_length]))) = u.val := by
                    funext r
                    rw [rangeBlock_getElem _ _ _ r.isLt]
                    simp only [v', Nat.le_add_right, Nat.add_lt_add_iff_left, r.isLt,
                      and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
                  rw [hfun]; exact u.property
                have hd1_v' : dnfHolds d1 v' := by
                  rcases hu with ⟨c, hc | hc, hcv⟩
                  · exact ⟨c, hc, hcv⟩
                  · exact absurd hdom_v' ((negDNF_holds ddom v').mp ⟨c, hc, hcv⟩)
                rw [← hi1 v' (Function.update ρ i (Quotient.mk (D.vertexSetoid hD) u))]
                · exact hd1_v'
                · intro x hx
                  by_cases hxi : x = i
                  · subst hxi
                    refine ⟨u, by simp, fun r => ?_⟩
                    simp only [v', Nat.le_add_right, Nat.add_lt_add_iff_left, r.isLt,
                      and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
                  · obtain ⟨ux, hux_q, hux_v⟩ := hrep x (List.mem_filter.mpr ⟨hx, by simp [hxi]⟩)
                    refine ⟨ux, by simp [Function.update_of_ne hxi, hux_q], fun r => ?_⟩
                    have hne : ¬ (i * D.arity ≤ x * D.arity + r.val ∧ x * D.arity + r.val < i * D.arity + D.arity) := by
                      intro ⟨h1, h2⟩
                      rcases Nat.lt_or_gt_of_ne hxi with hlt | hgt
                      · have := Nat.mul_le_mul_right D.arity hlt; nlinarith [r.isLt]
                      · have := Nat.mul_le_mul_right D.arity hgt; nlinarith [r.isLt]
                    simp only [v', hne, ↓reduceDIte, hux_v r]
              · intro h t
                let v' : ℕ → ℕ := fun k =>
                  if h : i * D.arity ≤ k ∧ k < i * D.arity + D.arity
                  then t ⟨k - i * D.arity, by omega⟩ else v k
                by_cases hdom_t : realizes D.domain t
                · have hP := h (Quotient.mk (D.vertexSetoid hD) ⟨t, hdom_t⟩)
                  have hd1_v' : dnfHolds d1 v' := by
                    rw [hi1 v' (Function.update ρ i (Quotient.mk (D.vertexSetoid hD) ⟨t, hdom_t⟩))]
                    · exact hP
                    · intro x hx
                      by_cases hxi : x = i
                      · subst hxi
                        refine ⟨⟨t, hdom_t⟩, by simp, fun r => ?_⟩
                        simp only [v', Nat.le_add_right, Nat.add_lt_add_iff_left, r.isLt,
                          and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
                      · obtain ⟨ux, hux_q, hux_v⟩ := hrep x (List.mem_filter.mpr ⟨hx, by simp [hxi]⟩)
                        refine ⟨ux, by simp [Function.update_of_ne hxi, hux_q], fun r => ?_⟩
                        have hne : ¬ (i * D.arity ≤ x * D.arity + r.val ∧ x * D.arity + r.val < i * D.arity + D.arity) := by
                          intro ⟨h1, h2⟩
                          rcases Nat.lt_or_gt_of_ne hxi with hlt | hgt
                          · have := Nat.mul_le_mul_right D.arity hlt; nlinarith [r.isLt]
                          · have := Nat.mul_le_mul_right D.arity hgt; nlinarith [r.isLt]
                        simp only [v', hne, ↓reduceDIte, hux_v r]
                  obtain ⟨c, hc, hcv⟩ := hd1_v'
                  exact ⟨c, List.mem_append_left _ hc, hcv⟩
                · have hndom : ¬ dnfHolds ddom v' := by
                    rw [hddom_iff v']
                    have hfun : (fun r : Fin D.arity => v' ((rangeBlock D.arity i)[r.val]'(by simp [rangeBlock_length]))) = t := by
                      funext r
                      rw [rangeBlock_getElem _ _ _ r.isLt]
                      simp only [v', Nat.le_add_right, Nat.add_lt_add_iff_left, r.isLt,
                        and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
                    rw [hfun]; exact hdom_t
                  obtain ⟨c, hc, hcv⟩ := (negDNF_holds ddom v').mpr hndom
                  exact ⟨c, List.mem_append_right _ hc, hcv⟩
    | _ + 5 => simp [validGStep] at hok
  have hfold : ∀ (l : List GInstr) (fvs : List (List ℕ)) (stO : List DNF)
      (stP : List ((ℕ → Quotient (D.vertexSetoid hD)) → Prop)),
      (∀ ins ∈ l, ins.2.1 < M ∧ ins.2.2 < M) →
      StackRel D hD fvs stO stP →
      (l.foldl validGStep (true, fvs)).1 = true →
      StackRel D hD (l.foldl validGStep (true, fvs)).2
        ((l.flatMap (translateGInstr D.code base)).foldl stepO stO)
        (l.foldl (evalGStep (D.quotientAdj hD)) stP) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hrel _; exact hrel
    | cons ins rest ih =>
      intro fvs stO stP hb hrel hok
      simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append] at hok ⊢
      have hbins := hb ins List.mem_cons_self
      have hok1 : (validGStep (true, fvs) ins).1 = true := by
        cases h1 : (validGStep (true, fvs) ins).1 with
        | true => rfl
        | false =>
          have hst : ∀ (r : List GInstr) (s : List (List ℕ)), (r.foldl validGStep (false, s)).1 = false := by
            intro r; induction r with
            | nil => intro _; rfl
            | cons a as iha => intro s; simp [validGStep, iha]
          have heq : validGStep (true, fvs) ins = (false, (validGStep (true, fvs) ins).2) :=
            Prod.ext h1 rfl
          rw [heq, hst] at hok
          cases hok
      have hrel1 := hstep fvs stO stP ins hbins.1 hbins.2 hrel hok1
      have heq : validGStep (true, fvs) ins = (true, (validGStep (true, fvs) ins).2) :=
        Prod.ext hok1 rfl
      rw [heq] at hok ⊢
      exact ih _ _ _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hrel1 hok
  have hfold_eq : gprog.foldl validGStep (true, []) = (true, [[]]) := by
    simp only [validGProg] at hval
    cases h : gprog.foldl validGStep (true, []) with
    | mk ok st =>
      rw [h] at hval
      cases ok with
      | false => simp at hval
      | true =>
        cases st with
        | nil => simp at hval
        | cons a r => cases a <;> cases r <;> simp at hval ⊢
  have hmain := hfold gprog [] [] [] (maxGVar_bound gprog) trivial (by rw [hfold_eq])
  rw [hfold_eq] at hmain
  have hrun_eq : (gprog.flatMap (translateGInstr D.code base)).foldl stepO [] = runO (translateGProg D.code gprog) := rfl
  rw [hrun_eq] at hmain
  cases hstO : runO (translateGProg D.code gprog) with
  | nil =>
    rw [hstO] at hmain; exact False.elim hmain
  | cons d0 rO =>
    cases hstP : gprog.foldl (evalGStep (D.quotientAdj hD)) [] with
    | nil =>
      rw [hstO, hstP] at hmain; exact False.elim hmain
    | cons P0 rP =>
      rw [hstO, hstP] at hmain
      obtain ⟨ha0, hi0, hrest⟩ := hmain
      cases rO with
      | cons _ _ => exact False.elim hrest
      | nil =>
        cases rP with
        | cons _ _ => exact False.elim hrest
        | nil =>
          refine ⟨d0, P0, rfl, rfl, fun ρ => ha0 ρ (fun _ => ρ 0) (by simp), fun _ ρ => ?_⟩
          rw [evalDNF0_iff]
          exact hi0 (fun _ => 0) ρ (by simp)
theorem evalGStep_relIso {V1 V2 : Type*} {R1 : V1 → V1 → Prop} {R2 : V2 → V2 → Prop}
    (e : RelIso R1 R2) (gprog : List GInstr) (hval : validGProg gprog = true) :
    ∀ (P1 : (ℕ → V1) → Prop) (P2 : (ℕ → V2) → Prop),
      gprog.foldl (evalGStep R1) [] = [P1] →
      gprog.foldl (evalGStep R2) [] = [P2] →
      ∀ ρ : ℕ → V1, P1 ρ ↔ P2 (e ∘ ρ) := by
  have hstep : ∀ (fvs : List (List ℕ)) (st1 : List ((ℕ → V1) → Prop)) (st2 : List ((ℕ → V2) → Prop))
      (ins : GInstr),
      st1.length = fvs.length → StackRelIso e st1 st2 →
      (validGStep (true, fvs) ins).1 = true →
      (evalGStep R1 st1 ins).length = (validGStep (true, fvs) ins).2.length ∧
      StackRelIso e (evalGStep R1 st1 ins) (evalGStep R2 st2 ins) := by
    intro fvs st1 st2 ⟨t, i, j⟩ hlen hrel hok
    match t with
    | 0 =>
      simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalGStep,
        List.length_cons]
      exact ⟨by omega, fun _ => Iff.rfl, hrel⟩
    | 1 =>
      simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalGStep,
        List.length_cons, StackRelIso]
      exact ⟨by omega, fun _ => by simp [Function.comp_apply, e.injective.eq_iff], hrel⟩
    | 2 =>
      simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalGStep,
        List.length_cons, StackRelIso]
      exact ⟨by omega, fun _ => by simp [Function.comp_apply, e.map_rel_iff], hrel⟩
    | 3 =>
      cases fvs with
      | nil => simp [validGStep] at hok
      | cons f2 r1 =>
        cases r1 with
        | nil => simp [validGStep] at hok
        | cons f1 rest =>
          cases st1 with
          | nil => simp at hlen
          | cons P2 rP1 =>
            cases rP1 with
            | nil => simp at hlen
            | cons P1 rP =>
              cases st2 with
              | nil => exact False.elim hrel
              | cons Q2 rQ1 =>
                obtain ⟨h2, hrel1⟩ := hrel
                cases rQ1 with
                | nil => exact False.elim hrel1
                | cons Q1 rQ =>
                  obtain ⟨h1, hrel2⟩ := hrel1
                  simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalGStep,
                    List.length_cons, StackRelIso] at hlen ⊢
                  exact ⟨by omega, fun ρ => by rw [h1 ρ, h2 ρ], hrel2⟩
    | 4 =>
      cases fvs with
      | nil => simp [validGStep] at hok
      | cons f1 rest =>
        cases st1 with
        | nil => simp at hlen
        | cons P1 rP =>
          cases st2 with
          | nil => exact False.elim hrel
          | cons Q1 rQ =>
            obtain ⟨h1, hrel1⟩ := hrel
            simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalGStep,
              List.length_cons, StackRelIso] at hlen ⊢
            refine ⟨by omega, fun ρ => ?_, hrel1⟩
            constructor
            · intro h y
              have hcomp : e ∘ Function.update ρ i (e.symm y) = Function.update (e ∘ ρ) i y := by
                funext k; by_cases hk : k = i
                · subst hk; simp
                · simp [Function.update_of_ne hk]
              rw [← hcomp]
              exact (h1 _).mp (h (e.symm y))
            · intro h x
              have hcomp : e ∘ Function.update ρ i x = Function.update (e ∘ ρ) i (e x) := by
                funext k; by_cases hk : k = i
                · subst hk; simp
                · simp [Function.update_of_ne hk]
              have := h (e x)
              rw [← hcomp] at this
              exact (h1 _).mpr this
    | _ + 5 => simp [validGStep] at hok
  have hfold : ∀ (l : List GInstr) (fvs : List (List ℕ))
      (st1 : List ((ℕ → V1) → Prop)) (st2 : List ((ℕ → V2) → Prop)),
      st1.length = fvs.length → StackRelIso e st1 st2 →
      (l.foldl validGStep (true, fvs)).1 = true →
      StackRelIso e (l.foldl (evalGStep R1) st1) (l.foldl (evalGStep R2) st2) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ hrel _; exact hrel
    | cons ins rest ih =>
      intro fvs st1 st2 hlen hrel hok
      simp only [List.foldl_cons] at hok ⊢
      have hok1 : (validGStep (true, fvs) ins).1 = true := by
        cases h1 : (validGStep (true, fvs) ins).1 with
        | true => rfl
        | false =>
          have hst : ∀ (r : List GInstr) (s : List (List ℕ)), (r.foldl validGStep (false, s)).1 = false := by
            intro r; induction r with
            | nil => intro _; rfl
            | cons a as iha => intro s; simp [validGStep, iha]
          have heq1 : validGStep (true, fvs) ins = (false, (validGStep (true, fvs) ins).2) := Prod.ext h1 rfl
          rw [heq1, hst] at hok
          cases hok
      obtain ⟨hlen1, hrel1⟩ := hstep fvs st1 st2 ins hlen hrel hok1
      have heq2 : validGStep (true, fvs) ins = (true, (validGStep (true, fvs) ins).2) := Prod.ext hok1 rfl
      rw [heq2] at hok
      exact ih _ _ _ hlen1 hrel1 hok
  intro P1 P2 h1 h2 ρ
  have hok : (gprog.foldl validGStep (true, [])).1 = true := by
    simp only [validGProg] at hval
    cases h : gprog.foldl validGStep (true, []) with
    | mk ok st => rw [h] at hval; cases ok <;> simp_all
  have hmain := hfold gprog [] [] [] rfl trivial hok
  rw [h1, h2] at hmain
  exact hmain.1 ρ
theorem checkNonIso_sound (G H : Description) (hG : G.Valid) (hH : H.Valid)
    (gprog : List GInstr) (hcheck : checkNonIso G.code H.code gprog = true) :
    ¬ Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH)) := by
  rintro ⟨e⟩
  simp only [checkNonIso, Bool.and_eq_true, bne_iff_ne] at hcheck
  rcases hcheck with ⟨hval, hne⟩
  obtain ⟨dG, PG, hdG, hPG, _, hiffG⟩ := translateGProg_correct G hG gprog hval
  obtain ⟨dH, PH, hdH, hPH, _, hiffH⟩ := translateGProg_correct H hH gprog hval
  by_cases hneV : Nonempty (Quotient (G.vertexSetoid hG))
  · obtain ⟨x0⟩ := hneV
    have heq : evalO (translateGProg G.code gprog) = evalO (translateGProg H.code gprog) := by
      simp only [evalO, hdG, hdH]
      apply Bool.eq_iff_iff.mpr
      rw [hiffG ⟨x0⟩ (fun _ => x0), hiffH ⟨e x0⟩ (e ∘ fun _ => x0)]
      exact evalGStep_relIso e gprog hval PG PH hPG hPH (fun _ => x0)
    exact hne heq
  · have hemptyG : IsEmpty (Quotient (G.vertexSetoid hG)) := not_nonempty_iff.mp hneV
    have hemptyH : IsEmpty (Quotient (H.vertexSetoid hH)) := e.symm.isEmpty
    have hdomG : ∀ t : Fin G.arity → ℕ, ¬ realizes G.domain t := fun t ht =>
      hemptyG.false (Quotient.mk (G.vertexSetoid hG) ⟨t, ht⟩)
    have hdomH : ∀ t : Fin H.arity → ℕ, ¬ realizes H.domain t := fun t ht =>
      hemptyH.false (Quotient.mk (H.vertexSetoid hH) ⟨t, ht⟩)
    let M := maxGVar gprog
    have hstepE : ∀ (fvs : List (List ℕ)) (stG stH : List DNF) (ins : GInstr),
        ins.2.1 < M → ins.2.2 < M → StackRelEmpty fvs stG stH →
        (validGStep (true, fvs) ins).1 = true →
        StackRelEmpty (validGStep (true, fvs) ins).2
          ((translateGInstr G.code (M * G.arity) ins).foldl stepO stG)
          ((translateGInstr H.code (M * H.arity) ins).foldl stepO stH) := by
      intro fvs stG stH ⟨t, i, j⟩ hi hj hrel hok
      simp only at hi hj
      match t with
      | 0 =>
        simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, translateGInstr,
          List.foldl_cons, List.foldl_nil, stepO, StackRelEmpty]
        exact ⟨fun _ _ _ => by simp [dnfHolds], hrel⟩
      | 1 =>
        simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, translateGInstr,
          Description.code]
        rw [compileFormulaCode_eq, compileFormulaCode_eq]
        obtain ⟨dG0, hdG0, _⟩ := compileBF_correct _ _ (by simp [rangeBlock_length])
          (disj_pair_lt G.arity i j M hi hj) G.identification stG
        obtain ⟨dH0, hdH0, _⟩ := compileBF_correct _ _ (by simp [rangeBlock_length])
          (disj_pair_lt H.arity i j M hi hj) H.identification stH
        rw [hdG0, hdH0]
        exact ⟨(fun h => nomatch h), hrel⟩
      | 2 =>
        simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, translateGInstr,
          Description.code]
        rw [compileFormulaCode_eq, compileFormulaCode_eq]
        obtain ⟨dG0, hdG0, _⟩ := compileBF_correct _ _ (by simp [rangeBlock_length])
          (disj_pair_lt G.arity i j M hi hj) G.edge stG
        obtain ⟨dH0, hdH0, _⟩ := compileBF_correct _ _ (by simp [rangeBlock_length])
          (disj_pair_lt H.arity i j M hi hj) H.edge stH
        rw [hdG0, hdH0]
        exact ⟨(fun h => nomatch h), hrel⟩
      | 3 =>
        cases fvs with
        | nil => simp [validGStep] at hok
        | cons f2 r1 =>
          cases r1 with
          | nil => simp [validGStep] at hok
          | cons f1 rest =>
            cases stG with
            | nil => exact False.elim hrel
            | cons dG2 rG1 =>
              cases stH with
              | nil => exact False.elim hrel
              | cons dH2 rH1 =>
                obtain ⟨h2, hrel1⟩ := hrel
                cases rG1 with
                | nil => exact False.elim hrel1
                | cons dG1 rG =>
                  cases rH1 with
                  | nil => exact False.elim hrel1
                  | cons dH1 rH =>
                    obtain ⟨h1, hrel2⟩ := hrel1
                    simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      translateGInstr, List.foldl_cons, List.foldl_nil, stepO, StackRelEmpty]
                    refine ⟨fun hf vG vH => ?_, hrel2⟩
                    rw [List.append_eq_nil_iff] at hf
                    rw [impDNF_holds, impDNF_holds, h1 hf.1 vG vH, h2 hf.2 vG vH]
      | 4 =>
        cases fvs with
        | nil => simp [validGStep] at hok
        | cons f1 rest =>
          cases stG with
          | nil => exact False.elim hrel
          | cons dG1 rG =>
            cases stH with
            | nil => exact False.elim hrel
            | cons dH1 rH =>
              obtain ⟨_, hrel1⟩ := hrel
              simp only [validGStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                translateGInstr, Description.code, List.foldl_append]
              rw [compileFormulaCode_eq, compileFormulaCode_eq]
              obtain ⟨ddG, hddG, hddG_iff⟩ := compileBF_realizes _ _ (rangeBlock_length G.arity i)
                (disj_single_lt G.arity i M hi) G.domain (dG1 :: rG)
              obtain ⟨ddH, hddH, hddH_iff⟩ := compileBF_realizes _ _ (rangeBlock_length H.arity i)
                (disj_single_lt H.arity i M hi) H.domain (dH1 :: rH)
              rw [hddG, hddH]
              simp only [List.foldl_cons, List.foldl_nil, stepO]
              obtain ⟨daG, hdaG, hdaG_iff⟩ := foldl_all_holds G.arity i (dG1 ++ negDNF ddG) rG
              obtain ⟨daH, hdaH, hdaH_iff⟩ := foldl_all_holds H.arity i (dH1 ++ negDNF ddH) rH
              rw [hdaG, hdaH]
              refine ⟨fun _ vG vH => ?_, hrel1⟩
              rw [hdaG_iff vG, hdaH_iff vH]
              have hTG : ∀ t : Fin G.arity → ℕ, dnfHolds (dG1 ++ negDNF ddG) (fun k => if h : i * G.arity ≤ k ∧ k < i * G.arity + G.arity then t ⟨k - i * G.arity, by omega⟩ else vG k) := by
                intro t
                let v' : ℕ → ℕ := fun k => if h : i * G.arity ≤ k ∧ k < i * G.arity + G.arity then t ⟨k - i * G.arity, by omega⟩ else vG k
                have hnd : ¬ dnfHolds ddG v' := by
                  rw [hddG_iff v']; exact hdomG _
                obtain ⟨c, hc, hcv⟩ := (negDNF_holds ddG v').mpr hnd
                exact ⟨c, List.mem_append_right _ hc, hcv⟩
              have hTH : ∀ t : Fin H.arity → ℕ, dnfHolds (dH1 ++ negDNF ddH) (fun k => if h : i * H.arity ≤ k ∧ k < i * H.arity + H.arity then t ⟨k - i * H.arity, by omega⟩ else vH k) := by
                intro t
                let v' : ℕ → ℕ := fun k => if h : i * H.arity ≤ k ∧ k < i * H.arity + H.arity then t ⟨k - i * H.arity, by omega⟩ else vH k
                have hnd : ¬ dnfHolds ddH v' := by
                  rw [hddH_iff v']; exact hdomH _
                obtain ⟨c, hc, hcv⟩ := (negDNF_holds ddH v').mpr hnd
                exact ⟨c, List.mem_append_right _ hc, hcv⟩
              simp [hTG, hTH]
      | _ + 5 => simp [validGStep] at hok
    have hfoldE : ∀ (l : List GInstr) (fvs : List (List ℕ)) (stG stH : List DNF),
        (∀ ins ∈ l, ins.2.1 < M ∧ ins.2.2 < M) → StackRelEmpty fvs stG stH →
        (l.foldl validGStep (true, fvs)).1 = true →
        StackRelEmpty (l.foldl validGStep (true, fvs)).2
          ((l.flatMap (translateGInstr G.code (M * G.arity))).foldl stepO stG)
          ((l.flatMap (translateGInstr H.code (M * H.arity))).foldl stepO stH) := by
      intro l
      induction l with
      | nil => intro _ _ _ _ hrel _; exact hrel
      | cons ins rest ih =>
        intro fvs stG stH hb hrel hok
        simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append] at hok ⊢
        have hbins := hb ins List.mem_cons_self
        have hok1 : (validGStep (true, fvs) ins).1 = true := by
          cases h1 : (validGStep (true, fvs) ins).1 with
          | true => rfl
          | false =>
            have hst : ∀ (r : List GInstr) (s : List (List ℕ)), (r.foldl validGStep (false, s)).1 = false := by
              intro r; induction r with
              | nil => intro _; rfl
              | cons a as iha => intro s; simp [validGStep, iha]
            have heq1 : validGStep (true, fvs) ins = (false, (validGStep (true, fvs) ins).2) := Prod.ext h1 rfl
            rw [heq1, hst] at hok
            cases hok
        have hrel1 := hstepE fvs stG stH ins hbins.1 hbins.2 hrel hok1
        have heq2 : validGStep (true, fvs) ins = (true, (validGStep (true, fvs) ins).2) := Prod.ext hok1 rfl
        rw [heq2] at hok ⊢
        exact ih _ _ _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hrel1 hok
    have hfold_eq : gprog.foldl validGStep (true, []) = (true, [[]]) := by
      simp only [validGProg] at hval
      cases h : gprog.foldl validGStep (true, []) with
      | mk ok st =>
        rw [h] at hval
        cases ok with
        | false => simp at hval
        | true =>
          cases st with
          | nil => simp at hval
          | cons a r => cases a <;> cases r <;> simp at hval ⊢
    have hmain := hfoldE gprog [] [] [] (maxGVar_bound gprog) trivial (by rw [hfold_eq])
    rw [hfold_eq] at hmain
    change StackRelEmpty [[]] (runO (translateGProg G.code gprog)) (runO (translateGProg H.code gprog)) at hmain
    rw [hdG, hdH] at hmain
    have heq : evalO (translateGProg G.code gprog) = evalO (translateGProg H.code gprog) := by
      simp only [evalO, hdG, hdH]
      exact Bool.eq_iff_iff.mpr (by rw [evalDNF0_iff, evalDNF0_iff]; exact hmain.1 rfl (fun _ => 0) (fun _ => 0))
    exact hne heq
inductive GForm : ℕ → Type
  | falsum {n} : GForm n
  | eq {n} : Fin n → Fin n → GForm n
  | adj {n} : Fin n → Fin n → GForm n
  | imp {n} : GForm n → GForm n → GForm n
  | all {n} : GForm (n + 1) → GForm n
def GForm.Realize {V : Type*} (R : V → V → Prop) : {n : ℕ} → GForm n → (Fin n → V) → Prop
  | _, .falsum, _ => False
  | _, .eq i j, u => u i = u j
  | _, .adj i j, u => R (u i) (u j)
  | _, .imp φ ψ, u => φ.Realize R u → ψ.Realize R u
  | _, .all φ, u => ∀ x : V, φ.Realize R (Fin.snoc u x)
def GForm.neg {n : ℕ} (φ : GForm n) : GForm n := .imp φ .falsum
def GForm.and {n : ℕ} (φ ψ : GForm n) : GForm n := .neg (.imp φ (.neg ψ))
def GForm.tru {n : ℕ} : GForm n := .imp .falsum .falsum
theorem GForm.realize_neg {V : Type*} (R : V → V → Prop) {n : ℕ} (φ : GForm n) (u : Fin n → V) :
    φ.neg.Realize R u ↔ ¬ φ.Realize R u := by
  simp [GForm.neg, GForm.Realize]
theorem GForm.realize_and {V : Type*} (R : V → V → Prop) {n : ℕ} (φ ψ : GForm n) (u : Fin n → V) :
    (φ.and ψ).Realize R u ↔ φ.Realize R u ∧ ψ.Realize R u := by
  simp [GForm.and, GForm.neg, GForm.Realize]
theorem GForm.realize_relIso {V1 V2 : Type*} {R1 : V1 → V1 → Prop} {R2 : V2 → V2 → Prop}
    (e : RelIso R1 R2) : ∀ {n : ℕ} (φ : GForm n) (u : Fin n → V1),
      φ.Realize R1 u ↔ φ.Realize R2 (e ∘ u) := by
  intro n φ
  induction φ with
  | falsum => intro _; rfl
  | eq i j => intro u; simp [GForm.Realize, e.injective.eq_iff]
  | adj i j => intro u; simp [GForm.Realize, e.map_rel_iff]
  | imp φ ψ ih1 ih2 => intro u; simp [GForm.Realize, ih1 u, ih2 u]
  | all φ ih =>
    intro u
    simp only [GForm.Realize]
    constructor
    · intro h y
      have h1 := (ih (Fin.snoc u (e.symm y))).mp (h (e.symm y))
      have heq : e ∘ Fin.snoc u (e.symm y) = Fin.snoc (e ∘ u) y := by
        funext k; refine Fin.lastCases ?_ ?_ k <;> simp [Fin.snoc_castSucc]
      rwa [heq] at h1
    · intro h x
      have h1 := h (e x)
      have heq : e ∘ Fin.snoc u x = Fin.snoc (e ∘ u) (e x) := by
        funext k; refine Fin.lastCases ?_ ?_ k <;> simp [Fin.snoc_castSucc]
      rw [← heq] at h1
      exact (ih (Fin.snoc u x)).mpr h1
def GForm.toGProg : {n : ℕ} → GForm n → List GInstr
  | _, .falsum => [(0, 0, 0)]
  | _, .eq i j => [(1, i.val, j.val)]
  | _, .adj i j => [(2, i.val, j.val)]
  | _, .imp φ ψ => φ.toGProg ++ ψ.toGProg ++ [(3, 0, 0)]
  | n, .all φ => φ.toGProg ++ [(4, n, 0)]
theorem GForm.toGProg_spec {V : Type*} (R : V → V → Prop) :
    ∀ {n : ℕ} (φ : GForm n) (fvs : List (List ℕ)) (st : List ((ℕ → V) → Prop)),
      ∃ fv : List ℕ, (∀ x ∈ fv, x < n) ∧
        φ.toGProg.foldl validGStep (true, fvs) = (true, fv :: fvs) ∧
        φ.toGProg.foldl (evalGStep R) st =
          (fun ρ => φ.Realize R (fun i : Fin n => ρ i.val)) :: st := by
  intro n φ
  induction φ with
  | falsum =>
    intro fvs st
    exact ⟨[], by simp, rfl, rfl⟩
  | eq i j =>
    intro fvs st
    refine ⟨[i.val, j.val], fun x hx => ?_, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact Fin.isLt _
  | adj i j =>
    intro fvs st
    refine ⟨[i.val, j.val], fun x hx => ?_, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact Fin.isLt _
  | imp φ ψ ih1 ih2 =>
    intro fvs st
    obtain ⟨fv1, hfv1, hv1, he1⟩ := ih1 fvs st
    obtain ⟨fv2, hfv2, hv2, he2⟩ := ih2 (fv1 :: fvs) ((fun ρ => φ.Realize R (fun i => ρ i.val)) :: st)
    refine ⟨fv1 ++ fv2, fun x hx => ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact hfv1 x h
      · exact hfv2 x h
    · simp only [GForm.toGProg, List.foldl_append, hv1, hv2, List.foldl_cons, List.foldl_nil, validGStep,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [GForm.toGProg, List.foldl_append, he1, he2, List.foldl_cons, List.foldl_nil, evalGStep,
        GForm.Realize]
  | @all n φ ih =>
    intro fvs st
    obtain ⟨fv, hfv, hv, he⟩ := ih fvs st
    refine ⟨fv.filter fun x => decide (x ≠ n), fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      simp only [decide_eq_true_eq] at hx2
      have := hfv x hx1
      omega
    · simp only [GForm.toGProg, List.foldl_append, hv, List.foldl_cons, List.foldl_nil, validGStep,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [GForm.toGProg, List.foldl_append, he, List.foldl_cons, List.foldl_nil, evalGStep]
      congr 1
      funext ρ
      simp only [GForm.Realize]
      apply propext
      apply forall_congr'
      intro x
      have hfn : (fun i : Fin (n + 1) => Function.update ρ n x i.val) =
          Fin.snoc (fun i : Fin n => ρ i.val) x := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp [Fin.snoc_castSucc, Function.update_of_ne (by omega : j.val ≠ n)]
      rw [hfn]
theorem GForm.toGProg_valid (φ : GForm 0) : validGProg φ.toGProg = true := by
  obtain ⟨fv, hfv, hv, _⟩ := GForm.toGProg_spec (fun (_ _ : Unit) => True) φ [] []
  have hnil : fv = [] := by
    cases fv with
    | nil => rfl
    | cons a _ => exact absurd (hfv a List.mem_cons_self) (Nat.not_lt_zero _)
  simp [validGProg, hv, hnil]
theorem boundedFormula_realize_perm {d : ℕ} (π : Equiv.Perm ℕ) :
    ∀ {n : ℕ} (φ : FirstOrder.Language.empty.BoundedFormula (Fin d) n)
      (v : Fin d → ℕ) (xs : Fin n → ℕ),
      letI : FirstOrder.Language.empty.Structure ℕ := FirstOrder.Language.emptyStructure
      φ.Realize (π ∘ v) (π ∘ xs) ↔ φ.Realize v xs := by
  intro n φ
  induction φ with
  | falsum => intro _ _; simp [FirstOrder.Language.BoundedFormula.Realize]
  | equal t u =>
    intro v xs
    have hterm : ∀ {m : ℕ} (x : FirstOrder.Language.empty.Term (Fin d ⊕ Fin m))
        (v : Fin d → ℕ) (xs : Fin m → ℕ),
        letI : FirstOrder.Language.empty.Structure ℕ := FirstOrder.Language.emptyStructure
        x.realize (Sum.elim (π ∘ v) (π ∘ xs)) = π (x.realize (Sum.elim v xs)) := by
      intro m x v xs
      cases x with
      | var s => cases s <;> rfl
      | func f _ => exact isEmptyElim f
    simp only [FirstOrder.Language.BoundedFormula.Realize, hterm, π.injective.eq_iff]
  | rel R _ => exact isEmptyElim R
  | imp φ ψ ih1 ih2 => intro v xs; simp [FirstOrder.Language.BoundedFormula.Realize, ih1, ih2]
  | all φ ih =>
    intro v xs
    simp only [FirstOrder.Language.BoundedFormula.Realize]
    constructor
    · intro h a
      have ha := h (π a)
      have heq : Fin.snoc (π ∘ xs) (π a) = π ∘ Fin.snoc xs a := by
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc_castSucc]
      rw [heq] at ha
      exact (ih v (Fin.snoc xs a)).mp ha
    · intro h a
      have ha := (ih v (Fin.snoc xs (π.symm a))).mpr (h (π.symm a))
      have heq : π ∘ Fin.snoc xs (π.symm a) = Fin.snoc (π ∘ xs) a := by
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp [Fin.snoc_castSucc]
      rwa [heq] at ha
theorem realizes_perm {d : ℕ} (π : Equiv.Perm ℕ) (φ : FirstOrder.Language.empty.Formula (Fin d))
    (v : Fin d → ℕ) : realizes φ (π ∘ v) ↔ realizes φ v := by
  have h := boundedFormula_realize_perm π φ v (@default (Fin 0 → ℕ) Unique.instInhabited)
  have h0 : π ∘ (@default (Fin 0 → ℕ) Unique.instInhabited) = @default (Fin 0 → ℕ) Unique.instInhabited :=
    Subsingleton.elim _ _
  rw [h0] at h
  unfold realizes FirstOrder.Language.Formula.Realize
  exact h
def autOfPerm (D : Description) (hD : D.Valid) (π : Equiv.Perm ℕ) :
    RelIso (D.quotientAdj hD) (D.quotientAdj hD) := by
  let mapV : D.Vertex → D.Vertex := fun u => ⟨π ∘ u.val, (realizes_perm π D.domain u.val).mpr u.property⟩
  let mapVInv : D.Vertex → D.Vertex := fun u => ⟨π.symm ∘ u.val, (realizes_perm π.symm D.domain u.val).mpr u.property⟩
  have hpair : ∀ (φ : FirstOrder.Language.empty.Formula (Fin (D.arity + D.arity)))
      (v w : Fin D.arity → ℕ),
      D.realizesPair φ (π ∘ v) (π ∘ w) ↔ D.realizesPair φ v w := by
    intro φ v w
    have hcomp : (fun i => Fin.addCases (motive := fun _ => ℕ) (π ∘ v) (π ∘ w) i) =
        π ∘ (fun i => Fin.addCases (motive := fun _ => ℕ) v w i) := by
      funext i
      by_cases hi : i.val < D.arity <;> simp [Fin.addCases, hi]
    simp only [Description.realizesPair, hcomp, realizes_perm]
  let f : Quotient (D.vertexSetoid hD) → Quotient (D.vertexSetoid hD) :=
    Quotient.lift (fun u => Quotient.mk (D.vertexSetoid hD) (mapV u)) fun u1 u2 h =>
      Quotient.sound ((hpair D.identification u1.val u2.val).mpr h)
  let g : Quotient (D.vertexSetoid hD) → Quotient (D.vertexSetoid hD) :=
    Quotient.lift (fun u => Quotient.mk (D.vertexSetoid hD) (mapVInv u)) fun u1 u2 h => by
      have hpair' : D.realizesPair D.identification (π.symm ∘ u1.val) (π.symm ∘ u2.val) ↔
          D.realizesPair D.identification u1.val u2.val := by
        have hcomp : (fun i => Fin.addCases (motive := fun _ => ℕ) (π.symm ∘ u1.val) (π.symm ∘ u2.val) i) =
            π.symm ∘ (fun i => Fin.addCases (motive := fun _ => ℕ) u1.val u2.val i) := by
          funext i
          by_cases hi : i.val < D.arity <;> simp [Fin.addCases, hi]
        simp only [Description.realizesPair, hcomp, realizes_perm]
      exact Quotient.sound (hpair'.mpr h)
  refine
    { toFun := f
      invFun := g
      left_inv := fun q => Quotient.inductionOn q fun u => by
        show Quotient.mk (D.vertexSetoid hD) (mapVInv (mapV u)) = Quotient.mk (D.vertexSetoid hD) u
        have heq : mapVInv (mapV u) = u := Subtype.ext (funext fun r => by simp [mapV, mapVInv])
        rw [heq]
      right_inv := fun q => Quotient.inductionOn q fun u => by
        show Quotient.mk (D.vertexSetoid hD) (mapV (mapVInv u)) = Quotient.mk (D.vertexSetoid hD) u
        have heq : mapV (mapVInv u) = u := Subtype.ext (funext fun r => by simp [mapV, mapVInv])
        rw [heq]
      map_rel_iff' := by
        intro q1 q2
        refine Quotient.inductionOn₂ q1 q2 fun u1 u2 => ?_
        constructor
        · rintro ⟨w1, w2, hw1, hw2, hadj⟩
          have he1 : D.identified (mapV u1) w1 := Quotient.exact hw1.symm
          have he2 : D.identified (mapV u2) w2 := Quotient.exact hw2.symm
          have h1 : D.adjacent (mapV u1) (mapV u2) := (hD.2.2.2 _ _ _ _ he1 he2).mpr hadj
          exact ⟨u1, u2, rfl, rfl, (hpair D.edge u1.val u2.val).mp h1⟩
        · rintro ⟨w1, w2, hw1, hw2, hadj⟩
          have he1 : D.identified u1 w1 := Quotient.exact hw1.symm
          have he2 : D.identified u2 w2 := Quotient.exact hw2.symm
          have h1 : D.adjacent u1 u2 := (hD.2.2.2 _ _ _ _ he1 he2).mpr hadj
          exact ⟨mapV u1, mapV u2, rfl, rfl, (hpair D.edge u1.val u2.val).mpr h1⟩ }
theorem perm_of_same_kernel {m : ℕ} (v w : Fin m → ℕ)
    (hker : ∀ i j : Fin m, v i = v j ↔ w i = w j) :
    ∃ π : Equiv.Perm ℕ, π ∘ v = w := by
  -- Build π by extending the finite bijection v i ↦ w i on Finset.image v univ
  let A : Finset ℕ := Finset.univ.image v
  let B : Finset ℕ := Finset.univ.image w
  have hbij : ∃ e : ↥A ≃ ↥B, ∀ i : Fin m, (e ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩).val = w i := by
    have hcard : A.card = B.card := by
      refine Finset.card_bij (fun a ha => w (Classical.choose (Finset.mem_image.mp ha))) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_image_of_mem w (Finset.mem_univ _)
      · intro a1 ha1 a2 ha2 heq
        have h1 := (Classical.choose_spec (Finset.mem_image.mp ha1)).2
        have h2 := (Classical.choose_spec (Finset.mem_image.mp ha2)).2
        rw [← h1, ← h2]
        exact (hker _ _).mpr heq
      · intro b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        refine ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), ?_⟩
        have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem v (Finset.mem_univ i)))).2
        exact (hker _ _).mp h1
    let toF : ↥A → ↥B := fun a =>
      ⟨w (Classical.choose (Finset.mem_image.mp a.property)),
       Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
    have hinj : Function.Injective toF := by
      intro a1 a2 h
      have heq : w (Classical.choose (Finset.mem_image.mp a1.property)) =
          w (Classical.choose (Finset.mem_image.mp a2.property)) := congrArg Subtype.val h
      apply Subtype.ext
      rw [← (Classical.choose_spec (Finset.mem_image.mp a1.property)).2,
          ← (Classical.choose_spec (Finset.mem_image.mp a2.property)).2]
      exact (hker _ _).mpr heq
    have hbijF : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, by simp [hcard]⟩
    refine ⟨Equiv.ofBijective toF hbijF, fun i => ?_⟩
    show w (Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem v (Finset.mem_univ i)))) = w i
    have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem v (Finset.mem_univ i)))).2
    exact (hker _ _).mp h1
  obtain ⟨e, he⟩ := hbij
  -- Extend e : A ≃ B to Perm ℕ by taking M = A ∪ B (finite) and mapping M \ A ↔ M \ B arbitrarily
  let M : Finset ℕ := A ∪ B
  have hcard_diff : (M \ A).card = (M \ B).card := by
    have hA : A ⊆ M := Finset.subset_union_left
    have hB : B ⊆ M := Finset.subset_union_right
    have hcardAB : A.card = B.card := by
      simpa using Fintype.card_congr e
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hA,
        Finset.inter_eq_left.mpr hB, hcardAB]
  obtain ⟨eRest⟩ : Nonempty (↥(M \ A) ≃ ↥(M \ B)) :=
    ⟨Fintype.equivOfCardEq (by simp [hcard_diff])⟩
  let f : ℕ → ℕ := fun n =>
    if hA : n ∈ A then (e ⟨n, hA⟩).val
    else if hM : n ∈ M then (eRest ⟨n, Finset.mem_sdiff.mpr ⟨hM, hA⟩⟩).val
    else n
  let g : ℕ → ℕ := fun n =>
    if hB : n ∈ B then (e.symm ⟨n, hB⟩).val
    else if hM : n ∈ M then (eRest.symm ⟨n, Finset.mem_sdiff.mpr ⟨hM, hB⟩⟩).val
    else n
  have hfg : Function.LeftInverse g f := by
    intro n
    simp only [f, g]
    by_cases hA : n ∈ A
    · simp only [hA, ↓reduceDIte, (e ⟨n, hA⟩).property, Subtype.coe_eta, Equiv.symm_apply_apply]
    · by_cases hM : n ∈ M
      · have hnotB : (eRest ⟨n, Finset.mem_sdiff.mpr ⟨hM, hA⟩⟩).val ∉ B :=
          (Finset.mem_sdiff.mp (eRest ⟨n, Finset.mem_sdiff.mpr ⟨hM, hA⟩⟩).property).2
        have hinM : (eRest ⟨n, Finset.mem_sdiff.mpr ⟨hM, hA⟩⟩).val ∈ M :=
          (Finset.mem_sdiff.mp (eRest ⟨n, Finset.mem_sdiff.mpr ⟨hM, hA⟩⟩).property).1
        simp only [hA, hM, hnotB, hinM, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hnotB : n ∉ B := fun hB => hM (Finset.mem_union_right A hB)
        simp only [hA, hM, hnotB, ↓reduceDIte]
  have hgf : Function.RightInverse g f := by
    intro n
    simp only [f, g]
    by_cases hB : n ∈ B
    · simp only [hB, ↓reduceDIte, (e.symm ⟨n, hB⟩).property, Subtype.coe_eta, Equiv.apply_symm_apply]
    · by_cases hM : n ∈ M
      · have hnotA : (eRest.symm ⟨n, Finset.mem_sdiff.mpr ⟨hM, hB⟩⟩).val ∉ A :=
          (Finset.mem_sdiff.mp (eRest.symm ⟨n, Finset.mem_sdiff.mpr ⟨hM, hB⟩⟩).property).2
        have hinM : (eRest.symm ⟨n, Finset.mem_sdiff.mpr ⟨hM, hB⟩⟩).val ∈ M :=
          (Finset.mem_sdiff.mp (eRest.symm ⟨n, Finset.mem_sdiff.mpr ⟨hM, hB⟩⟩).property).1
        simp only [hB, hM, hnotA, hinM, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hnotA : n ∉ A := fun hA => hM (Finset.mem_union_left B hA)
        simp only [hB, hM, hnotA, ↓reduceDIte]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  funext i
  simp only [Function.comp_apply, Equiv.coe_fn_mk, f]
  rw [dif_pos (Finset.mem_image_of_mem v (Finset.mem_univ i)), he i]
theorem finite_orbits (D : Description) (hD : D.Valid) (k : ℕ) :
    ∃ S : Finset (Fin k → Quotient (D.vertexSetoid hD)),
      ∀ u : Fin k → Quotient (D.vertexSetoid hD),
        ∃ s ∈ S, ∃ π : Equiv.Perm ℕ, (autOfPerm D hD π) ∘ s = u := by
  classical
  let PType := Fin k × Fin D.arity → Fin k × Fin D.arity → Bool
  let kerOf (v : Fin k → D.Vertex) : PType :=
    fun p q => decide ((v p.1).val p.2 = (v q.1).val q.2)
  let realized : Finset PType :=
    Finset.univ.filter (fun P : PType => ∃ v : Fin k → D.Vertex, kerOf v = P)
  have hPex : ∀ P : PType, P ∈ realized → ∃ v : Fin k → D.Vertex, kerOf v = P :=
    fun P hP => (Finset.mem_filter.mp hP).2
  let S : Finset (Fin k → Quotient (D.vertexSetoid hD)) :=
    realized.attach.image fun P =>
      fun i => Quotient.mk (D.vertexSetoid hD)
        (Classical.choose (hPex P.val P.property) i)
  refine ⟨S, fun u => ?_⟩
  have hlift : ∀ i : Fin k, ∃ v : D.Vertex, Quotient.mk (D.vertexSetoid hD) v = u i :=
    fun i => Quotient.exists_rep (u i)
  choose v hv using hlift
  let P : PType := kerOf v
  have hP : P ∈ realized := Finset.mem_filter.mpr ⟨Finset.mem_univ P, v, rfl⟩
  let w : Fin k → D.Vertex := Classical.choose (hPex P hP)
  have hw : kerOf w = P := Classical.choose_spec (hPex P hP)
  refine ⟨fun i => Quotient.mk (D.vertexSetoid hD) (w i),
    Finset.mem_image.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
  let eFin : Fin (k * D.arity) ≃ Fin k × Fin D.arity := finProdFinEquiv.symm
  have hker : ∀ a b : Fin (k * D.arity),
      (w (eFin a).1).val (eFin a).2 = (w (eFin b).1).val (eFin b).2 ↔
      (v (eFin a).1).val (eFin a).2 = (v (eFin b).1).val (eFin b).2 := by
    intro a b
    have h1 := congrFun (congrFun hw (eFin a)) (eFin b)
    simpa [kerOf, P, decide_eq_decide] using h1
  obtain ⟨π, hπ⟩ := perm_of_same_kernel (fun a => (w (eFin a).1).val (eFin a).2)
    (fun a => (v (eFin a).1).val (eFin a).2) hker
  refine ⟨π, ?_⟩
  funext i
  rw [Function.comp_apply, ← hv i]
  change Quotient.mk (D.vertexSetoid hD) ⟨π ∘ (w i).val, _⟩ = Quotient.mk (D.vertexSetoid hD) (v i)
  congr 1
  apply Subtype.ext
  funext r
  have h1 := congrFun hπ (eFin.symm (i, r))
  simpa [Function.comp_apply, Equiv.apply_symm_apply] using h1
theorem type_isolation (D : Description) (hD : D.Valid) (k : ℕ)
    (u : Fin k → Quotient (D.vertexSetoid hD)) :
    ∃ θ : GForm k,
      ∀ u' : Fin k → Quotient (D.vertexSetoid hD),
        θ.Realize (D.quotientAdj hD) u' ↔
          ∀ φ : GForm k, φ.Realize (D.quotientAdj hD) u' ↔ φ.Realize (D.quotientAdj hD) u := by
  classical
  obtain ⟨S, hS⟩ := finite_orbits D hD k
  let bad : Finset (Fin k → Quotient (D.vertexSetoid hD)) :=
    S.filter fun s => ∃ φ : GForm k, φ.Realize (D.quotientAdj hD) u ∧ ¬ φ.Realize (D.quotientAdj hD) s
  let dist (s : Fin k → Quotient (D.vertexSetoid hD)) : GForm k :=
    if h : ∃ φ : GForm k, φ.Realize (D.quotientAdj hD) u ∧ ¬ φ.Realize (D.quotientAdj hD) s
    then Classical.choose h
    else .tru
  let θ : GForm k := bad.toList.foldl (fun acc s => acc.and (dist s)) .tru
  have hfold : ∀ (l : List (Fin k → Quotient (D.vertexSetoid hD))) (init : GForm k) (u' : Fin k → Quotient (D.vertexSetoid hD)),
      (l.foldl (fun acc s => acc.and (dist s)) init).Realize (D.quotientAdj hD) u' ↔
        init.Realize (D.quotientAdj hD) u' ∧ ∀ s ∈ l, (dist s).Realize (D.quotientAdj hD) u' := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a as ih =>
      intro init u'
      simp only [List.foldl_cons, ih, GForm.realize_and, List.mem_cons, forall_eq_or_imp]
      tauto
  refine ⟨θ, fun u' => ?_⟩
  rw [hfold]
  simp only [GForm.tru, GForm.Realize, imp_self, true_and, Finset.mem_toList]
  constructor
  · intro h φ
    obtain ⟨s, hs, π, hπ⟩ := hS u'
    have hperm : ∀ ψ : GForm k, ψ.Realize (D.quotientAdj hD) s ↔ ψ.Realize (D.quotientAdj hD) u' := by
      intro ψ
      rw [← hπ]
      exact GForm.realize_relIso (autOfPerm D hD π) ψ s
    by_contra hneq
    have hex : ∃ ψ : GForm k, ψ.Realize (D.quotientAdj hD) u ∧ ¬ ψ.Realize (D.quotientAdj hD) s := by
      by_cases hu : φ.Realize (D.quotientAdj hD) u
      · exact ⟨φ, hu, fun hsφ => hneq ⟨fun _ => hu, fun _ => (hperm φ).mp hsφ⟩⟩
      · refine ⟨φ.neg, (GForm.realize_neg _ _ _).mpr hu, fun hsφ => ?_⟩
        rw [GForm.realize_neg] at hsφ
        exact hneq ⟨fun hu' => absurd ((hperm φ).mpr hu') hsφ, fun hu' => absurd hu' hu⟩
    have hs_bad : s ∈ bad := Finset.mem_filter.mpr ⟨hs, hex⟩
    have h1 := h s hs_bad
    have hspec := Classical.choose_spec hex
    simp only [dist, hex, ↓reduceDIte] at h1
    exact hspec.2 ((hperm _).mpr h1)
  · intro heq s hs_bad
    have hex := (Finset.mem_filter.mp hs_bad).2
    simp only [dist, hex, ↓reduceDIte]
    exact (heq _).mpr (Classical.choose_spec hex).1
theorem back_and_forth_iso (G H : Description) (hG : G.Valid) (hH : H.Valid)
    (helem : ∀ φ : GForm 0, φ.Realize (G.quotientAdj hG) Fin.elim0 ↔ φ.Realize (H.quotientAdj hH) Fin.elim0) :
    Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH)) := by
  let VG := Quotient (G.vertexSetoid hG)
  let VH := Quotient (H.vertexSetoid hH)
  by_cases hneG : Nonempty VG
  · have hneH : Nonempty VH := by
      by_contra h
      have hemptyH : IsEmpty VH := not_nonempty_iff.mp h
      have hsent := helem (.all .falsum)
      have hHtrue : (GForm.all GForm.falsum).Realize (H.quotientAdj hH) Fin.elim0 := fun y => hemptyH.false y
      obtain ⟨x0⟩ := hneG
      exact hsent.mpr hHtrue x0
    obtain ⟨g0⟩ := hneG
    obtain ⟨h0⟩ := hneH
    have : Nonempty VG := ⟨g0⟩
    have : Nonempty VH := ⟨h0⟩
    have : Countable VG := by
      have : Countable G.Vertex := Subtype.countable
      exact Quotient.countable
    have : Countable VH := by
      have : Countable H.Vertex := Subtype.countable
      exact Quotient.countable
    obtain ⟨enumG, hsurjG⟩ := exists_surjective_nat VG
    obtain ⟨enumH, hsurjH⟩ := exists_surjective_nat VH
    let SameType {k : ℕ} (u : Fin k → VG) (w : Fin k → VH) : Prop :=
      ∀ φ : GForm k, φ.Realize (G.quotientAdj hG) u ↔ φ.Realize (H.quotientAdj hH) w
    have hforth : ∀ {k : ℕ} (u : Fin k → VG) (w : Fin k → VH), SameType u w →
        ∀ x : VG, ∃ y : VH, SameType (Fin.snoc u x) (Fin.snoc w y) := by
      intro k u w hst x
      obtain ⟨θ, hθ⟩ := type_isolation G hG (k + 1) (Fin.snoc u x)
      have hexG : (GForm.all θ.neg).neg.Realize (G.quotientAdj hG) u := by
        simp only [GForm.realize_neg, GForm.Realize, not_forall, not_not]
        exact ⟨x, (hθ (Fin.snoc u x)).mpr fun _ => Iff.rfl⟩
      have hexH := (hst (GForm.all θ.neg).neg).mp hexG
      simp only [GForm.realize_neg, GForm.Realize, not_forall, not_not] at hexH
      obtain ⟨y, hy⟩ := hexH
      refine ⟨y, fun φ => ?_⟩
      constructor
      · intro hφ
        have hallG : (GForm.all (.imp θ φ)).Realize (G.quotientAdj hG) u := by
          intro x' hx'
          exact ((hθ (Fin.snoc u x')).mp hx' φ).mpr hφ
        exact (hst (GForm.all (.imp θ φ))).mp hallG y hy
      · intro hφ
        by_contra hnφ
        have hallG : (GForm.all (.imp θ φ.neg)).Realize (G.quotientAdj hG) u := by
          intro x' hx'
          rw [GForm.realize_neg]
          exact fun hx'φ => hnφ (((hθ (Fin.snoc u x')).mp hx' φ).mp hx'φ)
        have hallH := (hst (GForm.all (.imp θ φ.neg))).mp hallG
        exact (GForm.realize_neg _ _ _).mp (hallH y hy) hφ
    have hback : ∀ {k : ℕ} (u : Fin k → VG) (w : Fin k → VH), SameType u w →
        ∀ y : VH, ∃ x : VG, SameType (Fin.snoc u x) (Fin.snoc w y) := by
      intro k u w hst y
      obtain ⟨θ, hθ⟩ := type_isolation H hH (k + 1) (Fin.snoc w y)
      have hexH : (GForm.all θ.neg).neg.Realize (H.quotientAdj hH) w := by
        simp only [GForm.realize_neg, GForm.Realize, not_forall, not_not]
        exact ⟨y, (hθ (Fin.snoc w y)).mpr fun _ => Iff.rfl⟩
      have hexG := (hst (GForm.all θ.neg).neg).mpr hexH
      simp only [GForm.realize_neg, GForm.Realize, not_forall, not_not] at hexG
      obtain ⟨x, hx⟩ := hexG
      refine ⟨x, fun φ => ?_⟩
      constructor
      · intro hφ
        by_contra hnφ
        have hallH : (GForm.all (.imp θ φ.neg)).Realize (H.quotientAdj hH) w := by
          intro y' hy'
          rw [GForm.realize_neg]
          exact fun hy'φ => hnφ (((hθ (Fin.snoc w y')).mp hy' φ).mp hy'φ)
        have hallG := (hst (GForm.all (.imp θ φ.neg))).mpr hallH
        exact (GForm.realize_neg _ _ _).mp (hallG x hx) hφ
      · intro hφ
        have hallH : (GForm.all (.imp θ φ)).Realize (H.quotientAdj hH) w := by
          intro y' hy'
          exact ((hθ (Fin.snoc w y')).mp hy' φ).mpr hφ
        exact (hst (GForm.all (.imp θ φ))).mpr hallH x hx
    let Step (n : ℕ) := { p : (Fin (2 * n) → VG) × (Fin (2 * n) → VH) // SameType p.1 p.2 }
    let chain : (n : ℕ) → Step n := Nat.rec
      ⟨(Fin.elim0, Fin.elim0), fun φ => helem φ⟩
      (fun n prev =>
        let y_ex := hforth prev.val.1 prev.val.2 prev.property (enumG n)
        let y := Classical.choose y_ex
        let hy := Classical.choose_spec y_ex
        let x_ex := hback (Fin.snoc prev.val.1 (enumG n)) (Fin.snoc prev.val.2 y) hy (enumH n)
        let x := Classical.choose x_ex
        let hx := Classical.choose_spec x_ex
        ⟨(Fin.snoc (Fin.snoc prev.val.1 (enumG n)) x,
          Fin.snoc (Fin.snoc prev.val.2 y) (enumH n)), hx⟩)
    have hprefix : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin (2 * m)),
        (chain n).val.1 ⟨i.val, by omega⟩ = (chain m).val.1 i ∧
        (chain n).val.2 ⟨i.val, by omega⟩ = (chain m).val.2 i := by
      intro m n hmn
      induction hmn with
      | refl => intro i; exact ⟨rfl, rfl⟩
      | @step k hmk ih =>
        intro i
        have hi : i.val < 2 * m := i.isLt
        have hmk' : m ≤ k := hmk
        have h1 : (⟨i.val, by omega⟩ : Fin (2 * (k + 1))) =
            Fin.castSucc (Fin.castSucc (⟨i.val, by omega⟩ : Fin (2 * k))) := by
          ext; rfl
        rw [h1]
        have hstep1 : (chain (k + 1)).val.1 (Fin.castSucc (Fin.castSucc (⟨i.val, by omega⟩ : Fin (2 * k)))) =
            (chain k).val.1 ⟨i.val, by omega⟩ := by
          dsimp only [chain]
          simp only [Fin.snoc_castSucc]
        have hstep2 : (chain (k + 1)).val.2 (Fin.castSucc (Fin.castSucc (⟨i.val, by omega⟩ : Fin (2 * k)))) =
            (chain k).val.2 ⟨i.val, by omega⟩ := by
          dsimp only [chain]
          simp only [Fin.snoc_castSucc]
        rw [hstep1, hstep2]
        exact ih i
    have hcovG : ∀ n : ℕ, (chain (n + 1)).val.1 ⟨2 * n, by omega⟩ = enumG n := by
      intro n
      have h1 : (⟨2 * n, by omega⟩ : Fin (2 * (n + 1))) = Fin.castSucc (Fin.last (2 * n)) := by
        ext; rfl
      rw [h1]
      dsimp only [chain]
      simp [Fin.snoc]
    have hcovH : ∀ n : ℕ, (chain (n + 1)).val.2 ⟨2 * n + 1, by omega⟩ = enumH n := by
      intro n
      have h1 : (⟨2 * n + 1, by omega⟩ : Fin (2 * (n + 1))) = Fin.last (2 * n + 1) := by
        ext; rfl
      rw [h1]
      dsimp only [chain]
      simp [Fin.snoc]
    have hexG_idx : ∀ x : VG, ∃ n : ℕ, (chain (n + 1)).val.1 ⟨2 * n, by omega⟩ = x := by
      intro x; obtain ⟨n, rfl⟩ := hsurjG x; exact ⟨n, hcovG n⟩
    have hexH_idx : ∀ y : VH, ∃ n : ℕ, (chain (n + 1)).val.2 ⟨2 * n + 1, by omega⟩ = y := by
      intro y; obtain ⟨n, rfl⟩ := hsurjH y; exact ⟨n, hcovH n⟩
    let f : VG → VH := fun x =>
      let n := Classical.choose (hexG_idx x)
      (chain (n + 1)).val.2 ⟨2 * n, by omega⟩
    let g : VH → VG := fun y =>
      let n := Classical.choose (hexH_idx y)
      (chain (n + 1)).val.1 ⟨2 * n + 1, by omega⟩
    have hrel_pair : ∀ (m : ℕ) (i j : Fin (2 * m)),
        ((chain m).val.1 i = (chain m).val.1 j ↔ (chain m).val.2 i = (chain m).val.2 j) ∧
        (G.quotientAdj hG ((chain m).val.1 i) ((chain m).val.1 j) ↔
         H.quotientAdj hH ((chain m).val.2 i) ((chain m).val.2 j)) := by
      intro m i j
      exact ⟨(chain m).property (.eq i j), (chain m).property (.adj i j)⟩
    have hfg : Function.LeftInverse g f := by
      intro x
      let nx := Classical.choose (hexG_idx x)
      have hnx : (chain (nx + 1)).val.1 ⟨2 * nx, by omega⟩ = x := Classical.choose_spec (hexG_idx x)
      let y := (chain (nx + 1)).val.2 ⟨2 * nx, by omega⟩
      let ny := Classical.choose (hexH_idx y)
      have hny : (chain (ny + 1)).val.2 ⟨2 * ny + 1, by omega⟩ = y := Classical.choose_spec (hexH_idx y)
      let M := max (nx + 1) (ny + 1)
      have hp1 := hprefix (nx + 1) M (le_max_left _ _) ⟨2 * nx, by omega⟩
      have hp2 := hprefix (ny + 1) M (le_max_right _ _) ⟨2 * ny + 1, by omega⟩
      have heqY : (chain M).val.2 ⟨2 * ny + 1, by omega⟩ = (chain M).val.2 ⟨2 * nx, by omega⟩ := by
        rw [hp2.2, hp1.2, hny]
      have heqX := (hrel_pair M ⟨2 * ny + 1, by omega⟩ ⟨2 * nx, by omega⟩).1.mpr heqY
      rw [hp2.1, hp1.1, hnx] at heqX
      exact heqX
    have hgf : Function.RightInverse g f := by
      intro y
      let ny := Classical.choose (hexH_idx y)
      have hny : (chain (ny + 1)).val.2 ⟨2 * ny + 1, by omega⟩ = y := Classical.choose_spec (hexH_idx y)
      let x := (chain (ny + 1)).val.1 ⟨2 * ny + 1, by omega⟩
      let nx := Classical.choose (hexG_idx x)
      have hnx : (chain (nx + 1)).val.1 ⟨2 * nx, by omega⟩ = x := Classical.choose_spec (hexG_idx x)
      let M := max (nx + 1) (ny + 1)
      have hp1 := hprefix (nx + 1) M (le_max_left _ _) ⟨2 * nx, by omega⟩
      have hp2 := hprefix (ny + 1) M (le_max_right _ _) ⟨2 * ny + 1, by omega⟩
      have heqX : (chain M).val.1 ⟨2 * nx, by omega⟩ = (chain M).val.1 ⟨2 * ny + 1, by omega⟩ := by
        rw [hp1.1, hp2.1, hnx]
      have heqY := (hrel_pair M ⟨2 * nx, by omega⟩ ⟨2 * ny + 1, by omega⟩).1.mp heqX
      rw [hp1.2, hp2.2, hny] at heqY
      exact heqY
    refine ⟨{ toFun := f, invFun := g, left_inv := hfg, right_inv := hgf, map_rel_iff' := ?_ }⟩
    intro x1 x2
    let n1 := Classical.choose (hexG_idx x1)
    have hn1 : (chain (n1 + 1)).val.1 ⟨2 * n1, by omega⟩ = x1 := Classical.choose_spec (hexG_idx x1)
    let n2 := Classical.choose (hexG_idx x2)
    have hn2 : (chain (n2 + 1)).val.1 ⟨2 * n2, by omega⟩ = x2 := Classical.choose_spec (hexG_idx x2)
    let M := max (n1 + 1) (n2 + 1)
    have hp1 := hprefix (n1 + 1) M (le_max_left _ _) ⟨2 * n1, by omega⟩
    have hp2 := hprefix (n2 + 1) M (le_max_right _ _) ⟨2 * n2, by omega⟩
    have hrel := (hrel_pair M ⟨2 * n1, by omega⟩ ⟨2 * n2, by omega⟩).2
    rw [hp1.1, hp2.1, hp1.2, hp2.2, hn1, hn2] at hrel
    exact hrel.symm
  · have hemptyG : IsEmpty VG := not_nonempty_iff.mp hneG
    have hemptyH : IsEmpty VH := by
      by_contra h
      obtain ⟨y0⟩ := not_isEmpty_iff.mp h
      have hGtrue : (GForm.all GForm.falsum).Realize (G.quotientAdj hG) Fin.elim0 := fun x => hemptyG.false x
      exact (helem (.all .falsum)).mp hGtrue y0
    exact ⟨{ toEquiv := Equiv.equivOfIsEmpty VG VH, map_rel_iff' := fun {a} _ => (hemptyG.false a).elim }⟩
theorem checkNonIso_complete (G H : Description) (hG : G.Valid) (hH : H.Valid)
    (hne : ¬ Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH))) :
    ∃ gprog : List GInstr, checkNonIso G.code H.code gprog = true := by
  have hnot_elem : ¬ ∀ φ : GForm 0, φ.Realize (G.quotientAdj hG) Fin.elim0 ↔ φ.Realize (H.quotientAdj hH) Fin.elim0 :=
    fun helem => hne (back_and_forth_iso G H hG hH helem)
  push Not at hnot_elem
  obtain ⟨φ, hφ⟩ := hnot_elem
  by_cases hneG : Nonempty (Quotient (G.vertexSetoid hG))
  · by_cases hneH : Nonempty (Quotient (H.vertexSetoid hH))
    · refine ⟨φ.toGProg, ?_⟩
      have hval := GForm.toGProg_valid φ
      obtain ⟨dG, PG, hdG, hPG, _, hiffG⟩ := translateGProg_correct G hG φ.toGProg hval
      obtain ⟨dH, PH, hdH, hPH, _, hiffH⟩ := translateGProg_correct H hH φ.toGProg hval
      obtain ⟨_, _, _, heG⟩ := GForm.toGProg_spec (G.quotientAdj hG) φ [] []
      obtain ⟨_, _, _, heH⟩ := GForm.toGProg_spec (H.quotientAdj hH) φ [] []
      have hPG_eq : PG = fun _ => φ.Realize (G.quotientAdj hG) Fin.elim0 := by
        rw [heG] at hPG
        have h1 := List.cons.inj hPG |>.1.symm
        funext ρ
        rw [h1]
        dsimp only
        have h0 : (fun i : Fin 0 => ρ i.val) = Fin.elim0 := Subsingleton.elim _ _
        rw [h0]
      have hPH_eq : PH = fun _ => φ.Realize (H.quotientAdj hH) Fin.elim0 := by
        rw [heH] at hPH
        have h1 := List.cons.inj hPH |>.1.symm
        funext ρ
        rw [h1]
        dsimp only
        have h0 : (fun i : Fin 0 => ρ i.val) = Fin.elim0 := Subsingleton.elim _ _
        rw [h0]
      obtain ⟨g0⟩ := hneG
      obtain ⟨h0⟩ := hneH
      simp only [checkNonIso, hval, Bool.true_and, bne_iff_ne, evalO, hdG, hdH]
      intro heq
      have hiff : evalDNF0 dG = true ↔ evalDNF0 dH = true := by rw [heq]
      rw [hiffG ⟨g0⟩ (fun _ => g0), hiffH ⟨h0⟩ (fun _ => h0), hPG_eq, hPH_eq] at hiff
      rcases hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hiff.mp h1)
      · exact h1 (hiff.mpr h2)
    · let ψ : GForm 0 := .all .falsum
      refine ⟨ψ.toGProg, ?_⟩
      have hval := GForm.toGProg_valid ψ
      obtain ⟨dG, PG, hdG, hPG, _, hiffG⟩ := translateGProg_correct G hG ψ.toGProg hval
      obtain ⟨dH, PH, hdH, hPH, _, _⟩ := translateGProg_correct H hH ψ.toGProg hval
      obtain ⟨_, _, _, heG⟩ := GForm.toGProg_spec (G.quotientAdj hG) ψ [] []
      obtain ⟨g0⟩ := hneG
      have hPG_false : ¬ PG (fun _ => g0) := by
        rw [heG] at hPG
        have h1 := List.cons.inj hPG |>.1.symm
        rw [h1]
        intro h; exact h g0
      have hdG_false : evalDNF0 dG = false := by
        cases h : evalDNF0 dG with
        | false => rfl
        | true => exact absurd ((hiffG ⟨g0⟩ (fun _ => g0)).mp h) hPG_false
      have hdH_true : evalDNF0 dH = true := by
        rw [evalDNF0_iff]
        have htr : runO (translateGProg H.code ψ.toGProg) = [dH] := hdH
        dsimp only [ψ, GForm.toGProg, translateGProg, maxGVar, runO, Description.code] at htr
        have hmax1 : List.foldl (fun m (ins : GInstr) => max m (max ins.2.1 ins.2.2 + 1)) 0
            ([(0, 0, 0)] ++ [(4, 0, 0)]) = 1 := rfl
        rw [hmax1] at htr
        simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, translateGInstr, List.foldl_append, List.foldl_cons, List.foldl_nil,
          stepO] at htr
        rw [compileFormulaCode_eq] at htr
        obtain ⟨ddH, hddH, hddH_iff⟩ := compileBF_realizes (1 * H.arity) (rangeBlock H.arity 0)
          (rangeBlock_length H.arity 0) (disj_single_lt H.arity 0 1 Nat.zero_lt_one) H.domain [[]]
        rw [hddH] at htr
        obtain ⟨daH, hdaH, hdaH_iff⟩ := foldl_all_holds H.arity 0 ([] ++ negDNF ddH) []
        rw [hdaH] at htr
        have hdH_eq : dH = daH := List.cons.inj htr |>.1.symm
        rw [hdH_eq, hdaH_iff]
        intro t
        have hemptyH : IsEmpty (Quotient (H.vertexSetoid hH)) := not_nonempty_iff.mp hneH
        simp only [List.nil_append]
        rw [negDNF_holds, hddH_iff]
        intro hdom
        exact hemptyH.false (Quotient.mk (H.vertexSetoid hH) ⟨_, hdom⟩)
      simp [checkNonIso, hval, evalO, hdG, hdH, hdG_false, hdH_true]
  · have hneH : Nonempty (Quotient (H.vertexSetoid hH)) := by
      by_contra h
      have hemptyG : IsEmpty (Quotient (G.vertexSetoid hG)) := not_nonempty_iff.mp hneG
      have hemptyH : IsEmpty (Quotient (H.vertexSetoid hH)) := not_nonempty_iff.mp h
      exact hne ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _, map_rel_iff' := fun {a} _ => (hemptyG.false a).elim }⟩
    let ψ : GForm 0 := .all .falsum
    refine ⟨ψ.toGProg, ?_⟩
    have hval := GForm.toGProg_valid ψ
    obtain ⟨dG, PG, hdG, hPG, _, _⟩ := translateGProg_correct G hG ψ.toGProg hval
    obtain ⟨dH, PH, hdH, hPH, _, hiffH⟩ := translateGProg_correct H hH ψ.toGProg hval
    obtain ⟨_, _, _, heH⟩ := GForm.toGProg_spec (H.quotientAdj hH) ψ [] []
    obtain ⟨h0⟩ := hneH
    have hPH_false : ¬ PH (fun _ => h0) := by
      rw [heH] at hPH
      have h1 := List.cons.inj hPH |>.1.symm
      rw [h1]
      intro h; exact h h0
    have hdH_false : evalDNF0 dH = false := by
      cases h : evalDNF0 dH with
      | false => rfl
      | true => exact absurd ((hiffH ⟨h0⟩ (fun _ => h0)).mp h) hPH_false
    have hdG_true : evalDNF0 dG = true := by
      rw [evalDNF0_iff]
      have htr : runO (translateGProg G.code ψ.toGProg) = [dG] := hdG
      dsimp only [ψ, GForm.toGProg, translateGProg, maxGVar, runO, Description.code] at htr
      have hmax1 : List.foldl (fun m (ins : GInstr) => max m (max ins.2.1 ins.2.2 + 1)) 0
          ([(0, 0, 0)] ++ [(4, 0, 0)]) = 1 := rfl
      rw [hmax1] at htr
      simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, translateGInstr, List.foldl_append, List.foldl_cons, List.foldl_nil,
        stepO] at htr
      rw [compileFormulaCode_eq] at htr
      obtain ⟨ddG, hddG, hddG_iff⟩ := compileBF_realizes (1 * G.arity) (rangeBlock G.arity 0)
        (rangeBlock_length G.arity 0) (disj_single_lt G.arity 0 1 Nat.zero_lt_one) G.domain [[]]
      rw [hddG] at htr
      obtain ⟨daG, hdaG, hdaG_iff⟩ := foldl_all_holds G.arity 0 ([] ++ negDNF ddG) []
      rw [hdaG] at htr
      have hdG_eq : dG = daG := List.cons.inj htr |>.1.symm
      rw [hdG_eq, hdaG_iff]
      intro t
      have hemptyG : IsEmpty (Quotient (G.vertexSetoid hG)) := not_nonempty_iff.mp hneG
      simp only [List.nil_append]
      rw [negDNF_holds, hddG_iff]
      intro hdom
      exact hemptyG.false (Quotient.mk (G.vertexSetoid hG) ⟨_, hdom⟩)
    simp [checkNonIso, hval, evalO, hdG, hdH, hdG_true, hdH_false]
theorem primrec_list_getD {α : Type*} [Primcodable α] (d : α) :
    Primrec₂ (fun (l : List α) (i : ℕ) => l.getD i d) :=
  (Primrec.option_casesOn (g := fun _ x => x)
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const d) Primrec.snd).of_eq fun ⟨l, i⟩ => by
      simp only [List.getD_eq_getElem?_getD]
      cases l[i]? <;> rfl
theorem primrec_list_headD {α : Type*} [Primcodable α] (d : α) :
    Primrec (fun l : List α => l.headD d) :=
  (Primrec.list_casesOn (h := fun _ hr => hr.1) Primrec.id
    (Primrec.const d) (Primrec.fst.comp Primrec.snd)).of_eq fun l => by
      cases l <;> rfl
def atomVarsLt (n : ℕ) (a : Atom) : Bool :=
  match a with
  | (0, i, j, _) => decide (i < n ∧ j < n)
  | (1, i, j, _) => decide (i < n ∧ j < n)
  | (2, i, _, _) => decide (i < n)
  | (3, i, _, _) => decide (i < n)
  | _ => true
def allVarsLt (n : ℕ) (d : DNF) : Bool :=
  d.all fun c => c.all fun a => atomVarsLt n a
def substAtom (remap : List ℕ) (a : Atom) : Atom :=
  match a with
  | (0, i, j, k) => (0, remap.getD i 0, remap.getD j 0, k)
  | (1, i, j, k) => (1, remap.getD i 0, remap.getD j 0, k)
  | (2, i, k, u) => (2, remap.getD i 0, k, u)
  | (3, i, k, u) => (3, remap.getD i 0, k, u)
  | other => other
def substDNF (remap : List ℕ) (d : DNF) : DNF :=
  d.map fun c => c.map fun a => substAtom remap a
theorem substAtom_holds (remap : List ℕ) (a : Atom) (v w : ℕ → ℕ)
    (hlt : atomVarsLt remap.length a = true)
    (hw : ∀ i (hi : i < remap.length), w i = v (remap[i]'hi)) :
    atomHolds (substAtom remap a) v ↔ atomHolds a w := by
  rcases a with ⟨t, i, j, k⟩
  match t with
  | 0 =>
    simp only [atomVarsLt, decide_eq_true_eq] at hlt
    simp only [substAtom, atomHolds, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt.1, List.getElem?_eq_getElem hlt.2, Option.getD_some]
    rw [hw i hlt.1, hw j hlt.2]
  | 1 =>
    simp only [atomVarsLt, decide_eq_true_eq] at hlt
    simp only [substAtom, atomHolds, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt.1, List.getElem?_eq_getElem hlt.2, Option.getD_some]
    rw [hw i hlt.1, hw j hlt.2]
  | 2 =>
    simp only [atomVarsLt, decide_eq_true_eq] at hlt
    simp only [substAtom, atomHolds, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hw i hlt]
  | 3 =>
    simp only [atomVarsLt, decide_eq_true_eq] at hlt
    simp only [substAtom, atomHolds, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hw i hlt]
  | 4 | 5 | _ + 6 =>
    simp [substAtom, atomHolds]
theorem substDNF_holds (remap : List ℕ) (d : DNF) (v w : ℕ → ℕ)
    (hlt : allVarsLt remap.length d = true)
    (hw : ∀ i (hi : i < remap.length), w i = v (remap[i]'hi)) :
    dnfHolds (substDNF remap d) v ↔ dnfHolds d w := by
  simp only [allVarsLt, List.all_eq_true] at hlt
  simp only [dnfHolds, conjHolds, substDNF, List.mem_map]
  constructor
  · rintro ⟨c', ⟨c, hc, rfl⟩, hc'⟩
    refine ⟨c, hc, fun a ha => ?_⟩
    exact (substAtom_holds remap a v w (hlt c hc a ha) hw).mp
      (hc' (substAtom remap a) (List.mem_map.mpr ⟨a, ha, rfl⟩))
  · rintro ⟨c, hc, hch⟩
    refine ⟨c.map (substAtom remap), ⟨c, hc, rfl⟩, ?_⟩
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    exact (substAtom_holds remap a v w (hlt c hc a ha) hw).mpr (hch a ha)
theorem dnfHolds_congr_lt (n : ℕ) (d : DNF) (v1 v2 : ℕ → ℕ)
    (hlt : allVarsLt n d = true) (h : ∀ i < n, v1 i = v2 i) :
    dnfHolds d v1 ↔ dnfHolds d v2 := by
  have h1 := substDNF_holds (List.range n) d v1 v1 (by simpa [List.length_range] using hlt)
    (fun i hi => by simp [List.length_range] at hi; simp [List.getElem_range])
  have h2 := substDNF_holds (List.range n) d v1 v2 (by simpa [List.length_range] using hlt)
    (fun i hi => by
      simp only [List.length_range] at hi
      simp only [List.getElem_range]
      exact (h i hi).symm)
  exact h1.symm.trans h2
theorem allVarsLt_andDNF (n : ℕ) (d1 d2 : DNF)
    (h1 : allVarsLt n d1 = true) (h2 : allVarsLt n d2 = true) :
    allVarsLt n (andDNF d1 d2) = true := by
  simp only [allVarsLt, List.all_eq_true, andDNF, List.mem_flatMap, List.mem_map] at h1 h2 ⊢
  rintro _ ⟨c1, hc1, c2, hc2, rfl⟩ a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h1 c1 hc1 a ha
  · exact h2 c2 hc2 a ha
theorem allVarsLt_append (n : ℕ) (d1 d2 : DNF)
    (h1 : allVarsLt n d1 = true) (h2 : allVarsLt n d2 = true) :
    allVarsLt n (d1 ++ d2) = true := by
  simp only [allVarsLt, List.all_eq_true, List.mem_append] at h1 h2 ⊢
  rintro c (hc | hc) a ha
  · exact h1 c hc a ha
  · exact h2 c hc a ha
def offsetBlock (len off : ℕ) : List ℕ :=
  (List.range len).map fun r => off + r
theorem offsetBlock_length (len off : ℕ) : (offsetBlock len off).length = len := by
  simp [offsetBlock]
theorem offsetBlock_getElem (len off i : ℕ) (hi : i < (offsetBlock len off).length) :
    (offsetBlock len off)[i]'hi = off + i := by
  simp only [offsetBlock, List.getElem_map, List.getElem_range]
def andListDNF (ds : List DNF) : DNF :=
  ds.foldl andDNF [[]]
theorem andListDNF_holds (ds : List DNF) (v : ℕ → ℕ) :
    dnfHolds (andListDNF ds) v ↔ ∀ d ∈ ds, dnfHolds d v := by
  unfold andListDNF
  suffices ∀ (acc : DNF), dnfHolds (ds.foldl andDNF acc) v ↔ dnfHolds acc v ∧ ∀ d ∈ ds, dnfHolds d v by
    simpa [dnfHolds, conjHolds] using this [[]]
  induction ds with
  | nil => intro acc; simp
  | cons d rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, andDNF_holds, List.mem_cons, forall_eq_or_imp, and_assoc]
theorem dnfHolds_append (d1 d2 : DNF) (v : ℕ → ℕ) :
    dnfHolds (d1 ++ d2) v ↔ dnfHolds d1 v ∨ dnfHolds d2 v := by
  unfold dnfHolds
  simp only [List.mem_append]
  exact ⟨fun ⟨c, h, hc⟩ => h.elim (fun h1 => Or.inl ⟨c, h1, hc⟩) (fun h2 => Or.inr ⟨c, h2, hc⟩),
    fun h => h.elim (fun ⟨c, h1, hc⟩ => ⟨c, Or.inl h1, hc⟩) (fun ⟨c, h2, hc⟩ => ⟨c, Or.inr h2, hc⟩)⟩
def writeBlock {len : ℕ} (off : ℕ) (t : Fin len → ℕ) (v : ℕ → ℕ) : ℕ → ℕ :=
  fun k => if h : off ≤ k ∧ k < off + len then t ⟨k - off, by omega⟩ else v k
theorem writeBlock_in {len : ℕ} (off : ℕ) (t : Fin len → ℕ) (v : ℕ → ℕ) (i : Fin len) :
    writeBlock off t v (off + i.val) = t i := by
  have hi : i.val < len := i.isLt
  unfold writeBlock
  rw [dif_pos (by omega)]
  congr 1; ext; dsimp only; omega
theorem writeBlock_out {len : ℕ} (off : ℕ) (t : Fin len → ℕ) (v : ℕ → ℕ) (k : ℕ)
    (hk : k < off ∨ off + len ≤ k) : writeBlock off t v k = v k := by
  unfold writeBlock
  rw [dif_neg (by omega)]
def allBlockDNF (len off : ℕ) (d : DNF) : DNF :=
  (List.range len).foldl (fun acc r => elimAllDNF (off + r) acc) d
def exBlockDNF (len off : ℕ) (d : DNF) : DNF :=
  (List.range len).foldl (fun acc r => elimExistsDNF (off + r) acc) d
theorem writeBlock_snoc {n : ℕ} (off : ℕ) (t' : Fin n → ℕ) (a : ℕ) (v : ℕ → ℕ) :
    writeBlock off t' (Function.update v (off + n) a) = writeBlock off (Fin.snoc t' a) v := by
  funext k
  unfold writeBlock
  by_cases hk : off ≤ k ∧ k < off + n
  · rw [dif_pos hk, dif_pos (by omega)]
    have hcast : (⟨k - off, by omega⟩ : Fin (n + 1)) = (⟨k - off, by omega⟩ : Fin n).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases hkn : k = off + n
    · subst hkn
      rw [dif_neg (by omega), dif_pos (by omega), Function.update_self]
      have hlast : (⟨off + n - off, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
      rw [hlast]; simp [Fin.snoc]
    · rw [dif_neg hk, dif_neg (by omega), Function.update_of_ne hkn]
theorem writeBlock_init {n : ℕ} (off : ℕ) (t : Fin (n + 1) → ℕ) (v : ℕ → ℕ) :
    writeBlock off (fun i : Fin n => t i.castSucc) (Function.update v (off + n) (t (Fin.last n))) =
      writeBlock off t v := by
  rw [writeBlock_snoc]
  have hsn : Fin.snoc (fun i : Fin n => t i.castSucc) (t (Fin.last n)) = t := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc]
    · intro j; simp [Fin.snoc_castSucc]
  rw [hsn]
theorem allBlockDNF_holds (len off : ℕ) (d : DNF) (v : ℕ → ℕ) :
    dnfHolds (allBlockDNF len off d) v ↔ ∀ t : Fin len → ℕ, dnfHolds d (writeBlock off t v) := by
  unfold allBlockDNF
  induction len generalizing v with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    constructor
    · intro h t
      have heq : writeBlock off t v = v := by
        funext k; exact writeBlock_out off t v k (by omega)
      rwa [heq]
    · intro h
      have h0 := h Fin.elim0
      have heq : writeBlock off Fin.elim0 v = v := by
        funext k; exact writeBlock_out off Fin.elim0 v k (by omega)
      rwa [heq] at h0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, elimAllDNF_holds]
    simp only [ih]
    constructor
    · intro h t
      have h' := h (t (Fin.last n)) (fun i => t i.castSucc)
      rwa [writeBlock_init] at h'
    · intro h a t'
      have h' := h (Fin.snoc t' a)
      rwa [writeBlock_snoc]
theorem exBlockDNF_holds (len off : ℕ) (d : DNF) (v : ℕ → ℕ) :
    dnfHolds (exBlockDNF len off d) v ↔ ∃ t : Fin len → ℕ, dnfHolds d (writeBlock off t v) := by
  unfold exBlockDNF
  induction len generalizing v with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      have heq : writeBlock off Fin.elim0 v = v := by
        funext k; exact writeBlock_out off Fin.elim0 v k (by omega)
      rwa [heq]
    · rintro ⟨t, ht⟩
      have heq : writeBlock off t v = v := by
        funext k; exact writeBlock_out off t v k (by omega)
      rwa [heq] at ht
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, elimExistsDNF_holds]
    simp only [ih]
    constructor
    · rintro ⟨a, t', ht'⟩
      refine ⟨Fin.snoc t' a, ?_⟩
      rwa [← writeBlock_snoc]
    · rintro ⟨t, ht⟩
      refine ⟨t (Fin.last n), fun i => t i.castSucc, ?_⟩
      rwa [writeBlock_init]
def eqBlockDNF (len off1 off2 : ℕ) : DNF :=
  [(List.range len).flatMap fun r => [(0, off1 + r, off2 + r, 0), (0, off2 + r, off1 + r, 0)]]
theorem eqBlockDNF_holds (len off1 off2 : ℕ) (v : ℕ → ℕ) :
    dnfHolds (eqBlockDNF len off1 off2) v ↔ ∀ r : Fin len, v (off1 + r.val) = v (off2 + r.val) := by
  simp only [eqBlockDNF, dnfHolds, List.mem_singleton, exists_eq_left, conjHolds, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h r
    have h1 := h (0, off1 + r.val, off2 + r.val, 0) ⟨r.val, r.isLt, Or.inl rfl⟩
    have h2 := h (0, off2 + r.val, off1 + r.val, 0) ⟨r.val, r.isLt, Or.inr rfl⟩
    simp only [atomHolds, Nat.add_zero] at h1 h2
    omega
  · rintro h a ⟨r, hr, rfl | rfl⟩
    · simp only [atomHolds, Nat.add_zero]; exact le_of_eq (h ⟨r, hr⟩)
    · simp only [atomHolds, Nat.add_zero]; exact le_of_eq (h ⟨r, hr⟩).symm
def codeToDNF (base : ℕ) (remap : List ℕ) (fc : List ℕ) : DNF :=
  (runO (compileFormulaCode base remap fc)).headD []
theorem primrec_atomVarsLt : Primrec₂ atomVarsLt := by
  have hn : Primrec fun p : ℕ × Atom => p.1 := Primrec.fst
  have ht : Primrec fun p : ℕ × Atom => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : ℕ × Atom => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : ℕ × Atom => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hlti : PrimrecPred fun p : ℕ × Atom => p.2.2.1 < p.1 :=
    Primrec.nat_le.comp (Primrec.nat_add.comp hi (Primrec.const 1)) hn
  have hltj : PrimrecPred fun p : ℕ × Atom => p.2.2.2.1 < p.1 :=
    Primrec.nat_le.comp (Primrec.nat_add.comp hj (Primrec.const 1)) hn
  have h01 := primrec_decide (hlti.and hltj)
  have h23 := primrec_decide hlti
  have hfull :=
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h01 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h01 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h23 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h23 (Primrec.const true)
  exact hfull.of_eq fun ⟨n, ⟨t, i, j, k⟩⟩ => by
    match t with | 0 | 1 | 2 | 3 | _ + 4 => simp [atomVarsLt]
theorem primrec_allVarsLt : Primrec₂ allVarsLt := by
  have hinner : Primrec₂ fun (p : ℕ × DNF) (c : Conj) => c.all fun a => atomVarsLt p.1 a :=
    primrec_list_all (p := fun (q : (ℕ × DNF) × Conj) a => atomVarsLt q.1.1 a)
      (Primrec.snd : Primrec fun q : (ℕ × DNF) × Conj => q.2)
      (primrec_atomVarsLt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact primrec_list_all (p := fun (p : ℕ × DNF) c => c.all fun a => atomVarsLt p.1 a)
    Primrec.snd hinner
theorem primrec_substAtom : Primrec₂ substAtom := by
  have hr : Primrec fun p : List ℕ × Atom => p.1 := Primrec.fst
  have ht : Primrec fun p : List ℕ × Atom => p.2.1 := Primrec.fst.comp Primrec.snd
  have hi : Primrec fun p : List ℕ × Atom => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : List ℕ × Atom => p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hk : Primrec fun p : List ℕ × Atom => p.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hgi := (primrec_list_getD (0 : ℕ)).comp hr hi
  have hgj := (primrec_list_getD (0 : ℕ)).comp hr hj
  have h01 := Primrec.pair ht (Primrec.pair hgi (Primrec.pair hgj hk))
  have h23 := Primrec.pair ht (Primrec.pair hgi (Primrec.pair hj hk))
  have hfull :=
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h01 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h01 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h23 <|
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h23 Primrec.snd
  exact hfull.of_eq fun ⟨r, ⟨t, i, j, k⟩⟩ => by
    match t with | 0 | 1 | 2 | 3 | _ + 4 => simp [substAtom]
theorem primrec_substDNF : Primrec₂ substDNF := by
  have hinner : Primrec₂ fun (p : List ℕ × DNF) (c : Conj) => c.map fun a => substAtom p.1 a :=
    Primrec.list_map (g := fun (q : (List ℕ × DNF) × Conj) a => substAtom q.1.1 a)
      (Primrec.snd : Primrec fun q : (List ℕ × DNF) × Conj => q.2)
      (primrec_substAtom.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact Primrec.list_map (g := fun (p : List ℕ × DNF) c => c.map fun a => substAtom p.1 a)
    Primrec.snd hinner
theorem primrec_offsetBlock : Primrec₂ offsetBlock :=
  Primrec.list_map (g := fun (p : ℕ × ℕ) r => p.2 + r) (Primrec.list_range.comp Primrec.fst)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
theorem primrec_andListDNF : Primrec andListDNF :=
  Primrec.list_foldl (h := fun (_ : List DNF) (sb : DNF × DNF) => andDNF sb.1 sb.2) Primrec.id
    (Primrec.const ([[]] : DNF))
    (primrec_andDNF.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
theorem primrec_allBlockDNF : Primrec fun p : ℕ × ℕ × DNF => allBlockDNF p.1 p.2.1 p.2.2 :=
  Primrec.list_foldl (h := fun (p : ℕ × ℕ × DNF) (sb : DNF × ℕ) => elimAllDNF (p.2.1 + sb.2) sb.1)
    (Primrec.list_range.comp (Primrec.fst : Primrec fun p : ℕ × ℕ × DNF => p.1))
    (Primrec.snd.comp Primrec.snd)
    (primrec_elimAllDNF.comp
      (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd))
theorem primrec_exBlockDNF : Primrec fun p : ℕ × ℕ × DNF => exBlockDNF p.1 p.2.1 p.2.2 :=
  Primrec.list_foldl (h := fun (p : ℕ × ℕ × DNF) (sb : DNF × ℕ) => elimExistsDNF (p.2.1 + sb.2) sb.1)
    (Primrec.list_range.comp (Primrec.fst : Primrec fun p : ℕ × ℕ × DNF => p.1))
    (Primrec.snd.comp Primrec.snd)
    (primrec_elimExistsDNF.comp
      (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd))
theorem primrec_eqBlockDNF : Primrec fun p : ℕ × ℕ × ℕ => eqBlockDNF p.1 p.2.1 p.2.2 := by
  have ha : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.1 + q.2 :=
    Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hb : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.2 + q.2 :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have h1 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => [(0, q.1.2.1 + q.2, q.1.2.2 + q.2, 0), (0, q.1.2.2 + q.2, q.1.2.1 + q.2, 0)] :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const 0) (Primrec.pair ha (Primrec.pair hb (Primrec.const 0))))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 0) (Primrec.pair hb (Primrec.pair ha (Primrec.const 0))))
        (Primrec.const []))
  exact Primrec.list_cons.comp
    (primrec_list_flatMap (g := fun (p : ℕ × ℕ × ℕ) r => [(0, p.2.1 + r, p.2.2 + r, 0), (0, p.2.2 + r, p.2.1 + r, 0)])
      (Primrec.list_range.comp (Primrec.fst : Primrec fun p : ℕ × ℕ × ℕ => p.1)) h1)
    (Primrec.const [])
theorem primrec_codeToDNF : Primrec fun p : ℕ × List ℕ × List ℕ => codeToDNF p.1 p.2.1 p.2.2 :=
  (primrec_list_headD ([] : DNF)).comp (primrec_runO.comp primrec_compileFormulaCode)
theorem list_back_and_forth {V1 V2 : Type*} [Countable V1] [Countable V2]
    (R1 : V1 → V1 → Prop) (R2 : V2 → V2 → Prop) (S : List (V1 × V2) → Prop)
    (h0 : S [])
    (hforth : ∀ l, S l → ∀ a, ∃ b, S ((a, b) :: l))
    (hback : ∀ l, S l → ∀ b, ∃ a, S ((a, b) :: l))
    (hS : ∀ l, S l → ∀ q ∈ l, ∀ q' ∈ l, (q.1 = q'.1 ↔ q.2 = q'.2) ∧ (R1 q.1 q'.1 ↔ R2 q.2 q'.2)) :
    Nonempty (RelIso R1 R2) := by
  classical
  obtain ⟨e1, he1⟩ := exists_injective_nat V1
  obtain ⟨e2, he2⟩ := exists_injective_nat V2
  have step : ∀ (n : ℕ) (l : {l // S l}), ∃ l' : {l // S l}, l.1 ⊆ l'.1 ∧
      (∀ a, e1 a = n → ∃ b, (a, b) ∈ l'.1) ∧ (∀ b, e2 b = n → ∃ a, (a, b) ∈ l'.1) := by
    intro n l
    obtain ⟨l1, hl1, hs1⟩ : ∃ l1 : {l // S l}, l.1 ⊆ l1.1 ∧ (∀ a, e1 a = n → ∃ b, (a, b) ∈ l1.1) := by
      by_cases h : ∃ a, e1 a = n
      · obtain ⟨a, ha⟩ := h
        obtain ⟨b, hb⟩ := hforth l.1 l.2 a
        refine ⟨⟨_, hb⟩, List.subset_cons_self _ _, fun a' ha' => ⟨b, ?_⟩⟩
        rw [he1 (ha'.trans ha.symm)]; exact List.mem_cons_self
      · exact ⟨l, List.Subset.refl _, fun a ha => (h ⟨a, ha⟩).elim⟩
    by_cases h : ∃ b, e2 b = n
    · obtain ⟨b, hb⟩ := h
      obtain ⟨a, ha⟩ := hback l1.1 l1.2 b
      refine ⟨⟨_, ha⟩, List.subset_cons_of_subset _ hl1, fun a' ha' => ?_, fun b' hb' => ⟨a, ?_⟩⟩
      · obtain ⟨b', hb'⟩ := hs1 a' ha'
        exact ⟨b', List.mem_cons_of_mem _ hb'⟩
      · rw [he2 (hb'.trans hb.symm)]; exact List.mem_cons_self
    · exact ⟨l1, hl1, hs1, fun b hb => (h ⟨b, hb⟩).elim⟩
  choose nxt hsub hn1 hn2 using step
  let chain : ℕ → {l // S l} := fun n => Nat.rec ⟨[], h0⟩ (fun k l => nxt k l) n
  have hmono : ∀ m n, m ≤ n → (chain m).1 ⊆ (chain n).1 := by
    intro m n h
    induction h with
    | refl => exact List.Subset.refl _
    | step _ ih => exact List.Subset.trans ih (hsub _ _)
  have hf : ∀ a, ∃ b, ∃ n, (a, b) ∈ (chain n).1 := fun a => by
    obtain ⟨b, hb⟩ := hn1 (e1 a) (chain (e1 a)) a rfl
    exact ⟨b, e1 a + 1, hb⟩
  have hg : ∀ b, ∃ a, ∃ n, (a, b) ∈ (chain n).1 := fun b => by
    obtain ⟨a, ha⟩ := hn2 (e2 b) (chain (e2 b)) b rfl
    exact ⟨a, e2 b + 1, ha⟩
  have hall : ∀ q q' : V1 × V2, (∃ n, q ∈ (chain n).1) → (∃ n, q' ∈ (chain n).1) →
      (q.1 = q'.1 ↔ q.2 = q'.2) ∧ (R1 q.1 q'.1 ↔ R2 q.2 q'.2) := by
    rintro q q' ⟨n, hn⟩ ⟨n', hn'⟩
    exact hS _ (chain (max n n')).2 q (hmono _ _ (le_max_left _ _) hn) q' (hmono _ _ (le_max_right _ _) hn')
  choose f hf using hf
  choose g hg using hg
  exact ⟨{ toFun := f, invFun := g
           left_inv := fun a => ((hall _ _ (hg (f a)) (hf a)).1.mpr rfl)
           right_inv := fun b => ((hall _ _ (hf (g b)) (hg b)).1.mp rfl)
           map_rel_iff' := fun {a b} => (hall _ _ (hf a) (hf b)).2.symm }⟩
def HPat {U1 U2 A1 A2 : Type*} {s : ℕ} (h1 : U1 → Fin s → A1) (h2 : U2 → Fin s → A2)
    (l : List (U1 × U2)) : Prop :=
  ∀ q ∈ l, ∀ q' ∈ l, ∀ k k', h1 q.1 k = h1 q'.1 k' ↔ h2 q.2 k = h2 q'.2 k'
def HExt {U1 U2 A1 A2 : Type*} {s : ℕ} (h1 : U1 → Fin s → A1) (h2 : U2 → Fin s → A2) : Prop :=
  ∀ l : List (U1 × U2), l.length ≤ s → HPat h1 h2 l → ∀ (u : U1) (F : Finset A2),
    ∃ w : U2, HPat h1 h2 ((u, w) :: l) ∧
      ∀ k, h2 w k ∈ F → ∃ q ∈ l, ∃ k', h2 w k = h2 q.2 k'
theorem HExt.extend {U1 U2 A1 A2 : Type*} {s : ℕ} {h1 : U1 → Fin s → A1} {h2 : U2 → Fin s → A2}
    (H : HExt h1 h2) (l : List (U1 × U2)) (hl : HPat h1 h2 l) (u : U1) :
    ∃ w : U2, HPat h1 h2 ((u, w) :: l) := by
  classical
  let P : Fin s → Prop := fun k => ∃ q ∈ l, ∃ k', h1 u k = h1 q.1 k'
  let l0 : List (U1 × U2) := (List.finRange s).filterMap fun k =>
    if h : P k then some h.choose else none
  have hl0 : ∀ q ∈ l0, q ∈ l := by
    intro q hq
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hq
    split_ifs at hk with h
    rw [← Option.some.inj hk]; exact h.choose_spec.1
  have hlen : l0.length ≤ s := by
    simpa using List.length_filterMap_le (fun k : Fin s => if h : P k then some h.choose else none) (List.finRange s)
  have hcov : ∀ k, P k → ∃ q ∈ l0, ∃ k', h1 u k = h1 q.1 k' := by
    intro k hk
    refine ⟨hk.choose, List.mem_filterMap.mpr ⟨k, List.mem_finRange k, by rw [dif_pos hk]⟩, hk.choose_spec.2⟩
  let F : Finset A2 := (l.toFinset.biUnion fun q => Finset.univ.image (h2 q.2))
  obtain ⟨w, hw, hF⟩ := H l0 hlen (fun q hq q' hq' => hl q (hl0 q hq) q' (hl0 q' hq')) u F
  have key : ∀ q ∈ l, ∀ k k', h1 u k = h1 q.1 k' ↔ h2 w k = h2 q.2 k' := by
    intro q hq k k'
    constructor
    · intro h
      obtain ⟨q0, hq0, k0, hk0⟩ := hcov k ⟨q, hq, k', h⟩
      have e1 := (hw (u, w) List.mem_cons_self q0 (List.mem_cons_of_mem _ hq0) k k0).mp hk0
      have e2 := (hl q0 (hl0 q0 hq0) q hq k0 k').mp (hk0.symm.trans h)
      exact e1.trans e2
    · intro h
      have hm : h2 w k ∈ F := by
        rw [h]
        exact Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      obtain ⟨q0, hq0, k0, hk0⟩ := hF k hm
      have e1 := (hw (u, w) List.mem_cons_self q0 (List.mem_cons_of_mem _ hq0) k k0).mpr hk0
      have e2 := (hl q0 (hl0 q0 hq0) q hq k0 k').mpr (hk0.symm.trans h)
      exact e1.trans e2
  refine ⟨w, ?_⟩
  intro q hq q' hq' k k'
  rcases List.mem_cons.mp hq with rfl | hq <;> rcases List.mem_cons.mp hq' with rfl | hq'
  · exact hw _ List.mem_cons_self _ List.mem_cons_self k k'
  · exact key q' hq' k k'
  · rw [eq_comm, key q hq k' k, eq_comm]
  · exact hl q hq q' hq' k k'
theorem HPat.swap {U1 U2 A1 A2 : Type*} {s : ℕ} {h1 : U1 → Fin s → A1} {h2 : U2 → Fin s → A2}
    {l : List (U1 × U2)} (h : HPat h1 h2 l) : HPat h2 h1 (l.map Prod.swap) := by
  intro q hq q' hq' k k'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hq'
  exact (h p hp p' hp' k k').symm
def iffDNF (p q : DNF) : DNF := andDNF (impDNF p q) (impDNF q p)
theorem iffDNF_holds (p q : DNF) (v : ℕ → ℕ) :
    dnfHolds (iffDNF p q) v ↔ (dnfHolds p v ↔ dnfHolds q v) := by
  rw [iffDNF, andDNF_holds, impDNF_holds, impDNF_holds]
  exact iff_iff_implies_and_implies.symm
def allR (n : ℕ) (F : ℕ → DNF) : DNF := andListDNF ((List.range n).map F)
theorem allR_holds (n : ℕ) (F : ℕ → DNF) (v : ℕ → ℕ) :
    dnfHolds (allR n F) v ↔ ∀ i < n, dnfHolds (F i) v := by
  simp [allR, andListDNF_holds]
def HU (h : DNF) : Type := {w : ℕ → ℕ // dnfHolds h w}
def hat (h : DNF) (d s m : ℕ) (w : HU h) (k : Fin s) : Fin m → ℕ := fun e => w.1 (d + k.val * m + e.val)
theorem codeToDNF_holds {d : ℕ} (base : ℕ) (remap : List ℕ) (hlen : remap.length = d)
    (hlt : ∀ i : Fin d, remap[i.val]'(by omega) < base)
    (φ : FirstOrder.Language.empty.Formula (Fin d)) (v : ℕ → ℕ) :
    dnfHolds (codeToDNF base remap (formulaCode φ)) v ↔ realizes φ (fun i => v (remap[i.val]'(by omega))) := by
  obtain ⟨d0, h0, h1⟩ := compileBF_realizes base remap hlen hlt φ []
  have : codeToDNF base remap (formulaCode φ) = d0 := by
    unfold codeToDNF runO
    rw [compileFormulaCode_eq, h0]; rfl
  rw [this, h1 v]
theorem codeToDNF_dom (D : Description) (t : ℕ) (v : ℕ → ℕ) :
    dnfHolds (codeToDNF (D.arity + t) (offsetBlock D.arity 0) (formulaCode D.domain)) v ↔
      realizes D.domain (fun i => v i.val) := by
  have hlen : (offsetBlock D.arity 0).length = D.arity := offsetBlock_length _ _
  have hg : ∀ i : Fin D.arity, (offsetBlock D.arity 0)[i.val]'(by omega) = i.val := fun i => by
    rw [offsetBlock_getElem]; omega
  rw [codeToDNF_holds _ _ hlen (fun i => by rw [hg i]; omega)]
  simp only [hg]
theorem codeToDNF_pair (D : Description) (base o1 o2 : ℕ) (h1 : o1 + D.arity ≤ base) (h2 : o2 + D.arity ≤ base)
    (φ : FirstOrder.Language.empty.Formula (Fin (D.arity + D.arity))) (v : ℕ → ℕ) :
    dnfHolds (codeToDNF base (offsetBlock D.arity o1 ++ offsetBlock D.arity o2) (formulaCode φ)) v ↔
      D.realizesPair φ (fun i => v (o1 + i.val)) (fun i => v (o2 + i.val)) := by
  have hlen : (offsetBlock D.arity o1 ++ offsetBlock D.arity o2).length = D.arity + D.arity := by
    rw [List.length_append, offsetBlock_length, offsetBlock_length]
  have hg : ∀ i : Fin (D.arity + D.arity), (offsetBlock D.arity o1 ++ offsetBlock D.arity o2)[i.val]'(by omega) =
      Fin.addCases (motive := fun _ => ℕ) (fun i => o1 + i.val) (fun i => o2 + i.val) i := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, Fin.val_castAdd]
      rw [List.getElem_append_left (by rw [offsetBlock_length]; exact j.isLt), offsetBlock_getElem]
    · simp only [Fin.addCases_right, Fin.val_natAdd]
      rw [List.getElem_append_right (by rw [offsetBlock_length]; omega), offsetBlock_getElem, offsetBlock_length]
      omega
  rw [codeToDNF_holds _ _ hlen (fun i => by
    rw [hg i]; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]; omega
    · simp only [Fin.addCases_right]; omega)]
  unfold Description.realizesPair
  have : (fun i : Fin (D.arity + D.arity) => v ((offsetBlock D.arity o1 ++ offsetBlock D.arity o2)[i.val]'(by omega))) =
      fun i => Fin.addCases (motive := fun _ => ℕ) (fun i => v (o1 + i.val)) (fun i => v (o2 + i.val)) i := by
    funext i; rw [hg i]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
  rw [this]
theorem primrec_iffDNF : Primrec₂ iffDNF :=
  primrec_andDNF.comp (primrec_impDNF.comp Primrec.fst Primrec.snd) (primrec_impDNF.comp Primrec.snd Primrec.fst)
theorem primrec_allR {α : Type*} [Primcodable α] {n : α → ℕ} {F : α → ℕ → DNF}
    (hn : Primrec n) (hF : Primrec₂ F) : Primrec fun a => allR (n a) (F a) :=
  primrec_andListDNF.comp (Primrec.list_map (Primrec.list_range.comp hn) hF)
theorem primrec_eqB {α : Type*} [Primcodable α] {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => eqBlockDNF (a x) (b x) (c x) :=
  primrec_eqBlockDNF.comp (Primrec.pair ha (Primrec.pair hb hc))
section Lift
variable {α : Type*} [Primcodable α]
theorem prAnd {f g : α → DNF} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => andDNF (f x) (g x) :=
  primrec_andDNF.comp hf hg
theorem prImp {f g : α → DNF} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => impDNF (f x) (g x) :=
  primrec_impDNF.comp hf hg
theorem prIff {f g : α → DNF} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => iffDNF (f x) (g x) :=
  primrec_iffDNF.comp hf hg
theorem prExB {n o : α → ℕ} {g : α → DNF} (hn : Primrec n) (ho : Primrec o) (hg : Primrec g) :
    Primrec fun x => exBlockDNF (n x) (o x) (g x) :=
  primrec_exBlockDNF.comp (Primrec.pair hn (Primrec.pair ho hg))
theorem prAdd {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
  Primrec.nat_add.comp hf hg
theorem prSing {a : α → Atom} (ha : Primrec a) : Primrec fun x => ([[a x]] : DNF) :=
  Primrec.list_cons.comp (Primrec.list_cons.comp ha (Primrec.const [])) (Primrec.const [])
theorem prAnd2 {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x && g x :=
  Primrec.and.comp hf hg
theorem prOffs {n o : α → ℕ} (hn : Primrec n) (ho : Primrec o) : Primrec fun x => offsetBlock (n x) (o x) :=
  primrec_offsetBlock.comp hn ho
theorem prCode {b : α → ℕ} {r c : α → List ℕ} (hb : Primrec b) (hr : Primrec r) (hc : Primrec c) :
    Primrec fun x => codeToDNF (b x) (r x) (c x) := primrec_codeToDNF.comp (Primrec.pair hb (Primrec.pair hr hc))
end Lift
theorem ramsey_tuples {C : Type*} [Finite C] : ∀ (k : ℕ) (c : (Fin k → ℕ) → C),
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ a : C, ∀ x : Fin k → ℕ, StrictMono x → c (f ∘ x) = a := by
  intro k
  induction k with
  | zero =>
    intro c
    exact ⟨id, strictMono_id, c Fin.elim0, fun x _ => congrArg c (Subsingleton.elim _ _)⟩
  | succ k ih =>
    intro c
    -- one step: inside the subsequence `g`, fix its first element and make its colour constant
    have step : ∀ g : {g : ℕ → ℕ // StrictMono g}, ∃ g' : {g : ℕ → ℕ // StrictMono g}, ∃ a : C,
        (∃ e : ℕ → ℕ, StrictMono e ∧ (∀ n, 0 < e n) ∧ g'.1 = g.1 ∘ e) ∧
        ∀ x : Fin k → ℕ, StrictMono x → c (Fin.cons (g.1 0) (g'.1 ∘ x)) = a := by
      intro g
      obtain ⟨f, hf, a, ha⟩ := ih fun y => c (Fin.cons (g.1 0) fun i => g.1 (y i + 1))
      refine ⟨⟨fun n => g.1 (f n + 1), fun m n h => g.2 (Nat.succ_lt_succ (hf h))⟩, a,
        ⟨fun n => f n + 1, fun m n h => Nat.succ_lt_succ (hf h), fun n => Nat.succ_pos _, rfl⟩, fun x hx => ha x hx⟩
    choose nxt col he hcol using step
    let G : ℕ → {g : ℕ → ℕ // StrictMono g} := fun n => Nat.rec ⟨id, strictMono_id⟩ (fun _ g => nxt g) n
    let p : ℕ → ℕ := fun n => (G n).1 0
    -- later sequences are subsequences of earlier ones
    have hsub : ∀ n j, ∃ e : ℕ → ℕ, StrictMono e ∧ (G (n + j)).1 = (G n).1 ∘ e := by
      intro n j
      induction j with
      | zero => exact ⟨id, strictMono_id, rfl⟩
      | succ j ihj =>
        obtain ⟨e, h1, h2⟩ := ihj
        obtain ⟨e', h1', _, h2'⟩ := he (G (n + j))
        refine ⟨e ∘ e', h1.comp h1', ?_⟩
        change (nxt (G (n + j))).1 = _
        rw [h2', h2]; rfl
    have hp : StrictMono p := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      obtain ⟨e', _, hpos, h2'⟩ := he (G n)
      change (G n).1 0 < (nxt (G n)).1 0
      rw [h2']
      exact (G n).2 (hpos 0)
    have hin : ∀ n m, n < m → ∃ j, p m = (G (n + 1)).1 j ∧ m - (n + 1) ≤ j := by
      intro n m h
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
      obtain ⟨e, h1, h2⟩ := hsub (n + 1) j
      have hidx : n + j + 1 = n + 1 + j := by omega
      refine ⟨e 0, ?_, ?_⟩
      · change (G (n + j + 1)).1 0 = _
        rw [hidx, h2]; rfl
      · -- the index grows at least as fast as `j`
        have hge : ∀ i, p (n + 1 + i) ≥ (G (n + 1)).1 i := by
          intro i
          induction i with
          | zero => exact le_rfl
          | succ i ihi =>
            obtain ⟨e1, g1, g2⟩ := hsub (n + 1) i
            obtain ⟨e2, f1, f2, f3⟩ := he (G (n + 1 + i))
            have q1 : p (n + 1 + i) = (G (n + 1)).1 (e1 0) := by change (G _).1 0 = _; rw [g2]; rfl
            have q2 : p (n + 1 + (i + 1)) = (G (n + 1)).1 (e1 (e2 0)) := by
              change (nxt (G (n + 1 + i))).1 0 = _; rw [f3, g2]; rfl
            rw [q1] at ihi
            rw [q2]
            have a1 : i ≤ e1 0 := (G (n + 1)).2.le_iff_le.mp ihi
            have a2 : e1 0 < e1 (e2 0) := g1 (f2 0)
            exact (G (n + 1)).2.monotone (by omega)
        have h3 := hge j
        have h4 : p (n + 1 + j) = (G (n + 1)).1 (e 0) := by change (G _).1 0 = _; rw [h2]; rfl
        rw [h4] at h3
        have := (G (n + 1)).2.le_iff_le.mp h3
        omega
    have hcolor : ∀ n (x : Fin k → ℕ), StrictMono x → (∀ i, n < x i) →
        c (Fin.cons (p n) (p ∘ x)) = col (G n) := by
      intro n x hx hn
      choose j hj _ using fun i => hin n (x i) (hn i)
      have hjm : StrictMono j := by
        intro a b hab
        have := hp (hx hab)
        rw [hj a, hj b] at this
        exact (G (n + 1)).2.lt_iff_lt.mp this
      have := hcol (G n) j hjm
      rw [← this]
      congr 1
      have : p ∘ x = (nxt (G n)).1 ∘ j := funext fun i => hj i
      rw [this]
    obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber fun n => col (G n)
    have hinf : (Set.Infinite {n | col (G n) = a}) := Set.infinite_coe_iff.mp ha
    classical
    have : Infinite {n | col (G n) = a} := Set.infinite_coe_iff.mpr hinf
    let e := Nat.orderEmbeddingOfSet {n | col (G n) = a}
    have hmem : ∀ n, col (G (e n)) = a := fun n => by
      have : e n ∈ Set.range e := ⟨n, rfl⟩
      rw [Nat.orderEmbeddingOfSet_range] at this
      exact this
    refine ⟨fun n => p (e n), fun m n h => hp (e.strictMono h), a, fun x hx => ?_⟩
    have hcons : (fun n => p (e n)) ∘ x = Fin.cons (p (e (x 0))) (p ∘ fun i : Fin k => e (x i.succ)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    rw [hcons, hcolor _ (fun i : Fin k => e (x i.succ)) (fun a b h => e.strictMono (hx (Fin.succ_lt_succ_iff.mpr h)))
      (fun i => e.strictMono (hx (Fin.succ_pos i)))]
    exact hmem _
def rk {N : ℕ} (u : Fin N → ℕ) (i : Fin N) : ℕ := ((Finset.univ.image u).filter (· < u i)).card
theorem rk_lt {N : ℕ} (u : Fin N → ℕ) (i : Fin N) : rk u i < N := by
  have h1 : (Finset.univ.image u).filter (· < u i) ⊂ Finset.univ.image u :=
    Finset.filter_ssubset.mpr ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ _), lt_irrefl _⟩
  calc rk u i < (Finset.univ.image u).card := Finset.card_lt_card h1
    _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
    _ = N := by simp
def SameOrd {N : ℕ} (u u' : Fin N → ℕ) : Prop := ∀ i j, u i < u j ↔ u' i < u' j
theorem exists_strictMono_rk {N : ℕ} (u : Fin N → ℕ) :
    ∃ x : Fin N → ℕ, StrictMono x ∧ ∀ i, x ⟨rk u i, rk_lt u i⟩ = u i := by
  let S : Finset ℕ := Finset.univ.image u
  let emb := S.orderEmbOfFin rfl
  have hle : ∀ y ∈ S, y ≤ S.sup id := fun y hy => Finset.le_sup (f := id) hy
  let x : Fin N → ℕ := fun j => if h : j.val < S.card then emb ⟨j.val, h⟩ else S.sup id + 1 + j.val
  have hx : StrictMono x := by
    intro a b hab
    have hab' : a.val < b.val := hab
    simp only [x]
    by_cases hb : b.val < S.card
    · rw [dif_pos (hab'.trans hb), dif_pos hb]
      exact emb.strictMono (show (⟨a.val, _⟩ : Fin S.card) < ⟨b.val, _⟩ from hab')
    · rw [dif_neg hb]
      by_cases ha : a.val < S.card
      · rw [dif_pos ha]
        have := hle _ (S.orderEmbOfFin_mem rfl ⟨a.val, ha⟩)
        change S.orderEmbOfFin rfl _ < _
        omega
      · rw [dif_neg ha]; omega
  refine ⟨x, hx, fun i => ?_⟩
  have hi : u i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨j, hj⟩ : ∃ j, emb j = u i := by
    have : u i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  have hrk : rk u i = j.val := by
    have : S.filter (· < u i) = (Finset.Iio j).map emb.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
      constructor
      · rintro ⟨hy, hlt⟩
        have hr : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨j', rfl⟩ := hr
        exact ⟨j', emb.lt_iff_lt.mp (hj ▸ hlt), rfl⟩
      · rintro ⟨j', hj', rfl⟩
        exact ⟨S.orderEmbOfFin_mem rfl j', hj ▸ emb.strictMono hj'⟩
    change (S.filter (· < u i)).card = _
    rw [this, Finset.card_map, Fin.card_Iio]
  have hlt : rk u i < S.card := hrk ▸ j.isLt
  simp only [x]
  rw [dif_pos hlt, ← hj]
  congr 1
  exact Fin.ext hrk
def Dfn (n : ℕ) (S : (ℕ → ℕ) → Prop) : Prop :=
  ∃ d : DNF, allVarsLt n d = true ∧ ∀ v, dnfHolds d v ↔ S v
theorem substAtom_getD (remap : List ℕ) (a : Atom) (v : ℕ → ℕ) :
    atomHolds (substAtom remap a) v ↔ atomHolds a (fun i => v (remap.getD i 0)) := by
  rcases a with ⟨t, i, j, k⟩
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [substAtom, atomHolds]
theorem substDNF_getD (remap : List ℕ) (d : DNF) (v : ℕ → ℕ) :
    dnfHolds (substDNF remap d) v ↔ dnfHolds d (fun i => v (remap.getD i 0)) := by
  simp only [dnfHolds, conjHolds, substDNF, List.mem_map, exists_exists_and_eq_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, substAtom_getD]
theorem Dfn.of_local {n : ℕ} (hn : 0 < n) {S : (ℕ → ℕ) → Prop} (d : DNF) (hd : ∀ v, dnfHolds d v ↔ S v)
    (hS : ∀ v w : ℕ → ℕ, (∀ i < n, v i = w i) → (S v ↔ S w)) : Dfn n S := by
  refine ⟨substDNF (List.range n) d, ?_, fun v => ?_⟩
  · simp only [allVarsLt, List.all_eq_true, substDNF, List.mem_map]
    have hg : ∀ i, (List.range n).getD i 0 < n := fun i => by
      rw [List.getD_eq_getElem?_getD]
      by_cases hi : i < n
      · simp [hi]
      · simp [List.getElem?_eq_none (show (List.range n).length ≤ i by simpa using hi), hn]
    rintro _ ⟨c, _, rfl⟩ a' ha'
    obtain ⟨⟨t, i, j, k⟩, _, rfl⟩ := List.mem_map.mp ha'
    match t with
    | 0 | 1 => simp only [substAtom, atomVarsLt, decide_eq_true_eq]; exact ⟨hg i, hg j⟩
    | 2 | 3 => simp only [substAtom, atomVarsLt, decide_eq_true_eq]; exact hg i
    | 4 | 5 | _ + 6 => simp [substAtom, atomVarsLt]
  · rw [substDNF_getD, hd]
    refine hS _ _ fun i hi => ?_
    rw [List.getD_eq_getElem?_getD]; simp [hi]
theorem Dfn.local {n : ℕ} {S : (ℕ → ℕ) → Prop} (h : Dfn n S) (v w : ℕ → ℕ) (hvw : ∀ i < n, v i = w i) :
    S v ↔ S w := by
  obtain ⟨d, h1, h2⟩ := h
  rw [← h2, ← h2]; exact dnfHolds_congr_lt n d v w h1 hvw
theorem Dfn.congr {n : ℕ} {S T : (ℕ → ℕ) → Prop} (h : Dfn n S) (e : ∀ v, S v ↔ T v) : Dfn n T := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, h1, fun v => (h2 v).trans (e v)⟩
theorem Dfn.not {n : ℕ} (hn : 0 < n) {S : (ℕ → ℕ) → Prop} (h : Dfn n S) : Dfn n fun v => ¬ S v := by
  have hl := h.local
  obtain ⟨d, _, h2⟩ := h
  exact Dfn.of_local hn (negDNF d) (fun v => by rw [negDNF_holds, h2]) fun v w e => not_congr (hl v w e)
theorem Dfn.and {n : ℕ} {S T : (ℕ → ℕ) → Prop} (h : Dfn n S) (h' : Dfn n T) : Dfn n fun v => S v ∧ T v := by
  obtain ⟨d, h1, h2⟩ := h
  obtain ⟨d', h1', h2'⟩ := h'
  exact ⟨andDNF d d', allVarsLt_andDNF n d d' h1 h1', fun v => by rw [andDNF_holds, h2, h2']⟩
theorem Dfn.or {n : ℕ} {S T : (ℕ → ℕ) → Prop} (h : Dfn n S) (h' : Dfn n T) : Dfn n fun v => S v ∨ T v := by
  obtain ⟨d, h1, h2⟩ := h
  obtain ⟨d', h1', h2'⟩ := h'
  exact ⟨d ++ d', allVarsLt_append n d d' h1 h1', fun v => by rw [dnfHolds_append, h2, h2']⟩
theorem Dfn.imp {n : ℕ} (hn : 0 < n) {S T : (ℕ → ℕ) → Prop} (h : Dfn n S) (h' : Dfn n T) :
    Dfn n fun v => S v → T v :=
  ((h.not hn).or h').congr fun v => by rw [imp_iff_not_or]
theorem Dfn.lt {n i j : ℕ} (hi : i < n) (hj : j < n) : Dfn n fun v => v i < v j :=
  ⟨[[(0, i, j, 1)]], by simp [allVarsLt, atomVarsLt, hi, hj], fun v => by
    simp only [dnfHolds, List.mem_singleton, exists_eq_left, conjHolds, forall_eq, atomHolds]
    exact Nat.succ_le_iff⟩
theorem Dfn.eq {n i j : ℕ} (hi : i < n) (hj : j < n) : Dfn n fun v => v i = v j :=
  (((Dfn.lt hi hj).not (by omega)).and ((Dfn.lt hj hi).not (by omega))).congr fun v => by
    constructor
    · rintro ⟨h1, h2⟩; omega
    · intro h; omega
theorem Dfn.const {n i : ℕ} (hi : i < n) (c : ℕ) : Dfn n fun v => v i = c :=
  ⟨[[(2, i, c, 0), (3, i, c, 0)]], by simp [allVarsLt, atomVarsLt, hi], fun v => by
    simp only [dnfHolds, List.mem_singleton, exists_eq_left, conjHolds, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, atomHolds]
    omega⟩
theorem Dfn.false (n : ℕ) : Dfn n fun _ => False := ⟨[], rfl, fun v => by simp [dnfHolds]⟩
theorem Dfn.true (n : ℕ) : Dfn n fun _ => True := ⟨[[]], rfl, fun v => by simp [dnfHolds, conjHolds]⟩
theorem Dfn.exists {n : ℕ} (hn : 0 < n) {S : (ℕ → ℕ) → Prop} (h : Dfn (n + 1) S) :
    Dfn n fun v => ∃ a, S (Function.update v n a) := by
  have hl := h.local
  obtain ⟨d, _, h2⟩ := h
  refine Dfn.of_local hn (elimExistsDNF n d) (fun v => by simp only [elimExistsDNF_holds, h2]) fun v w e => ?_
  refine exists_congr fun a => hl _ _ fun i hi => ?_
  by_cases hin : i = n
  · subst hin; simp
  · rw [Function.update_of_ne hin, Function.update_of_ne hin]; exact e i (by omega)
theorem Dfn.forallFin {n : ℕ} {ι : Type*} [Finite ι] {S : ι → (ℕ → ℕ) → Prop} (h : ∀ i, Dfn n (S i)) :
    Dfn n fun v => ∀ i, S i v := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ s : Finset ι, Dfn n fun v => ∀ i ∈ s, S i v := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (Dfn.true n).congr fun v => by simp
    | insert i s _ ih => exact ((h i).and ih).congr fun v => by simp
  exact (this Finset.univ).congr fun v => by simp
theorem Dfn.existsFin {n : ℕ} {ι : Type*} [Finite ι] {S : ι → (ℕ → ℕ) → Prop} (h : ∀ i, Dfn n (S i)) :
    Dfn n fun v => ∃ i, S i v := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ s : Finset ι, Dfn n fun v => ∃ i ∈ s, S i v := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (Dfn.false n).congr fun v => by simp
    | insert i s _ ih => exact ((h i).or ih).congr fun v => by simp
  exact (this Finset.univ).congr fun v => by simp
theorem Dfn.realizes {n d : ℕ} (hn : 0 < n) (φ : FirstOrder.Language.empty.Formula (Fin d)) (g : Fin d → ℕ)
    (hg : ∀ i, g i < n) : Dfn n fun v => realizes φ fun i => v (g i) := by
  have hlen : (List.ofFn g).length = d := List.length_ofFn
  refine Dfn.of_local hn (codeToDNF n (List.ofFn g) (formulaCode φ)) (fun v => ?_) fun v w e => ?_
  · rw [codeToDNF_holds n (List.ofFn g) hlen (fun i => by simpa using hg i)]
    simp
  · rw [show (fun i => v (g i)) = fun i => w (g i) from funext fun i => e _ (hg i)]
theorem Dfn.ofProp (n : ℕ) (p : Prop) : Dfn n fun _ => p := by
  by_cases hp : p
  · exact (Dfn.true n).congr fun v => by simp [hp]
  · exact (Dfn.false n).congr fun v => by simp [hp]
theorem Dfn.sameOrd {n N : ℕ} (hn : 0 < n) (P : (Fin N → ℕ) → Prop)
    (hP : ∀ u u', SameOrd u u' → P u → P u') (a : Fin N → ℕ) (ha : ∀ i, a i < n) :
    Dfn n fun w => P fun i => w (a i) := by
  have h : Dfn n fun w => ∃ t : Fin N → Fin N → Prop,
      (∃ u, P u ∧ ∀ i j, u i < u j ↔ t i j) ∧ ∀ i j, w (a i) < w (a j) ↔ t i j := by
    refine Dfn.existsFin fun t => (Dfn.ofProp n _).and (Dfn.forallFin fun i => Dfn.forallFin fun j => ?_)
    by_cases ht : t i j
    · exact (Dfn.lt (ha i) (ha j)).congr fun v => by simp [ht]
    · exact ((Dfn.lt (ha i) (ha j)).not hn).congr fun v => by simp [ht]
  refine h.congr fun w => ⟨?_, fun hw => ⟨fun i j => w (a i) < w (a j), ⟨_, hw, fun i j => Iff.rfl⟩,
    fun i j => Iff.rfl⟩⟩
  rintro ⟨t, ⟨u, hu, hut⟩, hwt⟩
  exact hP u _ (fun i j => (hut i j).trans (hwt i j).symm) hu
def Canon {d s : ℕ} (g : (Fin d → ℕ) → Fin s → ℕ) : Prop :=
  ∀ v w v' w' : Fin d → ℕ, SameOrd (Fin.append v w) (Fin.append v' w') →
    ∀ k l, g v k = g w l ↔ g v' k = g w' l
def Codes {d s m : ℕ} (hdm : d < m) (g : (Fin d → ℕ) → Fin s → ℕ) (x : ℕ) (c : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, d < i.val → c i = 0) ∧
    ∃ l : Fin s, c ⟨d, hdm⟩ = l.val ∧ g (fun i => c ⟨i.val, i.isLt.trans hdm⟩) l = x
def LexLt {m : ℕ} (c' c : Fin m → ℕ) : Prop := ∃ i : Fin m, (∀ j, j < i → c' j = c j) ∧ c' i < c i
def IsRep {d s m : ℕ} (hdm : d < m) (g : (Fin d → ℕ) → Fin s → ℕ) (x : ℕ) (c : Fin m → ℕ) : Prop :=
  Codes hdm g x c ∧ ∀ c', Codes hdm g x c' → ¬ LexLt c' c
theorem IsRep.unique {d s m : ℕ} {hdm : d < m} {g : (Fin d → ℕ) → Fin s → ℕ} {x : ℕ} {c c' : Fin m → ℕ}
    (h : IsRep hdm g x c) (h' : IsRep hdm g x c') : c = c' := by
  rcases lt_trichotomy (toLex c) (toLex c') with hl | hl | hl
  · exact absurd hl (h'.2 c h.1)
  · exact toLex.injective hl
  · exact absurd hl (h.2 c' h'.1)
theorem Codes.inj {d s m : ℕ} {hdm : d < m} {g : (Fin d → ℕ) → Fin s → ℕ} {x x' : ℕ} {c : Fin m → ℕ}
    (h : Codes hdm g x c) (h' : Codes hdm g x' c) : x = x' := by
  obtain ⟨_, l, hl, rfl⟩ := h
  obtain ⟨_, l', hl', rfl⟩ := h'
  rw [Fin.ext (hl.symm.trans hl')]
theorem IsRep.eq_iff {d s m : ℕ} {hdm : d < m} {g : (Fin d → ℕ) → Fin s → ℕ} {x x' : ℕ} {c c' : Fin m → ℕ}
    (h : IsRep hdm g x c) (h' : IsRep hdm g x' c') : c = c' ↔ x = x' :=
  ⟨fun e => by subst e; exact h.1.inj h'.1, fun e => by subst e; exact h.unique h'⟩
theorem Dfn.codes {n d s m : ℕ} (hn : 0 < n) (hdm : d < m) (g : (Fin d → ℕ) → Fin s → ℕ) (hg : Canon g)
    (k : Fin s) (a : Fin d → ℕ) (b : Fin m → ℕ) (ha : ∀ i, a i < n) (hb : ∀ i, b i < n) :
    Dfn n fun w => Codes hdm g (g (fun i => w (a i)) k) fun e => w (b e) := by
  refine (Dfn.forallFin fun i => ?_).and (Dfn.existsFin fun l => (Dfn.const (hb _) l.val).and ?_)
  · by_cases hi : d < i.val
    · exact (Dfn.const (hb i) 0).congr fun v => by simp [hi]
    · exact (Dfn.true n).congr fun v => by simp [hi]
  · have := Dfn.sameOrd (N := d + d) hn
      (fun u => g (fun i => u (Fin.castAdd d i)) l = g (fun i => u (Fin.natAdd d i)) k)
      (fun u u' h => (hg _ _ _ _ (by
        rw [Fin.append_castAdd_natAdd, Fin.append_castAdd_natAdd]; exact h) l k).mp)
      (Fin.append (fun i : Fin d => b ⟨i.val, i.isLt.trans hdm⟩) a)
      (fun i => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]; exact hb _
        · rw [Fin.append_right]; exact ha _)
    exact this.congr fun v => by simp only [Fin.append_left, Fin.append_right]
theorem HExt.transfer {U1 U2 A1 A2 V1 V2 B1 B2 : Type*} {s : ℕ} {h1 : U1 → Fin s → A1} {h2 : U2 → Fin s → A2}
    {k1 : V1 → Fin s → B1} {k2 : V2 → Fin s → B2} (p1 : V1 → U1) (p2 : V2 → U2)
    (hp : Function.Surjective p2)
    (r1 : ∀ v v' k k', k1 v k = k1 v' k' ↔ h1 (p1 v) k = h1 (p1 v') k')
    (r2 : ∀ v v' k k', k2 v k = k2 v' k' ↔ h2 (p2 v) k = h2 (p2 v') k')
    (H : HExt h1 h2) : HExt k1 k2 := by
  classical
  intro l hl hP u F
  have fin : {a : A2 | ∃ v k, k2 v k ∈ F ∧ h2 (p2 v) k = a}.Finite := by
    refine (F.finite_toSet.biUnion (t := fun b => {a : A2 | ∃ v k, k2 v k = b ∧ h2 (p2 v) k = a})
      fun b _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro a ⟨v, k, h, rfl⟩ a' ⟨v', k', h', rfl⟩
      exact (r2 v v' k k').mp (h.trans h'.symm)
    · rintro a ⟨v, k, h, e⟩
      exact Set.mem_biUnion (x := k2 v k) h ⟨v, k, rfl, e⟩
  have hP' : HPat h1 h2 (l.map fun q => (p1 q.1, p2 q.2)) := by
    intro q hq q' hq' k k'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq'
    exact (r1 _ _ k k').symm.trans ((hP x hx y hy k k').trans (r2 _ _ k k'))
  obtain ⟨w, hw, hf⟩ := H _ (by simpa using hl) hP' (p1 u) fin.toFinset
  obtain ⟨w, rfl⟩ := hp w
  refine ⟨w, ?_, ?_⟩
  · intro q hq q' hq' k k'
    have := hw (p1 q.1, p2 q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩ : _ ∈ ((u, w) :: l).map fun q => (p1 q.1, p2 q.2))
      (p1 q'.1, p2 q'.2) (List.mem_map.mpr ⟨q', hq', rfl⟩ : _ ∈ ((u, w) :: l).map fun q => (p1 q.1, p2 q.2)) k k'
    exact (r1 _ _ k k').trans (this.trans (r2 _ _ k k').symm)
  · intro k hk
    obtain ⟨q, hq, k', e⟩ := hf k (fin.mem_toFinset.mpr ⟨w, k, hk, rfl⟩)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact ⟨x, hx, k', (r2 _ _ _ _).mpr e⟩
theorem realizes_of_kernel {d : ℕ} (φ : FirstOrder.Language.empty.Formula (Fin d)) (v w : Fin d → ℕ)
    (h : ∀ i j, v i = v j ↔ w i = w j) : realizes φ v ↔ realizes φ w := by
  obtain ⟨π, rfl⟩ := perm_of_same_kernel v w h
  exact (realizes_perm π φ v).symm
theorem realizesPair_of_kernel (D : Description) (φ : FirstOrder.Language.empty.Formula (Fin (D.arity + D.arity)))
    (v w v' w' : Fin D.arity → ℕ) (h1 : ∀ k k', v k = v k' ↔ v' k = v' k')
    (h2 : ∀ k k', v k = w k' ↔ v' k = w' k') (h3 : ∀ k k', w k = v k' ↔ w' k = v' k')
    (h4 : ∀ k k', w k = w k' ↔ w' k = w' k') : D.realizesPair φ v w ↔ D.realizesPair φ v' w' := by
  refine realizes_of_kernel φ _ _ fun i j => ?_
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) j
  · simp only [Fin.addCases_left]; exact h1 a b
  · simp only [Fin.addCases_left, Fin.addCases_right]; exact h2 a b
  · simp only [Fin.addCases_left, Fin.addCases_right]; exact h3 a b
  · simp only [Fin.addCases_right]; exact h4 a b
structure OStr where
  arity : ℕ
  dom : DNF
  ident : DNF
  edge : DNF
def OStr.Pt (K : OStr) (v : Fin K.arity → ℕ) : Prop :=
  dnfHolds K.dom fun i => if h : i < K.arity then v ⟨i, h⟩ else 0
def OStr.pair (K : OStr) (d : DNF) (v w : Fin K.arity → ℕ) : Prop :=
  dnfHolds d fun i => if h : i < K.arity then v ⟨i, h⟩ else
    if h' : i - K.arity < K.arity then w ⟨i - K.arity, h'⟩ else 0
def ORel (K L : OStr) : Prop :=
  ∃ R : {v // K.Pt v} → {v // L.Pt v} → Prop, (∀ a, ∃ b, R a b) ∧ (∀ b, ∃ a, R a b) ∧
    ∀ a b a' b', R a b → R a' b' → (K.pair K.ident a.1 a'.1 ↔ L.pair L.ident b.1 b'.1) ∧
      (K.pair K.edge a.1 a'.1 ↔ L.pair L.edge b.1 b'.1)
theorem ORel.refl (K : OStr) : ORel K K :=
  ⟨Eq, fun a => ⟨a, rfl⟩, fun a => ⟨a, rfl⟩, by rintro a _ a' _ rfl rfl; exact ⟨Iff.rfl, Iff.rfl⟩⟩
theorem ORel.trans {K L M : OStr} (h : ORel K L) (h' : ORel L M) : ORel K M := by
  obtain ⟨R, r1, r2, r3⟩ := h
  obtain ⟨R', r1', r2', r3'⟩ := h'
  refine ⟨fun a c => ∃ b, R a b ∧ R' b c, fun a => ?_, fun c => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := r1 a
    obtain ⟨c, hc⟩ := r1' b
    exact ⟨c, b, hb, hc⟩
  · obtain ⟨b, hb⟩ := r2' c
    obtain ⟨a, ha⟩ := r2 b
    exact ⟨a, b, ha, hb⟩
  · rintro a c a' c' ⟨b, h1, h2⟩ ⟨b', h1', h2'⟩
    exact ⟨(r3 _ _ _ _ h1 h1').1.trans (r3' _ _ _ _ h2 h2').1, (r3 _ _ _ _ h1 h1').2.trans (r3' _ _ _ _ h2 h2').2⟩
instance instPrimcodableDNF : Primcodable DNF := inferInstance
instance instDecidableEqDNF : DecidableEq DNF := inferInstance
abbrev OCode := ℕ × DNF × DNF × DNF
instance instPrimcodableOCode : Primcodable OCode := inferInstance
instance instDecidableEqOCode : DecidableEq OCode := inferInstance
theorem omk_eq_iff (D : Description) (hD : D.Valid) (v w : D.Vertex) :
    Quotient.mk (D.vertexSetoid hD) v = Quotient.mk (D.vertexSetoid hD) w ↔ D.identified v w :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
theorem oadj_mk_iff (D : Description) (hD : D.Valid) (v w : D.Vertex) :
    D.quotientAdj hD (Quotient.mk (D.vertexSetoid hD) v) (Quotient.mk (D.vertexSetoid hD) w) ↔ D.adjacent v w := by
  constructor
  · rintro ⟨v', w', h1, h2, h⟩
    exact (hD.2.2.2 _ _ _ _ ((omk_eq_iff D hD _ _).mp h1) ((omk_eq_iff D hD _ _).mp h2)).mp h
  · exact fun h => ⟨v, w, rfl, rfl, h⟩
theorem decidable_of_checker {C : Type} [Primcodable C] [Inhabited C] (chk : Description.Code → Description.Code → C → Bool)
    (hp : Primrec fun q : (Description.Code × Description.Code) × C => chk q.1.1 q.1.2 q.2)
    (hs : ∀ (G H : Description) (hG : G.Valid) (hH : H.Valid) (W : C), chk G.code H.code W = true →
      Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH)))
    (hc : ∀ (G H : Description) (hG : G.Valid) (hH : H.Valid),
      Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH)) → ∃ W : C, chk G.code H.code W = true) :
    type_of% @OMA.S_mo_231864.main := by
  classical
  let step : Description.Code × Description.Code → List GInstr × C → Option Bool := fun c x =>
    bif checkNonIso c.1 c.2 x.1 then some false else bif chk c.1 c.2 x.2 then some true else none
  have pstep : Primrec₂ step := by
    have h1 : Primrec fun q : (Description.Code × Description.Code) × (List GInstr × C) =>
        checkNonIso q.1.1 q.1.2 q.2.1 :=
      (primrec_checkNonIso.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))).of_eq fun _ => by dsimp only
    have h2 : Primrec fun q : (Description.Code × Description.Code) × (List GInstr × C) => chk q.1.1 q.1.2 q.2.2 :=
      (hp.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))).of_eq fun _ => by dsimp only
    exact Primrec.cond h1 (Primrec.const (some false)) (Primrec.cond h2 (Primrec.const (some true)) (Primrec.const none))
  let search : Description.Code × Description.Code → ℕ → Option Bool := fun c n =>
    (Encodable.decode (α := List GInstr × C) n).bind (step c)
  have psearch : Primrec₂ search :=
    Primrec.option_bind (Primrec.decode.comp Primrec.snd) (pstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine ⟨fun c => Nat.rfindOpt (search c), Partrec.rfindOpt psearch.to_comp, ?_⟩
  intro G H hG hH
  have hdom : (Nat.rfindOpt (search (G.code, H.code))).Dom := by
    rw [Nat.rfindOpt_dom]
    by_cases hiso : Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH))
    · obtain ⟨W, hW⟩ := hc G H hG hH hiso
      refine ⟨Encodable.encode (([], W) : List GInstr × C), ?_⟩
      simp only [search, Encodable.encodek, Option.bind_some, step, hW]
      cases checkNonIso G.code H.code [] <;> simp
    · obtain ⟨g, hg⟩ := checkNonIso_complete G H hG hH hiso
      refine ⟨Encodable.encode ((g, default) : List GInstr × C), false, ?_⟩
      simp [search, Encodable.encodek, step, hg]
  refine ⟨(Nat.rfindOpt (search (G.code, H.code))).get hdom, Part.get_mem hdom, ?_⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  generalize (Nat.rfindOpt (search (G.code, H.code))).get hdom = ans at hn
  simp only [search, Option.mem_def, Option.bind_eq_some_iff] at hn
  obtain ⟨x, _, hx⟩ := hn
  simp only [step] at hx
  cases h1 : checkNonIso G.code H.code x.1 with
  | true =>
    rw [h1] at hx; simp only [cond_true, Option.some.injEq] at hx
    subst hx
    exact ⟨fun h => absurd h (by simp), fun h => absurd h (checkNonIso_sound G H hG hH x.1 h1)⟩
  | false =>
    rw [h1] at hx; simp only [cond_false] at hx
    cases h2 : chk G.code H.code x.2 with
    | true =>
      rw [h2] at hx; simp only [cond_true, Option.some.injEq] at hx
      subst hx
      exact ⟨fun _ => hs G H hG hH x.2 h2, fun _ => rfl⟩
    | false => rw [h2] at hx; simp at hx
def CAuto {m : ℕ} (K : (Fin m → ℕ) → Prop) (E S : (Fin m → ℕ) → (Fin m → ℕ) → Prop) : Prop :=
  (∀ z, K z → ∃ z', K z' ∧ S z z') ∧ (∀ z', K z' → ∃ z, K z ∧ S z z') ∧
    ∀ z z' w w', K z → K z' → K w → K w' → S z z' → S w w' → (z = w ↔ z' = w') ∧ (E z w ↔ E z' w')
def CEmb (D : Description) {m : ℕ} (K : (Fin m → ℕ) → Prop) (E : (Fin m → ℕ) → (Fin m → ℕ) → Prop)
    (P : (Fin D.arity → ℕ) → (Fin m → ℕ) → Prop) : Prop :=
  (∀ v, realizes D.domain v → ∃ z, P v z) ∧ (∀ v z, P v z → realizes D.domain v ∧ K z) ∧
    ∀ v z v' z', P v z → P v' z' → (D.realizesPair D.identification v v' ↔ z = z') ∧
      (D.realizesPair D.edge v v' ↔ E z z')
def CMove {d m k : ℕ} (K : (Fin m → ℕ) → Prop) (E : (Fin m → ℕ) → (Fin m → ℕ) → Prop)
    (P : (Fin d → ℕ) → (Fin m → ℕ) → Prop) (R : (Fin k → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Prop) : Prop :=
  ∀ (c : ℕ) (z : Fin m → ℕ), K z → ∃ r, CAuto K E (R r) ∧ (∀ v y, (∀ i, v i < c) → P v y → R r y y) ∧
    ∃ v z', R r z z' ∧ P v z'
def Common (G H : Description) : Prop :=
  ∃ (m k : ℕ) (K : (Fin m → ℕ) → Prop) (E : (Fin m → ℕ) → (Fin m → ℕ) → Prop)
    (P : (Fin G.arity → ℕ) → (Fin m → ℕ) → Prop) (Q : (Fin H.arity → ℕ) → (Fin m → ℕ) → Prop)
    (R : (Fin k → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Prop),
    Dfn m (fun w => K fun i => w i.val) ∧
    Dfn (m + m) (fun w => E (fun i => w i.val) fun i => w (m + i.val)) ∧
    Dfn (G.arity + m) (fun w => P (fun i => w i.val) fun i => w (G.arity + i.val)) ∧
    Dfn (H.arity + m) (fun w => Q (fun i => w i.val) fun i => w (H.arity + i.val)) ∧
    Dfn (k + (m + m)) (fun w => R (fun i => w i.val) (fun i => w (k + i.val)) fun i => w (k + m + i.val)) ∧
    CEmb G K E P ∧ CEmb H K E Q ∧ CMove K E P R ∧ CMove K E Q R
theorem CAuto.refl {m : ℕ} (K : (Fin m → ℕ) → Prop) (E : (Fin m → ℕ) → (Fin m → ℕ) → Prop) : CAuto K E Eq :=
  ⟨fun z hz => ⟨z, hz, rfl⟩, fun z hz => ⟨z, hz, rfl⟩, by
    rintro z _ w _ _ _ _ _ rfl rfl; exact ⟨Iff.rfl, Iff.rfl⟩⟩
theorem CAuto.inv {m : ℕ} {K : (Fin m → ℕ) → Prop} {E S : (Fin m → ℕ) → (Fin m → ℕ) → Prop} (h : CAuto K E S) :
    CAuto K E fun a b => S b a :=
  ⟨h.2.1, h.1, fun z z' w w' k1 k2 k3 k4 h1 h2 =>
    ⟨(h.2.2 z' z w' w k2 k1 k4 k3 h1 h2).1.symm, (h.2.2 z' z w' w k2 k1 k4 k3 h1 h2).2.symm⟩⟩
theorem CAuto.comp {m : ℕ} {K : (Fin m → ℕ) → Prop} {E S T : (Fin m → ℕ) → (Fin m → ℕ) → Prop} (h : CAuto K E S)
    (h' : CAuto K E T) : CAuto K E fun a b => ∃ x, K x ∧ S a x ∧ T x b := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨x, hx, h1⟩ := h.1 z hz
    obtain ⟨y, hy, h2⟩ := h'.1 x hx
    exact ⟨y, hy, x, hx, h1, h2⟩
  · obtain ⟨x, hx, h1⟩ := h'.2.1 z hz
    obtain ⟨y, hy, h2⟩ := h.2.1 x hx
    exact ⟨y, hy, x, hx, h2, h1⟩
  · rintro z z' w w' k1 k2 k3 k4 ⟨x, hx, h1, h2⟩ ⟨y, hy, h3, h4⟩
    have e1 := h.2.2 z x w y k1 hx k3 hy h1 h3
    have e2 := h'.2.2 x z' y w' hx k2 hy k4 h2 h4
    exact ⟨e1.1.trans e2.1, e1.2.trans e2.2⟩
theorem exists_above {n : ℕ} (c : ℕ) (v : Fin n → ℕ) : ∃ c', c ≤ c' ∧ ∀ i, v i < c' :=
  ⟨max c (Finset.univ.sup v + 1), le_max_left _ _, fun i =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))) (le_max_right _ _)⟩
theorem common_sound (G H : Description) (hG : G.Valid) (hH : H.Valid) (h : Common G H) :
    Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH)) := by
  obtain ⟨m, k, K, E, P, Q, R, _, _, _, _, _, eP, eQ, mP, mQ⟩ := h
  have : Countable (Quotient (G.vertexSetoid hG)) := by
    have : Countable G.Vertex := Subtype.countable
    exact Quotient.countable
  have : Countable (Quotient (H.vertexSetoid hH)) := by
    have : Countable H.Vertex := Subtype.countable
    exact Quotient.countable
  refine list_back_and_forth (G.quotientAdj hG) (H.quotientAdj hH) (fun l => ∃ (γ : (Fin m → ℕ) → (Fin m → ℕ) → Prop)
    (c : ℕ), CAuto K E γ ∧ ∀ q ∈ l, ∃ (v : G.Vertex) (w : H.Vertex) (z y : Fin m → ℕ),
      Quotient.mk (G.vertexSetoid hG) v = q.1 ∧ Quotient.mk (H.vertexSetoid hH) w = q.2 ∧
      (∀ i, v.1 i < c) ∧ (∀ i, w.1 i < c) ∧ P v.1 z ∧ Q w.1 y ∧ γ z y) ?_ ?_ ?_ ?_
  · exact ⟨Eq, 0, CAuto.refl K E, fun q hq => by simp at hq⟩
  · rintro l ⟨γ, c, hγ, hl⟩ a
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    obtain ⟨z, hz⟩ := eP.1 u.1 u.2
    obtain ⟨z1, k1, g1⟩ := hγ.1 z (eP.2.1 _ _ hz).2
    obtain ⟨r, hr, fx, w', y', h1, h2⟩ := mQ c z1 k1
    obtain ⟨c1, d1, d2⟩ := exists_above c u.1
    obtain ⟨c2, d3, d4⟩ := exists_above c1 w'
    refine ⟨Quotient.mk (H.vertexSetoid hH) ⟨w', (eQ.2.1 _ _ h2).1⟩, fun a b => ∃ x, K x ∧ γ a x ∧ R r x b, c2,
      hγ.comp hr, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨u, ⟨w', (eQ.2.1 _ _ h2).1⟩, z, y', rfl, rfl, fun i => lt_of_lt_of_le (d2 i) d3, d4, hz, h2, z1, k1, g1, h1⟩
    · obtain ⟨v, w, z0, y0, i1, i2, i3, i4, i5, i6, i7⟩ := hl q hq
      exact ⟨v, w, z0, y0, i1, i2, fun i => lt_of_lt_of_le (i3 i) (d1.trans d3), fun i =>
        lt_of_lt_of_le (i4 i) (d1.trans d3), i5, i6, y0, (eQ.2.1 _ _ i6).2, i7, fx w.1 y0 i4 i6⟩
  · rintro l ⟨γ, c, hγ, hl⟩ b
    obtain ⟨u, rfl⟩ := Quotient.exists_rep b
    obtain ⟨y, hy⟩ := eQ.1 u.1 u.2
    obtain ⟨z1, k1, g1⟩ := hγ.2.1 y (eQ.2.1 _ _ hy).2
    obtain ⟨r, hr, fx, v', z', h1, h2⟩ := mP c z1 k1
    obtain ⟨c1, d1, d2⟩ := exists_above c u.1
    obtain ⟨c2, d3, d4⟩ := exists_above c1 v'
    refine ⟨Quotient.mk (G.vertexSetoid hG) ⟨v', (eP.2.1 _ _ h2).1⟩, fun a b => ∃ x, K x ∧ R r x a ∧ γ x b, c2,
      hr.inv.comp hγ, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨⟨v', (eP.2.1 _ _ h2).1⟩, u, z', y, rfl, rfl, d4, fun i => lt_of_lt_of_le (d2 i) d3, h2, hy, z1, k1, h1, g1⟩
    · obtain ⟨v, w, z0, y0, i1, i2, i3, i4, i5, i6, i7⟩ := hl q hq
      exact ⟨v, w, z0, y0, i1, i2, fun i => lt_of_lt_of_le (i3 i) (d1.trans d3), fun i =>
        lt_of_lt_of_le (i4 i) (d1.trans d3), i5, i6, z0, (eP.2.1 _ _ i5).2, fx v.1 z0 i3 i5, i7⟩
  · rintro l ⟨γ, c, hγ, hl⟩ q hq q' hq'
    obtain ⟨v, w, z, y, i1, i2, _, _, i5, i6, i7⟩ := hl q hq
    obtain ⟨v', w', z', y', j1, j2, _, _, j5, j6, j7⟩ := hl q' hq'
    rw [← i1, ← i2, ← j1, ← j2, omk_eq_iff, omk_eq_iff, oadj_mk_iff, oadj_mk_iff]
    have e1 := eP.2.2 _ _ _ _ i5 j5
    have e2 := eQ.2.2 _ _ _ _ i6 j6
    have e3 := hγ.2.2 z y z' y' (eP.2.1 _ _ i5).2 (eQ.2.1 _ _ i6).2 (eP.2.1 _ _ j5).2 (eQ.2.1 _ _ j6).2 i7 j7
    exact ⟨e1.1.trans (e3.1.trans e2.1.symm), e1.2.trans (e3.2.trans e2.2.symm)⟩
def rd (n o : ℕ) (v : ℕ → ℕ) : Fin n → ℕ := fun i => v (o + i.val)
theorem rd_in {n : ℕ} (o : ℕ) (t : Fin n → ℕ) (v : ℕ → ℕ) : rd n o (writeBlock o t v) = t :=
  funext fun i => writeBlock_in o t v i
theorem rd_out {n l : ℕ} (o o' : ℕ) (t : Fin l → ℕ) (v : ℕ → ℕ) (h : o + n ≤ o' ∨ o' + l ≤ o) :
    rd n o (writeBlock o' t v) = rd n o v :=
  funext fun i => writeBlock_out o' t v _ (by have := i.isLt; omega)
theorem ob_getD {n i : ℕ} (o : ℕ) (h : i < n) : (offsetBlock n o).getD i 0 = o + i := by
  have h' : i < (offsetBlock n o).length := by rw [offsetBlock_length]; exact h
  rw [List.getD_eq_getElem _ _ h', offsetBlock_getElem]
theorem ob_getD_left {n i : ℕ} (o : ℕ) (l : List ℕ) (h : i < n) : (offsetBlock n o ++ l).getD i 0 = o + i := by
  rw [List.getD_append _ _ _ _ (by rw [offsetBlock_length]; exact h), ob_getD o h]
theorem ob_getD_right {n : ℕ} (o i : ℕ) (l : List ℕ) : (offsetBlock n o ++ l).getD (n + i) 0 = l.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by rw [offsetBlock_length]; omega), offsetBlock_length, Nat.add_sub_cancel_left]
def Reps (n : ℕ) (h : DNF) (S : (ℕ → ℕ) → Prop) : Prop := allVarsLt n h = true ∧ ∀ v, dnfHolds h v ↔ S v
def p1D (a o : ℕ) (h : DNF) : DNF := substDNF (offsetBlock a o) h
def p2D (a b o o' : ℕ) (h : DNF) : DNF := substDNF (offsetBlock a o ++ offsetBlock b o') h
def p3D (a b c o o' o'' : ℕ) (h : DNF) : DNF :=
  substDNF (offsetBlock a o ++ (offsetBlock b o' ++ offsetBlock c o'')) h
theorem p1D_holds {a : ℕ} {h : DNF} {S : (Fin a → ℕ) → Prop} (hh : Reps a h fun w => S fun i => w i.val) (o : ℕ)
    (v : ℕ → ℕ) : dnfHolds (p1D a o h) v ↔ S (rd a o v) := by
  rw [p1D, substDNF_getD, hh.2]
  exact iff_of_eq (congrArg S (funext fun i => congrArg v (ob_getD o i.isLt)))
theorem p2D_holds {a b : ℕ} {h : DNF} {S : (Fin a → ℕ) → (Fin b → ℕ) → Prop}
    (hh : Reps (a + b) h fun w => S (fun i => w i.val) fun i => w (a + i.val)) (o o' : ℕ)
    (v : ℕ → ℕ) : dnfHolds (p2D a b o o' h) v ↔ S (rd a o v) (rd b o' v) := by
  rw [p2D, substDNF_getD, hh.2]
  exact iff_of_eq (congrArg₂ S (funext fun i => congrArg v (ob_getD_left o _ i.isLt))
    (funext fun i => congrArg v ((ob_getD_right o _ _).trans (ob_getD o' i.isLt))))
theorem p3D_holds {k m : ℕ} {h : DNF} {R : (Fin k → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Prop}
    (hh : Reps (k + (m + m)) h fun w => R (fun i => w i.val) (fun i => w (k + i.val)) fun i => w (k + m + i.val))
    (o o' o'' : ℕ) (v : ℕ → ℕ) : dnfHolds (p3D k m m o o' o'' h) v ↔ R (rd k o v) (rd m o' v) (rd m o'' v) := by
  rw [p3D, substDNF_getD, hh.2]
  have e1 : (fun i : Fin k => v ((offsetBlock k o ++ (offsetBlock m o' ++ offsetBlock m o'')).getD i.val 0)) = rd k o v :=
    funext fun i => congrArg v (ob_getD_left o _ i.isLt)
  have e2 : (fun i : Fin m => v ((offsetBlock k o ++ (offsetBlock m o' ++ offsetBlock m o'')).getD (k + i.val) 0)) =
      rd m o' v := funext fun i => congrArg v ((ob_getD_right o _ _).trans (ob_getD_left o' _ i.isLt))
  have e3 : (fun i : Fin m => v ((offsetBlock k o ++ (offsetBlock m o' ++ offsetBlock m o'')).getD (k + m + i.val) 0)) =
      rd m o'' v := funext fun i => congrArg v (by
    rw [Nat.add_assoc]; exact (ob_getD_right o _ _).trans ((ob_getD_right o' _ _).trans (ob_getD o'' i.isLt)))
  exact iff_of_eq ((congrFun (congrFun (congrArg R e1) _) _).trans
    ((congrFun (congrArg (R (rd k o v)) e2) _).trans (congrArg (R (rd k o v) (rd m o' v)) e3)))
theorem eqB_holds (n o o' : ℕ) (v : ℕ → ℕ) : dnfHolds (eqBlockDNF n o o') v ↔ rd n o v = rd n o' v := by
  rw [eqBlockDNF_holds, funext_iff]
  exact Iff.rfl
def autoD (m k o B : ℕ) (hK hE hR : DNF) : DNF :=
  andDNF (allBlockDNF m B (impDNF (p1D m B hK) (exBlockDNF m (B + m) (andDNF (p1D m (B + m) hK) (p3D k m m o B (B + m) hR)))))
  (andDNF (allBlockDNF m (B + m) (impDNF (p1D m (B + m) hK) (exBlockDNF m B (andDNF (p1D m B hK) (p3D k m m o B (B + m) hR)))))
  (allBlockDNF m B (allBlockDNF m (B + m) (allBlockDNF m (B + m + m) (allBlockDNF m (B + m + m + m)
    (impDNF (p1D m B hK) (impDNF (p1D m (B + m) hK) (impDNF (p1D m (B + m + m) hK) (impDNF (p1D m (B + m + m + m) hK)
      (impDNF (p3D k m m o B (B + m) hR) (impDNF (p3D k m m o (B + m + m) (B + m + m + m) hR)
        (andDNF (iffDNF (eqBlockDNF m B (B + m + m)) (eqBlockDNF m (B + m) (B + m + m + m)))
          (iffDNF (p2D m m B (B + m + m) hE) (p2D m m (B + m) (B + m + m + m) hE)))))))))))))) 
theorem autoD_holds {m k : ℕ} {hK hE hR : DNF} {K : (Fin m → ℕ) → Prop} {E : (Fin m → ℕ) → (Fin m → ℕ) → Prop}
    {R : (Fin k → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Prop} (rK : Reps m hK fun w => K fun i => w i.val)
    (rE : Reps (m + m) hE fun w => E (fun i => w i.val) fun i => w (m + i.val))
    (rR : Reps (k + (m + m)) hR fun w => R (fun i => w i.val) (fun i => w (k + i.val)) fun i => w (k + m + i.val))
    (o B : ℕ) (ho : o + k ≤ B) (v : ℕ → ℕ) :
    dnfHolds (autoD m k o B hK hE hR) v ↔ CAuto K E (R (rd k o v)) := by
  simp only [autoD, andDNF_holds, allBlockDNF_holds, impDNF_holds, exBlockDNF_holds, iffDNF_holds, eqB_holds,
    p1D_holds rK, p2D_holds rE, p3D_holds rR]
  simp (disch := omega) only [rd_in, rd_out]
  exact Iff.rfl
def embD (c : Description.Code) (m : ℕ) (hK hE hP : DNF) : DNF :=
  andDNF (allBlockDNF c.1 0 (impDNF (codeToDNF (c.1 + 0) (offsetBlock c.1 0) c.2.1) (exBlockDNF m c.1 (p2D c.1 m 0 c.1 hP))))
  (andDNF (allBlockDNF c.1 0 (allBlockDNF m c.1 (impDNF (p2D c.1 m 0 c.1 hP)
      (andDNF (codeToDNF (c.1 + 0) (offsetBlock c.1 0) c.2.1) (p1D m c.1 hK)))))
    (allBlockDNF c.1 0 (allBlockDNF m c.1 (allBlockDNF c.1 (c.1 + m) (allBlockDNF m (c.1 + m + c.1)
      (impDNF (p2D c.1 m 0 c.1 hP) (impDNF (p2D c.1 m (c.1 + m) (c.1 + m + c.1) hP)
        (andDNF (iffDNF (codeToDNF (c.1 + m + c.1) (offsetBlock c.1 0 ++ offsetBlock c.1 (c.1 + m)) c.2.2.1)
            (eqBlockDNF m c.1 (c.1 + m + c.1)))
          (iffDNF (codeToDNF (c.1 + m + c.1) (offsetBlock c.1 0 ++ offsetBlock c.1 (c.1 + m)) c.2.2.2)
            (p2D m m c.1 (c.1 + m + c.1) hE))))))))))
theorem embD_holds (D : Description) {m : ℕ} {hK hE hP : DNF} {K : (Fin m → ℕ) → Prop}
    {E : (Fin m → ℕ) → (Fin m → ℕ) → Prop} {P : (Fin D.arity → ℕ) → (Fin m → ℕ) → Prop}
    (rK : Reps m hK fun w => K fun i => w i.val)
    (rE : Reps (m + m) hE fun w => E (fun i => w i.val) fun i => w (m + i.val))
    (rP : Reps (D.arity + m) hP fun w => P (fun i => w i.val) fun i => w (D.arity + i.val)) (v : ℕ → ℕ) :
    dnfHolds (embD D.code m hK hE hP) v ↔ CEmb D K E P := by
  have d1 : ∀ v, dnfHolds (codeToDNF (D.arity + 0) (offsetBlock D.arity 0) (formulaCode D.domain)) v ↔
      realizes D.domain (rd D.arity 0 v) := fun v => by
    rw [codeToDNF_dom]
    exact iff_of_eq (congrArg _ (funext fun i => congrArg v (Nat.zero_add _).symm))
  have d2 : ∀ φ v, dnfHolds (codeToDNF (D.arity + m + D.arity) (offsetBlock D.arity 0 ++ offsetBlock D.arity (D.arity + m))
      (formulaCode φ)) v ↔ D.realizesPair φ (rd D.arity 0 v) (rd D.arity (D.arity + m) v) := fun φ v =>
    codeToDNF_pair D (D.arity + m + D.arity) 0 (D.arity + m) (by omega) (by omega) φ v
  simp only [embD, Description.code, andDNF_holds, allBlockDNF_holds, impDNF_holds, exBlockDNF_holds, iffDNF_holds,
    eqB_holds, p1D_holds rK, p2D_holds rE, p2D_holds rP, d1, d2]
  simp (disch := omega) only [rd_in, rd_out]
  exact Iff.rfl
def blD (d B : ℕ) : DNF := allR d fun i => [[(0, B + i, 0, 1)]]
theorem blD_holds (d B : ℕ) (v : ℕ → ℕ) : dnfHolds (blD d B) v ↔ ∀ i, rd d B v i < rd 1 0 v 0 := by
  rw [blD, allR_holds]
  have one : ∀ i, dnfHolds [[(0, B + i, 0, 1)]] v ↔ v (B + i) < v 0 := by
    intro i
    constructor
    · rintro ⟨c, hc, h⟩
      rw [List.mem_singleton.mp hc] at h
      exact h (0, B + i, 0, 1) (List.mem_singleton.mpr rfl)
    · intro h
      refine ⟨[(0, B + i, 0, 1)], List.mem_singleton.mpr rfl, fun a ha => ?_⟩
      rw [List.mem_singleton.mp ha]
      exact h
  exact ⟨fun h i => (one i.val).mp (h i.val i.isLt), fun h i hi => (one i).mpr (h ⟨i, hi⟩)⟩
def moveD (d m k : ℕ) (hK hE hP hR : DNF) : DNF :=
  allBlockDNF 1 0 (allBlockDNF m 1 (impDNF (p1D m 1 hK) (exBlockDNF k (1 + m) (andDNF
    (autoD m k (1 + m) (1 + m + k) hK hE hR) (andDNF
    (allBlockDNF d (1 + m + k) (allBlockDNF m (1 + m + k + d) (impDNF (blD d (1 + m + k))
      (impDNF (p2D d m (1 + m + k) (1 + m + k + d) hP) (p3D k m m (1 + m) (1 + m + k + d) (1 + m + k + d) hR)))))
    (exBlockDNF d (1 + m + k) (exBlockDNF m (1 + m + k + d) (andDNF (p3D k m m (1 + m) 1 (1 + m + k + d) hR)
      (p2D d m (1 + m + k) (1 + m + k + d) hP)))))))))
theorem moveD_holds {d m k : ℕ} {hK hE hP hR : DNF} {K : (Fin m → ℕ) → Prop}
    {E : (Fin m → ℕ) → (Fin m → ℕ) → Prop} {P : (Fin d → ℕ) → (Fin m → ℕ) → Prop}
    {R : (Fin k → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Prop} (rK : Reps m hK fun w => K fun i => w i.val)
    (rE : Reps (m + m) hE fun w => E (fun i => w i.val) fun i => w (m + i.val))
    (rP : Reps (d + m) hP fun w => P (fun i => w i.val) fun i => w (d + i.val))
    (rR : Reps (k + (m + m)) hR fun w => R (fun i => w i.val) (fun i => w (k + i.val)) fun i => w (k + m + i.val))
    (v : ℕ → ℕ) : dnfHolds (moveD d m k hK hE hP hR) v ↔ CMove K E P R := by
  simp only [moveD, andDNF_holds, allBlockDNF_holds, impDNF_holds, exBlockDNF_holds, blD_holds,
    p1D_holds rK, p2D_holds rP, p3D_holds rR, autoD_holds rK rE rR (1 + m) (1 + m + k) le_rfl]
  simp (disch := omega) only [rd_in, rd_out]
  exact ⟨fun h c z hz => h (fun _ => c) z hz, fun h c z hz => h (c 0) z hz⟩
abbrev KCert := (ℕ × ℕ) × (DNF × DNF) × (DNF × DNF) × DNF
def chkCommon (cG cH : Description.Code) (W : KCert) : Bool :=
  (allVarsLt W.1.1 W.2.1.1 && (allVarsLt (W.1.1 + W.1.1) W.2.1.2 && (allVarsLt (cG.1 + W.1.1) W.2.2.1.1 &&
    (allVarsLt (cH.1 + W.1.1) W.2.2.1.2 && allVarsLt (W.1.2 + (W.1.1 + W.1.1)) W.2.2.2)))) &&
  ((evalDNF0 (embD cG W.1.1 W.2.1.1 W.2.1.2 W.2.2.1.1) && evalDNF0 (embD cH W.1.1 W.2.1.1 W.2.1.2 W.2.2.1.2)) &&
    (evalDNF0 (moveD cG.1 W.1.1 W.1.2 W.2.1.1 W.2.1.2 W.2.2.1.1 W.2.2.2) &&
      evalDNF0 (moveD cH.1 W.1.1 W.1.2 W.2.1.1 W.2.1.2 W.2.2.1.2 W.2.2.2)))
def padT {a : ℕ} (u : Fin a → ℕ) : ℕ → ℕ := fun i => if h : i < a then u ⟨i, h⟩ else 0
def rel1 {a : ℕ} (h : DNF) (u : Fin a → ℕ) : Prop := dnfHolds h (padT u)
def rel2 {a b : ℕ} (h : DNF) (u : Fin a → ℕ) (u' : Fin b → ℕ) : Prop := dnfHolds h (padT (Fin.append u u'))
def rel3 {a b c : ℕ} (h : DNF) (u : Fin a → ℕ) (u' : Fin b → ℕ) (u'' : Fin c → ℕ) : Prop :=
  dnfHolds h (padT (Fin.append u (Fin.append u' u'')))
theorem reps1 {a : ℕ} {h : DNF} (hh : allVarsLt a h = true) :
    Reps a h fun w => rel1 h fun i : Fin a => w i.val := by
  refine ⟨hh, fun v => dnfHolds_congr_lt a h v _ hh fun i hi => ?_⟩
  show v i = if h : i < a then v i else 0
  rw [dif_pos hi]
theorem reps2 {a b : ℕ} {h : DNF} (hh : allVarsLt (a + b) h = true) :
    Reps (a + b) h fun w => rel2 h (fun i : Fin a => w i.val) fun i : Fin b => w (a + i.val) := by
  refine ⟨hh, fun v => dnfHolds_congr_lt _ h v _ hh fun i hi => ?_⟩
  refine Eq.symm ((dif_pos hi).trans ?_)
  have : ∀ j : Fin (a + b), Fin.append (fun i : Fin a => v i.val) (fun i : Fin b => v (a + i.val)) j = v j.val :=
    fun j => Fin.addCases (fun x => by rw [Fin.append_left]; rfl) (fun x => by rw [Fin.append_right]; rfl) j
  exact this ⟨i, hi⟩
theorem reps3 {k m : ℕ} {h : DNF} (hh : allVarsLt (k + (m + m)) h = true) :
    Reps (k + (m + m)) h fun w => rel3 h (fun i : Fin k => w i.val) (fun i : Fin m => w (k + i.val))
      fun i : Fin m => w (k + m + i.val) := by
  refine ⟨hh, fun v => ((reps2 hh).2 v).trans ?_⟩
  have e : (fun i : Fin (m + m) => v (k + i.val)) =
      Fin.append (fun i : Fin m => v (k + i.val)) fun i : Fin m => v (k + m + i.val) := funext fun j =>
    Fin.addCases (fun x => by rw [Fin.append_left]; rfl)
      (fun x => by rw [Fin.append_right]; exact congrArg v (Nat.add_assoc _ _ _).symm) j
  show dnfHolds h (padT (Fin.append (fun i : Fin k => v i.val) fun i : Fin (m + m) => v (k + i.val))) ↔ _
  rw [e]
  exact Iff.rfl
theorem chkCommon_iff (G H : Description) :
    (∃ W : KCert, chkCommon G.code H.code W = true) ↔ Common G H := by
  constructor
  · rintro ⟨⟨⟨m, k⟩, ⟨hK, hE⟩, ⟨hP, hQ⟩, hR⟩, hW⟩
    simp only [chkCommon, Bool.and_eq_true, evalDNF0_iff] at hW
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2⟩, b3, b4⟩ := hW
    have rK := reps1 a1
    have rE := reps2 a2
    have rP := reps2 (a := G.arity) a3
    have rQ := reps2 (a := H.arity) a4
    have rR := reps3 a5
    exact ⟨m, k, rel1 hK, rel2 hE, rel2 hP, rel2 hQ, rel3 hR, ⟨hK, rK⟩, ⟨hE, rE⟩, ⟨hP, rP⟩, ⟨hQ, rQ⟩, ⟨hR, rR⟩,
      (embD_holds G rK rE rP _).mp b1, (embD_holds H rK rE rQ _).mp b2, (moveD_holds rK rE rP rR _).mp b3,
      (moveD_holds rK rE rQ rR _).mp b4⟩
  · rintro ⟨m, k, K, E, P, Q, R, ⟨hK, rK⟩, ⟨hE, rE⟩, ⟨hP, rP⟩, ⟨hQ, rQ⟩, ⟨hR, rR⟩, b1, b2, b3, b4⟩
    refine ⟨((m, k), (hK, hE), (hP, hQ), hR), ?_⟩
    simp only [chkCommon, Bool.and_eq_true, evalDNF0_iff]
    exact ⟨⟨rK.1, rE.1, rP.1, rQ.1, rR.1⟩, ⟨(embD_holds G rK rE rP _).mpr b1, (embD_holds H rK rE rQ _).mpr b2⟩,
      (moveD_holds rK rE rP rR _).mpr b3, (moveD_holds rK rE rQ rR _).mpr b4⟩
section PrC
variable {α : Type*} [Primcodable α]
theorem prAllB {n o : α → ℕ} {g : α → DNF} (hn : Primrec n) (ho : Primrec o) (hg : Primrec g) :
    Primrec fun x => allBlockDNF (n x) (o x) (g x) :=
  (primrec_allBlockDNF.comp (Primrec.pair hn (Primrec.pair ho hg))).of_eq fun _ => by dsimp only
theorem prP1 {a o : α → ℕ} {h : α → DNF} (ha : Primrec a) (ho : Primrec o) (hh : Primrec h) :
    Primrec fun x => p1D (a x) (o x) (h x) := primrec_substDNF.comp (prOffs ha ho) hh
theorem prP2 {a b o o' : α → ℕ} {h : α → DNF} (ha : Primrec a) (hb : Primrec b) (ho : Primrec o) (ho' : Primrec o')
    (hh : Primrec h) : Primrec fun x => p2D (a x) (b x) (o x) (o' x) (h x) :=
  primrec_substDNF.comp (Primrec.list_append.comp (prOffs ha ho) (prOffs hb ho')) hh
theorem prP3 {a b c o o' o'' : α → ℕ} {h : α → DNF} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (ho : Primrec o)
    (ho' : Primrec o') (ho'' : Primrec o'') (hh : Primrec h) :
    Primrec fun x => p3D (a x) (b x) (c x) (o x) (o' x) (o'' x) (h x) :=
  primrec_substDNF.comp (Primrec.list_append.comp (prOffs ha ho)
    (Primrec.list_append.comp (prOffs hb ho') (prOffs hc ho''))) hh
theorem prAuto {m k o B : α → ℕ} {hK hE hR : α → DNF} (hm : Primrec m) (hk : Primrec k) (ho : Primrec o)
    (hB : Primrec B) (pK : Primrec hK) (pE : Primrec hE) (pR : Primrec hR) :
    Primrec fun x => autoD (m x) (k x) (o x) (B x) (hK x) (hE x) (hR x) := by
  have b1 := prAdd hB hm
  have b2 := prAdd b1 hm
  have b3 := prAdd b2 hm
  have k0 := prP1 hm hB pK
  have k1 := prP1 hm b1 pK
  have k2 := prP1 hm b2 pK
  have k3 := prP1 hm b3 pK
  have r1 := prP3 hk hm hm ho hB b1 pR
  have r2 := prP3 hk hm hm ho b2 b3 pR
  have s1 := prAllB hm hB (prImp k0 (prExB hm b1 (prAnd k1 r1)))
  have s2 := prAllB hm b1 (prImp k1 (prExB hm hB (prAnd k0 r1)))
  have t := prAnd (prIff (primrec_eqB hm hB b2) (primrec_eqB hm b1 b3)) (prIff (prP2 hm hm hB b2 pE) (prP2 hm hm b1 b3 pE))
  have s3 := prAllB hm hB (prAllB hm b1 (prAllB hm b2 (prAllB hm b3
    (prImp k0 (prImp k1 (prImp k2 (prImp k3 (prImp r1 (prImp r2 t)))))))))
  exact (prAnd s1 (prAnd s2 s3)).of_eq fun x => by unfold autoD; rfl
theorem prEmb {c : α → Description.Code} {m : α → ℕ} {hK hE hP : α → DNF} (hc : Primrec c) (hm : Primrec m)
    (pK : Primrec hK) (pE : Primrec hE) (pP : Primrec hP) :
    Primrec fun x => embD (c x) (m x) (hK x) (hE x) (hP x) := by
  have h0 := Primrec.const (α := α) (0 : ℕ)
  have hd : Primrec fun x => (c x).1 := Primrec.fst.comp hc
  have c1 : Primrec fun x => (c x).2.1 := Primrec.fst.comp (Primrec.snd.comp hc)
  have c2 : Primrec fun x => (c x).2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))
  have c3 : Primrec fun x => (c x).2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))
  have b1 := prAdd hd hm
  have b2 := prAdd b1 hd
  have dm := prCode (prAdd hd h0) (prOffs hd h0) c1
  have rm := Primrec.list_append.comp (prOffs hd h0) (prOffs hd b1)
  have q1 := prP2 hd hm h0 hd pP
  have q2 := prP2 hd hm b1 b2 pP
  have s1 := prAllB hd h0 (prImp dm (prExB hm hd q1))
  have s2 := prAllB hd h0 (prAllB hm hd (prImp q1 (prAnd dm (prP1 hm hd pK))))
  have t := prAnd (prIff (prCode b2 rm c2) (primrec_eqB hm hd b2)) (prIff (prCode b2 rm c3) (prP2 hm hm hd b2 pE))
  have s3 := prAllB hd h0 (prAllB hm hd (prAllB hd b1 (prAllB hm b2 (prImp q1 (prImp q2 t)))))
  exact (prAnd s1 (prAnd s2 s3)).of_eq fun x => by unfold embD; rfl
theorem prBl {d B : α → ℕ} (hd : Primrec d) (hB : Primrec B) : Primrec fun x => blD (d x) (B x) := by
  have h : Primrec fun q : α × ℕ => ([[(0, B q.1 + q.2, 0, 1)]] : DNF) :=
    prSing (Primrec.pair (Primrec.const 0) (Primrec.pair (prAdd (hB.comp Primrec.fst) Primrec.snd)
      (Primrec.pair (Primrec.const 0) (Primrec.const 1))))
  exact (primrec_allR hd h.to₂).of_eq fun x => by unfold blD; rfl
theorem prMove {d m k : α → ℕ} {hK hE hP hR : α → DNF} (hd : Primrec d) (hm : Primrec m) (hk : Primrec k)
    (pK : Primrec hK) (pE : Primrec hE) (pP : Primrec hP) (pR : Primrec hR) :
    Primrec fun x => moveD (d x) (m x) (k x) (hK x) (hE x) (hP x) (hR x) := by
  have h0 := Primrec.const (α := α) (0 : ℕ)
  have h1 := Primrec.const (α := α) (1 : ℕ)
  have b1 := prAdd h1 hm
  have b2 := prAdd b1 hk
  have b3 := prAdd b2 hd
  have q := prP2 hd hm b2 b3 pP
  have s1 := prAllB hd b2 (prAllB hm b3 (prImp (prBl hd b2) (prImp q (prP3 hk hm hm b1 b3 b3 pR))))
  have s2 := prExB hd b2 (prExB hm b3 (prAnd (prP3 hk hm hm b1 h1 b3 pR) q))
  exact (prAllB h1 h0 (prAllB hm h1 (prImp (prP1 hm h1 pK) (prExB hk b1
    (prAnd (prAuto hm hk b1 b2 pK pE pR) (prAnd s1 s2)))))).of_eq fun x => by unfold moveD; rfl
end PrC
theorem primrec_chkCommon :
    Primrec fun q : (Description.Code × Description.Code) × KCert => chkCommon q.1.1 q.1.2 q.2 := by
  have cG : Primrec fun q : (Description.Code × Description.Code) × KCert => q.1.1 := Primrec.fst.comp Primrec.fst
  have cH : Primrec fun q : (Description.Code × Description.Code) × KCert => q.1.2 := Primrec.snd.comp Primrec.fst
  have dG : Primrec fun q : (Description.Code × Description.Code) × KCert => q.1.1.1 := Primrec.fst.comp cG
  have dH : Primrec fun q : (Description.Code × Description.Code) × KCert => q.1.2.1 := Primrec.fst.comp cH
  have w1 : Primrec fun q : (Description.Code × Description.Code) × KCert => q.2.1 := Primrec.fst.comp Primrec.snd
  have hm : Primrec fun q : (Description.Code × Description.Code) × KCert => q.2.1.1 := Primrec.fst.comp w1
  have hk : Primrec fun q : (Description.Code × Description.Code) × KCert => q.2.1.2 := Primrec.snd.comp w1
  have w2 : Primrec fun q : (Description.Code × Description.Code) × KCert => q.2.2 := Primrec.snd.comp Primrec.snd
  have w3 : Primrec fun q : (Description.Code × Description.Code) × KCert => q.2.2.1 := Primrec.fst.comp w2
  have w4 : Primrec fun q : (Description.Code × Description.Code) × KCert => q.2.2.2 := Primrec.snd.comp w2
  have w5 : Primrec fun q : (Description.Code × Description.Code) × KCert => q.2.2.2.1 := Primrec.fst.comp w4
  have pK := Primrec.fst.comp w3
  have pE := Primrec.snd.comp w3
  have pP := Primrec.fst.comp w5
  have pQ := Primrec.snd.comp w5
  have pR := Primrec.snd.comp w4
  have mm := prAdd hm hm
  have v1 := primrec_allVarsLt.comp hm pK
  have v2 := primrec_allVarsLt.comp mm pE
  have v3 := primrec_allVarsLt.comp (prAdd dG hm) pP
  have v4 := primrec_allVarsLt.comp (prAdd dH hm) pQ
  have v5 := primrec_allVarsLt.comp (prAdd hk mm) pR
  have e1 := primrec_evalDNF0.comp (prEmb cG hm pK pE pP)
  have e2 := primrec_evalDNF0.comp (prEmb cH hm pK pE pQ)
  have e3 := primrec_evalDNF0.comp (prMove dG hm hk pK pE pP pR)
  have e4 := primrec_evalDNF0.comp (prMove dH hm hk pK pE pQ pR)
  exact (prAnd2 (prAnd2 v1 (prAnd2 v2 (prAnd2 v3 (prAnd2 v4 v5)))) (prAnd2 (prAnd2 e1 e2) (prAnd2 e3 e4))).of_eq
    fun q => by unfold chkCommon; rfl
theorem decidable_of_common
    (hc : ∀ (G H : Description) (hG : G.Valid) (hH : H.Valid),
      Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH)) → Common G H) :
    type_of% @OMA.S_mo_231864.main := by
  refine decidable_of_checker chkCommon primrec_chkCommon (fun G H hG hH W hW => ?_) fun G H hG hH h => ?_
  · exact common_sound G H hG hH ((chkCommon_iff G H).mp ⟨W, hW⟩)
  · exact (chkCommon_iff G H).mpr (hc G H hG hH h)
theorem quotientAdj_mk (G : Description) (hG : G.Valid) (v w : G.Vertex) :
    G.quotientAdj hG (Quotient.mk (G.vertexSetoid hG) v) (Quotient.mk (G.vertexSetoid hG) w) ↔ G.adjacent v w := by
  constructor
  · rintro ⟨v', w', hv, hw, h⟩
    exact (hG.2.2.2 v' v w' w (Quotient.exact hv) (Quotient.exact hw)).mp h
  · intro h
    exact ⟨v, w, rfl, rfl, h⟩
structure PureAction (V : Type) (E : V → V → Prop) where
  act : Equiv.Perm ℕ → V → V
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ π σ x, act (π * σ) x = act π (act σ x)
  rel : ∀ π x y, E (act π x) (act π y) ↔ E x y
  symm : ∀ x y, E x y → E y x
  supp : ∀ x, ∃ S : Finset ℕ, ∀ π : Equiv.Perm ℕ, (∀ a ∈ S, π a = a) → act π x = x
  orbits : ∃ R : Set V, R.Finite ∧ ∀ x, ∃ π, ∃ r ∈ R, act π r = x
def Vperm (D : Description) (π : Equiv.Perm ℕ) (v : D.Vertex) : D.Vertex :=
  ⟨π ∘ v.1, (realizes_of_kernel D.domain v.1 (π ∘ v.1) fun _ _ => π.injective.eq_iff.symm).mp v.2⟩
theorem Vperm_pair (D : Description) (π : Equiv.Perm ℕ)
    (φ : FirstOrder.Language.empty.Formula (Fin (D.arity + D.arity))) (v w : D.Vertex) :
    D.realizesPair φ (Vperm D π v).1 (Vperm D π w).1 ↔ D.realizesPair φ v.1 w.1 :=
  realizesPair_of_kernel D φ _ _ _ _ (fun _ _ => π.injective.eq_iff) (fun _ _ => π.injective.eq_iff)
    (fun _ _ => π.injective.eq_iff) fun _ _ => π.injective.eq_iff
def pureAction (D : Description) (hD : D.Valid) :
    PureAction (Quotient (D.vertexSetoid hD)) (D.quotientAdj hD) where
  act π := Quotient.map (sa := D.vertexSetoid hD) (sb := D.vertexSetoid hD) (Vperm D π)
    fun v w h => (Vperm_pair D π D.identification v w).mpr h
  act_one x := by
    induction x using Quotient.inductionOn with | _ v => exact congrArg _ (Subtype.ext rfl)
  act_mul π σ x := by
    induction x using Quotient.inductionOn with | _ v => exact congrArg _ (Subtype.ext rfl)
  rel π x y := by
    induction x using Quotient.inductionOn with | _ v => ?_
    induction y using Quotient.inductionOn with | _ w => ?_
    exact (quotientAdj_mk D hD _ _).trans ((Vperm_pair D π D.edge v w).trans (quotientAdj_mk D hD _ _).symm)
  symm x y := by
    induction x using Quotient.inductionOn with | _ v => ?_
    induction y using Quotient.inductionOn with | _ w => ?_
    exact fun h => (quotientAdj_mk D hD _ _).mpr (hD.2.2.1.symm _ _ ((quotientAdj_mk D hD _ _).mp h))
  supp x := by
    induction x using Quotient.inductionOn with | _ v => ?_
    refine ⟨Finset.univ.image v.1, fun π h => congrArg _ (Subtype.ext (funext fun i => ?_))⟩
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  orbits := by
    classical
    refine ⟨Set.range fun u : {u : Fin D.arity → Fin D.arity // realizes D.domain fun i => (u i).val} =>
      Quotient.mk (D.vertexSetoid hD) ⟨_, u.2⟩, Set.finite_range _, fun x => ?_⟩
    induction x using Quotient.inductionOn with | _ v => ?_
    have hk : ∀ i j, rk v.1 i = rk v.1 j ↔ v.1 i = v.1 j := by
      obtain ⟨f, hf, e⟩ := exists_strictMono_rk v.1
      intro i j
      rw [← e i, ← e j, hf.injective.eq_iff, Fin.mk.injEq]
    obtain ⟨π, hπ⟩ := perm_of_same_kernel (rk v.1) v.1 hk
    have hu : realizes D.domain fun i => ((⟨rk v.1 i, rk_lt v.1 i⟩ : Fin D.arity)).val :=
      (realizes_of_kernel D.domain _ _ hk).mpr v.2
    exact ⟨π, _, ⟨⟨fun i => ⟨rk v.1 i, rk_lt v.1 i⟩, hu⟩, rfl⟩, congrArg _ (Subtype.ext hπ)⟩
theorem exists_perm_on (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f S) : ∃ π : Equiv.Perm ℕ, ∀ a ∈ S, π a = f a := by
  let v : Fin S.card → ℕ := fun i => (S.equivFin.symm i).val
  have hv : ∀ i, v i ∈ S := fun i => (S.equivFin.symm i).2
  obtain ⟨π, hπ⟩ := perm_of_same_kernel v (f ∘ v) fun i j =>
    ⟨fun h => congrArg f h, fun h => hf (hv i) (hv j) h⟩
  refine ⟨π, fun a ha => ?_⟩
  have h := congrFun hπ (S.equivFin ⟨a, ha⟩)
  simpa [v] using h
theorem exists_perm_fresh (T S F : Finset ℕ) : ∃ τ : Equiv.Perm ℕ, (∀ a ∈ T, τ a = a) ∧ ∀ a ∈ S, a ∉ T → τ a ∉ F := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ a ∈ T ∪ S ∪ F, a < n :=
    ⟨(T ∪ S ∪ F).sup id + 1, fun a ha => Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)⟩
  obtain ⟨τ, hτ⟩ := exists_perm_on (T ∪ S) (fun a => if a ∈ T then a else a + n) (by
    intro a ha b hb h
    have ha' := hn a (Finset.mem_union_left _ ha)
    have hb' := hn b (Finset.mem_union_left _ hb)
    simp only at h
    split_ifs at h <;> omega)
  refine ⟨τ, fun a ha => by rw [hτ a (Finset.mem_union_left _ ha), if_pos ha], fun a ha hT hF => ?_⟩
  rw [hτ a (Finset.mem_union_right _ ha), if_neg hT] at hF
  have := hn _ (Finset.mem_union_right _ hF)
  omega
namespace PureAction
variable {V : Type} {E : V → V → Prop} (P : PureAction V E)
def Supports (S : Finset ℕ) (x : V) : Prop := ∀ π : Equiv.Perm ℕ, (∀ a ∈ S, π a = a) → P.act π x = x
theorem act_inv_act (π : Equiv.Perm ℕ) (x : V) : P.act π⁻¹ (P.act π x) = x := by
  rw [← P.act_mul, inv_mul_cancel, P.act_one]
variable {P}
theorem Supports.mono {S T : Finset ℕ} {x : V} (h : P.Supports S x) (hST : S ⊆ T) : P.Supports T x :=
  fun π hπ => h π fun a ha => hπ a (hST ha)
theorem Supports.congr {S : Finset ℕ} {x : V} (h : P.Supports S x) {π ρ : Equiv.Perm ℕ} (e : ∀ a ∈ S, π a = ρ a) :
    P.act π x = P.act ρ x := by
  have h1 : P.act (ρ⁻¹ * π) x = x := h _ fun a ha => by
    rw [Equiv.Perm.mul_apply, e a ha]; exact ρ.symm_apply_apply a
  rw [P.act_mul] at h1
  have h2 := congrArg (P.act ρ) h1
  rwa [← P.act_mul, mul_inv_cancel, P.act_one] at h2
theorem Supports.image {S : Finset ℕ} {x : V} (h : P.Supports S x) (σ : Equiv.Perm ℕ) :
    P.Supports (S.image σ) (P.act σ x) := by
  intro π hπ
  rw [← P.act_mul]
  exact h.congr fun a ha => hπ _ (Finset.mem_image_of_mem _ ha)
theorem Supports.inter {S T : Finset ℕ} {x : V} (hS : P.Supports S x) (hT : P.Supports T x) :
    P.Supports (S ∩ T) x := by
  classical
  intro π hπ
  obtain ⟨τ, h1, h2⟩ := exists_perm_fresh T S (S ∪ S.image π)
  have hx : P.act τ x = x := hT τ h1
  have hU : P.Supports (S.image τ) x := by simpa only [hx] using hS.image τ
  have key : ∀ b ∈ S.image τ, b ∈ S ∨ b ∈ S.image π → b ∈ S ∩ T := by
    intro b hb hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    by_cases hT' : a ∈ T
    · rw [h1 a hT']; exact Finset.mem_inter.mpr ⟨ha, hT'⟩
    · exact absurd (Finset.mem_union.mpr hb') (h2 a ha hT')
  obtain ⟨ρ, hρ⟩ := exists_perm_on (S ∪ S.image τ) (fun a => if a ∈ S.image τ then a else π a) (by
    intro a ha b hb h
    simp only at h
    have side : ∀ a b, a ∈ S ∪ S.image τ → a ∉ S.image τ → b ∈ S.image τ → π a ≠ b := by
      intro a b ha ha' hb e
      have haS : a ∈ S := (Finset.mem_union.mp ha).resolve_right ha'
      have hb2 : b ∈ S ∩ T := key b hb (Or.inr (e ▸ Finset.mem_image_of_mem _ haS))
      exact ha' (by
        have : a = b := π.injective (e.trans (hπ b hb2).symm)
        rwa [this])
    split_ifs at h with h3 h4 h4
    · exact h
    · exact absurd h.symm (side b a hb h4 h3)
    · exact absurd h (side a b ha h3 h4)
    · exact π.injective h)
  have e1 : P.act ρ x = x := hU ρ fun a ha => by
    rw [hρ a (Finset.mem_union_right _ ha), if_pos ha]
  have e2 : P.act π x = P.act ρ x := hS.congr fun a ha => by
    rw [hρ a (Finset.mem_union_left _ ha)]
    split_ifs with h3
    · exact hπ a (key a h3 (Or.inl ha))
    · rfl
  exact e2.trans e1
variable (P)
theorem exists_least (x : V) : ∃ S : Finset ℕ, P.Supports S x ∧ ∀ T, P.Supports T x → S ⊆ T := by
  classical
  have h : ∃ n, ∃ S : Finset ℕ, P.Supports S x ∧ S.card = n := by
    obtain ⟨S, hS⟩ := P.supp x
    exact ⟨_, S, hS, rfl⟩
  obtain ⟨S, hS, hc⟩ := Nat.find_spec h
  refine ⟨S, hS, fun T hT => ?_⟩
  have h1 := Nat.find_min' h ⟨S ∩ T, hS.inter hT, rfl⟩
  have h2 : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hc.trans_le h1)
  exact Finset.inter_eq_left.mp h2
noncomputable def msupp (x : V) : Finset ℕ := (P.exists_least x).choose
theorem msupp_supports (x : V) : P.Supports (P.msupp x) x := (P.exists_least x).choose_spec.1
theorem msupp_subset {x : V} {T : Finset ℕ} (h : P.Supports T x) : P.msupp x ⊆ T :=
  (P.exists_least x).choose_spec.2 T h
theorem msupp_act (σ : Equiv.Perm ℕ) (x : V) : P.msupp (P.act σ x) = (P.msupp x).image σ := by
  have h1 : ∀ (σ : Equiv.Perm ℕ) x, P.msupp (P.act σ x) ⊆ (P.msupp x).image σ := fun σ x =>
    P.msupp_subset ((P.msupp_supports x).image σ)
  refine (h1 σ x).antisymm fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  have h2 := h1 σ⁻¹ (P.act σ x)
  rw [P.act_inv_act] at h2
  obtain ⟨c, hc, hca⟩ := Finset.mem_image.mp (h2 ha)
  rw [← hca, show σ (σ⁻¹ c) = c from σ.apply_symm_apply c]
  exact hc
theorem exists_card_bound : ∃ d, ∀ x, (P.msupp x).card ≤ d := by
  obtain ⟨R, hR, h⟩ := P.orbits
  obtain ⟨d, hd⟩ := (hR.image fun x => (P.msupp x).card).bddAbove
  refine ⟨d, fun x => ?_⟩
  obtain ⟨π, r, hr, rfl⟩ := h x
  rw [P.msupp_act, Finset.card_image_of_injective _ π.injective]
  exact hd ⟨r, hr, rfl⟩
theorem infinite_orbit {x : V} {C : Finset ℕ} (h : ¬ P.msupp x ⊆ C) :
    {y | ∃ π : Equiv.Perm ℕ, (∀ a ∈ C, π a = a) ∧ P.act π x = y}.Infinite := by
  classical
  intro hfin
  obtain ⟨a, ha, haC⟩ := Finset.not_subset.mp h
  let F : Finset ℕ := hfin.toFinset.biUnion P.msupp
  obtain ⟨τ, h1, h2⟩ := exists_perm_fresh C (P.msupp x) F
  refine h2 a ha haC (Finset.mem_biUnion.mpr ⟨P.act τ x, hfin.mem_toFinset.mpr ⟨τ, h1, rfl⟩, ?_⟩)
  rw [P.msupp_act]
  exact Finset.mem_image_of_mem _ ha
end PureAction
theorem perm_of_same_kernel' {ι : Type*} [Finite ι] (v w : ι → ℕ) (h : ∀ i j, v i = v j ↔ w i = w j) :
    ∃ π : Equiv.Perm ℕ, ∀ i, π (v i) = w i := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨π, hπ⟩ := perm_of_same_kernel (v ∘ e.symm) (w ∘ e.symm) fun i j => h _ _
  exact ⟨π, fun i => by simpa using congrFun hπ (e i)⟩
namespace PureAction
variable {V : Type} {E : V → V → Prop} (P : PureAction V E)
theorem finite_orbits_on (Z : Finset V) : ∃ (C : Type) (_ : Finite C) (code : (V → V) → C),
    ∀ f g, code f = code g → ∃ π, ∀ z ∈ Z, g z = P.act π (f z) := by
  classical
  obtain ⟨R, hR, h⟩ := P.orbits
  choose p r hr hx using h
  have : Finite R := hR
  obtain ⟨b, hb⟩ : ∃ b, ∀ x ∈ R, ∀ a ∈ P.msupp x, a < b := by
    let F : Finset ℕ := hR.toFinset.biUnion P.msupp
    exact ⟨F.sup id + 1, fun x hx a ha => Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨x, hR.mem_toFinset.mpr hx, ha⟩))⟩
  refine ⟨(Z → R) × (Z × Fin b → Z × Fin b → Prop), inferInstance,
    fun f => (fun z => ⟨r (f z), hr _⟩, fun i j => p (f i.1) i.2 = p (f j.1) j.2), fun f g hfg => ?_⟩
  have h1 : ∀ z : Z, r (f z) = r (g z) := fun z => congrArg Subtype.val (congrFun (congrArg Prod.fst hfg) z)
  have h2 : ∀ i j : Z × Fin b, p (f i.1) i.2 = p (f j.1) j.2 ↔ p (g i.1) i.2 = p (g j.1) j.2 := fun i j =>
    iff_of_eq (congrFun (congrFun (congrArg Prod.snd hfg) i) j)
  obtain ⟨π, hπ⟩ := perm_of_same_kernel' (fun i : Z × Fin b => p (f i.1) i.2) (fun i => p (g i.1) i.2) h2
  refine ⟨π, fun z hz => ?_⟩
  rw [← hx (g z), ← hx (f z), ← P.act_mul, ← h1 ⟨z, hz⟩]
  exact ((P.msupp_supports _).congr fun a ha => hπ (⟨z, hz⟩, ⟨a, hb _ (hr _) a ha⟩)).symm
def hom : Equiv.Perm ℕ →* RelIso E E where
  toFun π := ⟨⟨P.act π, P.act π⁻¹, fun x => P.act_inv_act π x, fun x => by
    rw [← P.act_mul, mul_inv_cancel, P.act_one]⟩, P.rel π _ _⟩
  map_one' := RelIso.ext fun x => P.act_one x
  map_mul' π σ := RelIso.ext fun x => P.act_mul π σ x
def Opn (U : Subgroup (RelIso E E)) : Prop := ∃ Z : Finset V, ∀ γ : RelIso E E, (∀ z ∈ Z, γ z = z) → γ ∈ U
variable {P}
theorem Opn.mono {U W : Subgroup (RelIso E E)} (h : Opn U) (hUW : U ≤ W) : Opn W := by
  obtain ⟨Z, hZ⟩ := h
  exact ⟨Z, fun γ hγ => hUW (hZ γ hγ)⟩
theorem Opn.inf {U W : Subgroup (RelIso E E)} (h : Opn U) (h' : Opn W) : Opn (U ⊓ W) := by
  classical
  obtain ⟨Z, hZ⟩ := h
  obtain ⟨Y, hY⟩ := h'
  exact ⟨Z ∪ Y, fun γ hγ => ⟨hZ γ fun z hz => hγ z (Finset.mem_union_left _ hz),
    hY γ fun z hz => hγ z (Finset.mem_union_right _ hz)⟩⟩
variable (P)
def coset {U : Subgroup (RelIso E E)} (hU : Opn U) : PureAction (RelIso E E ⧸ U) fun _ _ => False where
  act π x := P.hom π • x
  act_one x := by rw [map_one, one_smul]
  act_mul π σ x := by rw [map_mul, mul_smul]
  rel _ _ _ := Iff.rfl
  symm _ _ h := h
  supp x := by
    classical
    induction x using QuotientGroup.induction_on with | _ γ => ?_
    obtain ⟨Z, hZ⟩ := hU
    refine ⟨Z.biUnion fun z => P.msupp (γ z), fun π hπ => ?_⟩
    show ((P.hom π * γ : RelIso E E) : RelIso E E ⧸ U) = (γ : RelIso E E ⧸ U)
    refine (QuotientGroup.eq.mpr (hZ _ fun z hz => ?_)).symm
    have h1 : P.act π (γ z) = γ z := P.msupp_supports _ π fun a ha => hπ a (Finset.mem_biUnion.mpr ⟨z, hz, ha⟩)
    show γ.symm (P.act π (γ z)) = z
    rw [h1, RelIso.symm_apply_apply]
  orbits := by
    classical
    obtain ⟨Z, hZ⟩ := hU
    obtain ⟨C, _, code, hc⟩ := P.finite_orbits_on Z
    let rep : C → RelIso E E := fun c => if h : ∃ γ : RelIso E E, code γ = c then h.choose else 1
    refine ⟨Set.range fun c => (rep c : RelIso E E ⧸ U), Set.finite_range _, fun x => ?_⟩
    induction x using QuotientGroup.induction_on with | _ γ => ?_
    have h : ∃ δ : RelIso E E, code δ = code γ := ⟨γ, rfl⟩
    have h1 : code (rep (code γ)) = code γ := by
      show code (dite _ _ _ : RelIso E E) = _
      rw [dif_pos h]; exact h.choose_spec
    obtain ⟨π, hπ⟩ := hc _ _ h1
    refine ⟨π, _, ⟨code γ, rfl⟩, ?_⟩
    show ((P.hom π * rep (code γ) : RelIso E E) : RelIso E E ⧸ U) = (γ : RelIso E E ⧸ U)
    refine QuotientGroup.eq.mpr (hZ _ fun z hz => ?_)
    show (P.hom π * rep (code γ)).symm (γ z) = z
    rw [hπ z hz]
    exact RelIso.symm_apply_apply (P.hom π * rep (code γ)) z
end PureAction
namespace PureAction
variable {V : Type} {E : V → V → Prop}
theorem finite_supported (P : PureAction V E) (N : Finset ℕ) : {x | P.msupp x ⊆ N}.Finite := by
  classical
  obtain ⟨R, hR, h⟩ := P.orbits
  have : Finite R := hR
  choose p r hr hx using h
  obtain ⟨b, hb⟩ : ∃ b, ∀ x ∈ R, ∀ a ∈ P.msupp x, a < b := by
    let F : Finset ℕ := hR.toFinset.biUnion P.msupp
    exact ⟨F.sup id + 1, fun x hx a ha => Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨x, hR.mem_toFinset.mpr hx, ha⟩))⟩
  let code : {x | P.msupp x ⊆ N} → R × (Fin b → Option N) := fun x =>
    (⟨r x, hr _⟩, fun a => if h : p x.1 a ∈ N then some ⟨p x.1 a, h⟩ else none)
  have hc : Function.Injective code := by
    intro x y hxy
    have h1 : r x.1 = r y.1 := congrArg (fun z => (Prod.fst z).1) hxy
    have h2 : ∀ a ∈ P.msupp (r x.1), p x.1 a = p y.1 a := by
      intro a ha
      have m1 : p x.1 a ∈ N := x.2 (by
        rw [← hx x.1, P.msupp_act]; rw [hx x.1]; exact Finset.mem_image_of_mem _ ha)
      have h3 := congrFun (congrArg Prod.snd hxy) ⟨a, hb _ (hr _) a ha⟩
      simp only [code, dif_pos m1] at h3
      split_ifs at h3 with m2
      exact congrArg Subtype.val (Option.some.inj h3)
    refine Subtype.ext ?_
    rw [← hx x.1, ← hx y.1, ← h1]
    exact (P.msupp_supports _).congr h2
  exact Finite.of_injective code hc
def Alg (Y Q : Subgroup (RelIso E E)) : Prop := Q.relIndex Y ≠ 0
theorem Alg.trans {Y Q W : Subgroup (RelIso E E)} (h : Alg Y Q) (h' : Alg Q W) : Alg Y W :=
  Subgroup.relIndex_ne_zero_trans h' h
theorem Alg.of_le {Y Q : Subgroup (RelIso E E)} (h : Y ≤ Q) : Alg Y Q := by
  rw [Alg, Subgroup.relIndex_eq_one.mpr h]; exact one_ne_zero
theorem Alg.inf {Y Q W : Subgroup (RelIso E E)} (h : Alg Y Q) (h' : Alg Y W) : Alg Y (Q ⊓ W) :=
  Subgroup.relIndex_inf_ne_zero h h'
def cj (γ : RelIso E E) (Q : Subgroup (RelIso E E)) : Subgroup (RelIso E E) := Q.map (MulAut.conj γ).toMonoidHom
theorem mem_cj {γ g : RelIso E E} {Q : Subgroup (RelIso E E)} : g ∈ cj γ Q ↔ γ⁻¹ * g * γ ∈ Q := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have : γ⁻¹ * (MulAut.conj γ).toMonoidHom q * γ = q := by
      show γ⁻¹ * (γ * q * γ⁻¹) * γ = q
      group
    rw [this]; exact hq
  · intro h
    refine ⟨_, h, ?_⟩
    show γ * (γ⁻¹ * g * γ) * γ⁻¹ = g
    group
theorem Alg.cj {Y Q : Subgroup (RelIso E E)} (h : Alg Y Q) (γ : RelIso E E) : Alg (cj γ Y) (PureAction.cj γ Q) := by
  unfold Alg PureAction.cj
  rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj γ).injective]
  exact h
theorem cj_mul (δ γ : RelIso E E) (Q : Subgroup (RelIso E E)) : cj δ (cj γ Q) = cj (δ * γ) Q := by
  ext g
  rw [mem_cj, mem_cj, mem_cj]
  simp only [mul_inv_rev, mul_assoc]
theorem cj_one (Q : Subgroup (RelIso E E)) : cj 1 Q = Q := by
  ext g
  rw [mem_cj]
  simp
theorem alg_cj_iff {Y Q : Subgroup (RelIso E E)} (γ : RelIso E E) : Alg (cj γ Y) (cj γ Q) ↔ Alg Y Q := by
  refine ⟨fun h => ?_, fun h => h.cj γ⟩
  have := h.cj γ⁻¹
  rwa [cj_mul, cj_mul, inv_mul_cancel, cj_one, cj_one] at this
theorem cj_self {γ : RelIso E E} {Q : Subgroup (RelIso E E)} (h : γ ∈ Q) : cj γ Q = Q := by
  ext g
  rw [mem_cj]
  constructor
  · intro hg
    have := Q.mul_mem (Q.mul_mem h hg) (Q.inv_mem h)
    rwa [show γ * (γ⁻¹ * g * γ) * γ⁻¹ = g by group] at this
  · intro hg
    exact Q.mul_mem (Q.mul_mem (Q.inv_mem h) hg) h
theorem Opn.cj {Q : Subgroup (RelIso E E)} (h : Opn Q) (γ : RelIso E E) : Opn (cj γ Q) := by
  classical
  obtain ⟨Z, hZ⟩ := h
  refine ⟨Z.image γ, fun g hg => mem_cj.mpr (hZ _ fun z hz => ?_)⟩
  show γ.symm (g (γ z)) = z
  rw [hg _ (Finset.mem_image_of_mem _ hz), RelIso.symm_apply_apply]
theorem alg_iff_orbit {Y Q : Subgroup (RelIso E E)} :
    Alg Y Q ↔ (MulAction.orbit Y ((1 : RelIso E E) : RelIso E E ⧸ Q)).Finite := by
  have h : MulAction.stabilizer Y ((1 : RelIso E E) : RelIso E E ⧸ Q) = Q.subgroupOf Y := by
    ext y
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
    show ((y.1 * 1 : RelIso E E) : RelIso E E ⧸ Q) = _ ↔ _
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  have h1 : Q.relIndex Y = (MulAction.orbit Y ((1 : RelIso E E) : RelIso E E ⧸ Q)).ncard := by
    rw [← MulAction.index_stabilizer, h]; rfl
  rw [Alg, h1]
  constructor
  · intro h2
    exact Set.finite_of_ncard_ne_zero h2
  · intro h2
    exact (Set.ncard_pos h2).mpr (MulAction.nonempty_orbit _) |>.ne'
variable (P : PureAction V E)
def SB (F : Finset ℕ) (Q : Subgroup (RelIso E E)) : Prop := ∀ π : Equiv.Perm ℕ, (∀ a ∈ F, π a = a) → P.hom π ∈ Q
theorem supports_mk {Q : Subgroup (RelIso E E)} (hQ : Opn Q) (F : Finset ℕ) (γ : RelIso E E) :
    (P.coset hQ).Supports F (γ : RelIso E E ⧸ Q) ↔ P.SB F (cj γ Q) := by
  refine forall_congr' fun π => imp_congr_right fun _ => ?_
  rw [mem_cj]
  show ((P.hom π * γ : RelIso E E) : RelIso E E ⧸ Q) = _ ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]
open Classical in
noncomputable def ls (Q : Subgroup (RelIso E E)) : Finset ℕ :=
  if h : Opn Q then (P.coset h).msupp ((1 : RelIso E E) : RelIso E E ⧸ Q) else ∅
theorem ls_supports {Q : Subgroup (RelIso E E)} (hQ : Opn Q) : P.SB (P.ls Q) Q := by
  have h := (P.supports_mk hQ _ 1).mp ((P.coset hQ).msupp_supports _)
  rw [cj_one] at h
  rw [ls, dif_pos hQ]
  exact h
theorem ls_subset {Q : Subgroup (RelIso E E)} (hQ : Opn Q) {F : Finset ℕ} (h : P.SB F Q) : P.ls Q ⊆ F := by
  rw [ls, dif_pos hQ]
  exact (P.coset hQ).msupp_subset ((P.supports_mk hQ F 1).mpr (by rwa [cj_one]))
theorem ls_cj {Q : Subgroup (RelIso E E)} (hQ : Opn Q) (γ : RelIso E E) :
    P.ls (cj γ Q) = (P.coset hQ).msupp (γ : RelIso E E ⧸ Q) :=
  (P.ls_subset (hQ.cj γ) ((P.supports_mk hQ _ γ).mp ((P.coset hQ).msupp_supports _))).antisymm
    ((P.coset hQ).msupp_subset ((P.supports_mk hQ _ γ).mpr (P.ls_supports (hQ.cj γ))))
theorem ls_subset_of_alg {Y Q : Subgroup (RelIso E E)} (hQ : Opn Q) {F : Finset ℕ} (hY : P.SB F Y) (h : Alg Y Q) :
    P.ls Q ⊆ F := by
  by_contra hF
  rw [ls, dif_pos hQ] at hF
  refine (P.coset hQ).infinite_orbit hF ((alg_iff_orbit.mp h).subset ?_)
  rintro _ ⟨π, hπ, rfl⟩
  exact ⟨⟨P.hom π, hY π hπ⟩, rfl⟩
theorem exists_conj_not_subset {Y Q : Subgroup (RelIso E E)} (hQ : Opn Q) (h : ¬ Alg Y Q) (N : Finset ℕ) :
    ∃ γ ∈ Y, ¬ P.ls (cj γ Q) ⊆ N := by
  by_contra hc
  push Not at hc
  refine h (alg_iff_orbit.mpr (((P.coset hQ).finite_supported N).subset ?_))
  rintro _ ⟨y, rfl⟩
  have h1 := hc y.1 y.2
  rw [P.ls_cj hQ] at h1
  show (P.coset hQ).msupp ((y.1 * 1 : RelIso E E) : RelIso E E ⧸ Q) ⊆ N
  rwa [mul_one]
def Chain : ℕ → Subgroup (RelIso E E) → Subgroup (RelIso E E) → Prop
  | 0, _, _ => True
  | n + 1, Q, W => ∃ Q', Opn Q' ∧ Alg Q' Q ∧ ¬ Alg Q Q' ∧ Alg W Q' ∧ Chain n Q' W
theorem Chain.start {n : ℕ} {Q R W : Subgroup (RelIso E E)} (h : Chain n Q W) (h1 : Alg Q R) (h2 : Alg R Q) :
    Chain n R W := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨Q', o, a, b, c, d⟩ := h
    exact ⟨Q', o, a.trans h1, fun h => b (h1.trans h), c, d⟩
theorem Chain.cj {n : ℕ} {Q W : Subgroup (RelIso E E)} (h : Chain n Q W) (γ : RelIso E E) :
    Chain n (PureAction.cj γ Q) (PureAction.cj γ W) := by
  induction n generalizing Q with
  | zero => trivial
  | succ n ih =>
    obtain ⟨Q', o, a, b, c, d⟩ := h
    exact ⟨_, o.cj γ, a.cj γ, fun h => b ((alg_cj_iff γ).mp h), c.cj γ, ih d⟩
theorem chain_bound (n : ℕ) : ∀ (Q W : Subgroup (RelIso E E)), Opn Q → Opn W → Alg W Q → Chain n Q W →
    ∀ F, P.SB F Q → ∃ γ ∈ Q, n ≤ (P.ls (cj γ W) \ F).card := by
  classical
  induction n with
  | zero => exact fun Q _ _ _ _ _ _ _ => ⟨1, Q.one_mem, Nat.zero_le _⟩
  | succ n ih =>
    rintro Q W hQ hW hWQ ⟨Q', o, a, b, c, d⟩ F hF
    obtain ⟨γ, hγ, hn⟩ := P.exists_conj_not_subset o b F
    obtain ⟨x, hx, hxF⟩ := Finset.not_subset.mp hn
    have o' := o.cj γ
    have a' : Alg (cj γ Q') Q := by have := a.cj γ; rwa [cj_self hγ] at this
    have m1 : Alg (cj γ Q') (Q ⊓ cj γ Q') := a'.inf (Alg.of_le le_rfl)
    have hs : P.SB (F ∪ P.ls (cj γ Q')) (Q ⊓ cj γ Q') := fun π hπ =>
      ⟨hF π fun a ha => hπ a (Finset.mem_union_left _ ha),
        P.ls_supports o' π fun a ha => hπ a (Finset.mem_union_right _ ha)⟩
    have c' := c.cj γ
    obtain ⟨δ, hδ, hc⟩ := ih (Q ⊓ cj γ Q') (cj γ W) (hQ.inf o') (hW.cj γ) (c'.trans m1)
      ((d.cj γ).start m1 (Alg.of_le inf_le_right)) _ hs
    refine ⟨δ * γ, Q.mul_mem hδ.1 hγ, ?_⟩
    rw [← cj_mul]
    have c2 : Alg (cj δ (cj γ W)) (cj γ Q') := by have := c'.cj δ; rwa [cj_self hδ.2] at this
    have hsub : P.ls (cj γ Q') ⊆ P.ls (cj δ (cj γ W)) :=
      P.ls_subset_of_alg o' (P.ls_supports ((hW.cj γ).cj δ)) c2
    refine Nat.succ_le_of_lt (hc.trans_lt (Finset.card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩))
    · have := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_union_left _ h)⟩
    · exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hsub hx, hxF⟩))).2 (Finset.mem_union_right _ hx)
end PureAction
namespace PureAction
variable {V : Type} {E : V → V → Prop}
def Mini (Y B : Subgroup (RelIso E E)) : Prop :=
  ¬ Alg Y B ∧ ∀ C, Opn C → Alg (Y ⊓ B) C → ¬ Alg Y C → Alg (Y ⊓ C) B
variable (P : PureAction V E)
include P in
theorem exists_chain_bound {W : Subgroup (RelIso E E)} (hW : Opn W) :
    ∃ N, ∀ n Q, Opn Q → Alg W Q → Chain n Q W → n ≤ N := by
  classical
  obtain ⟨d, hd⟩ := (P.coset hW).exists_card_bound
  refine ⟨d, fun n Q hQ hWQ h => ?_⟩
  obtain ⟨γ, -, hγ⟩ := P.chain_bound n Q W hQ hW hWQ h _ (P.ls_supports hQ)
  refine hγ.trans ((Finset.card_le_card Finset.sdiff_subset).trans ?_)
  rw [P.ls_cj hW]
  exact hd _
include P in
theorem exists_mini {Y X : Subgroup (RelIso E E)} (hY : Opn Y) (hX : Opn X) (h : ¬ Alg Y X) :
    ∃ B, Opn B ∧ Alg (Y ⊓ X) B ∧ Mini Y B := by
  by_contra hc
  push Not at hc
  obtain ⟨N, hN⟩ := P.exists_chain_bound (hY.inf hX)
  have key : ∀ n, ∃ B, Opn B ∧ Alg (Y ⊓ X) B ∧ ¬ Alg Y B ∧ Chain n (Y ⊓ B) (Y ⊓ X) := by
    intro n
    induction n with
    | zero => exact ⟨X, hX, Alg.of_le inf_le_right, h, trivial⟩
    | succ n ih =>
      obtain ⟨B, oB, aB, nB, cB⟩ := ih
      have h1 := hc B oB aB
      unfold Mini at h1
      push Not at h1
      obtain ⟨C, oC, aC, nC, h2⟩ := h1 nB
      have aYB : Alg (Y ⊓ X) (Y ⊓ B) := (Alg.of_le inf_le_left).inf aB
      exact ⟨C, oC, aYB.trans aC, nC, Y ⊓ B, hY.inf oB, (Alg.of_le inf_le_left).inf aC,
        fun h3 => h2 (h3.trans (Alg.of_le inf_le_right)), aYB, cB⟩
  obtain ⟨B, oB, aB, -, cB⟩ := key (N + 1)
  exact absurd (hN _ _ (hY.inf oB) ((Alg.of_le inf_le_left).inf aB) cB) (by omega)
theorem finite_orbits_fix (F : Finset ℕ) : ∃ (C : Type) (_ : Finite C) (code : V → C),
    ∀ x y, code x = code y → ∃ π : Equiv.Perm ℕ, (∀ a ∈ F, π a = a) ∧ P.act π x = y := by
  classical
  obtain ⟨R, hR, h⟩ := P.orbits
  choose p r hr hx using h
  have : Finite R := hR
  obtain ⟨b, hb⟩ : ∃ b, ∀ x ∈ R, ∀ a ∈ P.msupp x, a < b := by
    let F : Finset ℕ := hR.toFinset.biUnion P.msupp
    exact ⟨F.sup id + 1, fun x hx a ha => Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨x, hR.mem_toFinset.mpr hx, ha⟩))⟩
  let v : V → Fin b ⊕ F → ℕ := fun x => Sum.elim (fun a => p x a) (fun a => a)
  refine ⟨R × (Fin b ⊕ F → Fin b ⊕ F → Prop), inferInstance,
    fun x => (⟨r x, hr _⟩, fun i j => v x i = v x j), fun x y hxy => ?_⟩
  have h1 : r x = r y := congrArg (fun z => (Prod.fst z).1) hxy
  obtain ⟨π, hπ⟩ := perm_of_same_kernel' (v x) (v y) fun i j =>
    iff_of_eq (congrFun (congrFun (congrArg Prod.snd hxy) i) j)
  refine ⟨π, fun a ha => hπ (.inr ⟨a, ha⟩), ?_⟩
  rw [← hx y, ← hx x, ← P.act_mul, ← h1]
  exact (P.msupp_supports _).congr fun a ha => hπ (.inl ⟨a, hb _ (hr _) a ha⟩)
def Full (Y B : Subgroup (RelIso E E)) : Prop :=
  ∀ Y', Opn Y' → Y' ≤ Y → Alg Y Y' → ∀ y ∈ Y, ∃ y' ∈ Y', y⁻¹ * y' ∈ B
include P in
theorem exists_full {Y B : Subgroup (RelIso E E)} (hY : Opn Y) (hB : Opn B) :
    ∃ Y₁, Opn Y₁ ∧ Y₁ ≤ Y ∧ Alg Y Y₁ ∧ Full Y₁ B := by
  classical
  obtain ⟨C, _, code, hcode⟩ := (P.coset hB).finite_orbits_fix (P.ls Y)
  let im : Subgroup (RelIso E E) → Set C := fun U => (fun u : RelIso E E => code (u : RelIso E E ⧸ B)) '' U
  let S : Set (Set C) := {T | ∃ U, Opn U ∧ U ≤ Y ∧ Alg Y U ∧ im U = T}
  obtain ⟨T, ⟨U, oU, hU, aU, rfl⟩, hmin⟩ :=
    (Set.toFinite S).exists_minimal ⟨im Y, Y, hY, le_rfl, Alg.of_le le_rfl, rfl⟩
  refine ⟨U, oU, hU, aU, fun Y' oY' hY' aY' y hy => ?_⟩
  have h1 : im U ⊆ im Y' := hmin ⟨Y', oY', hY'.trans hU, aU.trans aY', rfl⟩ (Set.image_mono hY')
  obtain ⟨y', hy', h2⟩ := h1 ⟨y, hy, rfl⟩
  obtain ⟨π, hπ, h3⟩ := hcode _ _ h2
  have h4 : P.hom π ∈ Y' := P.ls_supports oY' π fun a ha =>
    hπ a (P.ls_subset_of_alg oY' (P.ls_supports hY) (aU.trans aY') ha)
  exact ⟨P.hom π * y', Y'.mul_mem h4 hy', QuotientGroup.eq.mp h3.symm⟩
end PureAction
namespace PureAction
open scoped Pointwise
variable {V : Type} {E : V → V → Prop}
def Dfb {B : Subgroup (RelIso E E)} (S : Set (RelIso E E ⧸ B)) : Prop := Opn (MulAction.stabilizer (RelIso E E) S)
theorem Dfb.of_le {B C : Subgroup (RelIso E E)} {S : Set (RelIso E E ⧸ B)} (h : Opn C) (hS : ∀ g ∈ C, g • S = S) :
    Dfb S := h.mono fun g hg => MulAction.mem_stabilizer_iff.mpr (hS g hg)
theorem Dfb.inter {B : Subgroup (RelIso E E)} {S T : Set (RelIso E E ⧸ B)} (h : Dfb S) (h' : Dfb T) : Dfb (S ∩ T) :=
  Dfb.of_le (h.inf h') fun g hg => by
    rw [Set.smul_set_inter, MulAction.mem_stabilizer_iff.mp hg.1, MulAction.mem_stabilizer_iff.mp hg.2]
theorem Dfb.diff {B : Subgroup (RelIso E E)} {S T : Set (RelIso E E ⧸ B)} (h : Dfb S) (h' : Dfb T) : Dfb (S \ T) :=
  Dfb.of_le (h.inf h') fun g hg => by
    rw [Set.smul_set_sdiff, MulAction.mem_stabilizer_iff.mp hg.1, MulAction.mem_stabilizer_iff.mp hg.2]
theorem stabilizer_smul_set {B : Subgroup (RelIso E E)} (γ : RelIso E E) (S : Set (RelIso E E ⧸ B)) :
    MulAction.stabilizer (RelIso E E) (γ • S) = cj γ (MulAction.stabilizer (RelIso E E) S) :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj γ S
theorem stabilizer_smul_point {B : Subgroup (RelIso E E)} (γ : RelIso E E) (c : RelIso E E ⧸ B) :
    MulAction.stabilizer (RelIso E E) (γ • c) = cj γ (MulAction.stabilizer (RelIso E E) c) :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj γ c
theorem Dfb.smul {B : Subgroup (RelIso E E)} {S : Set (RelIso E E ⧸ B)} (h : Dfb S) (γ : RelIso E E) : Dfb (γ • S) := by
  unfold Dfb
  rw [stabilizer_smul_set]
  exact Opn.cj h γ
def SM {B : Subgroup (RelIso E E)} (S : Set (RelIso E E ⧸ B)) : Prop :=
  Dfb S ∧ S.Infinite ∧ ∀ T ⊆ S, Dfb T → T.Finite ∨ (S \ T).Finite
theorem SM.smul {B : Subgroup (RelIso E E)} {S : Set (RelIso E E ⧸ B)} (h : SM S) (γ : RelIso E E) : SM (γ • S) := by
  refine ⟨h.1.smul γ, h.2.1.smul_set, fun T hT hT' => ?_⟩
  have h1 : γ⁻¹ • T ⊆ S := by
    rw [Set.smul_set_subset_iff_subset_inv_smul_set, inv_inv]; exact hT
  have h2 : ∀ U : Set (RelIso E E ⧸ B), (γ⁻¹ • U).Finite → U.Finite := fun U hU => by
    have := hU.smul_set (a := γ); rwa [smul_inv_smul] at this
  refine (h.2.2 _ h1 (hT'.smul _)).imp (h2 _) fun h3 => h2 _ ?_
  rwa [Set.smul_set_sdiff, inv_smul_smul]
variable (P : PureAction V E)
theorem dfb_support {B : Subgroup (RelIso E E)} {S : Set (RelIso E E ⧸ B)} (h : Dfb S) {π : Equiv.Perm ℕ}
    (hπ : ∀ a ∈ P.ls (MulAction.stabilizer (RelIso E E) S), π a = a) {x : RelIso E E ⧸ B} (hx : x ∈ S) :
    P.hom π • x ∈ S := by
  have h1 := MulAction.mem_stabilizer_iff.mp (P.ls_supports h π hπ)
  rw [← h1]
  exact Set.smul_mem_smul_set hx
include P in
theorem exists_sm {B : Subgroup (RelIso E E)} (hB : Opn B) {S : Set (RelIso E E ⧸ B)} (hS : Dfb S) (hi : S.Infinite) :
    ∃ T ⊆ S, SM T := by
  classical
  by_contra hno
  push Not at hno
  let W := P.coset hB
  let good : ℕ → Prop := fun d => ∃ T ⊆ S, Dfb T ∧ T.Infinite ∧ ∃ N : Finset ℕ, ∀ c ∈ T, (W.msupp c \ N).card ≤ d
  have hg : ∃ d, good d := by
    obtain ⟨d, hd⟩ := W.exists_card_bound
    exact ⟨d, S, le_rfl, hS, hi, ∅, fun c _ => (Finset.card_le_card Finset.sdiff_subset).trans (hd c)⟩
  obtain ⟨T, hTS, dT, iT, N, hN⟩ := Nat.find_spec hg
  have hmin : ∀ d < Nat.find hg, ¬ good d := fun d hd => Nat.find_min hg hd
  set d := Nat.find hg
  obtain ⟨C, _, code, hcode⟩ := W.finite_orbits_fix N
  have split : ∀ n, ∀ U ⊆ S, Dfb U → U.Infinite → ∃ f : Fin n → Set (RelIso E E ⧸ B),
      (∀ i, f i ⊆ U ∧ Dfb (f i) ∧ (f i).Infinite) ∧ ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
    intro n
    induction n with
    | zero => exact fun U _ _ _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      intro U hU dU iU
      have h1 : ∃ T ⊆ U, Dfb T ∧ T.Infinite ∧ (U \ T).Infinite := by
        by_contra hc
        push Not at hc
        refine hno U hU ⟨dU, iU, fun T hT dT => ?_⟩
        by_cases hf : T.Finite
        · exact .inl hf
        · exact .inr (hc T hT dT hf)
      obtain ⟨T, hT, dT, iT, iD⟩ := h1
      obtain ⟨f, hf, hd⟩ := ih T (hT.trans hU) dT iT
      refine ⟨Fin.cons (U \ T) f, fun i => ?_, fun i j => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨Set.sdiff_subset, dU.diff dT, iD⟩
        · exact ⟨(hf i).1.trans hT, (hf i).2⟩
      · refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
        · refine Fin.cases (fun h => absurd rfl h) (fun j _ => ?_) j
          exact Set.disjoint_left.mpr fun x hx hx' => hx.2 ((hf j).1 hx')
        · refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
          · exact Set.disjoint_left.mpr fun x hx' hx => hx.2 ((hf i).1 hx')
          · exact hd i j fun h' => h (congrArg _ h')
  obtain ⟨f, hf, hd⟩ := split (Nat.card C + 1) T hTS dT iT
  let N' : Finset ℕ := N ∪ Finset.univ.biUnion fun i => P.ls (MulAction.stabilizer (RelIso E E) (f i))
  have h1 : ∀ i, ∃ c ∈ f i, d ≤ (W.msupp c \ N').card := by
    intro i
    by_contra hc
    push Not at hc
    obtain ⟨c, hci⟩ := (hf i).2.2.nonempty
    have h2 := hc c hci
    exact hmin (d - 1) (by omega) ⟨f i, (hf i).1.trans hTS, (hf i).2.1, (hf i).2.2, N', fun c hc' => by
      have := hc c hc'; omega⟩
  choose c hc hcard using h1
  have h3 : ∀ i, ∀ a ∈ W.msupp (c i), a ∈ N' → a ∈ N := by
    intro i a ha haN
    by_contra hn
    have h4 : W.msupp (c i) \ N' ⊂ W.msupp (c i) \ N := by
      refine ⟨Finset.sdiff_subset_sdiff le_rfl Finset.subset_union_left, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨ha, hn⟩))).2 haN
    have := Finset.card_lt_card h4
    have := hN (c i) ((hf i).1 (hc i))
    have := hcard i
    omega
  obtain ⟨i, j, hij, hcij⟩ : ∃ i j, i ≠ j ∧ code (c i) = code (c j) := by
    by_contra hcon
    push Not at hcon
    have := Nat.card_le_card_of_injective (fun i => code (c i)) fun i j h => by
      by_contra hn; exact hcon i j hn h
    rw [Nat.card_fin] at this
    omega
  obtain ⟨π, hπ, hπc⟩ := hcode _ _ hcij
  have h5 : ∀ a ∈ W.msupp (c i), π a ∈ W.msupp (c j) := fun a ha => by
    rw [← hπc, W.msupp_act]; exact Finset.mem_image_of_mem _ ha
  obtain ⟨ρ, hρ⟩ := perm_of_same_kernel' (Sum.elim (fun a : W.msupp (c i) => a.1) (fun a : N' => a.1))
    (Sum.elim (fun a : W.msupp (c i) => π a.1) (fun a : N' => a.1)) (by
      have key : ∀ (a : W.msupp (c i)) (b : N'), a.1 = b.1 ↔ π a.1 = b.1 := by
        intro a b
        constructor
        · intro h
          rw [hπ _ (h3 i _ a.2 (h ▸ b.2)), h]
        · intro h
          have h6 := h3 j _ (h ▸ h5 _ a.2) b.2
          exact π.injective (h.trans (hπ _ h6).symm)
      rintro (a | a) (b | b)
      · exact π.injective.eq_iff.symm
      · exact key a b
      · exact eq_comm.trans ((key b a).trans eq_comm)
      · exact Iff.rfl)
  have h6 : W.act ρ (c i) = c j := by
    rw [← hπc]
    exact (W.msupp_supports _).congr fun a ha => hρ (.inl ⟨a, ha⟩)
  have h7 : c j ∈ f i := by
    rw [← h6]
    exact P.dfb_support (hf i).2.1 (fun a ha => hρ (.inr ⟨a, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)⟩)) (hc i)
  exact Set.disjoint_left.mp (hd i j hij) h7 (hc j)
end PureAction
theorem exists_center {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} [Nonempty ι] (o : ι → H) (R : ℝ) (hR : ∀ i, ‖o i‖ ≤ R) :
    ∃ (c : H) (r : ℝ), (∀ i, ‖c - o i‖ ≤ r) ∧ ∀ c', (∀ i, ‖c' - o i‖ ≤ r) → c' = c := by
  classical
  let A : Set ℝ := {r | 0 ≤ r ∧ ∃ c : H, ∀ i, ‖c - o i‖ ≤ r}
  have hA0 : A.Nonempty :=
    ⟨max R 0, le_max_right _ _, 0, fun i => by simpa using Or.inl (hR i)⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = sInf A := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ le_csInf hA0 fun r h => h.1
  have hle : ∀ r ∈ A, ρ ≤ r := fun r hr => hρ ▸ csInf_le ⟨0, fun r h => h.1⟩ hr
  have key : ∀ ε : ℝ, ∀ c c' : H, (∀ i, ‖c - o i‖ ≤ ρ + ε) → (∀ i, ‖c' - o i‖ ≤ ρ + ε) →
      ‖c - c'‖ ^ 2 ≤ 4 * ((ρ + ε) ^ 2 - ρ ^ 2) := by
    intro ε c c' hc hc'
    by_contra hlt
    rw [not_le] at hlt
    have hm : ∀ i, ‖(2⁻¹ : ℝ) • (c + c') - o i‖ ^ 2 ≤ (ρ + ε) ^ 2 - ‖c - c'‖ ^ 2 / 4 := by
      intro i
      have h1 := parallelogram_law_with_norm ℝ (c - o i) (c' - o i)
      have h2 : (c - o i) + (c' - o i) = (2 : ℝ) • ((2⁻¹ : ℝ) • (c + c') - o i) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul, two_smul]; abel
      have h3 : (c - o i) - (c' - o i) = c - c' := by abel
      have h4 : ‖(2 : ℝ)‖ = 2 := by norm_num
      rw [h2, h3, norm_smul, h4] at h1
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
      have a2 := pow_le_pow_left₀ (norm_nonneg _) (hc' i) 2
      nlinarith
    have hq0 : 0 ≤ (ρ + ε) ^ 2 - ‖c - c'‖ ^ 2 / 4 := (sq_nonneg _).trans (hm (Classical.arbitrary ι))
    have h5 := hle _ ⟨Real.sqrt_nonneg ((ρ + ε) ^ 2 - ‖c - c'‖ ^ 2 / 4), _, fun i => Real.le_sqrt_of_sq_le (hm i)⟩
    have h6 := pow_le_pow_left₀ hρ0 h5 2
    rw [Real.sq_sqrt hq0] at h6
    linarith
  have hex : ∀ n : ℕ, ∃ c : H, ∀ i, ‖c - o i‖ ≤ ρ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨_, c, hc⟩, hr⟩ := exists_lt_of_csInf_lt hA0 (show sInf A < ρ + 1 / ((n : ℝ) + 1) by linarith)
    exact ⟨c, fun i => (hc i).trans hr.le⟩
  choose u hu using hex
  have hcau : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    have hpos : (0 : ℝ) < 4 * (2 * ρ + 1) := by linarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ ^ 2 / (4 * (2 * ρ + 1)) from div_pos (pow_pos hδ 2) hpos)
    refine ⟨n, fun k hk => ?_⟩
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hp1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn0]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hkn : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hn0 (by have : (n : ℝ) ≤ k := Nat.cast_le.mpr hk
                                       linarith)
    have h1 := key (1 / ((n : ℝ) + 1)) (u k) (u n) (fun i => (hu k i).trans (by linarith)) (hu n)
    have h3 : 1 / ((n : ℝ) + 1) * (4 * (2 * ρ + 1)) < δ ^ 2 := (lt_div_iff₀ hpos).mp hn
    have h2 : ‖u k - u n‖ ^ 2 < δ ^ 2 := by
      refine lt_of_le_of_lt h1 (lt_of_le_of_lt ?_ h3)
      nlinarith [mul_le_mul_of_nonneg_left hp1 hp.le]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le h2
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcau
  have hcρ : ∀ i, ‖c - o i‖ ≤ ρ := by
    intro i
    have h1 : Filter.Tendsto (fun n => ‖u n - o i‖) Filter.atTop (nhds ‖c - o i‖) := (hc.sub_const _).norm
    have h2 : Filter.Tendsto (fun n : ℕ => ρ + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (ρ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using le_of_tendsto_of_tendsto' h1 h2 fun n => hu n i
  refine ⟨c, ρ, hcρ, fun c' hc' => ?_⟩
  have h := key 0 c' c (by simpa using hc') (by simpa using hcρ)
  have h0 : ‖c' - c‖ ^ 2 ≤ 0 := by simpa using h
  have h1 : ‖c' - c‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h1)
theorem l2_summable {X : Type*} (f : lp (fun _ : X => ℝ) 2) : Summable fun x => (f x) ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp f)
  simpa using h
theorem l2_norm_sq {X : Type*} (f : lp (fun _ : X => ℝ) 2) : ‖f‖ ^ 2 = ∑' x, (f x) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa using h
theorem memℓ2_of_summable {X : Type*} {f : X → ℝ} (h : Summable fun x => (f x) ^ 2) :
    Memℓp (E := fun _ : X => ℝ) f 2 := by
  refine (memℓp_gen_iff (p := 2) (by norm_num)).mpr ?_
  simpa using h
theorem exists_invariant_set {G X : Type*} [Group G] [MulAction G X] (S : Set X) (L : ℕ)
    (h : ∀ g : G, (symmDiff ((g • ·) '' S) S).Finite ∧ (symmDiff ((g • ·) '' S) S).ncard ≤ L) :
    ∃ T : Set X, (∀ g : G, (g • ·) '' T = T) ∧ (symmDiff T S).Finite := by
  classical
  have him : ∀ (U : Set X) (g : G) (x : X), x ∈ (g • ·) '' U ↔ g⁻¹ • x ∈ U := by
    intro U g x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨g⁻¹ • x, hx, by simp⟩
  let χ : X → ℝ := fun x => if x ∈ S then 1 else 0
  let d : G → X → ℝ := fun g x => χ (g⁻¹ • x) - χ x
  have hd0 : ∀ g x, x ∉ symmDiff ((g • ·) '' S) S → d g x = 0 := by
    intro g x hx
    have h1 : g⁻¹ • x ∈ S ↔ x ∈ S := by
      rw [Set.mem_symmDiff, him] at hx; tauto
    simp only [d, χ, h1, sub_self]
  have hd1 : ∀ g x, (d g x) ^ 2 ≤ 1 := by
    intro g x
    simp only [d, χ]
    split_ifs <;> norm_num
  have hdS : ∀ g, Summable fun x => (d g x) ^ 2 := fun g =>
    summable_of_ne_finset_zero (s := (h g).1.toFinset) fun x hx => by
      rw [hd0 g x (by simpa using hx)]; norm_num
  let o : G → lp (fun _ : X => ℝ) 2 := fun g => ⟨d g, memℓ2_of_summable (hdS g)⟩
  have ho : ∀ g x, o g x = d g x := fun g x => rfl
  have hbound : ∀ g, ‖o g‖ ≤ Real.sqrt L := by
    intro g
    refine Real.le_sqrt_of_sq_le ?_
    rw [l2_norm_sq, tsum_eq_sum (s := (h g).1.toFinset) fun x hx => by
      rw [ho, hd0 g x (by simpa using hx)]; norm_num]
    calc ∑ x ∈ (h g).1.toFinset, (o g x) ^ 2 ≤ ∑ x ∈ (h g).1.toFinset, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => hd1 g x
      _ = ((symmDiff ((g • ·) '' S) S).ncard : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (h g).1).symm
      _ ≤ L := Nat.cast_le.mpr (h g).2
  obtain ⟨c, r, hc, huniq⟩ := exists_center o _ hbound
  have hfix : ∀ (g : G) (x : X), c (g⁻¹ • x) + d g x = c x := by
    intro g x
    have hs : Summable fun x => (c (g⁻¹ • x)) ^ 2 :=
      (l2_summable c).comp_injective (MulAction.injective g⁻¹)
    let c1 : lp (fun _ : X => ℝ) 2 := ⟨fun x => c (g⁻¹ • x), memℓ2_of_summable hs⟩
    have hc1 : ∀ k, ‖(c1 + o g) - o k‖ = ‖c - o (g⁻¹ * k)‖ := by
      intro k
      have h2 : ‖(c1 + o g) - o k‖ ^ 2 = ‖c - o (g⁻¹ * k)‖ ^ 2 := by
        rw [l2_norm_sq, l2_norm_sq, ← (MulAction.toPerm g⁻¹).tsum_eq fun x => ((c - o (g⁻¹ * k)) x) ^ 2]
        refine tsum_congr fun y => ?_
        have e1 : ((c1 + o g) - o k) y = c (g⁻¹ • y) + d g y - d k y := rfl
        have e2 : (c - o (g⁻¹ * k)) ((MulAction.toPerm g⁻¹) y) = c (g⁻¹ • y) - d (g⁻¹ * k) (g⁻¹ • y) := rfl
        rw [e1, e2]
        have e3 : (g⁻¹ * k)⁻¹ • g⁻¹ • y = k⁻¹ • y := by
          rw [smul_smul]; congr 1; group
        simp only [d, e3]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
    have h3 := huniq (c1 + o g) fun k => (hc1 k).le.trans (hc _)
    exact congrArg (fun f : lp (fun _ : X => ℝ) 2 => f x) h3
  let f : X → ℝ := fun x => χ x + c x
  have hf : ∀ (g : G) (x : X), f (g⁻¹ • x) = f x := by
    intro g x
    have := hfix g x
    simp only [f, d] at this ⊢
    linarith
  refine ⟨{x | 1 / 2 < f x}, fun g => ?_, ?_⟩
  · ext x
    rw [him, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hf]
  · have h1 := (l2_summable c).tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
    refine (Filter.eventually_cofinite.mp h1).subset fun x hx => ?_
    rw [Set.mem_ofPred_eq, not_lt]
    rw [Set.mem_symmDiff, Set.mem_ofPred_eq] at hx
    by_cases hS : x ∈ S
    · have h2 : ¬ 1 / 2 < f x := by tauto
      have h3 : f x = 1 + c x := by simp only [f, χ, if_pos hS]
      rw [h3] at h2
      nlinarith
    · have h2 : 1 / 2 < f x := by tauto
      have h3 : f x = 0 + c x := by simp only [f, χ, if_neg hS]
      rw [h3] at h2
      nlinarith
namespace PureAction
open scoped Pointwise
variable {V : Type} {E : V → V → Prop}
def Canon {B : Subgroup (RelIso E E)} (S : Set (RelIso E E ⧸ B)) : Prop :=
  ∀ g : RelIso E E, (symmDiff (g • S) S).Finite → g • S = S
theorem Canon.smul {B : Subgroup (RelIso E E)} {S : Set (RelIso E E ⧸ B)} (h : Canon S) (γ : RelIso E E) :
    Canon (γ • S) := by
  intro g hg
  have h1 := hg.smul_set (a := γ⁻¹)
  rw [Set.smul_set_symmDiff, inv_smul_smul, smul_smul, smul_smul] at h1
  have h2 := congrArg (γ • ·) (h _ h1)
  simpa only [smul_smul, mul_assoc, mul_inv_cancel_left] using h2
def clStab {B : Subgroup (RelIso E E)} (S : Set (RelIso E E ⧸ B)) : Subgroup (RelIso E E) where
  carrier := {g | (symmDiff (g • S) S).Finite}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have h1 : (symmDiff ((a * b) • S) (a • S)).Finite := by
      rw [mul_smul, ← Set.smul_set_symmDiff]; exact Set.Finite.smul_set hb
    refine (h1.union ha).subset ?_
    exact symmDiff_triangle _ _ _
  inv_mem' {a} ha := by
    have h1 := Set.Finite.smul_set (a := a⁻¹) ha
    rw [Set.smul_set_symmDiff, inv_smul_smul, symmDiff_comm] at h1
    exact h1
variable (P : PureAction V E)
include P in
theorem exists_canon {B : Subgroup (RelIso E E)} (hB : Opn B) {S : Set (RelIso E E ⧸ B)} (hS : Dfb S) :
    ∃ T, Dfb T ∧ Canon T ∧ (symmDiff T S).Finite ∧ clStab S ≤ MulAction.stabilizer (RelIso E E) T := by
  classical
  obtain ⟨C, _, code, hcode⟩ := (P.coset hS).finite_orbits_fix (P.ls (MulAction.stabilizer (RelIso E E) S))
  have hinv : ∀ g h : RelIso E E, code g = code h → (symmDiff (g • S) S).ncard = (symmDiff (h • S) S).ncard := by
    intro g h hgh
    obtain ⟨π, hπ, h1⟩ := hcode _ _ hgh
    have h2 := MulAction.mem_stabilizer_iff.mp (P.ls_supports hS π hπ)
    have h3 : (P.hom π * g) • S = h • S := by
      have h4 := MulAction.mem_stabilizer_iff.mp (QuotientGroup.eq.mp h1)
      have h5 := congrArg ((P.hom π * g) • ·) h4
      simp only [smul_smul] at h5
      rw [← h5]
      exact congrArg (· • S) (mul_inv_cancel_left (P.hom π * g) h)
    have h6 : P.hom π • symmDiff (g • S) S = symmDiff (h • S) S := by
      rw [Set.smul_set_symmDiff, smul_smul, h3, h2]
    rw [← h6, Set.ncard_smul_set]
  obtain ⟨L, hL⟩ : ∃ L, ∀ g : RelIso E E, (symmDiff (g • S) S).ncard ≤ L := by
    let val : C → ℕ := fun c => if h : ∃ g : RelIso E E, code g = c then (symmDiff (h.choose • S) S).ncard else 0
    obtain ⟨L, hL⟩ := (Set.finite_range val).bddAbove
    refine ⟨L, fun g => ?_⟩
    have h1 : ∃ h : RelIso E E, code h = code g := ⟨g, rfl⟩
    have h2 : val (code g) = (symmDiff (g • S) S).ncard := by
      show dite _ _ _ = _
      rw [dif_pos h1]; exact hinv _ _ h1.choose_spec
    rw [← h2]; exact hL ⟨_, rfl⟩
  obtain ⟨T, hT, hTS⟩ := exists_invariant_set (G := clStab S) S L fun g => ⟨g.2, hL g.1⟩
  have hle : clStab S ≤ MulAction.stabilizer (RelIso E E) T := fun g hg =>
    MulAction.mem_stabilizer_iff.mpr (hT ⟨g, hg⟩)
  have hSc : MulAction.stabilizer (RelIso E E) S ≤ clStab S := fun g hg => by
    show (symmDiff (g • S) S).Finite
    rw [MulAction.mem_stabilizer_iff.mp hg, symmDiff_self]; exact Set.finite_empty
  refine ⟨T, hS.mono (hSc.trans hle), fun g hg => ?_, hTS, hle⟩
  refine MulAction.mem_stabilizer_iff.mp (hle ?_)
  show (symmDiff (g • S) S).Finite
  have h1 : (symmDiff (g • S) (g • T)).Finite := by
    rw [← Set.smul_set_symmDiff, symmDiff_comm]; exact hTS.smul_set
  refine ((h1.union hg).union hTS).subset ?_
  exact (symmDiff_triangle _ T _).trans (sup_le_sup_right (symmDiff_triangle _ (g • T) _) _)
theorem ls_cj_hom {Q : Subgroup (RelIso E E)} (hQ : Opn Q) (σ : Equiv.Perm ℕ) :
    P.ls (cj (P.hom σ) Q) = (P.ls Q).image σ := by
  have h1 : P.ls Q = (P.coset hQ).msupp ((1 : RelIso E E) : RelIso E E ⧸ Q) := by
    rw [← P.ls_cj hQ, cj_one]
  rw [P.ls_cj hQ, h1, ← (P.coset hQ).msupp_act]
  show (P.coset hQ).msupp _ = (P.coset hQ).msupp ((P.hom σ * 1 : RelIso E E) : RelIso E E ⧸ Q)
  rw [mul_one]
theorem ls_stabilizer {B : Subgroup (RelIso E E)} (hB : Opn B) (c : RelIso E E ⧸ B) :
    P.ls (MulAction.stabilizer (RelIso E E) c) = (P.coset hB).msupp c := by
  induction c using QuotientGroup.induction_on with | _ γ => ?_
  rw [← P.ls_cj hB]
  congr 1
  ext g
  rw [mem_cj, MulAction.mem_stabilizer_iff]
  show ((g * γ : RelIso E E) : RelIso E E ⧸ B) = _ ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]
theorem opn_stabilizer {B : Subgroup (RelIso E E)} (hB : Opn B) (c : RelIso E E ⧸ B) :
    Opn (MulAction.stabilizer (RelIso E E) c) := by
  induction c using QuotientGroup.induction_on with | _ γ => ?_
  refine (hB.cj γ).mono fun g hg => ?_
  rw [mem_cj] at hg
  rw [MulAction.mem_stabilizer_iff]
  show ((g * γ : RelIso E E) : RelIso E E ⧸ B) = _
  rw [eq_comm, QuotientGroup.eq, ← mul_assoc]; exact hg
include P in
theorem exists_incomparable {Q R : Subgroup (RelIso E E)} (hQ : Opn Q) (hR : Opn R) (h : ¬ Alg Q R) (h' : ¬ Alg R Q) :
    ∃ γ, ¬ P.ls (cj γ Q) ⊆ P.ls (cj γ R) ∧ ¬ P.ls (cj γ R) ⊆ P.ls (cj γ Q) := by
  classical
  obtain ⟨d, hd⟩ := (P.coset hQ).exists_card_bound
  have hb : ∀ γ, (P.ls (cj γ Q)).card ≤ d := fun γ => by rw [P.ls_cj hQ]; exact hd _
  let good : ℕ → Prop := fun n => ∃ γ, (P.ls (cj γ Q)).card = n
  have hn : ∃ n, good n := ⟨_, 1, rfl⟩
  obtain ⟨γ, hγ⟩ := Nat.findGreatest_spec (P := good) (hb 1) ⟨1, rfl⟩
  have hmax : ∀ δ, (P.ls (cj δ Q)).card ≤ (P.ls (cj γ Q)).card := fun δ => by
    rw [hγ]; exact Nat.le_findGreatest (hb δ) ⟨δ, rfl⟩
  obtain ⟨δ, hδ, h1⟩ := P.exists_conj_not_subset (hR.cj γ) (fun h2 => h ((alg_cj_iff γ).mp h2)) (P.ls (cj γ Q))
  have e1 : cj (δ * γ) Q = cj γ Q := by rw [← cj_mul, cj_self hδ]
  rw [cj_mul, ← e1] at h1
  by_cases h2 : P.ls (cj (δ * γ) Q) ⊆ P.ls (cj (δ * γ) R)
  · obtain ⟨ε, hε, h3⟩ := P.exists_conj_not_subset (hQ.cj (δ * γ)) (fun h2 => h' ((alg_cj_iff _).mp h2))
      (P.ls (cj (δ * γ) R))
    have e2 : cj (ε * (δ * γ)) R = cj (δ * γ) R := by rw [← cj_mul, cj_self hε]
    rw [cj_mul, ← e2] at h3
    refine ⟨ε * (δ * γ), h3, fun h4 => ?_⟩
    rw [e2] at h4
    have h5 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h2, fun h6 => h1 h6.ge⟩)
    have h6 := Finset.card_le_card h4
    have h7 := hmax (ε * (δ * γ))
    rw [e1] at h5
    omega
  · exact ⟨_, h2, h1⟩
include P in
theorem oneBased {B : Subgroup (RelIso E E)} (hB : Opn B) {S : Set (RelIso E E ⧸ B)} (hS : SM S) (hC : Canon S)
    {c : RelIso E E ⧸ B} (hc : c ∈ S)
    (h : ¬ Alg (MulAction.stabilizer (RelIso E E) S) (MulAction.stabilizer (RelIso E E) c)) :
    Alg (MulAction.stabilizer (RelIso E E) c) (MulAction.stabilizer (RelIso E E) S) := by
  classical
  by_contra h'
  obtain ⟨γ, h1, h2⟩ := P.exists_incomparable hS.1 (opn_stabilizer hB c) h h'
  rw [← stabilizer_smul_set, ← stabilizer_smul_point] at h1 h2
  have hS1 := hS.smul γ
  have hC1 := hC.smul γ
  have hc1 : γ • c ∈ γ • S := Set.smul_mem_smul_set hc
  generalize γ • S = S₁ at *
  generalize γ • c = c₁ at *
  have oS : Opn (MulAction.stabilizer (RelIso E E) S₁) := hS1.1
  obtain ⟨σ, hσ, hσ'⟩ := exists_perm_fresh (P.ls (MulAction.stabilizer (RelIso E E) c₁))
    (P.ls (MulAction.stabilizer (RelIso E E) S₁)) (P.ls (MulAction.stabilizer (RelIso E E) S₁))
  have hfix : P.hom σ • c₁ = c₁ := MulAction.mem_stabilizer_iff.mp (P.ls_supports (opn_stabilizer hB c₁) σ hσ)
  have hc2 : c₁ ∈ P.hom σ • S₁ := by
    have := Set.smul_mem_smul_set (a := P.hom σ) hc1
    rwa [hfix] at this
  have ls2 : P.ls (MulAction.stabilizer (RelIso E E) (P.hom σ • S₁)) =
      (P.ls (MulAction.stabilizer (RelIso E E) S₁)).image σ := by
    rw [stabilizer_smul_set, P.ls_cj_hom oS]
  have hS2 := hS1.smul (P.hom σ)
  have hinf : (S₁ ∩ P.hom σ • S₁).Infinite := by
    obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp h2
    have h3 : ¬ (P.coset hB).msupp c₁ ⊆ P.ls (MulAction.stabilizer (RelIso E E) S₁) ∪
        P.ls (MulAction.stabilizer (RelIso E E) (P.hom σ • S₁)) := by
      intro h4
      rw [← P.ls_stabilizer hB] at h4
      rcases Finset.mem_union.mp (h4 ha) with h5 | h5
      · exact ha' h5
      · rw [ls2] at h5
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h5
        have := σ.injective (hba.trans (hσ a ha).symm)
        exact ha' (this ▸ hb)
    refine ((P.coset hB).infinite_orbit h3).mono ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact ⟨P.dfb_support hS1.1 (fun a ha => hπ a (Finset.mem_union_left _ ha)) hc1,
      P.dfb_support hS2.1 (fun a ha => hπ a (Finset.mem_union_right _ ha)) hc2⟩
  have dI := hS1.1.inter hS2.1
  have f1 : (S₁ \ (S₁ ∩ P.hom σ • S₁)).Finite := (hS1.2.2 _ Set.inter_subset_left dI).resolve_left hinf
  have f2 : (P.hom σ • S₁ \ (S₁ ∩ P.hom σ • S₁)).Finite := (hS2.2.2 _ Set.inter_subset_right dI).resolve_left hinf
  have h3 := hC1 (P.hom σ) ((f2.union f1).subset (by
    rintro x (⟨h4, h5⟩ | ⟨h4, h5⟩)
    · exact .inl ⟨h4, fun h6 => h5 h6.1⟩
    · exact .inr ⟨h4, fun h6 => h5 h6.2⟩))
  rw [h3] at ls2
  obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp h1
  exact hσ' b hb hb' (ls2 ▸ Finset.mem_image_of_mem σ hb)
end PureAction
namespace PureAction
open scoped Pointwise
variable {V : Type} {E : V → V → Prop}
def orb {X : Type*} [MulAction (RelIso E E) X] (Y : Subgroup (RelIso E E)) (x : X) : Set X := {w | ∃ y ∈ Y, y • x = w}
theorem alg_iff_orb {X : Type*} [MulAction (RelIso E E) X] {Y : Subgroup (RelIso E E)} {x : X} :
    Alg Y (MulAction.stabilizer (RelIso E E) x) ↔ (orb Y x).Finite := by
  have h : MulAction.stabilizer Y x = (MulAction.stabilizer (RelIso E E) x).subgroupOf Y := rfl
  have e : orb Y x = MulAction.orbit Y x := by
    ext w
    exact ⟨fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩, fun ⟨y, h⟩ => ⟨y.1, y.2, h⟩⟩
  have h1 : (MulAction.stabilizer (RelIso E E) x).relIndex Y = (orb Y x).ncard := by
    rw [e, ← MulAction.index_stabilizer, h]; rfl
  rw [Alg, h1]
  refine ⟨fun h2 => Set.finite_of_ncard_ne_zero h2, fun h2 => ?_⟩
  exact ((Set.ncard_pos h2).mpr ⟨x, 1, Y.one_mem, one_smul _ _⟩).ne'
theorem stab_one (B : Subgroup (RelIso E E)) : MulAction.stabilizer (RelIso E E) ((1 : RelIso E E) : RelIso E E ⧸ B) = B :=
  MulAction.stabilizer_quotient B
theorem alg_iff_orb_one {Y B : Subgroup (RelIso E E)} : Alg Y B ↔ (orb Y ((1 : RelIso E E) : RelIso E E ⧸ B)).Finite := by
  rw [← alg_iff_orb, stab_one]
theorem orb_smul {X : Type*} [MulAction (RelIso E E) X] {Y : Subgroup (RelIso E E)} {g : RelIso E E} (hg : g ∈ Y) (x : X) :
    g • orb Y x = orb Y x := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨g * y, Y.mul_mem hg hy, by rw [mul_smul, h, smul_inv_smul]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g⁻¹ * y, Y.mul_mem (Y.inv_mem hg) hy, mul_smul _ _ _⟩
theorem dfb_orb {B Y : Subgroup (RelIso E E)} (hY : Opn Y) (x : RelIso E E ⧸ B) : Dfb (orb Y x) :=
  Dfb.of_le hY fun _ hg => orb_smul hg x
theorem orb_mono {X : Type*} [MulAction (RelIso E E) X] {Y Z : Subgroup (RelIso E E)} (h : Z ≤ Y) (x : X) :
    orb Z x ⊆ orb Y x := fun _ ⟨y, hy, e⟩ => ⟨y, h hy, e⟩
theorem SM.subset {B : Subgroup (RelIso E E)} {S T : Set (RelIso E E ⧸ B)} (h : SM S) (hT : T ⊆ S) (dT : Dfb T)
    (iT : T.Infinite) : SM T :=
  ⟨dT, iT, fun U hU dU => (h.2.2 U (hU.trans hT) dU).imp_right fun h => h.subset (Set.sdiff_subset_sdiff_left hT)⟩
theorem SM.congr {B : Subgroup (RelIso E E)} {S T : Set (RelIso E E ⧸ B)} (h : SM S) (dT : Dfb T)
    (hTS : (symmDiff T S).Finite) : SM T := by
  have h1 : (T \ S).Finite := hTS.subset fun x hx => .inl hx
  have h2 : (S \ T).Finite := hTS.subset fun x hx => .inr hx
  refine ⟨dT, fun hf => h.2.1 ((hf.union h2).subset fun x hx => ?_), fun U hU dU => ?_⟩
  · by_cases hxT : x ∈ T
    · exact .inl hxT
    · exact .inr ⟨hx, hxT⟩
  · refine (h.2.2 (U ∩ S) Set.inter_subset_right (dU.inter h.1)).imp (fun h3 => (h3.union h1).subset fun x hx => ?_)
      fun h3 => (h3.union h1).subset fun x hx => ?_
    · by_cases hxS : x ∈ S
      · exact .inl ⟨hx, hxS⟩
      · exact .inr ⟨hU hx, hxS⟩
    · by_cases hxS : x ∈ S
      · exact .inl ⟨hxS, fun h4 => hx.2 h4.1⟩
      · exact .inr ⟨hx.1, hxS⟩
theorem SM.meet {B : Subgroup (RelIso E E)} {S T U : Set (RelIso E E ⧸ B)} (h : SM S) (hT : T ⊆ S) (dT : Dfb T)
    (iT : T.Infinite) (hU : U ⊆ S) (dU : Dfb U) (iU : U.Infinite) : ∃ x, x ∈ T ∧ x ∈ U := by
  by_contra hc
  push Not at hc
  exact iU (((h.2.2 T hT dT).resolve_left iT).subset fun x hx => ⟨hU hx, fun h => hc x h hx⟩)
theorem Mini.of_alg {Y Y₁ B : Subgroup (RelIso E E)} (h : Mini Y B) (h1 : Y₁ ≤ Y) (h2 : Alg Y Y₁) : Mini Y₁ B := by
  refine ⟨fun h3 => h.1 (h2.trans h3), fun C oC aC nC => ?_⟩
  have a1 : Alg (Y ⊓ B) (Y₁ ⊓ B) := ((Alg.of_le inf_le_left).trans h2).inf (Alg.of_le inf_le_right)
  exact (Alg.of_le (inf_le_inf_right C h1)).trans (h.2 C oC (a1.trans aC) fun h3 => nC ((Alg.of_le h1).trans h3))
theorem Mini.cj {Y B : Subgroup (RelIso E E)} (h : Mini Y B) {γ : RelIso E E} (hγ : γ ∈ Y) : Mini Y (cj γ B) := by
  have e : PureAction.cj γ⁻¹ Y = Y := cj_self (Y.inv_mem hγ)
  have inf_cj : ∀ (δ : RelIso E E) (Q R : Subgroup (RelIso E E)),
      PureAction.cj δ (Q ⊓ R) = PureAction.cj δ Q ⊓ PureAction.cj δ R := fun δ Q R => by
    ext g; simp only [mem_cj, Subgroup.mem_inf]
  have back : ∀ Q : Subgroup (RelIso E E), PureAction.cj γ⁻¹ (PureAction.cj γ Q) = Q := fun Q => by
    rw [cj_mul, inv_mul_cancel, cj_one]
  refine ⟨fun h1 => h.1 ?_, fun C oC aC nC => ?_⟩
  · have := h1.cj γ⁻¹; rwa [e, back] at this
  · have h2 := aC.cj γ⁻¹
    rw [inf_cj, e, back] at h2
    have h3 := (h.2 _ (oC.cj γ⁻¹) h2 fun h4 => nC ((alg_cj_iff γ⁻¹).mp (by rwa [e]))).cj γ
    rwa [inf_cj, cj_mul, mul_inv_cancel, cj_one, cj_self hγ] at h3
theorem finite_alg {B : Subgroup (RelIso E E)} (P : PureAction V E) (hB : Opn B) {W : Subgroup (RelIso E E)}
    (hW : Opn W) : {c : RelIso E E ⧸ B | Alg W (MulAction.stabilizer (RelIso E E) c)}.Finite :=
  ((P.coset hB).finite_supported (P.ls W)).subset fun c hc => by
    show (P.coset hB).msupp c ⊆ _
    rw [← P.ls_stabilizer hB]
    exact P.ls_subset_of_alg (opn_stabilizer hB c) (P.ls_supports hW) hc
variable (P : PureAction V E)
include P in
theorem sm_orb {Y B : Subgroup (RelIso E E)} (hY : Opn Y) (hB : Opn B) (hm : Mini Y B) (hf : Full Y B) :
    SM (orb Y ((1 : RelIso E E) : RelIso E E ⧸ B)) := by
  have iO : (orb Y ((1 : RelIso E E) : RelIso E E ⧸ B)).Infinite := fun h => hm.1 (alg_iff_orb_one.mpr h)
  have dO := dfb_orb hY ((1 : RelIso E E) : RelIso E E ⧸ B)
  obtain ⟨T, hT, sT⟩ := P.exists_sm hB dO iO
  obtain ⟨S, dS, cS, hST, -⟩ := P.exists_canon hB sT.1
  have sS := sT.congr dS hST
  have oW : Opn (Y ⊓ MulAction.stabilizer (RelIso E E) S) := hY.inf dS
  have iST : (T ∩ S).Infinite := fun h => sT.2.1 ((h.union hST).subset fun x hx => by
    by_cases hxS : x ∈ S
    · exact .inl ⟨hx, hxS⟩
    · exact .inr (.inr ⟨hx, hxS⟩))
  obtain ⟨c, ⟨hcT, hcS⟩, hc⟩ := iST.exists_notMem_finite (P.finite_alg hB oW)
  obtain ⟨γ, hγ, rfl⟩ := hT hcT
  have hc' : ¬ Alg (Y ⊓ MulAction.stabilizer (RelIso E E) S)
      (MulAction.stabilizer (RelIso E E) (γ • ((1 : RelIso E E) : RelIso E E ⧸ B))) := hc
  have a1 := P.oneBased hB sS cS hcS fun h => hc' ((Alg.of_le inf_le_right).trans h)
  rw [stabilizer_smul_point, stab_one] at a1 hc'
  have a2 : Alg Y (MulAction.stabilizer (RelIso E E) S) := by
    by_contra h
    exact hc' ((hm.cj hγ).2 _ dS ((Alg.of_le inf_le_right).trans a1) h)
  refine sS.subset ?_ dO iO
  rintro _ ⟨y, hy, rfl⟩
  have e : cj γ⁻¹ Y = Y := cj_self (Y.inv_mem hγ)
  have h1 : cj γ⁻¹ (Y ⊓ MulAction.stabilizer (RelIso E E) S) ≤ Y := fun g hg => by
    have h2 := (mem_cj.mp hg).1
    rw [inv_inv] at h2
    have h3 := Y.mul_mem (Y.mul_mem (Y.inv_mem hγ) h2) hγ
    rwa [show γ⁻¹ * (γ * g * γ⁻¹) * γ = g by group] at h3
  have h2 : Alg Y (cj γ⁻¹ (Y ⊓ MulAction.stabilizer (RelIso E E) S)) := by
    have := ((Alg.of_le le_rfl).inf a2).cj γ⁻¹
    rwa [e] at this
  obtain ⟨y', hy', h3⟩ := hf _ (oW.cj _) h1 h2 (γ⁻¹ * y) (Y.mul_mem (Y.inv_mem hγ) hy)
  have h4 := (mem_cj.mp hy').2
  rw [inv_inv] at h4
  have h5 : y • ((1 : RelIso E E) : RelIso E E ⧸ B) =
      (γ * y' * γ⁻¹) • γ • ((1 : RelIso E E) : RelIso E E ⧸ B) := by
    rw [smul_smul]
    show ((y * 1 : RelIso E E) : RelIso E E ⧸ B) = ((γ * y' * γ⁻¹ * γ * 1 : RelIso E E) : RelIso E E ⧸ B)
    refine QuotientGroup.eq.mpr ?_
    rwa [show (y * 1)⁻¹ * (γ * y' * γ⁻¹ * γ * 1) = (γ⁻¹ * y)⁻¹ * y' by group]
  rw [h5, ← MulAction.mem_stabilizer_iff.mp h4]
  exact Set.smul_mem_smul_set hcS
theorem SM.transitive {Y Z B : Subgroup (RelIso E E)} (h : SM (orb Y ((1 : RelIso E E) : RelIso E E ⧸ B))) (hZ : Opn Z)
    (hZY : Z ≤ Y) {x y : RelIso E E ⧸ B} (hx : x ∈ orb Y ((1 : RelIso E E) : RelIso E E ⧸ B))
    (hy : y ∈ orb Y ((1 : RelIso E E) : RelIso E E ⧸ B)) (nx : ¬ Alg Z (MulAction.stabilizer (RelIso E E) x))
    (ny : ¬ Alg Z (MulAction.stabilizer (RelIso E E) y)) : ∃ z ∈ Z, z • x = y := by
  have sub : ∀ w ∈ orb Y ((1 : RelIso E E) : RelIso E E ⧸ B), orb Z w ⊆ orb Y ((1 : RelIso E E) : RelIso E E ⧸ B) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨z, hz, rfl⟩
    exact ⟨z * a, Y.mul_mem (hZY hz) ha, mul_smul _ _ _⟩
  obtain ⟨w, ⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := h.meet (sub x hx) (dfb_orb hZ x) (fun h => nx (alg_iff_orb.mpr h))
    (sub y hy) (dfb_orb hZ y) (fun h => ny (alg_iff_orb.mpr h))
  exact ⟨b⁻¹ * a, Z.mul_mem (Z.inv_mem hb) ha, by rw [mul_smul, h1, ← h2, inv_smul_smul]⟩
theorem SM.exchange {Y Z B C : Subgroup (RelIso E E)} (h : SM (orb Y ((1 : RelIso E E) : RelIso E E ⧸ B))) (hZ : Opn Z)
    (hZY : Z ≤ Y) (oC : Opn C) (aC : Alg (Z ⊓ B) C) (nC : ¬ Alg Z C) : Alg (Z ⊓ C) B := by
  classical
  by_contra hn
  let b : RelIso E E ⧸ B := ((1 : RelIso E E) : RelIso E E ⧸ B)
  let c : RelIso E E ⧸ C := ((1 : RelIso E E) : RelIso E E ⧸ C)
  have stC : ∀ g ∈ C, g • c = c := fun g hg => MulAction.mem_stabilizer_iff.mp ((stab_one C).symm ▸ hg)
  have hF : (orb (Z ⊓ B) c).Finite := alg_iff_orb_one.mp aC
  have iZ : (orb Z c).Infinite := fun h => nC (alg_iff_orb_one.mpr h)
  have iO : (orb (Z ⊓ C) b).Infinite := fun h => hn (alg_iff_orb_one.mpr h)
  have hcof : (orb Y b \ orb (Z ⊓ C) b).Finite :=
    (h.2.2 _ (orb_mono (inf_le_left.trans hZY) b) (dfb_orb (hZ.inf oC) b)).resolve_left iO
  obtain ⟨t, ht, htc⟩ := iZ.exists_subset_card_eq (hF.toFinset.card + 1)
  choose! z hz hzc using fun x (hx : x ∈ t) => ht hx
  have hbad : (⋃ x ∈ t, z x • (orb Y b \ orb (Z ⊓ C) b)).Finite := t.finite_toSet.biUnion fun x _ => hcof.smul_set
  obtain ⟨b', hb', hnb⟩ := h.2.1.exists_notMem_finite hbad
  have h1 : ∀ x ∈ t, ∃ w ∈ Z ⊓ C, (z x * w) • b = b' := by
    intro x hx
    by_contra hc
    refine hnb (Set.mem_biUnion hx ?_)
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, e⟩ := hb'
      exact ⟨(z x)⁻¹ * y, Y.mul_mem (Y.inv_mem (hZY (hz x hx))) hy, by rw [mul_smul, e]⟩
    · rintro ⟨w, hw, e⟩
      exact hc ⟨w, hw, by rw [mul_smul, e, smul_inv_smul]⟩
  choose! w hw hwb using h1
  obtain ⟨x₀, hx₀⟩ : t.Nonempty := Finset.card_pos.mp (by omega)
  let g := z x₀ * w x₀
  have hg : g ∈ Z := Z.mul_mem (hz _ hx₀) (hw _ hx₀).1
  have h2 : ∀ x ∈ t, g⁻¹ • x ∈ hF.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    refine ⟨g⁻¹ * (z x * w x), ⟨Z.mul_mem (Z.inv_mem hg) (Z.mul_mem (hz x hx) (hw x hx).1), ?_⟩, ?_⟩
    · have : (g⁻¹ * (z x * w x)) • b = b := by rw [mul_smul, hwb x hx, ← hwb x₀ hx₀, inv_smul_smul]
      have h3 := MulAction.mem_stabilizer_iff.mpr this
      rwa [stab_one] at h3
    · rw [mul_smul, mul_smul, stC _ (hw x hx).2, hzc x hx]
  have h3 := Finset.card_le_card_of_injOn (fun x => g⁻¹ • x) h2 fun x _ y _ e => MulAction.injective g⁻¹ e
  omega
end PureAction
namespace PureAction
open scoped Pointwise
variable {V : Type} {E : V → V → Prop}
theorem Alg.left {Y Y' Q : Subgroup (RelIso E E)} (h : Alg Y Q) (h' : Y' ≤ Y) : Alg Y' Q := (Alg.of_le h').trans h
theorem Alg.right {Y Q Q' : Subgroup (RelIso E E)} (h : Alg Y Q) (h' : Q ≤ Q') : Alg Y Q' := h.trans (Alg.of_le h')
theorem cj_inf (δ : RelIso E E) (Q R : Subgroup (RelIso E E)) : cj δ (Q ⊓ R) = cj δ Q ⊓ cj δ R := by
  ext g; simp only [mem_cj, Subgroup.mem_inf]
theorem orb_infinite {Y B : Subgroup (RelIso E E)} (h : ¬ Alg Y B) :
    (orb Y ((1 : RelIso E E) : RelIso E E ⧸ B)).Infinite := fun h' => h (alg_iff_orb_one.mpr h')
theorem mem_orb_one {Y B : Subgroup (RelIso E E)} {γ : RelIso E E} (h : γ ∈ Y) :
    γ • ((1 : RelIso E E) : RelIso E E ⧸ B) ∈ orb Y ((1 : RelIso E E) : RelIso E E ⧸ B) := ⟨γ, h, rfl⟩
theorem stab_smul_one (γ : RelIso E E) (B : Subgroup (RelIso E E)) :
    MulAction.stabilizer (RelIso E E) (γ • ((1 : RelIso E E) : RelIso E E ⧸ B)) = cj γ B := by
  rw [stabilizer_smul_point, stab_one]
theorem SM.mini {Y Z B D : Subgroup (RelIso E E)} (h : SM (orb Y ((1 : RelIso E E) : RelIso E E ⧸ D))) (hZ : Opn Z)
    (hZY : Z ≤ Y) (nD : ¬ Alg Z D) (aB : Alg (Z ⊓ D) B) : Mini Z (B ⊓ D) := by
  refine ⟨fun h1 => nD (h1.right inf_le_right), fun C oC aC nC => ?_⟩
  have h1 : Alg (Z ⊓ D) (Z ⊓ (B ⊓ D)) := (Alg.of_le inf_le_left).inf (aB.inf (Alg.of_le inf_le_right))
  have h2 := h.exchange hZ hZY oC (h1.trans aC) nC
  have h3 : Alg (Z ⊓ C) (Z ⊓ D) := (Alg.of_le inf_le_left).inf h2
  exact (h3.trans aB).inf h2
variable (P : PureAction V E)
include P in
theorem correspondence {Y Z B D : Subgroup (RelIso E E)} (h : SM (orb Y ((1 : RelIso E E) : RelIso E E ⧸ D)))
    (hZ : Opn Z) (hZY : Z ≤ Y) (oB : Opn B) (oD : Opn D) (nD : ¬ Alg Z D) (aB : Alg (Z ⊓ D) B) (nB : ¬ Alg Z B) :
    ∃ W, Opn W ∧ Alg Z W ∧ Alg (B ⊓ D) W ∧ Alg (D ⊓ W) B ∧ Alg (B ⊓ W) D := by
  have hm := h.mini hZ hZY nD aB
  have oBD := oB.inf oD
  obtain ⟨Z₁, oZ₁, hZ₁, aZ₁, hf⟩ := P.exists_full hZ oBD
  have hm₁ := hm.of_alg hZ₁ aZ₁
  have s₁ := P.sm_orb oZ₁ oBD hm₁ hf
  obtain ⟨S, dS, cS, hS, hcl⟩ := P.exists_canon oBD s₁.1
  have sS := s₁.congr dS hS
  have hle : Z₁ ≤ MulAction.stabilizer (RelIso E E) S := fun g hg => hcl (by
    show (symmDiff (g • orb Z₁ ((1 : RelIso E E) : RelIso E E ⧸ B ⊓ D)) (orb Z₁ _)).Finite
    rw [orb_smul hg, symmDiff_self]; exact Set.finite_empty)
  have h1S : ((1 : RelIso E E) : RelIso E E ⧸ B ⊓ D) ∈ S := by
    by_contra hn
    refine s₁.2.1 (hS.subset ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine .inr ⟨mem_orb_one hz, fun h2 => hn ?_⟩
    rw [← MulAction.mem_stabilizer_iff.mp (hle hz)] at h2
    exact Set.smul_mem_smul_set_iff.mp h2
  have a1 := P.oneBased oBD sS cS h1S fun h2 => hm₁.1 (by rw [stab_one] at h2; exact h2.left hle)
  rw [stab_one] at a1
  have key : ∀ X, B ⊓ D ≤ X → Alg (Z ⊓ X) (B ⊓ D) → Alg (X ⊓ MulAction.stabilizer (RelIso E E) S) (B ⊓ D) := by
    intro X hX aX
    refine alg_iff_orb_one.mpr ((hS.union (alg_iff_orb_one.mp aX)).subset ?_)
    rintro _ ⟨g, hg, rfl⟩
    have h2 : g • ((1 : RelIso E E) : RelIso E E ⧸ B ⊓ D) ∈ S := by
      rw [← MulAction.mem_stabilizer_iff.mp hg.2]; exact Set.smul_mem_smul_set h1S
    by_cases h3 : g • ((1 : RelIso E E) : RelIso E E ⧸ B ⊓ D) ∈ orb Z₁ ((1 : RelIso E E) : RelIso E E ⧸ B ⊓ D)
    · obtain ⟨z, hz, h4⟩ := h3
      refine .inr ⟨z, ⟨hZ₁ hz, ?_⟩, h4⟩
      have h5 : (g⁻¹ * z) • ((1 : RelIso E E) : RelIso E E ⧸ B ⊓ D) = ((1 : RelIso E E) : RelIso E E ⧸ B ⊓ D) := by
        rw [mul_smul, h4, inv_smul_smul]
      have h6 := MulAction.mem_stabilizer_iff.mpr h5
      rw [stab_one] at h6
      have := X.mul_mem hg.1 (hX h6)
      rwa [mul_inv_cancel_left] at this
    · exact .inl (.inl ⟨h2, h3⟩)
  refine ⟨_, dS, aZ₁.right hle, a1, (key D inf_le_right (aB.inf (Alg.of_le inf_le_right))).right inf_le_left,
    (key B inf_le_left ((Alg.of_le inf_le_right).inf (h.exchange hZ hZY oB aB nB))).right inf_le_right⟩
theorem ls_inf_subset {Q R T : Subgroup (RelIso E E)} (oQ : Opn Q) (oR : Opn R) (oT : Opn T) (h : Alg (Q ⊓ R) T) :
    P.ls T ⊆ P.ls Q ∪ P.ls R :=
  P.ls_subset_of_alg (Y := Q ⊓ R) oT (fun π hπ => Subgroup.mem_inf.mpr
    ⟨P.ls_supports oQ π fun a ha => hπ a (Finset.mem_union_left _ ha),
      P.ls_supports oR π fun a ha => hπ a (Finset.mem_union_right _ ha)⟩) h
theorem SM.spread {Y Z D : Subgroup (RelIso E E)} (h : SM (orb Y ((1 : RelIso E E) : RelIso E E ⧸ D))) (oY : Opn Y)
    (hZ : Opn Z) (hZY : Z ≤ Y) (oD : Opn D) {δ : RelIso E E} (hδ : δ ∈ Y) (nD : ¬ Alg Z (cj δ D)) (N : Finset ℕ) :
    ∃ z ∈ Z, P.ls (cj z (cj δ D)) ∩ N ⊆ P.ls Y ∧ ¬ P.ls (cj z (cj δ D)) ⊆ P.ls Y := by
  classical
  have nY : ¬ Alg Y D := fun h1 => h.2.1 (alg_iff_orb_one.mp h1)
  obtain ⟨γ, hγ, h1⟩ := P.exists_conj_not_subset oD nY (P.ls Y)
  obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp h1
  obtain ⟨τ, hτ, hτ'⟩ := exists_perm_fresh (P.ls Y) (P.ls (cj γ D)) (N ∪ P.ls Z ∪ P.ls Y)
  have hτY : P.hom τ ∈ Y := P.ls_supports oY τ hτ
  have e1 : P.ls (cj (P.hom τ * γ) D) = (P.ls (cj γ D)).image τ := by rw [← cj_mul, P.ls_cj_hom (oD.cj γ)]
  have m1 : τ a ∈ P.ls (cj (P.hom τ * γ) D) := by rw [e1]; exact Finset.mem_image_of_mem _ ha
  have h2 := hτ' a ha ha'
  simp only [Finset.mem_union, not_or] at h2
  obtain ⟨z, hz, h3⟩ := h.transitive hZ hZY (mem_orb_one hδ) (mem_orb_one (Y.mul_mem hτY hγ))
    (by rwa [stab_smul_one]) (by
      rw [stab_smul_one]
      exact fun h3 => h2.1.2 (P.ls_subset_of_alg (oD.cj _) (P.ls_supports hZ) h3 m1))
  have e2 : cj z (cj δ D) = cj (P.hom τ * γ) D := by
    rw [← stab_smul_one (P.hom τ * γ), ← h3, stabilizer_smul_point, stab_smul_one]
  refine ⟨z, hz, ?_, ?_⟩
  · rw [e2, e1]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx1
    by_cases hbY : b ∈ P.ls Y
    · rwa [hτ b hbY]
    · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ hx2)) (hτ' b hb hbY)
  · rw [e2]
    exact fun h3 => h2.2 (h3 m1)
include P in
theorem triviality {Y Z B D : Subgroup (RelIso E E)} (sB : SM (orb Y ((1 : RelIso E E) : RelIso E E ⧸ B)))
    (sD : SM (orb Y ((1 : RelIso E E) : RelIso E E ⧸ D))) (oY : Opn Y) (hZ : Opn Z) (hZY : Z ≤ Y) (oB : Opn B)
    (oD : Opn D) (aB : Alg (Z ⊓ D) B) : Alg (Y ⊓ D) B ∨ Alg Z B := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨nDB, nB⟩ := hc
  have nD : ¬ Alg Z D := fun h => nB (((Alg.of_le le_rfl).inf h).trans aB)
  obtain ⟨W, oW, aW, h3, h1, h2⟩ := P.correspondence sD hZ hZY oB oD nD aB nB
  have aYW : Alg Z (Y ⊓ W) := (Alg.of_le hZY).inf aW
  have n3 : ¬ Alg (Y ⊓ W) D := fun h => nD (aYW.trans h)
  have nYD : ¬ Alg Y D := fun h => nD (h.left hZY)
  have n4 : ¬ Alg (Y ⊓ B) D := fun h => nDB (sB.exchange oY le_rfl oD h nYD)
  obtain ⟨d, hd⟩ := (P.coset oB).exists_card_bound
  have hb : ∀ γ, (P.ls (cj γ B) \ P.ls Y).card ≤ d := fun γ =>
    (Finset.card_le_card Finset.sdiff_subset).trans (by rw [P.ls_cj oB]; exact hd _)
  let good : ℕ → Prop := fun n => ∃ γ ∈ Y, (P.ls (cj γ B) \ P.ls Y).card = n
  obtain ⟨γ, hγ, hγn⟩ := Nat.findGreatest_spec (P := good) (hb 1) ⟨1, Y.one_mem, rfl⟩
  have hmax : ∀ δ ∈ Y, (P.ls (cj δ B) \ P.ls Y).card ≤ (P.ls (cj γ B) \ P.ls Y).card := fun δ hδ => by
    rw [hγn]; exact Nat.le_findGreatest (hb δ) ⟨δ, hδ, rfl⟩
  have eY : cj γ Y = Y := cj_self hγ
  have n4' : ¬ Alg (Y ⊓ cj γ B) (cj γ D) := fun h => n4 ((alg_cj_iff γ).mp (by rwa [cj_inf, eY]))
  obtain ⟨δ, hδ, s1, -⟩ := SM.spread P sD oY (oY.inf (oB.cj γ)) inf_le_left oD hγ n4' (P.ls (cj γ B))
  have eB : cj (δ * γ) B = cj γ B := by rw [← cj_mul, cj_self hδ.2]
  have hδγ : δ * γ ∈ Y := Y.mul_mem hδ.1 hγ
  rw [cj_mul] at s1
  have c1 := h1.cj (δ * γ)
  rw [cj_inf, eB] at c1
  have l1 := P.ls_inf_subset (oD.cj _) (oW.cj _) (oB.cj _) c1
  have n3' : ¬ Alg (Y ⊓ cj (δ * γ) W) (cj (δ * γ) D) := fun h => n3 ((alg_cj_iff (δ * γ)).mp (by
    rwa [cj_inf, cj_self hδγ]))
  obtain ⟨z, hz, s2, s3⟩ := SM.spread P sD oY (oY.inf (oW.cj (δ * γ))) inf_le_left oD hδγ n3' (P.ls (cj (δ * γ) W))
  have eW : cj (z * (δ * γ)) W = cj (δ * γ) W := by rw [← cj_mul, cj_self hz.2]
  rw [cj_mul] at s2 s3
  have c3 := h3.cj (z * (δ * γ))
  have c2 := h2.cj (z * (δ * γ))
  rw [cj_inf, eW] at c2 c3
  have l3 := P.ls_inf_subset (oB.cj _) (oD.cj _) (oW.cj _) c3
  have l2 := P.ls_inf_subset (oB.cj _) (oW.cj _) (oD.cj _) c2
  have hfin := hmax _ (Y.mul_mem hz.1 hδγ)
  obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp s3
  have haW : a ∉ P.ls (cj (δ * γ) W) := fun h => ha' (s2 (Finset.mem_inter.mpr ⟨ha, h⟩))
  have hsub : insert a (P.ls (cj γ B) \ P.ls Y) ⊆ P.ls (cj (z * (δ * γ)) B) \ P.ls Y := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (l2 ha)).resolve_right haW, ha'⟩
    · obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      have hxW : x ∈ P.ls (cj (δ * γ) W) := (Finset.mem_union.mp (l1 hx1)).resolve_left fun h =>
        hx2 (s1 (Finset.mem_inter.mpr ⟨h, hx1⟩))
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (l3 hxW)).resolve_right fun h => hx2 (s2 ?_), hx2⟩
      exact Finset.mem_inter.mpr ⟨h, hxW⟩
  have han : a ∉ P.ls (cj γ B) \ P.ls Y := fun h => by
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp h
    exact haW ((Finset.mem_union.mp (l1 hx1)).resolve_left fun h => hx2 (s1 (Finset.mem_inter.mpr ⟨h, hx1⟩)))
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem han] at this
  omega
include P in
theorem exists_max {W : Subgroup (RelIso E E)} (hW : Opn W) (K : Subgroup (RelIso E E) → Prop)
    (hK : ∀ C, K C → Opn C ∧ Alg W C) {C₀ : Subgroup (RelIso E E)} (h₀ : K C₀) :
    ∃ C, K C ∧ ∀ C', K C' → Alg C' C → Alg C C' := by
  by_contra hc
  push Not at hc
  obtain ⟨N, hN⟩ := P.exists_chain_bound hW
  have key : ∀ n C, K C → Chain n C W := by
    intro n
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih =>
      intro C h
      obtain ⟨C', k', a, b⟩ := hc C h
      exact ⟨C', (hK C' k').1, a, b, (hK C' k').2, ih C' k'⟩
  exact absurd (hN _ _ (hK _ h₀).1 (hK _ h₀).2 (key (N + 1) _ h₀)) (by omega)
include P in
theorem exists_min {W : Subgroup (RelIso E E)} (hW : Opn W) (K : Subgroup (RelIso E E) → Prop)
    (hK : ∀ C, K C → Opn C ∧ Alg W C) {C₀ : Subgroup (RelIso E E)} (h₀ : K C₀) :
    ∃ C, K C ∧ ∀ C', K C' → Alg C C' → Alg C' C := by
  by_contra hc
  push Not at hc
  obtain ⟨N, hN⟩ := P.exists_chain_bound hW
  have key : ∀ n, ∃ C, K C ∧ Chain n C W := by
    intro n
    induction n with
    | zero => exact ⟨_, h₀, trivial⟩
    | succ n ih =>
      obtain ⟨C, h, hch⟩ := ih
      obtain ⟨C', k', a, b⟩ := hc C h
      exact ⟨C', k', C, (hK C h).1, a, b, (hK C h).2, hch⟩
  obtain ⟨C, h, hch⟩ := key (N + 1)
  exact absurd (hN _ _ (hK _ h).1 (hK _ h).2 hch) (by omega)
def Node (B : Subgroup (RelIso E E)) : Prop :=
  Opn B ∧ ¬ Alg ⊤ B ∧ ∀ C₁ C₂, Opn C₁ → Opn C₂ → Alg B C₁ → Alg B C₂ → Alg (C₁ ⊓ C₂) B → Alg C₁ B ∨ Alg C₂ B
theorem opn_top : Opn (⊤ : Subgroup (RelIso E E)) := ⟨∅, fun _ _ => trivial⟩
include P in
theorem Node.pred {B : Subgroup (RelIso E E)} (h : Node B) :
    ∃ p, Opn p ∧ Alg B p ∧ Mini p B ∧ SM (orb p ((1 : RelIso E E) : RelIso E E ⧸ B)) ∧
      ∀ C, Opn C → Alg B C → ¬ Alg C B → Alg p C := by
  obtain ⟨oB, nB, hB⟩ := h
  obtain ⟨p, ⟨oP, aP, nP⟩, hmax⟩ := P.exists_max oB (fun C => Opn C ∧ Alg B C ∧ ¬ Alg C B)
    (fun C h => ⟨h.1, h.2.1⟩) (C₀ := ⊤) ⟨opn_top, Alg.of_le le_top, nB⟩
  have hp : ∀ C, Opn C → Alg B C → ¬ Alg C B → Alg p C := fun C oC aC nC =>
    (hmax (p ⊓ C) ⟨oP.inf oC, aP.inf aC, fun h => (hB _ _ oP oC aP aC h).elim nP nC⟩
      (Alg.of_le inf_le_left)).right inf_le_right
  have hm : Mini p B := ⟨nP, fun C oC aC nC => by
    have h1 : Alg B C := (aP.inf (Alg.of_le le_rfl)).trans aC
    by_contra h2
    exact nC (hp C oC h1 fun h3 => h2 (h3.left inf_le_right))⟩
  obtain ⟨p₁, o₁, h₁, a₁, f₁⟩ := P.exists_full oP oB
  have hm₁ := hm.of_alg h₁ a₁
  exact ⟨p₁, o₁, aP.trans a₁, hm₁, P.sm_orb o₁ oB hm₁ f₁, fun C oC aC nC => (hp C oC aC nC).left h₁⟩
include P in
theorem Node.prime {B X Z : Subgroup (RelIso E E)} (h : Node B) (oX : Opn X) (oZ : Opn Z) (hXZ : Alg (X ⊓ Z) B) :
    Alg X B ∨ Alg Z B := by
  obtain ⟨p, oP, aP, mP, sP, -⟩ := Node.pred P h
  obtain ⟨oB, -, hB⟩ := h
  have step1 : ∀ Z Y, Opn Z → Opn Y → Z ≤ p → Alg (Z ⊓ Y) B → Alg Z B ∨ Alg (p ⊓ Y) B := by
    intro Z Y oZ oY hZ hZY
    by_contra hc
    push Not at hc
    obtain ⟨nZ, nY⟩ := hc
    obtain ⟨Q, ⟨oQ, hQ, aQ, nQ⟩, hmax⟩ := P.exists_max (oP.inf oY)
      (fun Q => Opn Q ∧ Q ≤ p ∧ Alg (p ⊓ Y) Q ∧ ¬ Alg (Z ⊓ Q) B) (fun C h => ⟨h.1, h.2.2.1⟩) (C₀ := p)
      ⟨oP, le_rfl, Alg.of_le inf_le_left, by rwa [inf_eq_left.mpr hZ]⟩
    have nQY : ¬ Alg Q Y := fun h1 => nQ (((Alg.of_le inf_le_left).inf (h1.left inf_le_right)).trans hZY)
    obtain ⟨D, oD, aD, mD⟩ := P.exists_mini oQ oY nQY
    have aD' : Alg (p ⊓ Y) D := (aQ.inf (Alg.of_le inf_le_right)).trans aD
    obtain ⟨Q₁, o₁, h₁, a₁, f₁⟩ := P.exists_full oQ oD
    have m₁ := mD.of_alg h₁ a₁
    have sD := P.sm_orb o₁ oD m₁ f₁
    have n₁ : ¬ Alg (Z ⊓ Q₁) B := fun h1 => nQ (((Alg.of_le inf_le_left).inf (a₁.left inf_le_right)).trans h1)
    have nB₁ : ¬ Alg Q₁ B := fun h1 => n₁ (h1.left inf_le_right)
    have sB : SM (orb Q₁ ((1 : RelIso E E) : RelIso E E ⧸ B)) :=
      sP.subset (orb_mono (h₁.trans hQ) _) (dfb_orb o₁ _) (orb_infinite nB₁)
    have a₂ : Alg (p ⊓ Y) (Q₁ ⊓ D) := (aQ.trans a₁).inf aD'
    have h2 : Alg (Z ⊓ (Q₁ ⊓ D)) B := by
      by_contra h3
      have h4 := hmax (Q₁ ⊓ D) ⟨o₁.inf oD, inf_le_left.trans (h₁.trans hQ), a₂, h3⟩
        (Alg.of_le (inf_le_left.trans h₁))
      exact mD.1 (h4.right inf_le_right)
    rcases P.triviality sB sD o₁ (oZ.inf o₁) inf_le_right oB oD (by rwa [inf_assoc]) with h3 | h3
    · exact nY (a₂.trans h3)
    · exact n₁ h3
  have step2 : ∀ Z, Opn Z → Alg (p ⊓ Z) B → Alg Z B := by
    intro Z oZ hZ
    by_contra nZ
    obtain ⟨U, ⟨oU, aU, hU⟩, hmin⟩ := P.exists_min oP (fun U => Opn U ∧ Alg p U ∧ Alg (U ⊓ Z) B)
      (fun C h => ⟨h.1, h.2.1⟩) (C₀ := p) ⟨oP, Alg.of_le le_rfl, hZ⟩
    by_cases hT : Alg ⊤ U
    · exact nZ (((hT.left le_top).inf (Alg.of_le le_rfl)).trans hU)
    obtain ⟨U', ⟨oU', aU', nU'⟩, hmax⟩ := P.exists_max oU (fun C => Opn C ∧ Alg U C ∧ ¬ Alg C U)
      (fun C h => ⟨h.1, h.2.1⟩) (C₀ := ⊤) ⟨opn_top, Alg.of_le le_top, hT⟩
    have mU : Mini U' U := ⟨nU', fun C oC aC nC => by
      by_contra h2
      have aUC : Alg U (U' ⊓ C) := aU'.inf ((aU'.inf (Alg.of_le le_rfl)).trans aC)
      exact nC ((hmax _ ⟨oU'.inf oC, aUC, h2⟩ (Alg.of_le inf_le_left)).right inf_le_right)⟩
    obtain ⟨U₁, o₁, h₁, a₁, f₁⟩ := P.exists_full oU' oU
    have m₁ := mU.of_alg h₁ a₁
    have sU := P.sm_orb o₁ oU m₁ f₁
    have nB : ¬ Alg (U₁ ⊓ Z) B := fun h1 =>
      m₁.1 (hmin U₁ ⟨o₁, aU.trans (aU'.trans a₁), h1⟩ (aU'.trans a₁))
    have nU : ¬ Alg (U₁ ⊓ Z) U := fun h1 => nB ((h1.inf (Alg.of_le inf_le_right)).trans hU)
    obtain ⟨W, oW, aW, aBW, h1, -⟩ := P.correspondence sU (o₁.inf oZ) inf_le_left oB oU nU
      ((Alg.of_le (le_inf inf_le_right (inf_le_left.trans inf_le_right))).trans hU) nB
    have aBU : Alg B U := aP.trans aU
    rcases hB U W oU oW aBU (((Alg.of_le le_rfl).inf aBU).trans aBW) h1 with h2 | h2
    · exact mP.1 (aU.trans h2)
    · exact nB (aW.trans h2)
  rcases step1 (p ⊓ X) Z (oP.inf oX) oZ inf_le_left (hXZ.left (inf_le_inf_right _ inf_le_right)) with h1 | h1
  · exact .inl (step2 X oX h1)
  · exact .inr (step2 Z oZ h1)
def join (l : List (Subgroup (RelIso E E))) : Subgroup (RelIso E E) := l.foldr (· ⊓ ·) ⊤
theorem join_append (l m : List (Subgroup (RelIso E E))) : join (l ++ m) = join l ⊓ join m := by
  induction l with
  | nil => exact (top_inf_eq _).symm
  | cons a l ih => show a ⊓ join (l ++ m) = a ⊓ join l ⊓ join m; rw [ih, inf_assoc]
include P in
theorem exists_nodes {X : Subgroup (RelIso E E)} (oX : Opn X) :
    ∃ l : List (Subgroup (RelIso E E)), (∀ B ∈ l, Node B) ∧ Alg X (join l) ∧ Alg (join l) X := by
  by_contra hc
  let good : Subgroup (RelIso E E) → Prop := fun X =>
    ∃ l : List (Subgroup (RelIso E E)), (∀ B ∈ l, Node B) ∧ Alg X (join l) ∧ Alg (join l) X
  obtain ⟨C, ⟨oC, aC, nC⟩, hmin⟩ := P.exists_min oX (fun C => Opn C ∧ Alg X C ∧ ¬ good C)
    (fun C h => ⟨h.1, h.2.1⟩) (C₀ := X) ⟨oX, Alg.of_le le_rfl, hc⟩
  by_cases hT : Alg ⊤ C
  · exact nC ⟨[], by simp, Alg.of_le le_top, hT⟩
  have h1 : ¬ Node C := fun h => nC ⟨[C], by simpa using h, by simp [join, Alg.of_le], by simp [join, Alg.of_le]⟩
  unfold Node at h1
  push Not at h1
  obtain ⟨C₁, C₂, o₁, o₂, a₁, a₂, h2, n₁, n₂⟩ := h1 oC hT
  have g₁ : good C₁ := by
    by_contra h; exact n₁ (hmin C₁ ⟨o₁, aC.trans a₁, h⟩ a₁)
  have g₂ : good C₂ := by
    by_contra h; exact n₂ (hmin C₂ ⟨o₂, aC.trans a₂, h⟩ a₂)
  obtain ⟨l₁, k₁, b₁, c₁⟩ := g₁
  obtain ⟨l₂, k₂, b₂, c₂⟩ := g₂
  refine nC ⟨l₁ ++ l₂, fun B hB => (List.mem_append.mp hB).elim (k₁ B) (k₂ B), ?_, ?_⟩
  · rw [join_append]; exact (a₁.trans b₁).inf (a₂.trans b₂)
  · rw [join_append]; exact ((c₁.left inf_le_left).inf (c₂.left inf_le_right)).trans h2
end PureAction
namespace PureAction
open scoped Pointwise
variable {V : Type} {E : V → V → Prop}
def hat (B : Subgroup (RelIso E E)) : Subgroup (RelIso E E) where
  carrier := {g | Alg B (cj g B) ∧ Alg (cj g B) B}
  one_mem' := by
    show Alg B (cj 1 B) ∧ Alg (cj 1 B) B
    rw [cj_one]; exact ⟨Alg.of_le le_rfl, Alg.of_le le_rfl⟩
  mul_mem' {a b} ha hb := by
    show Alg B (cj (a * b) B) ∧ Alg (cj (a * b) B) B
    rw [← cj_mul]
    exact ⟨ha.1.trans (hb.1.cj a), (hb.2.cj a).trans ha.2⟩
  inv_mem' {a} ha := by
    show Alg B (cj a⁻¹ B) ∧ Alg (cj a⁻¹ B) B
    have h1 := ha.1.cj a⁻¹
    have h2 := ha.2.cj a⁻¹
    rw [cj_mul, inv_mul_cancel, cj_one] at h1 h2
    exact ⟨h2, h1⟩
theorem le_hat (B : Subgroup (RelIso E E)) : B ≤ hat B := fun g hg => by
  show Alg B (cj g B) ∧ Alg (cj g B) B
  rw [cj_self hg]; exact ⟨Alg.of_le le_rfl, Alg.of_le le_rfl⟩
theorem alg_hat (P : PureAction V E) {B : Subgroup (RelIso E E)} (hB : Opn B) : Alg (hat B) B := by
  refine alg_iff_orb_one.mpr ((P.finite_alg hB hB).subset ?_)
  rintro _ ⟨g, hg, rfl⟩
  show Alg B _
  rw [stab_smul_one]; exact hg.1
theorem hat_congr {B B' : Subgroup (RelIso E E)} (h : Alg B B') (h' : Alg B' B) : hat B = hat B' := by
  have key : ∀ {B B' : Subgroup (RelIso E E)}, Alg B B' → Alg B' B → hat B ≤ hat B' := fun h h' g hg =>
    ⟨h'.trans (hg.1.trans (h.cj g)), (h'.cj g).trans (hg.2.trans h)⟩
  exact (key h h').antisymm (key h' h)
theorem hat_cj (g : RelIso E E) (B : Subgroup (RelIso E E)) : hat (cj g B) = cj g (hat B) := by
  ext a
  rw [mem_cj]
  show Alg _ _ ∧ Alg _ _ ↔ Alg _ _ ∧ Alg _ _
  rw [← alg_cj_iff g (Y := B), ← alg_cj_iff g (Q := B), cj_mul, cj_mul]
  simp only [mul_assoc, mul_inv_cancel_left]
theorem Node.congr {B B' : Subgroup (RelIso E E)} (h : Node B) (oB' : Opn B') (h1 : Alg B B') (h2 : Alg B' B) :
    Node B' :=
  ⟨oB', fun h3 => h.2.1 (h3.trans h2), fun C₁ C₂ o₁ o₂ a₁ a₂ h3 =>
    (h.2.2 C₁ C₂ o₁ o₂ (h1.trans a₁) (h1.trans a₂) (h3.trans h2)).imp (fun h => h.trans h1) fun h => h.trans h1⟩
theorem cj_inv_cancel (g : RelIso E E) (B : Subgroup (RelIso E E)) : cj g⁻¹ (cj g B) = B := by
  rw [cj_mul, inv_mul_cancel, cj_one]
theorem alg_cj_left {g : RelIso E E} {B C : Subgroup (RelIso E E)} : Alg (cj g B) C ↔ Alg B (cj g⁻¹ C) := by
  rw [← alg_cj_iff g⁻¹, cj_inv_cancel]
theorem alg_cj_right {g : RelIso E E} {B C : Subgroup (RelIso E E)} : Alg B (cj g C) ↔ Alg (cj g⁻¹ B) C := by
  rw [← alg_cj_iff g⁻¹, cj_inv_cancel]
theorem cj_top (g : RelIso E E) : cj g ⊤ = ⊤ := cj_self trivial
theorem Node.cj {B : Subgroup (RelIso E E)} (h : Node B) (g : RelIso E E) : Node (PureAction.cj g B) := by
  refine ⟨h.1.cj g, fun h1 => h.2.1 ?_, fun C₁ C₂ o₁ o₂ a₁ a₂ h3 => ?_⟩
  · rwa [alg_cj_right, cj_top] at h1
  · rw [alg_cj_right, cj_inf] at h3
    rw [alg_cj_left] at a₁ a₂
    rw [alg_cj_right, alg_cj_right]
    exact h.2.2 _ _ (o₁.cj _) (o₂.cj _) a₁ a₂ h3
def CNode (J : Subgroup (RelIso E E)) : Prop := Node J ∧ hat J = J
theorem CNode.cj {J : Subgroup (RelIso E E)} (h : CNode J) (g : RelIso E E) : CNode (PureAction.cj g J) :=
  ⟨h.1.cj g, by rw [hat_cj, h.2]⟩
theorem CNode.eq {J J' : Subgroup (RelIso E E)} (h : CNode J) (h' : CNode J') (a : Alg J J') (b : Alg J' J) : J = J' := by
  rw [← h.2, ← h'.2, hat_congr a b]
theorem CNode.mem_of_cj {J : Subgroup (RelIso E E)} (h : CNode J) {g : RelIso E E} (hg : PureAction.cj g J = J) : g ∈ J := by
  rw [← h.2]
  show Alg _ _ ∧ Alg _ _
  rw [hg]; exact ⟨Alg.of_le le_rfl, Alg.of_le le_rfl⟩
theorem Node.canon (P : PureAction V E) {B : Subgroup (RelIso E E)} (h : Node B) :
    CNode (hat B) ∧ Alg B (hat B) ∧ Alg (hat B) B := by
  have a := P.alg_hat h.1
  have b : Alg B (hat B) := Alg.of_le (le_hat B)
  exact ⟨⟨h.congr (h.1.mono (le_hat B)) b a, (hat_congr b a).symm⟩, b, a⟩
def Pre (p J : Subgroup (RelIso E E)) : Prop :=
  Opn p ∧ Alg J p ∧ Mini p J ∧ Full p J ∧ ∀ C, Opn C → Alg J C → ¬ Alg C J → Alg p C
theorem Node.exists_pre (P : PureAction V E) {J : Subgroup (RelIso E E)} (h : Node J) : ∃ p, Pre p J := by
  obtain ⟨p, oP, aP, mP, -, hp⟩ := Node.pred P h
  obtain ⟨p₁, o₁, h₁, a₁, f₁⟩ := P.exists_full oP h.1
  exact ⟨p₁, o₁, aP.trans a₁, mP.of_alg h₁ a₁, f₁, fun C oC aC nC => (hp C oC aC nC).left h₁⟩
theorem Pre.cj {p J : Subgroup (RelIso E E)} (h : Pre p J) (g : RelIso E E) : Pre (PureAction.cj g p) (PureAction.cj g J) := by
  obtain ⟨o, a, ⟨m1, m2⟩, f, c⟩ := h
  refine ⟨o.cj g, a.cj g, ⟨fun h => m1 ((alg_cj_iff g).mp h), fun C oC aC nC => ?_⟩, fun Y' oY' hY' aY' y hy => ?_,
    fun C oC aC nC => ?_⟩
  · rw [alg_cj_right, cj_inf, cj_inv_cancel]
    rw [← cj_inf, alg_cj_left] at aC
    rw [alg_cj_left] at nC
    exact m2 _ (oC.cj _) aC nC
  · have h1 : PureAction.cj g⁻¹ Y' ≤ p := fun x hx => by
      have := mem_cj.mp (hY' (mem_cj.mp hx))
      simpa [mul_assoc] using this
    obtain ⟨y', hy', h2⟩ := f _ (oY'.cj g⁻¹) h1 (by rwa [alg_cj_left] at aY') _ (mem_cj.mp hy)
    have h3 := mem_cj.mp hy'
    rw [inv_inv] at h3
    refine ⟨_, h3, mem_cj.mpr ?_⟩
    rwa [show g⁻¹ * (y⁻¹ * (g * y' * g⁻¹)) * g = (g⁻¹ * y * g)⁻¹ * y' by group]
  · rw [alg_cj_left] at aC ⊢
    exact c _ (oC.cj _) aC fun h => nC (by rwa [alg_cj_right])
def cjs (p J : Subgroup (RelIso E E)) : Set (Subgroup (RelIso E E)) := {j | ∃ g ∈ p, cj g J = j}
theorem Pre.unique {p p' J : Subgroup (RelIso E E)} (h : Pre p J) (h' : Pre p' J) : cjs p J = cjs p' J := by
  have key : ∀ {p p' : Subgroup (RelIso E E)}, Pre p J → Pre p' J → cjs p J ⊆ cjs p' J := by
    rintro p p' h h' _ ⟨g, hg, rfl⟩
    have a1 : Alg p p' := h.2.2.2.2 p' h'.1 h'.2.1 h'.2.2.1.1
    obtain ⟨g', hg', h1⟩ := h.2.2.2.1 (p ⊓ p') (h.1.inf h'.1) inf_le_left ((Alg.of_le le_rfl).inf a1) g hg
    refine ⟨g', hg'.2, ?_⟩
    rw [show g' = g * (g⁻¹ * g') by group, ← cj_mul, cj_self h1]
  exact (key h h').antisymm (key h' h)
open Classical in
noncomputable def nu (J : Subgroup (RelIso E E)) : Set (Subgroup (RelIso E E)) :=
  if h : ∃ p, Pre p J then cjs h.choose J else ∅
theorem Pre.nu_eq {p J : Subgroup (RelIso E E)} (h : Pre p J) : nu J = cjs p J := by
  have h1 : ∃ p, Pre p J := ⟨p, h⟩
  rw [nu, dif_pos h1]
  exact h1.choose_spec.unique h
theorem cjs_cj (g : RelIso E E) (p J : Subgroup (RelIso E E)) : cjs (cj g p) (cj g J) = cj g '' cjs p J := by
  ext j
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨_, ⟨_, mem_cj.mp ha, rfl⟩, ?_⟩
    rw [cj_mul, cj_mul]; congr 1; group
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨g * a * g⁻¹, mem_cj.mpr (by simpa [mul_assoc] using ha), ?_⟩
    rw [cj_mul, cj_mul]; congr 1; group
theorem nu_cj (P : PureAction V E) {J : Subgroup (RelIso E E)} (h : Node J) (g : RelIso E E) :
    nu (cj g J) = cj g '' nu J := by
  obtain ⟨p, hp⟩ := h.exists_pre P
  rw [(hp.cj g).nu_eq, hp.nu_eq, cjs_cj]
theorem mem_nu (P : PureAction V E) {J : Subgroup (RelIso E E)} (h : Node J) : J ∈ nu J := by
  obtain ⟨p, hp⟩ := h.exists_pre P
  rw [hp.nu_eq]; exact ⟨1, p.one_mem, cj_one J⟩
def nst (ν : Set (Subgroup (RelIso E E))) : Subgroup (RelIso E E) where
  carrier := {g | cj g '' ν = ν}
  one_mem' := by
    show cj 1 '' ν = ν
    rw [show cj (1 : RelIso E E) = id from funext cj_one, Set.image_id]
  mul_mem' {a b} ha hb := by
    show cj (a * b) '' ν = ν
    rw [show cj (a * b) = cj a ∘ cj b from funext fun Q => (cj_mul a b Q).symm, Set.image_comp, hb, ha]
  inv_mem' {a} ha := by
    show cj a⁻¹ '' ν = ν
    conv_lhs => rw [← show cj a '' ν = ν from ha]
    rw [← Set.image_comp, show cj a⁻¹ ∘ cj a = id from funext (cj_inv_cancel a), Set.image_id]
theorem Pre.le_nst {p J : Subgroup (RelIso E E)} (h : Pre p J) : p ≤ nst (nu J) := fun g hg => by
  show PureAction.cj g '' nu J = nu J
  rw [h.nu_eq, ← cjs_cj, cj_self hg]
  ext j
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a * g, p.mul_mem ha hg, (cj_mul _ _ _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a * g⁻¹, p.mul_mem ha (p.inv_mem hg), by rw [cj_mul, inv_mul_cancel_right]⟩
theorem CNode.sm (P : PureAction V E) {J : Subgroup (RelIso E E)} (h : CNode J) :
    SM (orb (nst (nu J)) ((1 : RelIso E E) : RelIso E E ⧸ J)) := by
  obtain ⟨p, hp⟩ := h.1.exists_pre P
  have e : orb (nst (nu J)) ((1 : RelIso E E) : RelIso E E ⧸ J) = orb p ((1 : RelIso E E) : RelIso E E ⧸ J) := by
    refine Set.Subset.antisymm ?_ (orb_mono hp.le_nst _)
    rintro _ ⟨g, hg, rfl⟩
    have h1 : PureAction.cj g J ∈ nu J := by
      rw [← show PureAction.cj g '' nu J = nu J from hg]; exact Set.mem_image_of_mem _ (mem_nu P h.1)
    rw [hp.nu_eq] at h1
    obtain ⟨a, ha, h2⟩ := h1
    refine ⟨a, ha, ?_⟩
    have h3 : a⁻¹ * g ∈ J := h.mem_of_cj (by rw [← cj_mul, ← h2, cj_inv_cancel])
    show ((a * 1 : RelIso E E) : RelIso E E ⧸ J) = ((g * 1 : RelIso E E) : RelIso E E ⧸ J)
    rw [mul_one, mul_one]; exact QuotientGroup.eq.mpr h3
  rw [e]
  exact P.sm_orb hp.1 h.1.1 hp.2.2.1 hp.2.2.2.1
theorem opn_nst (P : PureAction V E) {J : Subgroup (RelIso E E)} (h : Node J) : Opn (nst (nu J)) := by
  obtain ⟨p, hp⟩ := h.exists_pre P
  exact hp.1.mono hp.le_nst
theorem CNode.transitive (P : PureAction V E) {J j j' Z : Subgroup (RelIso E E)} (h : CNode J) (hZ : Opn Z)
    (hZν : Z ≤ nst (nu J)) (hj : j ∈ nu J) (hj' : j' ∈ nu J) (n : ¬ Alg Z j) (n' : ¬ Alg Z j') : ∃ z ∈ Z, PureAction.cj z j = j' := by
  obtain ⟨p, hp⟩ := h.1.exists_pre P
  rw [hp.nu_eq] at hj hj'
  obtain ⟨a, ha, rfl⟩ := hj
  obtain ⟨b, hb, rfl⟩ := hj'
  obtain ⟨z, hz, h1⟩ := (h.sm P).transitive hZ hZν (mem_orb_one (hp.le_nst ha)) (mem_orb_one (hp.le_nst hb))
    (by rwa [stab_smul_one]) (by rwa [stab_smul_one])
  exact ⟨z, hz, by rw [← stab_smul_one b, ← h1, stabilizer_smul_point, stab_smul_one]⟩
theorem CNode.alg_nst (P : PureAction V E) {J C : Subgroup (RelIso E E)} (h : CNode J) (oC : Opn C) (aC : Alg J C)
    (nC : ¬ Alg C J) : Alg (nst (nu J)) C := by
  obtain ⟨p, hp⟩ := h.1.exists_pre P
  by_contra hn
  have h1 := (h.sm P).exchange (opn_nst P h.1) le_rfl oC (aC.left inf_le_right) hn
  exact hp.2.2.1.1 (((Alg.of_le hp.le_nst).inf (hp.2.2.2.2 C oC aC nC)).trans h1)
end PureAction
theorem exists_orderIso_extends {k : ℕ} (u v : Fin k → ℚ) (hu : StrictMono u) (hv : StrictMono v) :
    ∃ g : ℚ ≃o ℚ, ∀ i, g (u i) = v i := by
  classical
  let p0 : Order.PartialIso ℚ ℚ := ⟨Finset.univ.image fun i => (u i, v i), by
    intro p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    change cmp (u i) (u j) = cmp (v i) (v j)
    rw [hu.cmp_map_eq, hv.cmp_map_eq]⟩
  let cof : ℚ ⊕ ℚ → Order.Cofinal (Order.PartialIso ℚ ℚ) := fun p =>
    Sum.recOn p (Order.PartialIso.definedAtLeft ℚ) (Order.PartialIso.definedAtRight ℚ)
  let I : Order.Ideal (Order.PartialIso ℚ ℚ) := Order.idealOfCofinals p0 cof
  let F := fun a => Order.PartialIso.funOfIdeal a I (Order.cofinal_meets_idealOfCofinals _ cof (Sum.inl a))
  let G := fun b => Order.PartialIso.invOfIdeal b I (Order.cofinal_meets_idealOfCofinals _ cof (Sum.inr b))
  refine ⟨OrderIso.ofCmpEqCmp (fun a => (F a).val) (fun b => (G b).val) fun a b => ?_, fun i => ?_⟩
  · obtain ⟨f, hf, ha⟩ := (F a).prop
    obtain ⟨g, hg, hb⟩ := (G b).prop
    obtain ⟨m, _, fm, gm⟩ := I.directed _ hf _ hg
    exact m.prop (a, _) (fm ha) (_, b) (gm hb)
  · obtain ⟨f, hf, ha⟩ := (F (u i)).prop
    obtain ⟨m, _, fm, gm⟩ := I.directed _ hf _ (Order.mem_idealOfCofinals p0 cof)
    have h1 := m.prop (u i, _) (fm ha) (u i, v i) (gm (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have h2 : cmp (F (u i)).val (v i) = Ordering.eq := by rw [← h1]; exact cmp_self_eq_eq _
    exact cmp_eq_eq_iff _ _ |>.mp h2
def Er (r : Finset ℚ) : Subgroup (ℚ ≃o ℚ) where
  carrier := {g | ∀ a ∈ r, g a = a}
  one_mem' := fun a _ => rfl
  mul_mem' := fun {g h} hg hh a ha => by
    change (g * h) a = a
    rw [RelIso.mul_apply, hh a ha, hg a ha]
  inv_mem' := fun {g} hg a ha => by
    have h1 : g⁻¹ (g a) = a := RelIso.inv_apply_self g a
    rwa [hg a ha] at h1
def Elem (Γ : Type*) {S : Type*} [Group Γ] [MulAction Γ S] (X : Set S) (f : S → S) : Prop :=
  ∀ F : Finset S, (F : Set S) ⊆ X → ∃ γ : Γ, ∀ x ∈ F, f x = γ • x
def AlgOver (Γ : Type*) {S : Type*} [Group Γ] [MulAction Γ S] (X : Set S) (s : S) : Prop :=
  ∃ F : Finset S, (F : Set S) ⊆ X ∧ {t : S | ∃ γ : Γ, (∀ x ∈ F, γ • x = x) ∧ t = γ • s}.Finite
theorem exists_gap_sequences (r : Finset ℚ) : ∃ A : ℚ → ℕ → ℚ, (∀ x ∈ r, ∀ n, A x n = x) ∧
    (∀ x y m n, x < y → m < n → A x m < A y n) ∧
    ∀ g ∈ Er r, ∀ x n, A (g x) n = A x n := by
  classical
  let L : ℚ → Finset ℚ := fun x => r.filter (· < x)
  have hL : ∀ x b, b ∈ L x ↔ b ∈ r ∧ b < x := fun x b => Finset.mem_filter
  have ex : ∀ C : Finset ℚ, ∃ a : ℕ → ℚ, ∀ x, x ∉ r → L x = C → StrictMono a ∧ ∀ n, a n ∉ r ∧ L (a n) = C := by
    intro C
    by_cases hC : ∃ x, x ∉ r ∧ L x = C
    · obtain ⟨x, hx, hxC⟩ := hC
      let I := {y : ℚ // y ∉ r ∧ L y = C}
      haveI : Nonempty I := ⟨⟨x, hx, hxC⟩⟩
      haveI : NoMaxOrder I := ⟨fun y => by
        obtain ⟨z, hyz, hz⟩ : ∃ z, y.1 < z ∧ ∀ b ∈ r, y.1 < b → z < b := by
          by_cases hne : (r.filter (y.1 < ·)).Nonempty
          · obtain ⟨z, h1, h2⟩ := exists_between (show y.1 < (r.filter (y.1 < ·)).min' hne from
              (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2)
            exact ⟨z, h1, fun b hb hyb => h2.trans_le (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hb, hyb⟩))⟩
          · exact ⟨y.1 + 1, by linarith, fun b hb hyb => (hne ⟨b, Finset.mem_filter.mpr ⟨hb, hyb⟩⟩).elim⟩
        refine ⟨⟨z, fun hzr => lt_irrefl z (hz z hzr hyz), ?_⟩, hyz⟩
        rw [← y.2.2]
        ext b
        rw [hL, hL]
        refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, h.2.trans hyz⟩⟩
        by_contra hb
        rcases (not_lt.mp hb).lt_or_eq with h3 | h3
        · exact lt_asymm h.2 (hz b h.1 h3)
        · exact y.2.1 (h3 ▸ h.1)⟩
      obtain ⟨a, ha⟩ := Nat.exists_strictMono I
      exact ⟨fun n => (a n).1, fun _ _ _ => ⟨fun i j hij => ha hij, fun n => (a n).2⟩⟩
    · exact ⟨fun _ => 0, fun x hx hxC => (hC ⟨x, hx, hxC⟩).elim⟩
  choose a ha using ex
  have hout : ∀ x, x ∉ r → ∀ n, a (L x) n ∉ r ∧ L (a (L x) n) = L x := fun x hx => (ha (L x) x hx rfl).2
  have up : ∀ x, x ∉ r → ∀ n, ∀ b ∈ r, b < x → b < a (L x) n := by
    intro x hx n b hb hbx
    have h1 : b ∈ L (a (L x) n) := by rw [(hout x hx n).2]; exact (hL _ _).mpr ⟨hb, hbx⟩
    exact ((hL _ _).mp h1).2
  have down : ∀ x, x ∉ r → ∀ n, ∀ b ∈ r, x ≤ b → a (L x) n < b := by
    intro x hx n b hb hxb
    rcases lt_trichotomy (a (L x) n) b with h | h | h
    · exact h
    · exact ((hout x hx n).1 (h ▸ hb)).elim
    · have h1 : b ∈ L (a (L x) n) := (hL _ _).mpr ⟨hb, h⟩
      rw [(hout x hx n).2] at h1
      exact (not_lt.mpr hxb ((hL _ _).mp h1).2).elim
  refine ⟨fun x n => if x ∈ r then x else a (L x) n, fun x hx n => if_pos hx, fun x y m n hxy hmn => ?_,
    fun g hg x n => ?_⟩
  · by_cases hx : x ∈ r <;> by_cases hy : y ∈ r
    · simpa only [if_pos hx, if_pos hy] using hxy
    · simpa only [if_pos hx, if_neg hy] using up y hy n x hx hxy
    · simpa only [if_neg hx, if_pos hy] using down x hx m y hy hxy.le
    · simp only [if_neg hx, if_neg hy]
      by_cases hE : L x = L y
      · rw [hE]; exact (ha (L y) y hy rfl).1 hmn
      · obtain ⟨b, hb, hbx⟩ : ∃ b ∈ L y, b ∉ L x := by
          by_contra hcon
          push Not at hcon
          refine hE (Finset.Subset.antisymm (fun b hb => ?_) hcon)
          exact (hL _ _).mpr ⟨((hL _ _).mp hb).1, ((hL _ _).mp hb).2.trans hxy⟩
        have hbr := ((hL _ _).mp hb).1
        have hxb : x ≤ b := not_lt.mp fun h => hbx ((hL _ _).mpr ⟨hbr, h⟩)
        exact (down x hx m b hbr hxb).trans (up y hy n b hbr ((hL _ _).mp hb).2)
  · have hgr : ∀ b ∈ r, g b = b := hg
    by_cases hx : x ∈ r
    · rw [hgr x hx]
    · have hgx : g x ∉ r := fun h => hx (by
        have h1 := hgr _ h
        rwa [g.injective h1] at h)
      have hLx : L (g x) = L x := by
        ext b
        rw [hL, hL]
        refine and_congr_right fun hb => ?_
        conv_lhs => rw [← hgr b hb]
        exact g.lt_iff_lt
      simp only [if_neg hx, if_neg hgx, hLx]
theorem closed_of_finitary {Q E : Type*} [TopologicalSpace E] [DiscreteTopology E] (X : Set (Q → E))
    (h : ∀ x : Q → E, (∀ Z : Finset Q, ∃ y ∈ X, ∀ q ∈ Z, y q = x q) → x ∈ X) : IsClosed X := by
  refine isClosed_of_closure_subset fun x hx => h x fun Z => ?_
  have ho : IsOpen (⋂ q ∈ Z, {y : Q → E | y q = x q}) :=
    isOpen_biInter_finset fun q _ => by
      have hc : Continuous fun y : Q → E => y q := continuous_apply q
      exact hc.isOpen_preimage {x q} (isOpen_discrete _)
  obtain ⟨y, hy, hyX⟩ := mem_closure_iff.mp hx _ ho (Set.mem_iInter₂.mpr fun q _ => rfl)
  exact ⟨y, hyX, fun q hq => Set.mem_iInter₂.mp hy q hq⟩
theorem fixed_rel_finite {Q E : Type*} (r : Finset ℚ) [MulAction (Er r) Q] [MulAction (Er r) E]
    (Φ : Q → Set E) (hfin : ∀ q, (Φ q).Finite)
    (hS : ∀ q, ∃ D : Finset ℚ, ∀ g : Er r, (∀ a ∈ D, g.1 a = a) → g • q = q ∧ ∀ e ∈ Φ q, g • e = e)
    (X : Set (Q → E)) (hX : ∀ x ∈ X, ∀ q, x q ∈ Φ q) (hne : X.Nonempty)
    (hinv : ∀ x ∈ X, ∀ g : Er r, (fun q => g⁻¹ • x (g • q)) ∈ X)
    (Z : Finset (Er r × Q)) : ∃ x ∈ X, ∀ p ∈ Z, x (p.1 • p.2) = p.1 • x p.2 := by
  classical
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨A, hAr, hAlt, hAg⟩ := exists_gap_sequences r
  choose S hS using hS
  have agree : ∀ (q : Q) (g h : Er r), (∀ a ∈ S q, g.1 a = h.1 a) → g⁻¹ • x0 (g • q) = h⁻¹ • x0 (h • q) := by
    intro q g h hgh
    obtain ⟨h1, h2⟩ := hS q (h⁻¹ * g) fun a ha => by
      change (h.1⁻¹ * g.1) a = a
      rw [RelIso.mul_apply, hgh a ha, RelIso.inv_apply_self]
    have h3 := h2 _ (hX _ (hinv x0 hx0 g) q)
    rw [mul_smul] at h1
    have h4 : g • q = h • q := inv_smul_eq_iff.mp h1
    rw [mul_smul, smul_inv_smul] at h3
    rw [← h3, h4]
  let D : Finset ℚ := r ∪ Z.biUnion fun p => S p.2
  let e := D.orderEmbOfFin rfl
  have hrange : ∀ b ∈ D, ∃ i, e i = b := by
    intro b hb
    have h1 : b ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hb
    exact h1
  have hg : ∀ t : Fin D.card → ℕ, ∃ g : Er r, StrictMono t → ∀ i, g.1 (e i) = A (e i) (t i) := by
    intro t
    by_cases ht : StrictMono t
    · obtain ⟨g, hg⟩ := exists_orderIso_extends (fun i => e i) (fun i => A (e i) (t i)) e.strictMono
        fun i j hij => hAlt _ _ _ _ (e.strictMono hij) (ht hij)
      refine ⟨⟨g, fun a ha => ?_⟩, fun _ => hg⟩
      obtain ⟨i, rfl⟩ := hrange a (Finset.mem_union_left _ ha)
      exact (hg i).trans (hAr _ ha _)
    · exact ⟨1, fun h => (ht h).elim⟩
  choose G hG using hg
  have _ : ∀ p : Z, Finite (Φ p.1.2) := fun p => (hfin _).to_subtype
  obtain ⟨f, hf, a, ha⟩ := ramsey_tuples (C := ∀ p : Z, Φ p.1.2) D.card fun t p =>
    ⟨(G t)⁻¹ • x0 (G t • p.1.2), hX _ (hinv x0 hx0 (G t)) _⟩
  let E' : Finset ℚ := D ∪ Z.biUnion fun p => D.image p.1.1
  let e' := E'.orderEmbOfFin rfl
  have hrange' : ∀ b ∈ E', ∃ i, e' i = b := by
    intro b hb
    have h1 : b ∈ Set.range e' := by rw [Finset.range_orderEmbOfFin]; exact hb
    exact h1
  obtain ⟨g0, hg0⟩ := exists_orderIso_extends (fun i => e' i) (fun i => A (e' i) (f i)) e'.strictMono
    fun i j hij => hAlt _ _ _ _ (e'.strictMono hij) (hf hij)
  let g : Er r := ⟨g0, fun a ha => by
    obtain ⟨i, rfl⟩ := hrange' a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
    exact (hg0 i).trans (hAr _ ha _)⟩
  have main : ∀ h : Er r, (∀ b ∈ D, h.1 b ∈ E') → ∀ p (hp : p ∈ Z),
      (g * h)⁻¹ • x0 ((g * h) • p.2) = (a ⟨p, hp⟩).1 := by
    intro h hE p hp
    have hs : ∀ i, ∃ j, e' j = h.1 (e i) := fun i => hrange' _ (hE _ (Finset.orderEmbOfFin_mem D rfl i))
    choose s hs using hs
    have hsm : StrictMono fun i => (s i : ℕ) := by
      intro i j hij
      have h1 : e' (s i) < e' (s j) := by
        rw [hs, hs]; exact h.1.strictMono (e.strictMono hij)
      exact e'.lt_iff_lt.mp h1
    have h1 := congrArg Subtype.val (congrFun (ha _ hsm) ⟨p, hp⟩)
    rw [← h1]
    refine agree _ _ _ fun b hb => ?_
    obtain ⟨i, rfl⟩ := hrange b (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hb⟩))
    rw [hG _ (hf.comp hsm)]
    change (g0 * h.1) (e i) = _
    rw [RelIso.mul_apply, ← hs]
    refine (hg0 (s i)).trans ?_
    rw [hs, hAg _ h.2]
    rfl
  refine ⟨fun q => g⁻¹ • x0 (g • q), hinv x0 hx0 g, fun p hp => ?_⟩
  have h1 := main p.1 (fun b hb => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hb⟩)) p hp
  have h2 := main 1 (fun b hb => Finset.mem_union_left _ hb) p hp
  rw [mul_one] at h2
  change g⁻¹ • x0 (g • p.1 • p.2) = p.1 • g⁻¹ • x0 (g • p.2)
  rw [h2, ← h1, mul_inv_rev, mul_smul p.1⁻¹, smul_inv_smul, mul_smul g]
theorem fixed_rel {Q E : Type*} (r : Finset ℚ) [MulAction (Er r) Q] [MulAction (Er r) E]
    (Φ : Q → Set E) (hfin : ∀ q, (Φ q).Finite)
    (hS : ∀ q, ∃ D : Finset ℚ, ∀ g : Er r, (∀ a ∈ D, g.1 a = a) → g • q = q ∧ ∀ e ∈ Φ q, g • e = e)
    (X : Set (Q → E)) (hX : ∀ x ∈ X, ∀ q, x q ∈ Φ q) (hne : X.Nonempty)
    (hinv : ∀ x ∈ X, ∀ g : Er r, (fun q => g⁻¹ • x (g • q)) ∈ X)
    (hcl : ∀ x : Q → E, (∀ Z : Finset Q, ∃ y ∈ X, ∀ q ∈ Z, y q = x q) → x ∈ X) :
    ∃ x ∈ X, ∀ (g : Er r) (q : Q), x (g • q) = g • x q := by
  let _ : TopologicalSpace E := ⊥
  have _ : DiscreteTopology E := ⟨rfl⟩
  have hK : IsCompact X := (isCompact_univ_pi fun q => (hfin q).isCompact).of_isClosed_subset
    (closed_of_finitary X hcl) fun x hx q _ => hX x hx q
  obtain ⟨x, hx, h⟩ := hK.inter_iInter_nonempty
    (fun p : Er r × Q => {x : Q → E | x (p.1 • p.2) = p.1 • x p.2})
    (fun p => isClosed_eq (continuous_apply _) (continuous_of_discreteTopology.comp (continuous_apply _))) fun u => by
      obtain ⟨x, hx, h⟩ := fixed_rel_finite r Φ hfin hS X hX hne hinv u
      exact ⟨x, hx, Set.mem_iInter₂.mpr h⟩
  exact ⟨x, hx, fun g q => Set.mem_iInter.mp h (g, q)⟩
section Extension
variable {Γ S : Type*} [Group Γ] [MulAction Γ S]
def Exts (Γ : Type*) {S : Type*} [Group Γ] [MulAction Γ S] (X : Set S) (f : S → S) :
    Set ({s | AlgOver Γ X s} → S) :=
  {y | ∀ (F : Finset {s | AlgOver Γ X s}) (B : Finset S), (B : Set S) ⊆ X →
    ∃ γ : Γ, (∀ s ∈ F, y s = γ • s.1) ∧ ∀ x ∈ B, f x = γ • x}
theorem exts_finitary (X : Set S) (f : S → S) (x : {s | AlgOver Γ X s} → S)
    (h : ∀ Z : Finset {s | AlgOver Γ X s}, ∃ y ∈ Exts Γ X f, ∀ q ∈ Z, y q = x q) : x ∈ Exts Γ X f := by
  intro F B hB
  obtain ⟨y, hy, hyx⟩ := h F
  obtain ⟨γ, h1, h2⟩ := hy F B hB
  exact ⟨γ, fun s hs => (hyx s hs).symm.trans (h1 s hs), h2⟩
theorem exts_values (X : Set S) (f : S → S) (hf : Elem Γ X f) :
    ∃ Φ : {s | AlgOver Γ X s} → Set S, (∀ s, (Φ s).Finite) ∧ (∀ y ∈ Exts Γ X f, ∀ s, y s ∈ Φ s) ∧
      (Exts Γ X f).Nonempty := by
  classical
  choose B hB hfin using fun s : {s | AlgOver Γ X s} => s.2
  choose γ hγ using fun s => hf (B s) (hB s)
  let Φ : {s | AlgOver Γ X s} → Set S := fun s => {t | ∃ δ : Γ, (∀ x ∈ B s, f x = δ • x) ∧ t = δ • s.1}
  have hΦ : ∀ s, (Φ s).Finite := by
    intro s
    refine ((hfin s).image (γ s • ·)).subset ?_
    rintro t ⟨δ, hδ, rfl⟩
    refine ⟨((γ s)⁻¹ * δ) • s.1, ⟨(γ s)⁻¹ * δ, fun x hx => ?_, rfl⟩, ?_⟩
    · rw [mul_smul, ← hδ x hx, hγ s x hx, inv_smul_smul]
    · change γ s • ((γ s)⁻¹ * δ) • s.1 = δ • s.1
      rw [mul_smul, smul_inv_smul]
  refine ⟨Φ, hΦ, fun y hy s => ?_, ?_⟩
  · obtain ⟨δ, h1, h2⟩ := hy {s} (B s) (hB s)
    exact ⟨δ, h2, h1 s (Finset.mem_singleton_self s)⟩
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  have hK : IsCompact (Set.univ.pi Φ) := isCompact_univ_pi fun s => (hΦ s).isCompact
  obtain ⟨y, _, hy⟩ := hK.inter_iInter_nonempty
    (fun p : Finset {s | AlgOver Γ X s} × {B : Finset S // (B : Set S) ⊆ X} =>
      {y : {s | AlgOver Γ X s} → S | ∃ δ : Γ, (∀ s ∈ p.1, y s = δ • s.1) ∧ ∀ x ∈ p.2.1, f x = δ • x})
    (fun p => closed_of_finitary _ fun x h => by
      obtain ⟨y, ⟨δ, h1, h2⟩, hyx⟩ := h p.1
      exact ⟨δ, fun s hs => (hyx s hs).symm.trans (h1 s hs), h2⟩) fun u => by
      let F := u.biUnion Prod.fst
      let C : Finset S := (u.biUnion fun p => p.2.1) ∪ F.biUnion B
      have hC : (C : Set S) ⊆ X := by
        intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
        · obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp h
          exact p.2.2 h
        · obtain ⟨s, _, h⟩ := Finset.mem_biUnion.mp h
          exact hB s h
      obtain ⟨δ, hδ⟩ := hf C hC
      refine ⟨fun s => if s ∈ F then δ • s.1 else γ s • s.1, fun s _ => ?_, Set.mem_iInter₂.mpr fun p hp => ?_⟩
      · by_cases hs : s ∈ F
        · simp only [if_pos hs]
          exact ⟨δ, fun x hx => hδ x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, hx⟩)), rfl⟩
        · simp only [if_neg hs]
          exact ⟨γ s, hγ s, rfl⟩
      · exact ⟨δ, fun s hs => if_pos (Finset.mem_biUnion.mpr ⟨p, hp, hs⟩), fun x hx =>
          hδ x (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩))⟩
  exact ⟨y, fun F C hC => Set.mem_iInter.mp hy (F, ⟨C, hC⟩)⟩
theorem algOver_of_mem {X : Set S} {x : S} (hx : x ∈ X) : AlgOver Γ X x := by
  refine ⟨{x}, by simpa using hx, (Set.finite_singleton x).subset ?_⟩
  rintro t ⟨γ, h, rfl⟩
  exact h x (Finset.mem_singleton_self x)
theorem exts_total (X : Set S) (f : S → S) (y : {s | AlgOver Γ X s} → S) (hy : y ∈ Exts Γ X f) :
    ∃ f' : S → S, Elem Γ {s | AlgOver Γ X s} f' ∧ (∀ x ∈ X, f' x = f x) ∧ ∀ s, f' s.1 = y s := by
  classical
  let f' : S → S := fun s => if h : AlgOver Γ X s then y ⟨s, h⟩ else s
  have h0 : ∀ s : {s | AlgOver Γ X s}, f' s.1 = y s := fun s => dif_pos s.2
  refine ⟨f', fun F hF => ?_, fun x hx => ?_, h0⟩
  · obtain ⟨γ, h1, _⟩ := hy (F.subtype fun s => s ∈ {s | AlgOver Γ X s}) ∅ (by simp)
    exact ⟨γ, fun x hx => (h0 ⟨x, hF hx⟩).trans (h1 ⟨x, hF hx⟩ (Finset.mem_subtype.mpr hx))⟩
  · obtain ⟨γ, h1, h2⟩ := hy {⟨x, algOver_of_mem hx⟩} {x} (by simpa using hx)
    rw [h2 x (Finset.mem_singleton_self x)]
    exact (h0 ⟨x, algOver_of_mem hx⟩).trans (h1 _ (Finset.mem_singleton_self _))
end Extension
theorem elem_extends_equivariant {Γ S : Type*} [Group Γ] [MulAction Γ S] (ρ ρ' : (ℚ ≃o ℚ) →* Γ)
    (hρ : ∀ s : S, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    (hρ' : ∀ s : S, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ' g • s = s)
    (r : Finset ℚ) (X : Set S) (f : S → S) (hf : Elem Γ X f)
    (hX : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ x ∈ X, ρ g • x ∈ X)
    (hfX : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ x ∈ X, f (ρ g • x) = ρ' g • f x) :
    ∃ f' : S → S, Elem Γ {s | AlgOver Γ X s} f' ∧ (∀ x ∈ X, f' x = f x) ∧
      ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ s, AlgOver Γ X s → f' (ρ g • s) = ρ' g • f' s := by
  classical
  obtain ⟨Φ, hfin, hΦ, hne⟩ := exts_values (Γ := Γ) X f hf
  have hcl : ∀ g : Er r, ∀ s, AlgOver Γ X s → AlgOver Γ X (ρ g.1 • s) := by
    rintro g s ⟨F, hF, hfin⟩
    refine ⟨F.image (ρ g.1 • ·), fun x hx => ?_, (hfin.image (ρ g.1 • ·)).subset ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hX g.1 g.2 z (hF hz)
    · rintro t ⟨γ, h, rfl⟩
      refine ⟨((ρ g.1)⁻¹ * γ * ρ g.1) • s, ⟨(ρ g.1)⁻¹ * γ * ρ g.1, fun x hx => ?_, rfl⟩, ?_⟩
      · rw [mul_smul, mul_smul, h _ (Finset.mem_image_of_mem _ hx), inv_smul_smul]
      · change ρ g.1 • ((ρ g.1)⁻¹ * γ * ρ g.1) • s = γ • ρ g.1 • s
        rw [mul_smul, mul_smul, smul_inv_smul]
  let _ : MulAction (Er r) {s | AlgOver Γ X s} :=
    { smul := fun g s => ⟨ρ g.1 • s.1, hcl g s.1 s.2⟩
      one_smul := fun s => Subtype.ext (by
        change ρ 1 • s.1 = s.1
        rw [map_one, one_smul])
      mul_smul := fun g h s => Subtype.ext (by
        change ρ (g.1 * h.1) • s.1 = ρ g.1 • ρ h.1 • s.1
        rw [map_mul, mul_smul]) }
  let _ : MulAction (Er r) S := MulAction.compHom S (ρ'.comp (Er r).subtype)
  have e1 : ∀ (g : Er r) (s : {s | AlgOver Γ X s}), (g • s).1 = ρ g.1 • s.1 := fun _ _ => rfl
  have e2 : ∀ (g : Er r) (s : S), g • s = ρ' g.1 • s := fun _ _ => rfl
  obtain ⟨y, hy, hyg⟩ := fixed_rel r Φ hfin (fun s => by
      obtain ⟨D, hD⟩ := hρ s.1
      choose D' hD' using hρ'
      refine ⟨D ∪ (hfin s).toFinset.biUnion D', fun g hg => ⟨Subtype.ext ?_, fun t ht => ?_⟩⟩
      · exact hD g.1 fun a ha => hg a (Finset.mem_union_left _ ha)
      · exact hD' t g.1 fun a ha => hg a (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, (hfin s).mem_toFinset.mpr ht, ha⟩))) (Exts Γ X f) hΦ hne (by
      intro y hy g F B hB
      obtain ⟨γ, h1, h2⟩ := hy (F.image (g • ·)) (B.image (ρ g.1 • ·)) (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact hX g.1 g.2 z (hB hz))
      have e3 : ∀ t : S, g⁻¹ • t = (ρ' g.1)⁻¹ • t := fun t => by
        rw [e2, ← map_inv]; rfl
      refine ⟨(ρ' g.1)⁻¹ * γ * ρ g.1, fun s hs => ?_, fun x hx => ?_⟩
      · change g⁻¹ • y (g • s) = _
        rw [h1 _ (Finset.mem_image_of_mem _ hs), e3, e1, mul_smul, mul_smul]
      · have h3 := h2 _ (Finset.mem_image_of_mem _ hx)
        rw [hfX g.1 g.2 x (hB hx)] at h3
        rw [mul_smul, mul_smul, ← h3, inv_smul_smul]) (exts_finitary X f)
  obtain ⟨f', h1, h2, h3⟩ := exts_total X f y hy
  refine ⟨f', h1, h2, fun g hg s hs => ?_⟩
  have h4 := hyg ⟨g, hg⟩ ⟨s, hs⟩
  rw [← h3, ← h3] at h4
  exact h4
section Coord
variable {Γ S : Type*} [Group Γ] [MulAction Γ S]
def Clo (Γ : Type*) {S : Type*} [Group Γ] [MulAction Γ S] (X : Set S) : Prop := ∀ s, AlgOver Γ X s → s ∈ X
theorem AlgOver.mono {X Y : Set S} (h : X ⊆ Y) {s : S} (hs : AlgOver Γ X s) : AlgOver Γ Y s :=
  let ⟨F, hF, h1⟩ := hs; ⟨F, hF.trans h, h1⟩
theorem AlgOver.of_mem {X : Set S} {s : S} (h : s ∈ X) : AlgOver Γ X s :=
  ⟨{s}, by simpa using h, (Set.finite_singleton s).subset fun t ⟨γ, h1, h2⟩ => by
    rw [h2]; exact h1 s (Finset.mem_singleton_self s)⟩
theorem AlgOver.smul {X : Set S} {s : S} (h : AlgOver Γ X s) (g : Γ) : AlgOver Γ ((g • ·) '' X) (g • s) := by
  classical
  obtain ⟨F, hF, h1⟩ := h
  refine ⟨F.image (g • ·), by rw [Finset.coe_image]; exact Set.image_mono hF, (h1.image (g • ·)).subset ?_⟩
  rintro _ ⟨γ, h2, rfl⟩
  refine ⟨(g⁻¹ * γ * g) • s, ⟨g⁻¹ * γ * g, fun x hx => ?_, rfl⟩, ?_⟩
  · have := h2 (g • x) (Finset.mem_image_of_mem _ hx)
    rw [mul_smul, mul_smul, this, inv_smul_smul]
  · show g • (g⁻¹ * γ * g) • s = γ • g • s
    rw [smul_smul, smul_smul]; congr 1; group
theorem Elem.mono {X Y : Set S} {f : S → S} (h : X ⊆ Y) (hf : Elem Γ Y f) : Elem Γ X f := fun F hF => hf F (hF.trans h)
theorem Elem.congr {X : Set S} {f f' : S → S} (hf : Elem Γ X f) (h : ∀ x ∈ X, f' x = f x) : Elem Γ X f' := fun F hF =>
  (hf F hF).imp fun _ h1 x hx => (h x (hF hx)).trans (h1 x hx)
theorem Elem.inj {X : Set S} {f : S → S} (hf : Elem Γ X f) {x y : S} (hx : x ∈ X) (hy : y ∈ X) (h : f x = f y) : x = y := by
  classical
  obtain ⟨γ, h1⟩ := hf {x, y} (by intro z; simp; rintro (rfl | rfl) <;> assumption)
  rw [h1 x (by simp), h1 y (by simp)] at h
  exact MulAction.injective γ h
theorem Elem.alg {X : Set S} {f : S → S} (hf : Elem Γ X f) {Y : Set S} (hY : Y ⊆ X) {s : S} (hs : s ∈ X)
    (h : AlgOver Γ Y s) : AlgOver Γ (f '' Y) (f s) := by
  classical
  obtain ⟨F, hF, h1⟩ := h
  obtain ⟨γ, h2⟩ := hf (insert s F) (by
    rw [Finset.coe_insert]; exact Set.insert_subset hs (hF.trans hY))
  have h3 : AlgOver Γ (F : Set S) s := ⟨F, le_rfl, h1⟩
  have h4 := h3.smul γ
  rw [h2 s (Finset.mem_insert_self _ _)]
  refine h4.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hF hx, h2 x (Finset.mem_insert_of_mem hx)⟩
theorem Elem.clo {X : Set S} {f : S → S} (hf : Elem Γ X f) (hX : Clo Γ X) : Clo Γ (f '' X) := by
  classical
  rintro s ⟨F, hF, h1⟩
  obtain ⟨F₀, hF₀, rfl⟩ : ∃ F₀ : Finset S, (F₀ : Set S) ⊆ X ∧ F₀.image f = F := by
    rw [Finset.subset_set_image_iff] at hF; exact hF
  obtain ⟨γ, h2⟩ := hf F₀ hF₀
  have h3 : AlgOver Γ ((F₀.image f : Finset S) : Set S) s := ⟨_, le_rfl, h1⟩
  have h4 := h3.smul γ⁻¹
  have h5 : AlgOver Γ (F₀ : Set S) (γ⁻¹ • s) := h4.mono (by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    show γ⁻¹ • f x ∈ _
    rw [h2 x hx, inv_smul_smul]; exact hx)
  obtain ⟨G, hG, h6⟩ := h5
  let O := h6.toFinset
  have hO : (O : Set S) ⊆ X := fun t ht => hX t (by
    obtain ⟨g, hg, rfl⟩ := h6.mem_toFinset.mp ht
    have h7 : AlgOver Γ (G : Set S) (γ⁻¹ • s) := ⟨G, le_rfl, h6⟩
    refine (h7.smul g).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    show g • x ∈ X
    rw [hg x hx]; exact hF₀ (hG hx))
  obtain ⟨δ, h7⟩ := hf (F₀ ∪ O) (by rw [Finset.coe_union]; exact Set.union_subset hF₀ hO)
  -- `δ` maps the orbit onto the orbit of `s`
  have h8 : δ⁻¹ • s ∈ O := by
    refine h6.mem_toFinset.mpr ⟨δ⁻¹ * γ, fun x hx => ?_, by rw [mul_smul, smul_inv_smul]⟩
    have hx' := hG hx
    rw [mul_smul, ← h2 x hx', h7 x (Finset.mem_union_left _ hx'), inv_smul_smul]
  exact ⟨δ⁻¹ • s, hO h8, by rw [h7 _ (Finset.mem_union_right _ h8), smul_inv_smul]⟩
structure Coord (Γ S : Type*) [Group Γ] [MulAction Γ S] where
  nd : S → Prop
  bs : S → S
  nd_smul : ∀ (γ : Γ) s, nd s → nd (γ • s)
  bs_smul : ∀ (γ : Γ) s, nd s → bs (γ • s) = γ • bs s
  bs_alg : ∀ s, nd s → AlgOver Γ {s} (bs s)
  new : ∀ (X D : Set S), Clo Γ X → (∀ d ∈ D, nd d ∧ bs d ∈ X) → ∀ s, nd s → AlgOver Γ (X ∪ D) s → s ∈ X ∨ s ∈ D
  trans : ∀ (F : Finset S) (s s' : S), nd s → nd s' → bs s = bs s' → bs s ∈ F → ¬ AlgOver Γ (F : Set S) s →
    ¬ AlgOver Γ (F : Set S) s' → ∃ γ : Γ, (∀ x ∈ F, γ • x = x) ∧ γ • s = s'
  clo : ∀ X : Set S, Clo Γ {s | AlgOver Γ X s}
variable (K : Coord Γ S)
theorem Coord.elem_union {X D : Set S} {f : S → S} (hf : Elem Γ X f) (hX : Clo Γ X)
    (hD : ∀ d ∈ D, K.nd d ∧ K.bs d ∈ X ∧ d ∉ X) (hfD : ∀ d ∈ D, K.nd (f d) ∧ K.bs (f d) = f (K.bs d) ∧ f d ∉ f '' X)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, f d = f d' → d = d') : Elem Γ (X ∪ D) f := by
  classical
  have hX' := hf.clo hX
  have key : ∀ (T : Finset S), (T : Set S) ⊆ D → ∀ F : Finset S, (F : Set S) ⊆ X → ∃ γ : Γ, ∀ x ∈ F ∪ T, f x = γ • x := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ F hF; rw [Finset.union_empty]; exact hf F hF
    | insert d T hd ih =>
      intro hT F hF
      rw [Finset.coe_insert, Set.insert_subset_iff] at hT
      obtain ⟨hdD, hTD⟩ := hT
      have hF' : ((insert (K.bs d) F : Finset S) : Set S) ⊆ X := by
        rw [Finset.coe_insert]; exact Set.insert_subset (hD d hdD).2.1 hF
      obtain ⟨γ, hγ⟩ := ih hTD _ hF'
      have m : K.bs d ∈ insert (K.bs d) F ∪ T := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      have n1 : ¬ AlgOver Γ ((insert (K.bs d) F ∪ T : Finset S) : Set S) d := fun h => by
        rcases K.new X T hX (fun d hd => ⟨(hD d (hTD hd)).1, (hD d (hTD hd)).2.1⟩) d (hD d hdD).1
          (h.mono (by rw [Finset.coe_union]; exact Set.union_subset_union_left _ hF')) with h1 | h1
        · exact (hD d hdD).2.2 h1
        · exact hd h1
      have n2 : ¬ AlgOver Γ ((insert (K.bs d) F ∪ T : Finset S) : Set S) (γ⁻¹ • f d) := fun h => by
        have h1 := h.smul γ
        rw [smul_inv_smul] at h1
        have h2 : AlgOver Γ (f '' X ∪ f '' T) (f d) := h1.mono (by
          rintro _ ⟨x, hx, rfl⟩
          show γ • x ∈ _
          rw [← hγ x hx]
          rcases Finset.mem_union.mp hx with hx | hx
          · exact .inl ⟨x, hF' hx, rfl⟩
          · exact .inr ⟨x, hx, rfl⟩)
        rcases K.new _ _ hX' (by
          rintro _ ⟨x, hx, rfl⟩
          have := hfD x (hTD hx)
          exact ⟨this.1, by rw [this.2.1]; exact Set.mem_image_of_mem _ (hD x (hTD hx)).2.1⟩) _ (hfD d hdD).1 h2 with h3 | h3
        · exact (hfD d hdD).2.2 h3
        · obtain ⟨x, hx, h4⟩ := h3
          exact hd (hinj x (hTD hx) d hdD h4 ▸ hx)
      have e : K.bs d = K.bs (γ⁻¹ • f d) := by
        rw [K.bs_smul _ _ (hfD d hdD).1, (hfD d hdD).2.1, hγ _ m, inv_smul_smul]
      obtain ⟨z, hz, h5⟩ := K.trans _ _ _ (hD d hdD).1 (K.nd_smul γ⁻¹ _ (hfD d hdD).1) e m n1 n2
      refine ⟨γ * z, fun x hx => ?_⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · rw [mul_smul, hz x (Finset.mem_union_left _ (Finset.mem_insert_of_mem hx))]
        exact hγ x (Finset.mem_union_left _ (Finset.mem_insert_of_mem hx))
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [mul_smul, h5, smul_inv_smul]
        · rw [mul_smul, hz x (Finset.mem_union_right _ hx)]
          exact hγ x (Finset.mem_union_right _ hx)
  intro F hF
  obtain ⟨γ, hγ⟩ := key (F.filter (· ∈ D)) (fun x hx => (Finset.mem_filter.mp hx).2) (F.filter (· ∈ X))
    fun x hx => (Finset.mem_filter.mp hx).2
  refine ⟨γ, fun x hx => hγ x ?_⟩
  rcases hF hx with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
structure Unif {W : Type*} [MulAction (ℚ ≃o ℚ) W] (ρ : (ℚ ≃o ℚ) →* Γ) (U : Set S) (c : S → W) : Prop where
  clo : Clo Γ U
  inv : ∀ g, ∀ x ∈ U, ρ g • x ∈ U
  equi : ∀ g, ∀ x ∈ U, K.nd x → c (ρ g • x) = g • c x
  inj : ∀ x ∈ U, ∀ y ∈ U, K.nd x → K.nd y → K.bs x = K.bs y → c x = c y → x = y
  surj : ∀ x ∈ U, K.nd x → ∀ w, ∃ y ∈ U, K.nd y ∧ K.bs y = K.bs x ∧ c y = w
structure Part (ρ ρ' : (ℚ ≃o ℚ) →* Γ) (r : Finset ℚ) (U U' : Set S) (X : Set S) (f : S → S) : Prop where
  sub : X ⊆ U
  clo : Clo Γ X
  inv : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ x ∈ X, ρ g • x ∈ X
  elem : Elem Γ X f
  maps : ∀ x ∈ X, f x ∈ U'
  equi : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ x ∈ X, f (ρ g • x) = ρ' g • f x
  all : ∀ v ∈ X, (∀ d ∈ U, K.nd d → K.bs d = v → d ∈ X) ∧ (∀ d ∈ U', K.nd d → K.bs d = f v → d ∈ f '' X) ∨
    ∀ d ∈ X, K.nd d → K.bs d ≠ v
theorem Elem.nd {X : Set S} {f : S → S} (hf : Elem Γ X f) {x : S} (hx : x ∈ X) : K.nd (f x) ↔ K.nd x := by
  obtain ⟨γ, h⟩ := hf {x} (by simpa using hx)
  rw [h x (Finset.mem_singleton_self x)]
  refine ⟨fun h => ?_, K.nd_smul γ x⟩
  have := K.nd_smul γ⁻¹ _ h
  rwa [inv_smul_smul] at this
theorem Elem.bs {X : Set S} {f : S → S} (hf : Elem Γ X f) {x : S} (hx : x ∈ X) (hx' : K.bs x ∈ X) (h : K.nd x) :
    K.bs (f x) = f (K.bs x) := by
  classical
  obtain ⟨γ, h1⟩ := hf {x, K.bs x} (by intro z; simp; rintro (rfl | rfl) <;> assumption)
  rw [h1 x (by simp), h1 _ (by simp), K.bs_smul γ x h]
theorem Coord.bs_mem {X : Set S} (hX : Clo Γ X) {x : S} (hx : x ∈ X) (h : K.nd x) : K.bs x ∈ X :=
  hX _ ((K.bs_alg x h).mono (by simpa using hx))
variable {W : Type*} [MulAction (ℚ ≃o ℚ) W]
theorem Part.step {ρ ρ' : (ℚ ≃o ℚ) →* Γ}
    (hρ : ∀ s : S, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    (hρ' : ∀ s : S, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ' g • s = s)
    {r : Finset ℚ} {U U' : Set S} {c c' : S → W} (hU : Unif K ρ U c) (hU' : Unif K ρ' U' c')
    (hne : ∀ d ∈ U, K.nd d → ∀ X f, Part K ρ ρ' r U U' X f → K.bs d ∈ X → ∃ d' ∈ U', K.nd d' ∧ K.bs d' = f (K.bs d))
    (hne' : ∀ d ∈ U', K.nd d → ∀ X f, Part K ρ ρ' r U U' X f → ∀ v ∈ X, f v = K.bs d → ∃ d' ∈ U, K.nd d' ∧ K.bs d' = v)
    {X : Set S} {f : S → S} (h : Part K ρ ρ' r U U' X f) :
    ∃ X' f', Part K ρ ρ' r U U' X' f' ∧ X ⊆ X' ∧ (∀ x ∈ X, f' x = f x) ∧
      (∀ d ∈ U, K.nd d → K.bs d ∈ X → d ∈ X') ∧ ∀ d ∈ U', K.nd d → K.bs d ∈ f '' X → d ∈ f' '' X' := by
  classical
  let D : Set S := {d | d ∈ U ∧ K.nd d ∧ K.bs d ∈ X ∧ d ∉ X}
  have hb : ∀ d ∈ D, ∃ d' ∈ U', K.nd d' ∧ K.bs d' = f (K.bs d) ∧ c' d' = c d := by
    rintro d ⟨hd, nd, bd, -⟩
    obtain ⟨e, he, ne, be⟩ := hne d hd nd X f h bd
    obtain ⟨y, hy, ny, by', cy⟩ := hU'.surj e he ne (c d)
    exact ⟨y, hy, ny, by'.trans be, cy⟩
  choose! β hβU hβn hβb hβc using hb
  let f₁ : S → S := fun s => if s ∈ D then β s else f s
  have f₁X : ∀ x ∈ X, f₁ x = f x := fun x hx => if_neg fun hd => hd.2.2.2 hx
  have f₁D : ∀ d ∈ D, f₁ d = β d := fun d hd => if_pos hd
  have none : ∀ d ∈ D, ∀ e ∈ X, K.nd e → K.bs e ≠ K.bs d := fun d hd =>
    ((h.all _ hd.2.2.1).resolve_left fun h1 => hd.2.2.2 (h1.1 d hd.1 hd.2.1 rfl))
  have e₁ : Elem Γ (X ∪ D) f₁ := by
    refine K.elem_union (h.elem.congr f₁X) h.clo (fun d hd => ⟨hd.2.1, hd.2.2.1, hd.2.2.2⟩) (fun d hd => ?_) ?_
    · rw [f₁D d hd, f₁X _ hd.2.2.1]
      refine ⟨hβn d hd, hβb d hd, ?_⟩
      rintro ⟨x, hx, h1⟩
      rw [f₁X x hx] at h1
      have nx : K.nd x := (Elem.nd K h.elem hx).mp (h1 ▸ hβn d hd)
      have bx := K.bs_mem h.clo hx nx
      have h2 := Elem.bs K h.elem hx bx nx
      rw [h1, hβb d hd] at h2
      exact none d hd x hx nx (h.elem.inj bx hd.2.2.1 h2.symm)
    · intro d hd d' hd' h1
      rw [f₁D d hd, f₁D d' hd'] at h1
      refine hU.inj d hd.1 d' hd'.1 hd.2.1 hd'.2.1 ?_ ?_
      · refine h.elem.inj hd.2.2.1 hd'.2.2.1 ?_
        rw [← hβb d hd, ← hβb d' hd', h1]
      · rw [← hβc d hd, ← hβc d' hd', h1]
  have DE : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ d ∈ D, ρ g • d ∈ D := by
    rintro g hg d ⟨hd, nd, bd, nX⟩
    refine ⟨hU.inv g d hd, K.nd_smul _ _ nd, by rw [K.bs_smul _ _ nd]; exact h.inv g hg _ bd, fun h1 => nX ?_⟩
    have := h.inv g⁻¹ (fun a ha => by
      have h2 : g⁻¹ (g a) = a := RelIso.inv_apply_self g a
      rwa [hg a ha] at h2) _ h1
    rwa [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at this
  obtain ⟨f₂, e₂, f₂X, q₂⟩ := elem_extends_equivariant ρ ρ' hρ hρ' r (X ∪ D) f₁ e₁
    (fun g hg x hx => hx.imp (h.inv g hg x) (DE g hg x)) (by
      rintro g hg x (hx | hx)
      · rw [f₁X x hx, f₁X _ (h.inv g hg x hx), h.equi g hg x hx]
      · rw [f₁D x hx, f₁D _ (DE g hg x hx)]
        have h1 := DE g hg x hx
        refine hU'.inj _ (hβU _ h1) _ (hU'.inv g _ (hβU x hx)) (hβn _ h1) (K.nd_smul _ _ (hβn x hx)) ?_ ?_
        · rw [hβb _ h1, K.bs_smul _ _ hx.2.1, K.bs_smul _ _ (hβn x hx), hβb x hx, h.equi g hg _ hx.2.2.1]
        · rw [hβc _ h1, hU.equi g x hx.1 hx.2.1, hU'.equi g _ (hβU x hx) (hβn x hx), hβc x hx])
  have XX : X ∪ D ⊆ {s | AlgOver Γ (X ∪ D) s} := fun _ => AlgOver.of_mem
  have f₂f : ∀ x ∈ X, f₂ x = f x := fun x hx => (f₂X x (.inl hx)).trans (f₁X x hx)
  have f₂β : ∀ d ∈ D, f₂ d = β d := fun d hd => (f₂X d (.inr hd)).trans (f₁D d hd)
  have imU : f₂ '' (X ∪ D) ⊆ U' := by
    rintro _ ⟨x, hx | hx, rfl⟩
    · rw [f₂f x hx]; exact h.maps x hx
    · rw [f₂β x hx]; exact hβU x hx
  have fw : ∀ d ∈ U, K.nd d → K.bs d ∈ X → d ∈ {s | AlgOver Γ (X ∪ D) s} := fun d hd nd bd => XX (by
    by_cases hX : d ∈ X
    · exact .inl hX
    · exact .inr ⟨hd, nd, bd, hX⟩)
  have bw : ∀ d ∈ U', K.nd d → K.bs d ∈ f '' X → d ∈ f₂ '' {s | AlgOver Γ (X ∪ D) s} := by
    rintro d hd nd ⟨v, hv, h1⟩
    rcases h.all v hv with h2 | h2
    · obtain ⟨x, hx, rfl⟩ := h2.2 d hd nd h1.symm
      exact ⟨x, XX (.inl hx), f₂f x hx⟩
    · obtain ⟨e, he, ne, be⟩ := hne' d hd nd X f h v hv h1
      obtain ⟨y, hy, ny, by', cy⟩ := hU.surj e he ne (c' d)
      have hyD : y ∈ D := ⟨hy, ny, by rw [by', be]; exact hv, fun hyX => h2 y hyX ny (by'.trans be)⟩
      refine ⟨y, XX (.inr hyD), ?_⟩
      rw [f₂β y hyD]
      refine hU'.inj _ (hβU y hyD) d hd (hβn y hyD) nd ?_ ?_
      · rw [hβb y hyD, by', be, h1]
      · rw [hβc y hyD, cy]
  refine ⟨{s | AlgOver Γ (X ∪ D) s}, f₂, ⟨fun s hs => ?_, K.clo _, fun g hg s hs => ?_, e₂, fun s hs => ?_, q₂, ?_⟩,
    fun x hx => XX (.inl hx), f₂f, fw, bw⟩
  · exact hU.clo s (AlgOver.mono (Set.union_subset h.sub fun d hd => hd.1) hs)
  · refine AlgOver.mono ?_ (AlgOver.smul hs (ρ g))
    rintro _ ⟨x, hx, rfl⟩
    exact hx.imp (h.inv g hg x) (DE g hg x)
  · exact hU'.clo _ ((e₂.alg XX hs hs).mono imU)
  · intro v hv
    by_cases hvX : v ∈ X
    · refine .inl ⟨fun d hd nd bd => fw d hd nd (bd ▸ hvX), fun d hd nd bd => bw d hd nd ?_⟩
      rw [bd, f₂f v hvX]; exact Set.mem_image_of_mem _ hvX
    · refine .inr fun d hd nd bd => hvX ?_
      rcases K.new X D h.clo (fun d hd => ⟨hd.2.1, hd.2.2.1⟩) d nd hd with h1 | h1
      · rw [← bd]; exact K.bs_mem h.clo h1 nd
      · rw [← bd]; exact h1.2.2.1
theorem Part.full {ρ ρ' : (ℚ ≃o ℚ) →* Γ}
    (hρ : ∀ s : S, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    (hρ' : ∀ s : S, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ' g • s = s)
    {r : Finset ℚ} {U U' : Set S} {c c' : S → W} (hU : Unif K ρ U c) (hU' : Unif K ρ' U' c')
    (hne : ∀ d ∈ U, K.nd d → ∀ X f, Part K ρ ρ' r U U' X f → K.bs d ∈ X → ∃ d' ∈ U', K.nd d' ∧ K.bs d' = f (K.bs d))
    (hne' : ∀ d ∈ U', K.nd d → ∀ X f, Part K ρ ρ' r U U' X f → ∀ v ∈ X, f v = K.bs d → ∃ d' ∈ U, K.nd d' ∧ K.bs d' = v)
    {X : Set S} {f : S → S} (h : Part K ρ ρ' r U U' X f) :
    ∃ X' f', Part K ρ ρ' r U U' X' f' ∧ X ⊆ X' ∧ (∀ x ∈ X, f' x = f x) ∧
      (∀ d ∈ U, K.nd d → K.bs d ∈ X' → d ∈ X') ∧ ∀ d ∈ U', K.nd d → K.bs d ∈ f' '' X' → d ∈ f' '' X' := by
  classical
  let PM := {p : Set S × (S → S) // Part K ρ ρ' r U U' p.1 p.2}
  have hs : ∀ p : PM, ∃ q : PM, p.1.1 ⊆ q.1.1 ∧ (∀ x ∈ p.1.1, q.1.2 x = p.1.2 x) ∧
      (∀ d ∈ U, K.nd d → K.bs d ∈ p.1.1 → d ∈ q.1.1) ∧
      ∀ d ∈ U', K.nd d → K.bs d ∈ p.1.2 '' p.1.1 → d ∈ q.1.2 '' q.1.1 := fun p => by
    obtain ⟨X', f', a, b⟩ := Part.step K hρ hρ' hU hU' hne hne' p.2
    exact ⟨⟨(X', f'), a⟩, b⟩
  choose nxt n1 n2 n3 n4 using hs
  let p : ℕ → PM := fun n => Nat.rec ⟨(X, f), h⟩ (fun _ q => nxt q) n
  have mono : ∀ n k, (p n).1.1 ⊆ (p (n + k)).1.1 ∧ ∀ x ∈ (p n).1.1, (p (n + k)).1.2 x = (p n).1.2 x := by
    intro n k
    induction k with
    | zero => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ k ih =>
      exact ⟨ih.1.trans (n1 (p (n + k))), fun x hx => (n2 (p (n + k)) x (ih.1 hx)).trans (ih.2 x hx)⟩
  have mono' : ∀ {n m}, n ≤ m → (p n).1.1 ⊆ (p m).1.1 ∧ ∀ x ∈ (p n).1.1, (p m).1.2 x = (p n).1.2 x := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact mono n k
  let X' : Set S := {x | ∃ n, x ∈ (p n).1.1}
  let f' : S → S := fun x => if hx : ∃ n, x ∈ (p n).1.1 then (p hx.choose).1.2 x else x
  have hf' : ∀ n, ∀ x ∈ (p n).1.1, f' x = (p n).1.2 x := by
    intro n x hx
    have h1 : ∃ n, x ∈ (p n).1.1 := ⟨n, hx⟩
    show dite _ _ _ = _
    rw [dif_pos h1]
    rcases le_total n h1.choose with h2 | h2
    · exact (mono' h2).2 x hx
    · exact ((mono' h2).2 x h1.choose_spec).symm
  have fin : ∀ F : Finset S, (F : Set S) ⊆ X' → ∃ n, (F : Set S) ⊆ (p n).1.1 := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | insert a F ha ih =>
      intro hF
      rw [Finset.coe_insert, Set.insert_subset_iff] at hF
      obtain ⟨n, hn⟩ := ih hF.2
      obtain ⟨m, hm⟩ := hF.1
      refine ⟨max n m, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨(mono' (le_max_right n m)).1 hm, hn.trans (mono' (le_max_left n m)).1⟩
  have fw : ∀ d ∈ U, K.nd d → K.bs d ∈ X' → d ∈ X' := fun d hd nd ⟨n, hn⟩ => ⟨n + 1, n3 (p n) d hd nd hn⟩
  have bw : ∀ d ∈ U', K.nd d → K.bs d ∈ f' '' X' → d ∈ f' '' X' := by
    rintro d hd nd ⟨v, ⟨n, hn⟩, h1⟩
    rw [hf' n v hn] at h1
    obtain ⟨x, hx, h2⟩ := n4 (p n) d hd nd ⟨v, hn, h1⟩
    exact ⟨x, ⟨n + 1, hx⟩, (hf' (n + 1) x hx).trans h2⟩
  refine ⟨X', f', ⟨fun x ⟨n, hn⟩ => (p n).2.sub hn, fun s ⟨F, hF, h1⟩ => ?_, fun g hg x ⟨n, hn⟩ => ⟨n, (p n).2.inv g hg x hn⟩,
    fun F hF => ?_, fun x ⟨n, hn⟩ => ?_, fun g hg x ⟨n, hn⟩ => ?_, fun v hv => .inl ⟨fun d hd nd bd => fw d hd nd (bd ▸ hv),
      fun d hd nd bd => bw d hd nd (bd ▸ Set.mem_image_of_mem _ hv)⟩⟩, fun x hx => ⟨0, hx⟩, hf' 0, fw, bw⟩
  · obtain ⟨n, hn⟩ := fin F hF
    exact ⟨n, (p n).2.clo s ⟨F, hn, h1⟩⟩
  · obtain ⟨n, hn⟩ := fin F hF
    obtain ⟨γ, h1⟩ := (p n).2.elem F hn
    exact ⟨γ, fun x hx => (hf' n x (hn hx)).trans (h1 x hx)⟩
  · rw [hf' n x hn]; exact (p n).2.maps x hn
  · rw [hf' n x hn, hf' n _ ((p n).2.inv g hg x hn)]; exact (p n).2.equi g hg x hn
end Coord
namespace PureAction
variable {V : Type} {E : V → V → Prop}
inductive Srt (E : V → V → Prop) : Type
  | pt (x : V) : Srt E
  | nd (J : Subgroup (RelIso E E)) (h : CNode J) : Srt E
  | vs (ν : Set (Subgroup (RelIso E E))) (h : ∃ J g, CNode J ∧ ν = cj g '' nu J) : Srt E
theorem Srt.nd_ext {J J' : Subgroup (RelIso E E)} {h : CNode J} {h' : CNode J'} (e : J = J') :
    Srt.nd J h = Srt.nd J' h' := by subst e; rfl
theorem Srt.vs_ext {ν ν' : Set (Subgroup (RelIso E E))} {h : ∃ J g, CNode J ∧ ν = cj g '' nu J}
    {h' : ∃ J g, CNode J ∧ ν' = cj g '' nu J} (e : ν = ν') : Srt.vs ν h = Srt.vs ν' h' := by subst e; rfl
theorem image_cj_mul (a b : RelIso E E) (ν : Set (Subgroup (RelIso E E))) : cj a '' (cj b '' ν) = cj (a * b) '' ν := by
  rw [← Set.image_comp]; congr 1; exact funext fun Q => cj_mul a b Q
theorem image_cj_one (ν : Set (Subgroup (RelIso E E))) : cj (1 : RelIso E E) '' ν = ν := by
  rw [show cj (1 : RelIso E E) = id from funext cj_one, Set.image_id]
instance : MulAction (RelIso E E) (Srt E) where
  smul γ s := match s with
    | .pt x => .pt (γ x)
    | .nd J h => .nd (cj γ J) (h.cj γ)
    | .vs ν h => .vs (cj γ '' ν) (by
        obtain ⟨J, g, h1, rfl⟩ := h
        exact ⟨J, γ * g, h1, image_cj_mul _ _ _⟩)
  one_smul s := by
    cases s with
    | pt x => rfl
    | nd J h => exact Srt.nd_ext (cj_one J)
    | vs ν h => exact Srt.vs_ext (image_cj_one ν)
  mul_smul a b s := by
    cases s with
    | pt x => rfl
    | nd J h => exact Srt.nd_ext (cj_mul a b J).symm
    | vs ν h => exact Srt.vs_ext (image_cj_mul a b ν).symm
noncomputable def Srt.bs : Srt E → Srt E
  | .nd J h => .vs (nu J) ⟨J, 1, h, (image_cj_one _).symm⟩
  | s => s
def Srt.isNd : Srt E → Prop
  | .nd _ _ => True
  | _ => False
abbrev sst (s : Srt E) : Subgroup (RelIso E E) := MulAction.stabilizer (RelIso E E) s
theorem sst_nd {J : Subgroup (RelIso E E)} (h : CNode J) : sst (.nd J h) = J := by
  ext g
  constructor
  · intro hg
    have h1 : Srt.nd (cj g J) (h.cj g) = Srt.nd J h := hg
    exact h.mem_of_cj (Srt.nd.inj h1)
  · exact fun hg => Srt.nd_ext (cj_self hg)
theorem sst_vs {ν : Set (Subgroup (RelIso E E))} (h : ∃ J g, CNode J ∧ ν = cj g '' nu J) : sst (.vs ν h) = nst ν := by
  ext g
  constructor
  · intro hg
    have h1 : g • Srt.vs ν h = Srt.vs ν h := hg
    exact Srt.vs.inj h1
  · exact fun hg => Srt.vs_ext hg
theorem opn_sst (P : PureAction V E) (s : Srt E) : Opn (sst s) := by
  cases s with
  | pt x => exact ⟨{x}, fun γ h => congrArg Srt.pt (h x (by simp))⟩
  | nd J h => rw [sst_nd]; exact h.1.1
  | vs ν h =>
    rw [sst_vs]
    obtain ⟨J, g, h1, rfl⟩ := h
    rw [← nu_cj P h1.1]; exact opn_nst P (h1.1.cj g)
def fx (F : Finset (Srt E)) : Subgroup (RelIso E E) where
  carrier := {γ | ∀ x ∈ F, γ • x = x}
  one_mem' := fun x _ => one_smul _ x
  mul_mem' {a b} ha hb := fun x hx => by rw [mul_smul, hb x hx, ha x hx]
  inv_mem' {a} ha := fun x hx => by rw [inv_smul_eq_iff, ha x hx]
theorem fx_anti {F G : Finset (Srt E)} (h : F ⊆ G) : fx G ≤ fx F := fun _ hg x hx => hg x (h hx)
theorem fx_le {F : Finset (Srt E)} {x : Srt E} (h : x ∈ F) : fx F ≤ sst x := fun _ hg => hg x h
theorem algOver_iff {X : Set (Srt E)} {s : Srt E} :
    AlgOver (RelIso E E) X s ↔ ∃ F : Finset (Srt E), (F : Set (Srt E)) ⊆ X ∧ Alg (fx F) (sst s) := by
  refine exists_congr fun F => and_congr_right fun _ => ?_
  rw [alg_iff_orb]
  have : {t : Srt E | ∃ γ : RelIso E E, (∀ x ∈ F, γ • x = x) ∧ t = γ • s} = orb (fx F) s := by
    ext t
    exact ⟨fun ⟨γ, h1, h2⟩ => ⟨γ, h1, h2.symm⟩, fun ⟨γ, h1, h2⟩ => ⟨γ, h1, h2.symm⟩⟩
  rw [this]
theorem algOver_one {X : Set (Srt E)} {x s : Srt E} (hx : x ∈ X) (h : Alg (sst x) (sst s)) :
    AlgOver (RelIso E E) X s :=
  algOver_iff.mpr ⟨{x}, by simpa using hx, h.left (fx_le (Finset.mem_singleton_self x))⟩
theorem alg_fx {Y : Subgroup (RelIso E E)} {F : Finset (Srt E)} (h : ∀ x ∈ F, Alg Y (sst x)) : Alg Y (fx F) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact Alg.of_le fun _ _ x hx => absurd hx (Finset.notMem_empty x)
  | insert a F ha ih =>
    refine ((h a (Finset.mem_insert_self a F)).inf (ih fun x hx => h x (Finset.mem_insert_of_mem hx))).right ?_
    intro g hg x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hg.1
    · exact hg.2 x hx
theorem opn_fx (P : PureAction V E) (F : Finset (Srt E)) : Opn (fx F) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact opn_top.mono fun _ _ x hx => absurd hx (Finset.notMem_empty x)
  | insert a F ha ih =>
    refine ((opn_sst P a).inf ih).mono fun g hg x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hg.1
    · exact hg.2 x hx
theorem algOver_clo (X : Set (Srt E)) : Clo (RelIso E E) {s | AlgOver (RelIso E E) X s} := by
  classical
  intro s hs
  obtain ⟨F, hF, h1⟩ := algOver_iff.mp hs
  choose! G hG hG' using fun x (hx : x ∈ F) => algOver_iff.mp (hF hx)
  refine algOver_iff.mpr ⟨F.biUnion G, fun y hy => ?_, (alg_fx fun x hx => ?_).trans h1⟩
  · obtain ⟨x, hx, h2⟩ := Finset.mem_biUnion.mp hy
    exact hG x hx h2
  · exact (hG' x hx).left (fx_anti (Finset.subset_biUnion_of_mem G hx))
theorem Node.alg_fx (P : PureAction V E) {J : Subgroup (RelIso E E)} (h : Node J) {F : Finset (Srt E)}
    (hF : Alg (fx F) J) : ∃ x ∈ F, Alg (sst x) J := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd (hF.left fun _ _ x hx => absurd hx (Finset.notMem_empty x)) h.2.1
  | insert a F ha ih =>
    have h1 : Alg (sst a ⊓ fx F) J := hF.left fun g hg x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hg.1
      · exact hg.2 x hx
    rcases Node.prime P h (opn_sst P a) (opn_fx P F) h1 with h2 | h2
    · exact ⟨a, Finset.mem_insert_self a F, h2⟩
    · obtain ⟨x, hx, h3⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, h3⟩
theorem CNode.alg_bs (P : PureAction V E) {J : Subgroup (RelIso E E)} (h : CNode J) : Alg J (nst (nu J)) := by
  obtain ⟨p, hp⟩ := h.1.exists_pre P
  exact hp.2.1.right hp.le_nst
noncomputable def coord (P : PureAction V E) : Coord (RelIso E E) (Srt E) where
  nd := Srt.isNd
  bs := Srt.bs
  nd_smul γ s h := by cases s <;> first | exact h | exact trivial
  bs_smul γ s h := by
    cases s with
    | pt x => rfl
    | nd J hJ => exact Srt.vs_ext (nu_cj P hJ.1 γ)
    | vs ν h => rfl
  bs_alg s h := by
    cases s with
    | nd J hJ =>
      refine algOver_one (Set.mem_singleton _) ?_
      show Alg _ (sst (Srt.vs _ _))
      rw [sst_nd, sst_vs]; exact hJ.alg_bs P
    | pt x => exact h.elim
    | vs ν h' => exact h.elim
  new X D hX hD s h hs := by
    cases s with
    | pt x => exact h.elim
    | vs ν h' => exact h.elim
    | nd J hJ =>
      obtain ⟨F, hF, h1⟩ := algOver_iff.mp hs
      rw [sst_nd] at h1
      obtain ⟨x, hx, h2⟩ := hJ.1.alg_fx P h1
      rcases hF hx with h3 | h3
      · exact .inl (hX _ (algOver_one h3 (by rwa [sst_nd])))
      · obtain ⟨h4, h5⟩ := hD x h3
        cases x with
        | pt x => exact h4.elim
        | vs ν h' => exact h4.elim
        | nd d hd =>
          rw [sst_nd] at h2
          by_cases e : d = J
          · subst e; exact .inr h3
          · refine .inl (hX _ (algOver_one h5 ?_))
            show Alg (sst (Srt.vs _ _)) _
            rw [sst_nd, sst_vs]
            exact hd.alg_nst P hJ.1.1 h2 fun h6 => e (hd.eq hJ h2 h6)
  trans F s s' h h' e hb n n' := by
    cases s with
    | pt x => exact h.elim
    | vs ν h' => exact h.elim
    | nd j hj =>
      cases s' with
      | pt x => exact h'.elim
      | vs ν h' => exact h'.elim
      | nd j' hj' =>
        have e' : nu j = nu j' := Srt.vs.inj e
        have h1 : fx F ≤ nst (nu j) := by
          have := fx_le hb
          rwa [show sst (Srt.nd j hj).bs = nst (nu j) from sst_vs _] at this
        obtain ⟨z, hz, h2⟩ := hj.transitive P (opn_fx P F) h1 (mem_nu P hj.1) (by rw [e']; exact mem_nu P hj'.1)
          (fun h => n (algOver_iff.mpr ⟨F, le_rfl, by rwa [sst_nd]⟩))
          (fun h => n' (algOver_iff.mpr ⟨F, le_rfl, by rwa [sst_nd]⟩))
        exact ⟨z, hz, Srt.nd_ext h2⟩
  clo := algOver_clo
theorem join_alg (P : PureAction V E) {X : Set (Srt E)} : ∀ l : List (Subgroup (RelIso E E)),
    (∀ B ∈ l, Node B ∧ ∀ h : CNode (hat B), Srt.nd (hat B) h ∈ X) →
    ∃ F : Finset (Srt E), (F : Set (Srt E)) ⊆ X ∧ Alg (fx F) (join l) := by
  classical
  intro l
  induction l with
  | nil => exact fun _ => ⟨∅, by simp, Alg.of_le le_top⟩
  | cons B l ih =>
    intro h
    obtain ⟨F, hF, h1⟩ := ih fun B hB => h B (by simp [hB])
    obtain ⟨nB, h2⟩ := h B (by simp)
    obtain ⟨c1, c2, c3⟩ := nB.canon P
    refine ⟨insert (.nd _ c1) F, ?_, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset (h2 c1) hF
    · refine Alg.inf ?_ (h1.left (fx_anti (Finset.subset_insert _ _)))
      have := (Alg.of_le (fx_le (Finset.mem_insert_self (Srt.nd _ c1) F)))
      rw [sst_nd] at this
      exact this.trans c3
theorem reach (P : PureAction V E) {U X : Set (Srt E)} (hU : Clo (RelIso E E) U) (hX : Clo (RelIso E E) X)
    (h : ∀ d ∈ U, d.isNd → d.bs ∈ X → d ∈ X) : (∀ d ∈ U, d.isNd → d ∈ X) ∧ ∀ x, Srt.pt x ∈ U → Srt.pt x ∈ X := by
  have nodes : ∀ J (hJ : CNode J), Srt.nd J hJ ∈ U → Srt.nd J hJ ∈ X := by
    intro J₀ hJ₀ hU₀
    by_contra hn
    obtain ⟨J, ⟨⟨hJ, hJU, hJX⟩, aJ⟩, hmin⟩ := P.exists_min hJ₀.1.1
      (fun C => (∃ hC : CNode C, Srt.nd C hC ∈ U ∧ Srt.nd C hC ∉ X) ∧ Alg J₀ C)
      (fun C ⟨⟨hC, _⟩, a⟩ => ⟨hC.1.1, a⟩) (C₀ := J₀) ⟨⟨hJ₀, hU₀, hn⟩, Alg.of_le le_rfl⟩
    obtain ⟨p, hp⟩ := hJ.1.exists_pre P
    obtain ⟨l, hl, a1, a2⟩ := P.exists_nodes hp.1
    have mem : ∀ (l : List (Subgroup (RelIso E E))), Alg p (join l) → ∀ B ∈ l, Alg p B := by
      intro l
      induction l with
      | nil => intro _ B hB; exact absurd hB (by simp)
      | cons A l ih =>
        intro ha B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact ha.right inf_le_left
        · exact ih (ha.right inf_le_right) B hB
    obtain ⟨F, hF, h1⟩ := join_alg P (X := X) l fun B hB => ⟨hl B hB, fun hc => by
      obtain ⟨-, c2, -⟩ := (hl B hB).canon P
      have aB : Alg p (hat B) := (mem l a1 B hB).trans c2
      have aJB : Alg J (hat B) := hp.2.1.trans aB
      by_contra hBX
      have h2 := hmin (hat B) ⟨⟨hc, hU _ (algOver_one hJU (by rwa [sst_nd, sst_nd])), hBX⟩, aJ.trans aJB⟩ aJB
      exact hp.2.2.1.1 (aB.trans h2)⟩
    refine hJX (h _ hJU trivial (hX _ (algOver_iff.mpr ⟨F, hF, ?_⟩)))
    show Alg _ (sst (Srt.vs _ _))
    rw [sst_vs]
    exact (h1.trans a2).right hp.le_nst
  refine ⟨fun d hd nd => ?_, fun x hx => ?_⟩
  · cases d with
    | pt x => exact nd.elim
    | vs ν h' => exact nd.elim
    | nd J hJ => exact nodes J hJ hd
  · obtain ⟨l, hl, a1, a2⟩ := P.exists_nodes (opn_sst P (Srt.pt x))
    have mem : ∀ (l : List (Subgroup (RelIso E E))), Alg (sst (Srt.pt x)) (join l) → ∀ B ∈ l, Alg (sst (Srt.pt x)) B := by
      intro l
      induction l with
      | nil => intro _ B hB; exact absurd hB (by simp)
      | cons A l ih =>
        intro ha B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact ha.right inf_le_left
        · exact ih (ha.right inf_le_right) B hB
    obtain ⟨F, hF, h1⟩ := join_alg P (X := X) l fun B hB => ⟨hl B hB, fun hc => by
      obtain ⟨-, c2, -⟩ := (hl B hB).canon P
      refine nodes _ hc (hU _ (algOver_one hx ?_))
      rw [sst_nd]; exact (mem l a1 B hB).trans c2⟩
    exact hX _ (algOver_iff.mpr ⟨F, hF, h1.trans a2⟩)
end PureAction
namespace PureAction
variable {V : Type} {E : V → V → Prop}
def Rich (U : Set (Srt E)) : Prop := ∀ s : Srt E, s.isNd → s.bs ∈ U → ∃ y ∈ U, y.isNd ∧ y.bs = s.bs
theorem total (P : PureAction V E) {W : Type*} [MulAction (ℚ ≃o ℚ) W] {ρ ρ' : (ℚ ≃o ℚ) →* RelIso E E}
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    (hρ' : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ' g • s = s)
    {r : Finset ℚ} {U U' : Set (Srt E)} {c c' : Srt E → W} (hU : Unif P.coord ρ U c) (hU' : Unif P.coord ρ' U' c')
    (rU : Rich U) (rU' : Rich U') {X : Set (Srt E)} {f : Srt E → Srt E} (h : Part P.coord ρ ρ' r U U' X f) :
    ∃ X' f', Part P.coord ρ ρ' r U U' X' f' ∧ X ⊆ X' ∧ (∀ x ∈ X, f' x = f x) ∧
      (∀ x, Srt.pt x ∈ U → Srt.pt x ∈ X') ∧ ∀ x, Srt.pt x ∈ U' → Srt.pt x ∈ f' '' X' := by
  have move : ∀ (γ : RelIso E E) (d : Srt E), d.isNd → (γ • d).isNd ∧ (γ • d).bs = γ • d.bs := fun γ d nd =>
    ⟨P.coord.nd_smul γ d nd, P.coord.bs_smul γ d nd⟩
  obtain ⟨X', f', h', hX, hf, fw, bw⟩ := Part.full P.coord hρ hρ' hU hU' (fun d hd nd X f h hb => by
      obtain ⟨γ, h1⟩ := h.elem {d.bs} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hb)
      have h2 := h1 _ (Finset.mem_singleton_self _)
      obtain ⟨y, hy, ny, by'⟩ := rU' (γ • d) (move γ d nd).1 (by rw [(move γ d nd).2, ← h2]; exact h.maps _ hb)
      exact ⟨y, hy, ny, by'.trans ((move γ d nd).2.trans h2.symm)⟩) (fun d hd nd X f h v hv h1 => by
      obtain ⟨γ, h2⟩ := h.elem {v} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hv)
      have h3 : v = γ⁻¹ • Srt.bs d := by
        rw [← show f v = Srt.bs d from h1, h2 _ (Finset.mem_singleton_self _), inv_smul_smul]
      have h4 := move γ⁻¹ d nd
      obtain ⟨y, hy, ny, by'⟩ := rU (γ⁻¹ • d) h4.1 (by rw [h4.2, ← h3]; exact h.sub hv)
      exact ⟨y, hy, ny, by'.trans (h4.2.trans h3.symm)⟩) h
  exact ⟨X', f', h', hX, hf, (P.reach hU.clo h'.clo fw).2, (P.reach hU'.clo (h'.elem.clo h'.clo) bw).2⟩
theorem fixed_of_alg_empty (P : PureAction V E) {s : Srt E} (h : AlgOver (RelIso E E) ∅ s) (π : Equiv.Perm ℕ) :
    P.hom π • s = s := by
  obtain ⟨F, hF, h1⟩ := algOver_iff.mp h
  have h2 : Alg ⊤ (sst s) := h1.left fun g _ x hx => absurd (hF hx) (Set.notMem_empty x)
  have h3 := P.ls_subset_of_alg (F := ∅) (Y := ⊤) (opn_sst P s) (fun _ _ => Subgroup.mem_top _) h2
  exact P.ls_supports (opn_sst P s) π fun a ha => absurd (h3 ha) (Finset.notMem_empty a)
theorem uniform_unique (P P' : PureAction V E) {W : Type*} [MulAction (ℚ ≃o ℚ) W] {ρ ρ' : (ℚ ≃o ℚ) →* RelIso E E}
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    (hρ' : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ' g • s = s)
    (hP : ∀ g, ∃ π, ρ g = P.hom π) (hP' : ∀ g, ∃ π, ρ' g = P'.hom π)
    {U U' : Set (Srt E)} {c c' : Srt E → W} (hU : Unif P.coord ρ U c) (hU' : Unif P.coord ρ' U' c')
    (rU : Rich U) (rU' : Rich U') :
    ∃ X' f', Part P.coord ρ ρ' ∅ U U' X' f' ∧
      (∀ x, Srt.pt x ∈ U → Srt.pt x ∈ X') ∧ ∀ x, Srt.pt x ∈ U' → Srt.pt x ∈ f' '' X' := by
  have fix : ∀ s : Srt E, AlgOver (RelIso E E) ∅ s → ∀ g, ρ g • s = s ∧ ρ' g • s = s := fun s hs g => by
    obtain ⟨π, h1⟩ := hP g
    obtain ⟨π', h2⟩ := hP' g
    exact ⟨by rw [h1]; exact P.fixed_of_alg_empty hs π, by rw [h2]; exact P'.fixed_of_alg_empty hs π'⟩
  obtain ⟨X', f', h, -, -, h1, h2⟩ := P.total (r := ∅) (X := {s | AlgOver (RelIso E E) ∅ s}) (f := id) hρ hρ' hU hU' rU rU' {
    sub := fun s hs => hU.clo s (AlgOver.mono (Set.empty_subset _) hs)
    clo := algOver_clo _
    inv := fun g _ s hs => by rw [(fix s hs g).1]; exact hs
    elem := fun F _ => ⟨1, fun x _ => (one_smul _ x).symm⟩
    maps := fun s hs => hU'.clo s (AlgOver.mono (Set.empty_subset _) hs)
    equi := fun g _ s hs => by rw [id, id, (fix s hs g).1, (fix s hs g).2]
    all := fun v _ => .inr fun d hd nd _ => by
      cases d with
      | pt x => exact nd.elim
      | vs ν h' => exact nd.elim
      | nd J hJ =>
        obtain ⟨F, hF, h1⟩ := algOver_iff.mp hd
        rw [sst_nd] at h1
        exact hJ.1.2.1 (h1.left fun g _ x hx => absurd (hF hx) (Set.notMem_empty x)) }
  exact ⟨X', f', h, h1, h2⟩
end PureAction
section Swap
variable {Γ S : Type*} [Group Γ] [MulAction Γ S] (K : Coord Γ S) {W : Type*} [MulAction (ℚ ≃o ℚ) W]
theorem Part.swap {ρ : (ℚ ≃o ℚ) →* Γ}
    (hρ : ∀ s : S, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    {r : Finset ℚ} {U B : Set S} {c : S → W} (hU : Unif K ρ U c) (hBU : B ⊆ U) (hB : Clo Γ B)
    (iB : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ x ∈ B, ρ g • x ∈ B) {d d' : S} (hd : d ∈ U) (hd' : d' ∈ U)
    (nd : K.nd d) (nd' : K.nd d') (hb : K.bs d = K.bs d') (hbB : K.bs d ∈ B) (dB : d ∉ B) (dB' : d' ∉ B)
    (fd : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ρ g • d = d) (fd' : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ρ g • d' = d') :
    ∃ X f, Part K ρ ρ r U U X f ∧ B ⊆ X ∧ (∀ x ∈ B, f x = x) ∧ d ∈ X ∧ f d = d' := by
  classical
  let D : Set S := {e | e ∈ U ∧ K.nd e ∧ K.bs e ∈ B ∧ e ∉ B}
  let σ : S → S := Equiv.swap d d'
  have mD : d ∈ D := ⟨hd, nd, hbB, dB⟩
  have mD' : d' ∈ D := ⟨hd', nd', hb ▸ hbB, dB'⟩
  have σB : ∀ x ∈ B, σ x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => dB (h ▸ hx)) fun h => dB' (h ▸ hx)
  have σD : ∀ e ∈ D, σ e ∈ D ∧ K.bs (σ e) = K.bs e := by
    intro e he
    by_cases h1 : e = d
    · subst h1; rw [show σ e = d' from Equiv.swap_apply_left _ _]; exact ⟨mD', hb.symm⟩
    · by_cases h2 : e = d'
      · subst h2; rw [show σ e = d from Equiv.swap_apply_right _ _]; exact ⟨mD, hb⟩
      · rw [show σ e = e from Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨he, rfl⟩
  have σσ : ∀ e, σ (σ e) = e := Equiv.swap_apply_self d d'
  have e₁ : Elem Γ (B ∪ D) σ := by
    refine K.elem_union (fun F hF => ⟨1, fun x hx => by rw [one_smul]; exact σB x (hF hx)⟩) hB
      (fun e he => ⟨he.2.1, he.2.2.1, he.2.2.2⟩) (fun e he => ?_) fun e _ e' _ h => (Equiv.swap d d').injective h
    obtain ⟨h1, h2⟩ := σD e he
    refine ⟨h1.2.1, by rw [h2, σB _ he.2.2.1], ?_⟩
    rintro ⟨x, hx, h3⟩
    rw [σB x hx] at h3
    exact h1.2.2.2 (h3 ▸ hx)
  have DE : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ e ∈ D, ρ g • e ∈ D := by
    rintro g hg e ⟨h1, h2, h3, h4⟩
    refine ⟨hU.inv g e h1, K.nd_smul _ _ h2, by rw [K.bs_smul _ _ h2]; exact iB g hg _ h3, fun h5 => h4 ?_⟩
    have := iB g⁻¹ (fun a ha => by
      have h2 : g⁻¹ (g a) = a := RelIso.inv_apply_self g a
      rwa [hg a ha] at h2) _ h5
    rwa [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at this
  have σE : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ x, σ (ρ g • x) = ρ g • σ x := by
    intro g hg x
    by_cases h1 : x = d
    · subst h1; rw [fd g hg, show σ x = d' from Equiv.swap_apply_left _ _, fd' g hg]
    · by_cases h2 : x = d'
      · subst h2; rw [fd' g hg, show σ x = d from Equiv.swap_apply_right _ _, fd g hg]
      · rw [show σ x = x from Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine Equiv.swap_apply_of_ne_of_ne (fun h => h1 ?_) fun h => h2 ?_
        · exact MulAction.injective (ρ g) (h.trans (fd g hg).symm)
        · exact MulAction.injective (ρ g) (h.trans (fd' g hg).symm)
  obtain ⟨f, e₂, fX, q⟩ := elem_extends_equivariant ρ ρ hρ hρ r (B ∪ D) σ e₁
    (fun g hg x hx => hx.imp (iB g hg x) (DE g hg x)) fun g hg x _ => σE g hg x
  have XX : B ∪ D ⊆ {s | AlgOver Γ (B ∪ D) s} := fun _ => AlgOver.of_mem
  have fB : ∀ x ∈ B, f x = x := fun x hx => (fX x (.inl hx)).trans (σB x hx)
  have fD : ∀ e ∈ D, f e = σ e := fun e he => fX e (.inr he)
  have inU : ∀ e ∈ U, K.nd e → K.bs e ∈ B → e ∈ B ∪ D := fun e he ne be => by
    by_cases h : e ∈ B
    · exact .inl h
    · exact .inr ⟨he, ne, be, h⟩
  have imU : f '' (B ∪ D) ⊆ U := by
    rintro _ ⟨x, hx | hx, rfl⟩
    · rw [fB x hx]; exact hBU hx
    · rw [fD x hx]; exact (σD x hx).1.1
  refine ⟨{s | AlgOver Γ (B ∪ D) s}, f, ⟨fun s hs => ?_, K.clo _, fun g hg s hs => ?_, e₂, fun s hs => ?_, q, fun v hv => ?_⟩,
    fun x hx => XX (.inl hx), fB, XX (.inr mD), (fD d mD).trans (Equiv.swap_apply_left _ _)⟩
  · exact hU.clo s (AlgOver.mono (Set.union_subset hBU fun e he => he.1) hs)
  · refine AlgOver.mono ?_ (AlgOver.smul hs (ρ g))
    rintro _ ⟨x, hx, rfl⟩
    exact hx.imp (iB g hg x) (DE g hg x)
  · exact hU.clo _ ((e₂.alg XX hs hs).mono imU)
  · by_cases hvB : v ∈ B
    · refine .inl ⟨fun e he ne be => XX (inU e he ne (be ▸ hvB)), fun e he ne be => ?_⟩
      rw [fB v hvB] at be
      rcases inU e he ne (be ▸ hvB) with h1 | h1
      · exact ⟨e, XX (.inl h1), fB e h1⟩
      · exact ⟨σ e, XX (.inr (σD e h1).1), (fD _ (σD e h1).1).trans (σσ e)⟩
    · refine .inr fun e he ne be => hvB ?_
      rcases K.new B D hB (fun e he => ⟨he.2.1, he.2.2.1⟩) e ne he with h1 | h1
      · rw [← be]; exact K.bs_mem hB h1 ne
      · rw [← be]; exact h1.2.2.1
end Swap
namespace PureAction
variable {V : Type} {E : V → V → Prop}
theorem total_all (P : PureAction V E) {W : Type*} [MulAction (ℚ ≃o ℚ) W] {ρ ρ' : (ℚ ≃o ℚ) →* RelIso E E}
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    (hρ' : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ' g • s = s)
    {r : Finset ℚ} {U U' : Set (Srt E)} {c c' : Srt E → W} (hU : Unif P.coord ρ U c) (hU' : Unif P.coord ρ' U' c')
    (rU : Rich U) (rU' : Rich U') {X : Set (Srt E)} {f : Srt E → Srt E} (h : Part P.coord ρ ρ' r U U' X f) :
    ∃ f', Part P.coord ρ ρ' r U U' U f' ∧ (∀ x ∈ X, f' x = f x) ∧ ∀ y ∈ U', ∃ x ∈ U, f' x = y := by
  have all : ∀ {U X : Set (Srt E)}, Clo (RelIso E E) U → Clo (RelIso E E) X → Rich U →
      (∀ d ∈ U, d.isNd → d.bs ∈ X → d ∈ X) → U ⊆ X := by
    intro U X hU hX rU h s hs
    obtain ⟨h1, h2⟩ := P.reach hU hX h
    cases s with
    | pt x => exact h2 x hs
    | nd J hJ => exact h1 _ hs trivial
    | vs ν hν =>
      obtain ⟨J, g, hJ, e⟩ := hν
      have e' : (Srt.nd (cj g J) (hJ.cj g)).bs = Srt.vs ν ⟨J, g, hJ, e⟩ := Srt.vs_ext ((nu_cj P hJ.1 g).trans e.symm)
      obtain ⟨y, hy, ny, h3⟩ := rU (Srt.nd (cj g J) (hJ.cj g)) trivial (by rw [e']; exact hs)
      rw [← e', ← h3]
      exact P.coord.bs_mem hX (h1 y hy ny) ny
  have move : ∀ (γ : RelIso E E) (d : Srt E), d.isNd → (γ • d).isNd ∧ (γ • d).bs = γ • d.bs := fun γ d nd =>
    ⟨P.coord.nd_smul γ d nd, P.coord.bs_smul γ d nd⟩
  obtain ⟨X', f', h', hX, hf, fw, bw⟩ := Part.full P.coord hρ hρ' hU hU' (fun d hd nd X f h hb => by
      obtain ⟨γ, h1⟩ := h.elem {d.bs} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hb)
      have h2 := h1 _ (Finset.mem_singleton_self _)
      obtain ⟨y, hy, ny, by'⟩ := rU' (γ • d) (move γ d nd).1 (by rw [(move γ d nd).2, ← h2]; exact h.maps _ hb)
      exact ⟨y, hy, ny, by'.trans ((move γ d nd).2.trans h2.symm)⟩) (fun d hd nd X f h v hv h1 => by
      obtain ⟨γ, h2⟩ := h.elem {v} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hv)
      have h3 : v = γ⁻¹ • Srt.bs d := by
        rw [← show f v = Srt.bs d from h1, h2 _ (Finset.mem_singleton_self _), inv_smul_smul]
      have h4 := move γ⁻¹ d nd
      obtain ⟨y, hy, ny, by'⟩ := rU (γ⁻¹ • d) h4.1 (by rw [h4.2, ← h3]; exact h.sub hv)
      exact ⟨y, hy, ny, by'.trans (h4.2.trans h3.symm)⟩) h
  obtain rfl : X' = U := h'.sub.antisymm (all hU.clo h'.clo rU fw)
  exact ⟨f', h', hf, fun y hy => all hU'.clo (h'.elem.clo h'.clo) rU' bw hy⟩
structure Au (ρ : (ℚ ≃o ℚ) →* RelIso E E) (r : Finset ℚ) (U : Set (Srt E)) (α : Srt E → Srt E) : Prop where
  elem : Elem (RelIso E E) U α
  maps : ∀ x ∈ U, α x ∈ U
  onto : ∀ y ∈ U, ∃ x ∈ U, α x = y
  equi : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ x ∈ U, α (ρ g • x) = ρ g • α x
theorem Au.id (ρ : (ℚ ≃o ℚ) →* RelIso E E) (r : Finset ℚ) (U : Set (Srt E)) : Au ρ r U id :=
  ⟨fun _ _ => ⟨1, fun x _ => (one_smul _ x).symm⟩, fun _ h => h, fun y h => ⟨y, h, rfl⟩, fun _ _ _ _ => rfl⟩
theorem Au.mono {ρ : (ℚ ≃o ℚ) →* RelIso E E} {r r' : Finset ℚ} {U : Set (Srt E)} {α : Srt E → Srt E} (h : Au ρ r U α)
    (hr : r ⊆ r') : Au ρ r' U α := ⟨h.elem, h.maps, h.onto, fun g hg => h.equi g fun a ha => hg a (hr ha)⟩
theorem Au.comp {ρ : (ℚ ≃o ℚ) →* RelIso E E} {r : Finset ℚ} {U : Set (Srt E)} {α β : Srt E → Srt E} (hβ : Au ρ r U β)
    (hα : Au ρ r U α) (inv : ∀ g, ∀ x ∈ U, ρ g • x ∈ U) : Au ρ r U (β ∘ α) := by
  classical
  refine ⟨fun F hF => ?_, fun x hx => hβ.maps _ (hα.maps x hx), fun y hy => ?_, fun g hg x hx => ?_⟩
  · obtain ⟨γ, h1⟩ := hα.elem F hF
    obtain ⟨δ, h2⟩ := hβ.elem (F.image α) (by
      rw [Finset.coe_image]; rintro _ ⟨x, hx, rfl⟩; exact hα.maps x (hF hx))
    refine ⟨δ * γ, fun x hx => ?_⟩
    show β (α x) = _
    rw [h2 _ (Finset.mem_image_of_mem α hx), h1 x hx, mul_smul]
  · obtain ⟨x, hx, rfl⟩ := hβ.onto y hy
    obtain ⟨w, hw, rfl⟩ := hα.onto x hx
    exact ⟨w, hw, rfl⟩
  · show β (α _) = _
    rw [hα.equi g hg x hx, hβ.equi g hg _ (hα.maps x hx)]; rfl
theorem exists_swap (P : PureAction V E) {W : Type*} [MulAction (ℚ ≃o ℚ) W] {ρ : (ℚ ≃o ℚ) →* RelIso E E}
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    {r : Finset ℚ} {U B : Set (Srt E)} {c : Srt E → W} (hU : Unif P.coord ρ U c) (rU : Rich U) (hBU : B ⊆ U)
    (hB : Clo (RelIso E E) B) (iB : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ∀ x ∈ B, ρ g • x ∈ B) {d d' : Srt E}
    (hd : d ∈ U) (hd' : d' ∈ U) (nd : d.isNd) (nd' : d'.isNd) (hb : d.bs = d'.bs) (hbB : d.bs ∈ B) (dB : d ∉ B)
    (dB' : d' ∉ B) (fd : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ρ g • d = d)
    (fd' : ∀ g : ℚ ≃o ℚ, (∀ a ∈ r, g a = a) → ρ g • d' = d') :
    ∃ α, Au ρ r U α ∧ (∀ x ∈ B, α x = x) ∧ α d = d' := by
  obtain ⟨X, f, h, hBX, fB, dX, fdd⟩ := Part.swap P.coord hρ hU hBU hB iB hd hd' nd nd' hb hbB dB dB' fd fd'
  obtain ⟨α, h', hα, ho⟩ := P.total_all hρ hρ hU hU rU rU h
  exact ⟨α, ⟨h'.elem, h'.maps, ho, h'.equi⟩, fun x hx => (hα x (hBX hx)).trans (fB x hx), (hα d dX).trans fdd⟩
def Bs (P : PureAction V E) (ι : ℚ → ℕ) (T : Set ℚ) : Set (Srt E) := {s | (P.ls (sst s) : Set ℕ) ⊆ ι '' T}
theorem sb_fx (P : PureAction V E) (F : Finset (Srt E)) : P.SB (F.biUnion fun x => P.ls (sst x)) (fx F) :=
  fun π hπ x hx => P.ls_supports (opn_sst P x) π fun a ha => hπ a (Finset.mem_biUnion.mpr ⟨x, hx, ha⟩)
theorem clo_Bs (P : PureAction V E) (ι : ℚ → ℕ) (T : Set ℚ) : Clo (RelIso E E) (P.Bs ι T) := by
  intro s hs
  obtain ⟨F, hF, h⟩ := algOver_iff.mp hs
  intro a ha
  obtain ⟨x, hx, h1⟩ := Finset.mem_biUnion.mp (P.ls_subset_of_alg (opn_sst P s) (P.sb_fx F) h ha)
  exact hF hx h1
theorem ls_smul (P : PureAction V E) (π : Equiv.Perm ℕ) (s : Srt E) :
    P.ls (sst (P.hom π • s)) = (P.ls (sst s)).image π := by
  rw [← P.ls_cj_hom (opn_sst P s)]
  congr 1
  exact MulAction.stabilizer_smul_eq_stabilizer_map_conj _ _
theorem Bs_subset (P : PureAction V E) {ι : ℚ → ℕ} (hι : Function.Injective ι) {T : Set ℚ} (hT : T.Infinite)
    {U : Set (Srt E)} (hU : Clo (RelIso E E) U) (h : ∀ x, (P.msupp x : Set ℕ) ⊆ ι '' T → Srt.pt x ∈ U) :
    P.Bs ι T ⊆ U := by
  classical
  intro s hs
  obtain ⟨Z, hZ⟩ := opn_sst P s
  let S : Finset ℕ := Z.biUnion P.msupp
  have hT' : (ι '' T).Infinite := hT.image hι.injOn
  -- move the supports of `Z` into the atoms of `T`, fixing the support of `s`
  obtain ⟨t, ht, htc⟩ := (hT'.sdiff (P.ls (sst s)).finite_toSet).exists_subset_card_eq (S \ P.ls (sst s)).card
  let e := Finset.equivOfCardEq htc.symm
  let f : ℕ → ℕ := fun a => if h : a ∈ S \ P.ls (sst s) then e ⟨a, h⟩ else a
  have hf1 : ∀ a (h : a ∈ S \ P.ls (sst s)), f a = e ⟨a, h⟩ := fun a h => dif_pos h
  have hf2 : ∀ a ∈ P.ls (sst s), f a = a := fun a h => dif_neg fun h' => (Finset.mem_sdiff.mp h').2 h
  obtain ⟨σ, hσ⟩ := exists_perm_on (S ∪ P.ls (sst s)) f (by
    intro a ha b hb hab
    have ca := Finset.mem_union.mp ha
    have cb := Finset.mem_union.mp hb
    by_cases h1 : a ∈ P.ls (sst s) <;> by_cases h2 : b ∈ P.ls (sst s)
    · rwa [hf2 a h1, hf2 b h2] at hab
    · have hb' : b ∈ S \ P.ls (sst s) := Finset.mem_sdiff.mpr ⟨cb.resolve_right h2, h2⟩
      rw [hf2 a h1, hf1 b hb'] at hab
      exact absurd h1 (hab ▸ (ht (e ⟨b, hb'⟩).2).2)
    · have ha' : a ∈ S \ P.ls (sst s) := Finset.mem_sdiff.mpr ⟨ca.resolve_right h1, h1⟩
      rw [hf2 b h2, hf1 a ha'] at hab
      exact absurd h2 (hab ▸ (ht (e ⟨a, ha'⟩).2).2)
    · have ha' : a ∈ S \ P.ls (sst s) := Finset.mem_sdiff.mpr ⟨ca.resolve_right h1, h1⟩
      have hb' : b ∈ S \ P.ls (sst s) := Finset.mem_sdiff.mpr ⟨cb.resolve_right h2, h2⟩
      rw [hf1 a ha', hf1 b hb'] at hab
      exact congrArg Subtype.val (e.injective (Subtype.ext hab)))
  have fixs : P.hom σ • s = s := P.ls_supports (opn_sst P s) σ fun a ha =>
    (hσ a (Finset.mem_union_right _ ha)).trans (hf2 a ha)
  refine hU s (algOver_iff.mpr ⟨Z.image fun z => Srt.pt (P.act σ z), ?_, Alg.of_le fun γ hγ => ?_⟩)
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    refine h _ fun a ha => ?_
    rw [Finset.mem_coe, P.msupp_act] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hbS : b ∈ S := Finset.mem_biUnion.mpr ⟨z, hz, hb⟩
    rw [hσ b (Finset.mem_union_left _ hbS)]
    by_cases h1 : b ∈ P.ls (sst s)
    · rw [hf2 b h1]; exact hs h1
    · rw [hf1 b (Finset.mem_sdiff.mpr ⟨hbS, h1⟩)]; exact (ht (e _).2).1
  · have h1 : (P.hom σ)⁻¹ * γ * P.hom σ ∈ sst s := hZ _ fun z hz => by
      have h2 : Srt.pt (γ (P.act σ z)) = Srt.pt (P.act σ z) := hγ _ (Finset.mem_image_of_mem _ hz)
      show (P.hom σ).symm (γ (P.act σ z)) = z
      rw [Srt.pt.inj h2]; exact RelIso.symm_apply_apply (P.hom σ) z
    have h2 : ((P.hom σ)⁻¹ * γ * P.hom σ) • s = s := h1
    rw [mul_smul, mul_smul, fixs, inv_smul_eq_iff, fixs] at h2
    exact h2
end PureAction
theorem fix_of_image {g : ℚ ≃o ℚ} {F : Finset ℚ} (h : ∀ a ∈ F, g a ∈ F) : ∀ a ∈ F, g a = a := by
  intro a ha
  have h1 := Finset.orderEmbOfFin_unique (s := F) rfl (f := fun i => g (F.orderEmbOfFin rfl i))
    (fun i => h _ (Finset.orderEmbOfFin_mem F rfl i)) fun i j hij => g.strictMono ((F.orderEmbOfFin rfl).strictMono hij)
  have h2 : a ∈ Set.range (F.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨i, rfl⟩ := h2
  exact congrFun h1 i
namespace PureAction
variable {V : Type} {E : V → V → Prop}
theorem move_one (P : PureAction V E) {W : Type*} [MulAction (ℚ ≃o ℚ) W] {ρ : (ℚ ≃o ℚ) →* RelIso E E}
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    {ι : ℚ → ℕ} (hι : Function.Injective ι) (hπ : ∀ g, ∃ π, ρ g = P.hom π ∧ ∀ a, π (ι a) = ι (g a))
    {U : Set (Srt E)} {c : Srt E → W} (hU : Unif P.coord ρ U c) (rU : Rich U)
    (hpt : ∀ x, (P.msupp x : Set ℕ) ⊆ Set.range ι → Srt.pt x ∈ U) (R : Finset ℚ) (c₀ b : ℕ) {d : Srt E} (hd : d ∈ U)
    (nd : d.isNd) (hbs : d.bs ∈ P.Bs ι Set.univ) (fd : ∀ g : ℚ ≃o ℚ, (∀ a ∈ R, g a = a) → ρ g • d = d)
    (hb : ∀ γ : RelIso E E, (P.ls (cj γ (sst d))).card ≤ b) :
    ∃ (t : Finset ℚ) (α : Srt E → Srt E), Au ρ (R ∪ t) U α ∧ (∀ x ∈ P.Bs ι (t : Set ℚ)ᶜ, α x = x) ∧
      α d ∈ P.Bs ι Set.univ ∧ (∀ a ∈ t, ∃ k : ℕ, (k : ℚ) = a ∧ c₀ ≤ k) ∧ t.card ≤ b := by
  classical
  by_cases hdB : d ∈ P.Bs ι Set.univ
  · exact ⟨∅, id, Au.id _ _ _, fun _ _ => rfl, hdB, by simp, by simp⟩
  have move : ∀ (γ : RelIso E E) (d : Srt E), d.isNd → (γ • d).isNd ∧ (γ • d).bs = γ • d.bs := fun γ d nd =>
    ⟨P.coord.nd_smul γ d nd, P.coord.bs_smul γ d nd⟩
  have n : ¬ Alg (sst d.bs) (sst d) := fun h => hdB (P.clo_Bs ι _ d (algOver_one hbs h))
  obtain ⟨γ, hγ, h1⟩ := P.exists_conj_not_subset (opn_sst P d) n (P.ls (sst d.bs))
  obtain ⟨ny, by'⟩ := move γ d nd
  have hγ' : γ • d.bs = d.bs := hγ
  rw [hγ'] at by'
  have sy : sst (γ • d) = cj γ (sst d) := MulAction.stabilizer_smul_eq_stabilizer_map_conj γ d
  rw [← sy] at h1
  have cy := hb γ
  rw [← sy] at cy
  generalize γ • d = y at *
  set L := P.ls (sst d.bs) with hL
  set S := P.ls (sst y) with hS
  -- naturals above `c₀` whose atoms are not in `L`
  obtain ⟨k₀, hk₀, hkL⟩ : ∃ k₀ : ℕ, c₀ ≤ k₀ ∧ ∀ a : ℕ, ι ((k₀ + a : ℕ) : ℚ) ∉ L := by
    have hinj : Function.Injective fun k : ℕ => ι (k : ℚ) := fun x y h => Nat.cast_injective (hι h)
    have hfin : {k : ℕ | ι (k : ℚ) ∈ L}.Finite := L.finite_toSet.preimage hinj.injOn
    obtain ⟨m, hm⟩ := hfin.bddAbove
    exact ⟨max c₀ (m + 1), le_max_left _ _, fun a ha => by
      have := hm ha
      have := le_max_right c₀ (m + 1)
      omega⟩
  let q : ℕ → ℚ := fun a => ((k₀ + a : ℕ) : ℚ)
  have hq : Function.Injective q := fun x y h => by
    have : k₀ + x = k₀ + y := Nat.cast_injective h
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_on (S ∪ L) (fun a => if a ∈ L then a else ι (q a)) (by
    intro a _ b _ hab
    by_cases h1 : a ∈ L <;> by_cases h2 : b ∈ L <;> simp only [h1, h2, if_true, if_false] at hab
    · exact hab
    · exact absurd h1 (hab ▸ hkL b)
    · exact absurd h2 (hab ▸ hkL a)
    · exact hq (hι hab))
  have σL : ∀ a ∈ L, σ a = a := fun a ha => (hσ a (Finset.mem_union_right _ ha)).trans (if_pos ha)
  have σS : ∀ a ∈ S, a ∉ L → σ a = ι (q a) := fun a ha h => (hσ a (Finset.mem_union_left _ ha)).trans (if_neg h)
  let t : Finset ℚ := (S \ L).image q
  obtain ⟨ny', by''⟩ := move (P.hom σ) y ny
  have fν : P.hom σ • d.bs = d.bs := P.ls_supports (opn_sst P d.bs) σ σL
  rw [by', fν] at by''
  have ly : P.ls (sst (P.hom σ • y)) = S.image σ := P.ls_smul σ y
  have LT : ∀ a ∈ L, ∃ x : ℚ, x ∉ t ∧ ι x = a := fun a ha => by
    obtain ⟨x, -, hx⟩ := hbs ha
    refine ⟨x, fun hxt => ?_, hx⟩
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hxt
    exact hkL e (hx ▸ ha)
  have yB : P.hom σ • y ∈ P.Bs ι Set.univ := by
    intro a ha
    rw [ly] at ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    by_cases h2 : e ∈ L
    · rw [σL e h2]; exact hbs h2
    · rw [σS e he h2]; exact ⟨_, trivial, rfl⟩
  have BU : ∀ T : Set ℚ, T.Infinite → P.Bs ι T ⊆ U := fun T hT => P.Bs_subset hι hT hU.clo fun x hx =>
    hpt x (hx.trans (Set.image_subset_range _ _))
  have hTi : ((t : Set ℚ)ᶜ).Infinite := t.finite_toSet.infinite_compl
  have hT0 : ∀ g : ℚ ≃o ℚ, (∀ a ∈ R, g a = a) → ∀ x : ℚ, ι x ∈ L → g x = x := by
    intro g hg x hx
    obtain ⟨π, h2, h3⟩ := hπ g
    have h4 : P.hom π • d.bs = d.bs := by
      rw [← h2, ← (move (ρ g) d nd).2, fd g hg]
    have h5 : L.image π = L := by
      conv_rhs => rw [hL, ← h4, P.ls_smul π]
    refine fix_of_image (F := L.preimage ι hι.injOn) (fun a ha => ?_) x (Finset.mem_preimage.mpr hx)
    rw [Finset.mem_preimage] at ha ⊢
    rw [← h3, ← h5]; exact Finset.mem_image_of_mem _ ha
  obtain ⟨α, hα, αB, αd⟩ := P.exists_swap (r := R ∪ t) hρ hU rU (BU _ hTi) (P.clo_Bs ι _) (fun g hg x hx => by
      obtain ⟨π, h2, h3⟩ := hπ g
      rw [h2]
      intro a ha
      rw [P.ls_smul] at ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨u, hu, rfl⟩ := hx he
      refine ⟨g u, fun h4 => hu ?_, (h3 u).symm⟩
      have h5 := hg (g u) (Finset.mem_union_right _ h4)
      rwa [g.injective h5] at h4)
    hd (BU _ Set.infinite_univ yB) nd ny' by''.symm (fun a ha => by
      obtain ⟨x, hx, h2⟩ := LT a ha; exact ⟨x, hx, h2⟩)
    (fun h => hdB (h.trans (Set.image_mono (Set.subset_univ _)))) (fun h => by
      obtain ⟨e, he, heL⟩ := Finset.not_subset.mp h1
      have h2 : ι (q e) ∈ P.ls (sst (P.hom σ • y)) := by
        rw [ly, ← σS e he heL]; exact Finset.mem_image_of_mem _ he
      obtain ⟨u, hu, h3⟩ := h h2
      rw [hι h3] at hu
      exact hu (Finset.mem_image_of_mem q (Finset.mem_sdiff.mpr ⟨he, heL⟩)))
    (fun g hg => fd g fun a ha => hg a (Finset.mem_union_left _ ha)) fun g hg => by
      obtain ⟨π, h2, h3⟩ := hπ g
      rw [h2]
      refine P.ls_supports (opn_sst P _) π fun a ha => ?_
      rw [ly] at ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      by_cases h4 : e ∈ L
      · rw [σL e h4]
        obtain ⟨x, -, rfl⟩ := LT e h4
        rw [h3, hT0 g (fun a ha => hg a (Finset.mem_union_left _ ha)) x h4]
      · rw [σS e he h4, h3, hg (q e) (Finset.mem_union_right _
          (Finset.mem_image_of_mem q (Finset.mem_sdiff.mpr ⟨he, h4⟩)))]
  refine ⟨t, α, hα, αB, αd ▸ yB, fun a ha => ?_, Finset.card_image_le.trans
    ((Finset.card_le_card Finset.sdiff_subset).trans cy)⟩
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨k₀ + e, rfl, by omega⟩
def Down : List (Srt E) → Prop
  | [] => True
  | d :: l => d.isNd ∧ AlgOver (RelIso E E) {e | e ∈ l} d.bs ∧ Down l
theorem move_all (P : PureAction V E) {W : Type*} [MulAction (ℚ ≃o ℚ) W] {ρ : (ℚ ≃o ℚ) →* RelIso E E}
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s)
    {ι : ℚ → ℕ} (hι : Function.Injective ι) (hπ : ∀ g, ∃ π, ρ g = P.hom π ∧ ∀ a, π (ι a) = ι (g a))
    {U : Set (Srt E)} {c : Srt E → W} (hU : Unif P.coord ρ U c) (rU : Rich U)
    (hpt : ∀ x, (P.msupp x : Set ℕ) ⊆ Set.range ι → Srt.pt x ∈ U) (R : Finset ℚ) (c₀ b : ℕ) : ∀ l : List (Srt E),
    Down l → (∀ d ∈ l, d ∈ U ∧ (∀ g : ℚ ≃o ℚ, (∀ a ∈ R, g a = a) → ρ g • d = d) ∧
      ∀ γ : RelIso E E, (P.ls (cj γ (sst d))).card ≤ b) →
    ∃ (t : Finset ℚ) (α : Srt E → Srt E), Au ρ (R ∪ t) U α ∧ (∀ x ∈ P.Bs ι {a | a < c₀}, α x = x) ∧
      (∀ d ∈ l, α d ∈ P.Bs ι Set.univ) ∧ (∀ a ∈ t, ∃ k : ℕ, (k : ℚ) = a) ∧ t.card ≤ b * l.length := by
  classical
  intro l
  induction l with
  | nil => exact fun _ _ => ⟨∅, id, Au.id _ _ _, fun _ _ => rfl, by simp, by simp, by simp⟩
  | cons d l ih =>
    rintro ⟨nd, ad, dl⟩ h
    obtain ⟨t, α, hα, αC, αl, ht, hc⟩ := ih dl fun e he => h e (by simp [he])
    obtain ⟨hdU, fd, hb⟩ := h d (by simp)
    have hlU : {e | e ∈ l} ⊆ U := fun e he => (h e (by simp [show e ∈ l from he])).1
    have hbU : d.bs ∈ U := P.coord.bs_mem hU.clo hdU nd
    have h1 : (α d).isNd := (Elem.nd P.coord hα.elem hdU).mpr nd
    have h2 : (α d).bs = α d.bs := Elem.bs P.coord hα.elem hdU hbU nd
    have h3 : (α d).bs ∈ P.Bs ι Set.univ := by
      rw [h2]
      refine P.clo_Bs ι _ _ ((hα.elem.alg hlU hbU ad).mono ?_)
      rintro _ ⟨e, he, rfl⟩
      exact αl e he
    -- a bound above all rationals used so far
    obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℕ, ∀ e ∈ l, ∀ x : ℚ, ι x ∈ P.ls (sst (α e)) → x < c₁ := by
      let F : Finset ℚ := l.toFinset.biUnion fun e => (P.ls (sst (α e))).preimage ι hι.injOn
      obtain ⟨m, hm⟩ := F.finite_toSet.bddAbove
      obtain ⟨c₁, h4⟩ := exists_nat_gt m
      exact ⟨c₁, fun e he x hx => (hm (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he,
        Finset.mem_preimage.mpr hx⟩)).trans_lt h4⟩
    obtain ⟨t', β, hβ, βB, βd, ht', hc'⟩ := P.move_one hρ hι hπ hU rU hpt (R ∪ t) (max c₀ c₁) b (hα.maps d hdU) h1 h3
      (fun g hg => by
        rw [← hα.equi g hg d hdU, fd g fun a ha => hg a (Finset.mem_union_left _ ha)]) (fun γ => by
        obtain ⟨δ, h4⟩ := hα.elem {d} (by simpa using hdU)
        rw [h4 d (by simp), show sst (δ • d) = cj δ (sst d) from
          MulAction.stabilizer_smul_eq_stabilizer_map_conj δ d, cj_mul]
        exact hb _)
    have big : ∀ x : ℚ, x < (max c₀ c₁ : ℕ) → x ∉ t' := fun x hx hxt => by
      obtain ⟨k, rfl, hk⟩ := ht' x hxt
      exact absurd (Nat.cast_lt.mp hx) (by omega)
    refine ⟨t ∪ t', β ∘ α, ?_, fun x hx => ?_, fun e he => ?_, fun a ha => ?_, ?_⟩
    · have := hβ.comp (hα.mono Finset.subset_union_left) hU.inv
      rwa [Finset.union_assoc] at this
    · show β (α x) = x
      rw [αC x hx]
      refine βB x (hx.trans (Set.image_mono fun a ha => big a (lt_of_lt_of_le ha ?_)))
      exact Nat.cast_le.mpr (le_max_left _ _)
    · show β (α e) ∈ _
      rcases List.mem_cons.mp he with rfl | he
      · exact βd
      · rw [βB (α e) fun a ha => by
          obtain ⟨x, -, rfl⟩ := αl e he ha
          exact ⟨x, big x (lt_of_lt_of_le (hc₁ e he x ha) (Nat.cast_le.mpr (le_max_right _ _))), rfl⟩]
        exact αl e he
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact ht a ha
      · obtain ⟨k, hk, -⟩ := ht' a ha; exact ⟨k, hk⟩
    · refine (Finset.card_union_le _ _).trans ?_
      rw [List.length_cons, Nat.mul_succ]; omega
end PureAction
namespace PureAction
variable {V : Type} {E : V → V → Prop}
theorem Down.append : ∀ {l l' : List (Srt E)}, Down l → Down l' → Down (l ++ l')
  | [], _, _, h' => h'
  | _ :: _, _, ⟨h1, h2, h3⟩, h' =>
    ⟨h1, h2.mono fun _ he => List.mem_append_left _ he, h3.append h'⟩
theorem Down.smul (P : PureAction V E) (γ : RelIso E E) : ∀ {l : List (Srt E)}, Down l → Down (l.map (γ • ·))
  | [], _ => trivial
  | d :: l, ⟨h1, h2, h3⟩ => by
    refine ⟨P.coord.nd_smul γ d h1, ?_, h3.smul P γ⟩
    have h4 : (γ • d).bs = γ • d.bs := P.coord.bs_smul γ d h1
    show AlgOver _ _ (γ • d).bs
    rw [h4]
    refine (h2.smul γ).mono ?_
    rintro _ ⟨e, he, rfl⟩
    exact List.mem_map_of_mem he
theorem down_list {s : Srt E} : ∀ lp : List (Subgroup (RelIso E E)),
    (∀ B ∈ lp, ∃ (hc : CNode (hat B)) (l : List (Srt E)), Down l ∧ (∀ d ∈ l, AlgOver (RelIso E E) {s} d) ∧
      Srt.nd (hat B) hc ∈ l) →
    ∃ L : List (Srt E), Down L ∧ (∀ d ∈ L, AlgOver (RelIso E E) {s} d) ∧
      ∀ B ∈ lp, ∃ hc : CNode (hat B), Srt.nd (hat B) hc ∈ L := by
  intro lp
  induction lp with
  | nil => exact fun _ => ⟨[], trivial, by simp, by simp⟩
  | cons B lp ih =>
    intro h
    obtain ⟨L, h1, h2, h3⟩ := ih fun B hB => h B (List.mem_cons_of_mem _ hB)
    obtain ⟨hc, l, h4, h5, h6⟩ := h B (List.mem_cons_self ..)
    refine ⟨l ++ L, h4.append h1, fun d hd => (List.mem_append.mp hd).elim (h5 d) (h2 d), fun B' hB' => ?_⟩
    rcases List.mem_cons.mp hB' with rfl | hB'
    · exact ⟨hc, List.mem_append_left _ h6⟩
    · obtain ⟨hc', h7⟩ := h3 B' hB'
      exact ⟨hc', List.mem_append_right _ h7⟩
theorem algOver_trans {s t d : Srt E} (h : AlgOver (RelIso E E) {s} t) (h' : AlgOver (RelIso E E) {t} d) :
    AlgOver (RelIso E E) {s} d :=
  algOver_clo {s} d (h'.mono (by rintro _ rfl; exact h))
theorem alg_of_join {Y : Subgroup (RelIso E E)} : ∀ (l : List (Subgroup (RelIso E E))), Alg Y (join l) →
    ∀ B ∈ l, Alg Y B := by
  intro l
  induction l with
  | nil => intro _ B hB; exact absurd hB (by simp)
  | cons A l ih =>
    intro ha B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ha.right inf_le_left
    · exact ih (ha.right inf_le_right) B hB
theorem CNode.exists_down (P : PureAction V E) {J₀ : Subgroup (RelIso E E)} (h₀ : CNode J₀) :
    ∃ l : List (Srt E), Down l ∧ (∀ d ∈ l, AlgOver (RelIso E E) {Srt.nd J₀ h₀} d) ∧ Srt.nd J₀ h₀ ∈ l := by
  let good : (C : Subgroup (RelIso E E)) → CNode C → Prop := fun C hC =>
    ∃ l : List (Srt E), Down l ∧ (∀ d ∈ l, AlgOver (RelIso E E) {Srt.nd C hC} d) ∧ Srt.nd C hC ∈ l
  by_contra hn
  obtain ⟨J, ⟨⟨hJ, nJ⟩, aJ⟩, hmin⟩ := P.exists_min h₀.1.1 (fun C => (∃ hC : CNode C, ¬ good C hC) ∧ Alg J₀ C)
    (fun C ⟨⟨hC, _⟩, a⟩ => ⟨hC.1.1, a⟩) (C₀ := J₀) ⟨⟨h₀, hn⟩, Alg.of_le le_rfl⟩
  obtain ⟨p, hp⟩ := hJ.1.exists_pre P
  obtain ⟨lp, hl, a1, a2⟩ := P.exists_nodes hp.1
  obtain ⟨L, h1, h2, h3⟩ := down_list (s := Srt.nd J hJ) lp fun B hB => by
    obtain ⟨c1, c2, -⟩ := (hl B hB).canon P
    have aB : Alg p (hat B) := (alg_of_join lp a1 B hB).trans c2
    have aJB : Alg J (hat B) := hp.2.1.trans aB
    have g : good (hat B) c1 := by
      by_contra h
      exact hp.2.2.1.1 (aB.trans (hmin (hat B) ⟨⟨c1, h⟩, aJ.trans aJB⟩ aJB))
    obtain ⟨l, k1, k2, k3⟩ := g
    exact ⟨c1, l, k1, fun d hd => algOver_trans (algOver_one (Set.mem_singleton _) (by rwa [sst_nd, sst_nd])) (k2 d hd), k3⟩
  obtain ⟨F, hF, h4⟩ := join_alg P (X := {e | e ∈ L}) lp fun B hB => ⟨hl B hB, fun hc => (h3 B hB).choose_spec⟩
  refine nJ ⟨Srt.nd J hJ :: L, ⟨trivial, algOver_iff.mpr ⟨F, hF, ?_⟩, h1⟩, fun d hd => ?_, List.mem_cons_self ..⟩
  · show Alg _ (sst (Srt.vs _ _))
    rw [sst_vs]
    exact (h4.trans a2).right hp.le_nst
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact AlgOver.of_mem (Set.mem_singleton _)
    · exact h2 d hd
theorem exists_down (P : PureAction V E) (x : V) : ∃ l : List (Srt E), Down l ∧
    AlgOver (RelIso E E) {e | e ∈ l} (Srt.pt x) ∧ ∀ d ∈ l, AlgOver (RelIso E E) {Srt.pt x} d := by
  obtain ⟨lp, hl, a1, a2⟩ := P.exists_nodes (opn_sst P (Srt.pt x))
  obtain ⟨L, h1, h2, h3⟩ := down_list (s := Srt.pt x) lp fun B hB => by
    obtain ⟨c1, c2, -⟩ := (hl B hB).canon P
    obtain ⟨l, k1, k2, k3⟩ := c1.exists_down P
    exact ⟨c1, l, k1, fun d hd => algOver_trans (algOver_one (Set.mem_singleton _)
      (by rw [sst_nd]; exact (alg_of_join lp a1 B hB).trans c2)) (k2 d hd), k3⟩
  obtain ⟨F, hF, h4⟩ := join_alg P (X := {e | e ∈ L}) lp fun B hB => ⟨hl B hB, fun hc => (h3 B hB).choose_spec⟩
  exact ⟨L, h1, algOver_iff.mpr ⟨F, hF, h4.trans a2⟩, h2⟩
theorem exists_down_bound (P : PureAction V E) : ∃ N b, ∀ x : V, ∃ l : List (Srt E), Down l ∧ l.length ≤ N ∧
    AlgOver (RelIso E E) {e | e ∈ l} (Srt.pt x) ∧ ∀ d ∈ l, AlgOver (RelIso E E) {Srt.pt x} d ∧
      ∀ γ, (P.ls (cj γ (sst d))).card ≤ b := by
  classical
  obtain ⟨R, hR, h⟩ := P.orbits
  choose l h1 h2 h3 using P.exists_down
  have hbd : ∀ d : Srt E, ∃ b, ∀ γ, (P.ls (cj γ (sst d))).card ≤ b := fun d => by
    obtain ⟨b, hb⟩ := (P.coset (opn_sst P d)).exists_card_bound
    exact ⟨b, fun γ => by rw [P.ls_cj (opn_sst P d)]; exact hb _⟩
  choose bd hbd using hbd
  refine ⟨hR.toFinset.sup fun x => (l x).length, hR.toFinset.sup fun x => (l x).toFinset.sup bd, fun x => ?_⟩
  obtain ⟨π, r, hr, rfl⟩ := h x
  have hr' := hR.mem_toFinset.mpr hr
  have e : (Srt.pt (P.act π r) : Srt E) = P.hom π • (Srt.pt r : Srt E) := rfl
  refine ⟨(l r).map (P.hom π • ·), (h1 r).smul P _, ?_, ?_, fun d hd => ?_⟩
  · rw [List.length_map]; exact Finset.le_sup (f := fun x => (l x).length) hr'
  · rw [e]
    refine ((h2 r).smul (P.hom π)).mono ?_
    rintro _ ⟨d, hd, rfl⟩
    exact List.mem_map_of_mem hd
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    refine ⟨?_, fun γ => ?_⟩
    · rw [e]
      refine ((h3 r d' hd').smul (P.hom π)).mono ?_
      rintro _ ⟨y, rfl, rfl⟩
      rfl
    · rw [show sst (P.hom π • d') = cj (P.hom π) (sst d') from MulAction.stabilizer_smul_eq_stabilizer_map_conj _ d', cj_mul]
      refine (hbd d' _).trans ((Finset.le_sup (f := bd) (List.mem_toFinset.mpr hd')).trans ?_)
      exact Finset.le_sup (f := fun x => (l x).toFinset.sup bd) hr'
end PureAction
open Order in
theorem exists_orderIso {ι : Type*} [Finite ι] (u u' : ι → ℚ) (h : ∀ i j, u i < u j ↔ u' i < u' j) :
    ∃ g : ℚ ≃o ℚ, ∀ i, g (u i) = u' i := by
  classical
  have := Fintype.ofFinite ι
  let p0 : PartialIso ℚ ℚ := ⟨Finset.univ.image fun i => (u i, u' i), by
    intro p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy (u i) (u j) with hij | hij | hij
    · exact ((cmp_eq_lt_iff _ _).mpr hij).trans ((cmp_eq_lt_iff _ _).mpr ((h i j).mp hij)).symm
    · have e : u' i = u' j := le_antisymm (not_lt.mp fun c => absurd ((h j i).mpr c) (by rw [hij]; exact lt_irrefl _))
        (not_lt.mp fun c => absurd ((h i j).mpr c) (by rw [hij]; exact lt_irrefl _))
      exact ((cmp_eq_eq_iff _ _).mpr hij).trans ((cmp_eq_eq_iff _ _).mpr e).symm
    · exact ((cmp_eq_gt_iff _ _).mpr hij).trans ((cmp_eq_gt_iff _ _).mpr ((h j i).mp hij)).symm⟩
  let tc : ℚ ⊕ ℚ → Cofinal (PartialIso ℚ ℚ) := fun p =>
    Sum.recOn p (PartialIso.definedAtLeft ℚ) (PartialIso.definedAtRight ℚ)
  let I : Ideal (PartialIso ℚ ℚ) := idealOfCofinals p0 tc
  let F : ∀ a : ℚ, { b : ℚ // ∃ f ∈ I, (a, b) ∈ Subtype.val f } := fun a =>
    PartialIso.funOfIdeal a I (cofinal_meets_idealOfCofinals _ tc (Sum.inl a))
  let F' : ∀ b : ℚ, { a : ℚ // ∃ f ∈ I, (a, b) ∈ Subtype.val f } := fun b =>
    PartialIso.invOfIdeal b I (cofinal_meets_idealOfCofinals _ tc (Sum.inr b))
  have key : ∀ a b, cmp a (F' b).1 = cmp (F a).1 b := by
    intro a b
    obtain ⟨f, hf, ha⟩ := (F a).2
    obtain ⟨g, hg, hb⟩ := (F' b).2
    obtain ⟨m, _, fm, gm⟩ := I.directed _ hf _ hg
    exact m.2 (a, _) (fm ha) (_, b) (gm hb)
  refine ⟨OrderIso.ofCmpEqCmp (fun a => (F a).1) (fun b => (F' b).1) key, fun i => ?_⟩
  change (F (u i)).1 = u' i
  obtain ⟨f, hf, ha⟩ := (F (u i)).2
  obtain ⟨m, _, fm, gm⟩ := I.directed _ hf _ (mem_idealOfCofinals p0 tc)
  have hp : (u i, u' i) ∈ m.1 := gm (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have e := m.2 _ (fm ha) _ hp
  simp only [cmp_self_eq_eq] at e
  exact (cmp_eq_eq_iff _ _).mp e.symm
theorem Dfn.of_invariant {n N : ℕ} (hn : 0 < n) (S : (Fin N → ℚ) → Prop)
    (hS : ∀ (g : ℚ ≃o ℚ) x, S x → S fun i => g (x i)) (a : Fin N → ℕ) (ha : ∀ i, a i < n) :
    Dfn n fun w => S fun i => ((w (a i) : ℕ) : ℚ) := by
  refine Dfn.sameOrd hn (fun u : Fin N → ℕ => S fun i => ((u i : ℕ) : ℚ)) (fun u u' h hu => ?_) a ha
  obtain ⟨g, hg⟩ := exists_orderIso (fun i => ((u i : ℕ) : ℚ)) (fun i => ((u' i : ℕ) : ℚ)) fun i j => by
    simpa only [Nat.cast_lt] using h i j
  have := hS g _ hu
  simpa only [hg] using this
theorem Dfn.of_invariant' {n : ℕ} (hn : 0 < n) {ι : Type} [Finite ι] (S : (ι → ℚ) → Prop)
    (hS : ∀ (g : ℚ ≃o ℚ) x, S x → S fun i => g (x i)) (a : ι → ℕ) (ha : ∀ i, a i < n) :
    Dfn n fun w => S fun i => ((w (a i) : ℕ) : ℚ) := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine (Dfn.of_invariant hn (fun x : Fin N → ℚ => S fun i => x (e i)) (fun g x hx => hS g _ hx)
    (fun j => a (e.symm j)) fun j => ha _).congr fun w => ?_
  simp only [Equiv.symm_apply_apply]
theorem mem_of_fixed {ι : Type} [Finite ι] (u : ι → ℚ) (a : ℚ)
    (h : ∀ g : ℚ ≃o ℚ, (∀ i, g (u i) = u i) → g a = a) : ∃ i, u i = a := by
  classical
  have := Fintype.ofFinite ι
  by_contra hn
  have hne : ∀ i, u i ≠ a := fun i e => hn ⟨i, e⟩
  let s : Finset ℚ := insert (a + 1) ((Finset.univ.image u).filter fun x => a < x)
  have hs : s.Nonempty := ⟨a + 1, Finset.mem_insert_self _ _⟩
  have hm : a < s.min' hs := by
    rcases Finset.mem_insert.mp (s.min'_mem hs) with e | e
    · rw [e]; linarith
    · exact (Finset.mem_filter.mp e).2
  obtain ⟨b, hab, hb⟩ := exists_between hm
  have hu : ∀ i, a < u i → b < u i := fun i hi => lt_of_lt_of_le hb
    (s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩)))
  obtain ⟨g, hg⟩ := exists_orderIso (fun o : Option ι => o.elim a u) (fun o : Option ι => o.elim b u) (by
    rintro (_ | i) (_ | j)
    · simp
    · exact ⟨hu j, fun c => lt_trans hab c⟩
    · exact ⟨fun c => lt_trans c hab, fun c => by
        rcases lt_trichotomy (u i) a with d | d | d
        · exact d
        · exact absurd d (hne i)
        · exact absurd (hu i d) (not_lt.mpr c.le)⟩
    · exact Iff.rfl)
  have e1 : g a = b := hg none
  exact absurd (e1.symm.trans (h g fun i => hg (some i))) (ne_of_gt hab)
def RealQ {d : ℕ} (φ : FirstOrder.Language.empty.Formula (Fin d)) (v : Fin d → ℚ) : Prop :=
  realizes φ fun i => Denumerable.eqv ℚ (v i)
theorem realQ_cast {d : ℕ} (φ : FirstOrder.Language.empty.Formula (Fin d)) (v : Fin d → ℕ) :
    RealQ φ (fun i => (v i : ℚ)) ↔ realizes φ v :=
  realizes_of_kernel φ _ _ fun i j => by
    rw [(Denumerable.eqv ℚ).injective.eq_iff, Nat.cast_inj]
theorem realQ_iso {d : ℕ} (φ : FirstOrder.Language.empty.Formula (Fin d)) (g : ℚ ≃o ℚ) (v : Fin d → ℚ) :
    RealQ φ (fun i => g (v i)) ↔ RealQ φ v :=
  realizes_of_kernel φ _ _ fun i j => by
    rw [(Denumerable.eqv ℚ).injective.eq_iff, (Denumerable.eqv ℚ).injective.eq_iff, g.injective.eq_iff]
structure QSpace where
  K : Type
  act : (ℚ ≃o ℚ) → K → K
  act_trans : ∀ g h x, act (h.trans g) x = act g (act h x)
  E : K → K → Prop
  rel : ∀ g x y, E (act g x) (act g y) ↔ E x y
  n : ℕ
  rep : Fin n → K
  orb : ∀ x, ∃ i g, act g (rep i) = x
  rep_inj : ∀ i j g, act g (rep i) = rep j → i = j
  supp : K → Finset ℚ
  fix : ∀ g x, act g x = x ↔ ∀ a ∈ supp x, g a = a
structure QEmb (M : QSpace) (D : Description) (N : ℕ) (p : (Fin D.arity → ℚ) → M.K) : Prop where
  eqv : ∀ (g : ℚ ≃o ℚ) v, RealQ D.domain v → p (fun i => g (v i)) = M.act g (p v)
  ident : ∀ v w : Fin D.arity → ℕ, realizes D.domain v → realizes D.domain w →
    (D.realizesPair D.identification v w ↔ p (fun i => (v i : ℚ)) = p fun i => (w i : ℚ))
  edge : ∀ v w : Fin D.arity → ℕ, realizes D.domain v → realizes D.domain w →
    (D.realizesPair D.edge v w ↔ M.E (p fun i => (v i : ℚ)) (p fun i => (w i : ℚ)))
  move : ∀ (c : ℕ) (z : M.K), (∀ a ∈ M.supp z, ∃ t : ℕ, (t : ℚ) = a) →
    ∃ (r : Fin N → ℕ) (α : M.K ≃ M.K), (∀ x y, M.E (α x) (α y) ↔ M.E x y) ∧
      (∀ g : ℚ ≃o ℚ, (∀ i, g (r i : ℚ) = (r i : ℚ)) → ∀ x, α (M.act g x) = M.act g (α x)) ∧
      (∀ v : Fin D.arity → ℕ, realizes D.domain v → (∀ i, v i < c) →
        α (p fun i => (v i : ℚ)) = p fun i => (v i : ℚ)) ∧
      ∃ v : Fin D.arity → ℕ, realizes D.domain v ∧ α z = p fun i => (v i : ℚ)
structure QModel (G H : Description) extends QSpace where
  N : ℕ
  p : (Fin G.arity → ℚ) → K
  q : (Fin H.arity → ℚ) → K
  hp : QEmb toQSpace G N p
  hq : QEmb toQSpace H N q
namespace QSpace
variable (M : QSpace)
theorem act_symm (g : ℚ ≃o ℚ) (x : M.K) : M.act g.symm (M.act g x) = x := by
  rw [← M.act_trans]
  exact (M.fix _ _).mpr fun a _ => g.symm_apply_apply a
theorem act_symm' (g : ℚ ≃o ℚ) (x : M.K) : M.act g (M.act g.symm x) = x := by
  rw [← M.act_trans]
  exact (M.fix _ _).mpr fun a _ => g.apply_symm_apply a
theorem act_congr {g h : ℚ ≃o ℚ} {x : M.K} (e : ∀ a ∈ M.supp x, g a = h a) : M.act g x = M.act h x := by
  have h1 : M.act (g.trans h.symm) x = x := (M.fix _ _).mpr fun a ha => by
    change h.symm (g a) = a
    rw [e a ha]; exact h.symm_apply_apply a
  rw [M.act_trans] at h1
  have h2 := congrArg (M.act h) h1
  rwa [M.act_symm'] at h2
theorem eq_of_act {g h : ℚ ≃o ℚ} {x : M.K} (e : M.act g x = M.act h x) : ∀ a ∈ M.supp x, g a = h a := by
  have h1 : M.act (g.trans h.symm) x = x := by rw [M.act_trans, e, M.act_symm]
  intro a ha
  have h2 : h.symm (g a) = a := (M.fix _ _).mp h1 a ha
  exact (h.symm_apply_eq.mp h2)
theorem supp_act {g : ℚ ≃o ℚ} {x : M.K} {a : ℚ} (ha : a ∈ M.supp x) : g a ∈ M.supp (M.act g x) := by
  obtain ⟨i, hi⟩ := mem_of_fixed (fun i : M.supp (M.act g x) => i.1) (g a) fun h hh => by
    have h1 : M.act h (M.act g x) = M.act g x := (M.fix _ _).mpr fun b hb => hh ⟨b, hb⟩
    rw [← M.act_trans] at h1
    exact M.eq_of_act h1 a ha
  rw [← hi]; exact i.2
def sz (i : Fin M.n) : ℕ := (M.supp (M.rep i)).card
noncomputable def en (i : Fin M.n) (j : Fin (M.sz i)) : ℚ := ((M.supp (M.rep i)).equivFin.symm j).1
theorem en_mem (i : Fin M.n) (j : Fin (M.sz i)) : M.en i j ∈ M.supp (M.rep i) :=
  ((M.supp (M.rep i)).equivFin.symm j).2
theorem en_surj (i : Fin M.n) {a : ℚ} (ha : a ∈ M.supp (M.rep i)) : ∃ j, M.en i j = a :=
  ⟨(M.supp (M.rep i)).equivFin ⟨a, ha⟩, by
    change ((M.supp (M.rep i)).equivFin.symm ((M.supp (M.rep i)).equivFin ⟨a, ha⟩)).1 = a
    rw [Equiv.symm_apply_apply]⟩
def bd : ℕ := Finset.univ.sup M.sz
theorem sz_le (i : Fin M.n) : M.sz i ≤ M.bd := Finset.le_sup (Finset.mem_univ i)
def ix (i : Fin M.n) (j : Fin (M.sz i)) : Fin (M.bd + 1) := Fin.succ ⟨j.1, lt_of_lt_of_le j.2 (M.sz_le i)⟩
def Cd (w : Fin (M.bd + 1) → ℕ) (z : M.K) : Prop :=
  ∃ i : Fin M.n, (w 0 = i.1 ∧ ∀ j : Fin M.bd, M.sz i ≤ j.1 → w j.succ = 0) ∧
    ∃ g, M.act g (M.rep i) = z ∧ ∀ j, g (M.en i j) = (w (M.ix i j) : ℚ)
theorem cd_left {w : Fin (M.bd + 1) → ℕ} {z z' : M.K} (h : M.Cd w z) (h' : M.Cd w z') : z = z' := by
  obtain ⟨i, ⟨hi, _⟩, g, rfl, hg⟩ := h
  obtain ⟨i', ⟨hi', _⟩, g', rfl, hg'⟩ := h'
  obtain rfl : i = i' := Fin.ext (hi.symm.trans hi')
  refine M.act_congr fun a ha => ?_
  obtain ⟨j, rfl⟩ := M.en_surj i ha
  rw [hg, hg']
theorem cd_right {w w' : Fin (M.bd + 1) → ℕ} {z : M.K} (h : M.Cd w z) (h' : M.Cd w' z) : w = w' := by
  obtain ⟨i, ⟨hi, hp⟩, g, e, hg⟩ := h
  obtain ⟨i', ⟨hi', hp'⟩, g', e', hg'⟩ := h'
  have h1 : M.act (g.trans g'.symm) (M.rep i) = M.rep i' := by rw [M.act_trans, e, ← e', M.act_symm]
  obtain rfl := M.rep_inj _ _ _ h1
  have h2 := M.eq_of_act (e.trans e'.symm)
  funext t
  refine Fin.cases (hi.trans hi'.symm) (fun j => ?_) t
  by_cases hj : M.sz i ≤ j.1
  · rw [hp j hj, hp' j hj]
  · have h3 := h2 _ (M.en_mem i ⟨j.1, not_le.mp hj⟩)
    rw [hg, hg'] at h3
    exact Nat.cast_injective h3
theorem cd_exists {z : M.K} (h : ∀ a ∈ M.supp z, ∃ t : ℕ, (t : ℚ) = a) : ∃ w, M.Cd w z := by
  classical
  obtain ⟨i, g, rfl⟩ := M.orb z
  choose f hf using fun j => h _ (M.supp_act (g := g) (M.en_mem i j))
  refine ⟨Fin.cons i.1 fun j => if hj : j.1 < M.sz i then f ⟨j.1, hj⟩ else 0, i, ⟨rfl, fun j hj => ?_⟩, g, rfl, fun j => ?_⟩
  · rw [Fin.cons_succ, dif_neg (not_lt.mpr hj)]
  · rw [ix, Fin.cons_succ, dif_pos j.2, hf]
theorem cd_supp {w : Fin (M.bd + 1) → ℕ} {z : M.K} (h : M.Cd w z) : ∀ a ∈ M.supp z, ∃ t : ℕ, (t : ℚ) = a := by
  obtain ⟨i, _, g, rfl, hg⟩ := h
  intro a ha
  obtain ⟨j, hj⟩ := mem_of_fixed (fun j => g (M.en i j)) a fun h hh => by
    refine (M.fix _ _).mp ?_ a ha
    rw [← M.act_trans]
    refine M.act_congr fun b hb => ?_
    obtain ⟨j, rfl⟩ := M.en_surj i hb
    exact hh j
  exact ⟨_, (hg j).symm.trans hj⟩
theorem dfn_rel {n b : ℕ} (hn : 0 < n) (Φ : M.K → M.K → (Fin b → ℚ) → Prop)
    (hΦ : ∀ (g : ℚ ≃o ℚ) x y r, Φ x y r → Φ (M.act g x) (M.act g y) fun i => g (r i))
    (a1 a2 : Fin (M.bd + 1) → ℕ) (c : Fin b → ℕ) (h1 : ∀ i, a1 i < n) (h2 : ∀ i, a2 i < n) (hc : ∀ i, c i < n) :
    Dfn n fun w => ∃ x y, M.Cd (fun i => w (a1 i)) x ∧ M.Cd (fun i => w (a2 i)) y ∧
      Φ x y fun i => ((w (c i) : ℕ) : ℚ) := by
  let S : ∀ i j : Fin M.n, (Fin (M.sz i) ⊕ (Fin (M.sz j) ⊕ Fin b) → ℚ) → Prop := fun i j u =>
    ∃ g h, (∀ t, g (M.en i t) = u (Sum.inl t)) ∧ (∀ t, h (M.en j t) = u (Sum.inr (Sum.inl t))) ∧
      Φ (M.act g (M.rep i)) (M.act h (M.rep j)) fun t => u (Sum.inr (Sum.inr t))
  let ad : ∀ i j : Fin M.n, Fin (M.sz i) ⊕ (Fin (M.sz j) ⊕ Fin b) → ℕ := fun i j =>
    Sum.elim (fun t => a1 (M.ix i t)) (Sum.elim (fun t => a2 (M.ix j t)) c)
  have key : Dfn n fun w => ∃ i j : Fin M.n,
      ((w (a1 0) = i.1 ∧ ∀ t : Fin M.bd, M.sz i ≤ t.1 → w (a1 t.succ) = 0) ∧
        (w (a2 0) = j.1 ∧ ∀ t : Fin M.bd, M.sz j ≤ t.1 → w (a2 t.succ) = 0)) ∧
        S i j fun t => ((w (ad i j t) : ℕ) : ℚ) := by
    refine Dfn.existsFin fun i => Dfn.existsFin fun j => ((((Dfn.const (h1 0) i.1).and
      (Dfn.forallFin fun t => (Dfn.ofProp n _).imp hn (Dfn.const (h1 _) 0)))).and ((Dfn.const (h2 0) j.1).and
      (Dfn.forallFin fun t => (Dfn.ofProp n _).imp hn (Dfn.const (h2 _) 0)))).and
      (Dfn.of_invariant' hn (S i j) ?_ (ad i j) ?_)
    · rintro f u ⟨g, h, e1, e2, e3⟩
      refine ⟨g.trans f, h.trans f, fun t => congrArg f (e1 t), fun t => congrArg f (e2 t), ?_⟩
      rw [M.act_trans, M.act_trans]
      exact hΦ f _ _ _ e3
    · rintro (t | t | t)
      · exact h1 _
      · exact h2 _
      · exact hc _
  refine key.congr fun w => ⟨?_, ?_⟩
  · rintro ⟨i, j, ⟨p1, p2⟩, g, h, e1, e2, e3⟩
    exact ⟨_, _, ⟨i, p1, g, rfl, e1⟩, ⟨j, p2, h, rfl, e2⟩, e3⟩
  · rintro ⟨x, y, ⟨i, p1, g, rfl, e1⟩, ⟨j, p2, h, rfl, e2⟩, e3⟩
    exact ⟨i, j, ⟨p1, p2⟩, g, h, e1, e2, e3⟩
noncomputable def cmb {b : ℕ} (i j : Fin M.n) (g h : ℚ ≃o ℚ) (r : Fin b → ℚ) : Fin (M.sz i) ⊕ (Fin (M.sz j) ⊕ Fin b) → ℚ :=
  Sum.elim (fun t => g (M.en i t)) (Sum.elim (fun t => h (M.en j t)) r)
theorem cmb_trans {b : ℕ} (i j : Fin M.n) (g h f : ℚ ≃o ℚ) (r : Fin b → ℚ) (t) :
    M.cmb i j (g.trans f) (h.trans f) (fun i => f (r i)) t = f (M.cmb i j g h r t) := by
  rcases t with t | t | t <;> rfl
abbrev Ty (b : ℕ) : Type := Σ i : Fin M.n, Σ j : Fin M.n,
  (Fin (M.sz i) ⊕ (Fin (M.sz j) ⊕ Fin b) → Fin (M.sz i) ⊕ (Fin (M.sz j) ⊕ Fin b) → Prop)
def OfTy {b : ℕ} (T : M.Ty b → Prop) (x y : M.K) (r : Fin b → ℚ) : Prop :=
  ∃ i j g h, M.act g (M.rep i) = x ∧ M.act h (M.rep j) = y ∧
    T ⟨i, j, fun s t => M.cmb i j g h r s < M.cmb i j g h r t⟩
theorem ofTy_inv {b : ℕ} (T : M.Ty b → Prop) (f : ℚ ≃o ℚ) (x y : M.K) (r : Fin b → ℚ) (H : M.OfTy T x y r) :
    M.OfTy T (M.act f x) (M.act f y) fun i => f (r i) := by
  obtain ⟨i, j, g, h, rfl, rfl, hT⟩ := H
  refine ⟨i, j, g.trans f, h.trans f, M.act_trans _ _ _, M.act_trans _ _ _, ?_⟩
  have e : (fun s t => M.cmb i j (g.trans f) (h.trans f) (fun i => f (r i)) s <
      M.cmb i j (g.trans f) (h.trans f) (fun i => f (r i)) t) = fun s t => M.cmb i j g h r s < M.cmb i j g h r t := by
    funext s t
    rw [M.cmb_trans, M.cmb_trans, f.lt_iff_lt]
  rw [e]; exact hT
theorem exists_ty {b : ℕ} (r : Fin b → ℚ) (α : M.K → M.K)
    (hα : ∀ g : ℚ ≃o ℚ, (∀ i, g (r i) = r i) → ∀ x, α (M.act g x) = M.act g (α x)) :
    ∃ T : M.Ty b → Prop, ∀ x y, M.OfTy T x y r ↔ α x = y := by
  refine ⟨fun c => ∃ i j g h, α (M.act g (M.rep i)) = M.act h (M.rep j) ∧
    c = ⟨i, j, fun s t => M.cmb i j g h r s < M.cmb i j g h r t⟩, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨i, j, g, h, rfl, rfl, i0, j0, g0, h0, e0, he⟩
    obtain rfl : i = i0 := congrArg Sigma.fst he
    have he1 := eq_of_heq (Sigma.mk.inj he).2
    obtain rfl : j = j0 := congrArg Sigma.fst he1
    have he2 := eq_of_heq (Sigma.mk.inj he1).2
    obtain ⟨f, hf⟩ := exists_orderIso (M.cmb i j g0 h0 r) (M.cmb i j g h r) fun s t =>
      iff_of_eq (congrFun (congrFun he2 s) t).symm
    have e1 : M.act f (M.act g0 (M.rep i)) = M.act g (M.rep i) := by
      rw [← M.act_trans]
      refine M.act_congr fun a ha => ?_
      obtain ⟨t, rfl⟩ := M.en_surj i ha
      exact hf (Sum.inl t)
    have e2 : M.act f (M.act h0 (M.rep j)) = M.act h (M.rep j) := by
      rw [← M.act_trans]
      refine M.act_congr fun a ha => ?_
      obtain ⟨t, rfl⟩ := M.en_surj j ha
      exact hf (Sum.inr (Sum.inl t))
    rw [← e1, hα f (fun t => hf (Sum.inr (Sum.inr t))), e0, e2]
  · rintro rfl
    obtain ⟨i, g, rfl⟩ := M.orb x
    obtain ⟨j, h, e⟩ := M.orb (α (M.act g (M.rep i)))
    exact ⟨i, j, g, h, rfl, e, i, j, g, h, e.symm, rfl⟩
theorem supp_natural {b : ℕ} (r : Fin b → ℕ) (α : M.K → M.K)
    (hα : ∀ g : ℚ ≃o ℚ, (∀ i, g (r i : ℚ) = (r i : ℚ)) → ∀ x, α (M.act g x) = M.act g (α x)) {x : M.K}
    (hx : ∀ a ∈ M.supp x, ∃ t : ℕ, (t : ℚ) = a) : ∀ a ∈ M.supp (α x), ∃ t : ℕ, (t : ℚ) = a := by
  intro a ha
  obtain ⟨s, hs⟩ := mem_of_fixed (Sum.elim (fun i => (r i : ℚ)) fun i : M.supp x => i.1) a fun g hg => by
    refine (M.fix _ _).mp ?_ a ha
    rw [← hα g fun i => hg (Sum.inl i)]
    exact congrArg α ((M.fix _ _).mpr fun b hb => hg (Sum.inr ⟨b, hb⟩))
  rcases s with i | i
  · exact ⟨r i, hs⟩
  · obtain ⟨t, ht⟩ := hx _ i.2
    exact ⟨t, ht.trans hs⟩
end QSpace
namespace QSpace
variable (M : QSpace)
def KK (w : Fin (M.bd + 1) → ℕ) : Prop := ∃ z, M.Cd w z
def EE (w w' : Fin (M.bd + 1) → ℕ) : Prop := ∃ x y, M.Cd w x ∧ M.Cd w' y ∧ M.E x y
def PP (D : Description) (p : (Fin D.arity → ℚ) → M.K) (v : Fin D.arity → ℕ) (w : Fin (M.bd + 1) → ℕ) : Prop :=
  realizes D.domain v ∧ M.Cd w (p fun i => (v i : ℚ))
def RR {N L : ℕ} (eT : (M.Ty N → Prop) ≃ Fin L) (r : Fin (N + 1) → ℕ) (w w' : Fin (M.bd + 1) → ℕ) : Prop :=
  ∃ T, r 0 = (eT T).1 ∧ ∃ x y, M.Cd w x ∧ M.Cd w' y ∧ M.OfTy T x y fun t => ((r t.succ : ℕ) : ℚ)
theorem dfn_KK : Dfn (M.bd + 1) fun w => M.KK fun i => w i.val :=
  (M.dfn_rel (b := 0) (Nat.succ_pos _) (fun _ _ _ => True) (fun _ _ _ _ _ => trivial) (fun i => i.val) (fun i => i.val)
    Fin.elim0 (fun i => i.2) (fun i => i.2) fun i => i.elim0).congr fun _ =>
      ⟨fun ⟨x, _, h, _⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, x, h, h, trivial⟩⟩
theorem dfn_EE : Dfn (M.bd + 1 + (M.bd + 1)) fun w => M.EE (fun i => w i.val) fun i => w (M.bd + 1 + i.val) :=
  M.dfn_rel (b := 0) (Nat.add_pos_left (Nat.succ_pos _) _) (fun x y _ => M.E x y) (fun g x y _ h => (M.rel g x y).mpr h)
    (fun i => i.val) (fun i => M.bd + 1 + i.val) Fin.elim0 (fun i => Nat.lt_add_right _ i.2)
    (fun i => Nat.add_lt_add_left i.2 _) fun i => i.elim0
theorem dfn_PP {D : Description} {N : ℕ} {p : (Fin D.arity → ℚ) → M.K} (hp : QEmb M D N p) :
    Dfn (D.arity + (M.bd + 1)) fun w => M.PP D p (fun i => w i.val) fun i => w (D.arity + i.val) := by
  refine (M.dfn_rel (b := D.arity) (Nat.add_pos_right _ (Nat.succ_pos _)) (fun x _ r => RealQ D.domain r ∧ x = p r)
    (fun g x y r h => ⟨(realQ_iso _ g r).mpr h.1, by rw [h.2, hp.eqv g r h.1]⟩)
    (fun i => D.arity + i.val) (fun i => D.arity + i.val) (fun i => i.val) (fun i => Nat.add_lt_add_left i.2 _)
    (fun i => Nat.add_lt_add_left i.2 _) fun i => Nat.lt_add_right _ i.2).congr fun w => ⟨?_, ?_⟩
  · rintro ⟨x, _, h, _, h1, rfl⟩
    exact ⟨(realQ_cast _ _).mp h1, h⟩
  · rintro ⟨h1, h⟩
    exact ⟨_, _, h, h, (realQ_cast _ _).mpr h1, rfl⟩
theorem dfn_RR {N L : ℕ} (eT : (M.Ty N → Prop) ≃ Fin L) :
    Dfn (N + 1 + (M.bd + 1 + (M.bd + 1))) fun w => M.RR eT (fun i => w i.val) (fun i => w (N + 1 + i.val))
      fun i => w (N + 1 + (M.bd + 1) + i.val) := by
  have : Finite (M.Ty N → Prop) := Finite.of_equiv _ eT.symm
  refine Dfn.existsFin fun T => (Dfn.const (i := (0 : Fin (N + 1)).val) (by simp) _).and
    (M.dfn_rel (Nat.add_pos_left (Nat.succ_pos _) _) (M.OfTy T) (M.ofTy_inv T) (fun i => N + 1 + i.val)
      (fun i => N + 1 + (M.bd + 1) + i.val) (fun t : Fin N => t.succ.val) (fun i => ?_) (fun i => ?_) fun t => ?_)
  · have := i.2; omega
  · have := i.2; omega
  · have := t.succ.2; omega
theorem p_natural {D : Description} {N : ℕ} {p : (Fin D.arity → ℚ) → M.K} (hp : QEmb M D N p) (v : Fin D.arity → ℕ)
    (hv : realizes D.domain v) : ∀ a ∈ M.supp (p fun i => (v i : ℚ)), ∃ t : ℕ, (t : ℚ) = a := by
  intro a ha
  obtain ⟨i, hi⟩ := mem_of_fixed (fun i => (v i : ℚ)) a fun g hg => by
    refine (M.fix _ _).mp ?_ a ha
    rw [← hp.eqv g _ ((realQ_cast _ _).mpr hv)]
    exact congrArg p (funext hg)
  exact ⟨_, hi⟩
theorem emb {D : Description} {N : ℕ} {p : (Fin D.arity → ℚ) → M.K} (hp : QEmb M D N p) :
    CEmb D M.KK M.EE (M.PP D p) := by
  refine ⟨fun v hv => ?_, fun v z h => ⟨h.1, _, h.2⟩, fun v z v' z' h h' => ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := M.cd_exists (M.p_natural hp v hv)
    exact ⟨w, hv, hw⟩
  · refine (hp.ident v v' h.1 h'.1).trans ⟨fun e => ?_, fun e => ?_⟩
    · exact M.cd_right h.2 (by rw [e]; exact h'.2)
    · subst e; exact M.cd_left h.2 h'.2
  · refine (hp.edge v v' h.1 h'.1).trans ⟨fun e => ⟨_, _, h.2, h'.2, e⟩, ?_⟩
    rintro ⟨x, y, hx, hy, e⟩
    rwa [M.cd_left h.2 hx, M.cd_left h'.2 hy]
theorem move {D : Description} {N L : ℕ} (eT : (M.Ty N → Prop) ≃ Fin L) {p : (Fin D.arity → ℚ) → M.K}
    (hp : QEmb M D N p) : CMove M.KK M.EE (M.PP D p) (M.RR eT) := by
  rintro c w ⟨z, hz⟩
  obtain ⟨r, α, hE, hα, hfix, v, hv, hzv⟩ := hp.move c z (M.cd_supp hz)
  obtain ⟨T, hT⟩ := M.exists_ty (fun i => (r i : ℚ)) α hα
  have hα' : ∀ g : ℚ ≃o ℚ, (∀ i, g (r i : ℚ) = (r i : ℚ)) → ∀ x, α.symm (M.act g x) = M.act g (α.symm x) := by
    intro g hg x
    apply α.injective
    rw [hα g hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hR : ∀ w w', M.RR eT (Fin.cons (eT T).1 r) w w' ↔ ∃ x, M.Cd w x ∧ M.Cd w' (α x) := by
    intro w w'
    constructor
    · rintro ⟨T', h0, x, y, hx, hy, h⟩
      obtain rfl : T = T' := eT.injective (Fin.ext h0)
      obtain rfl := (hT x y).mp h
      exact ⟨x, hx, hy⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨T, rfl, x, _, hx, hy, (hT x _).mpr rfl⟩
  refine ⟨Fin.cons (eT T).1 r, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro w ⟨x, hx⟩
    obtain ⟨w', hw'⟩ := M.cd_exists (M.supp_natural r α hα (M.cd_supp hx))
    exact ⟨w', ⟨_, hw'⟩, (hR _ _).mpr ⟨x, hx, hw'⟩⟩
  · rintro w' ⟨y, hy⟩
    obtain ⟨w, hw⟩ := M.cd_exists (M.supp_natural r α.symm hα' (M.cd_supp hy))
    exact ⟨w, ⟨_, hw⟩, (hR _ _).mpr ⟨_, hw, by rw [Equiv.apply_symm_apply]; exact hy⟩⟩
  · intro z z' w w' _ _ _ _ h h'
    obtain ⟨x, hx, hx'⟩ := (hR _ _).mp h
    obtain ⟨y, hy, hy'⟩ := (hR _ _).mp h'
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨?_, ?_⟩⟩
    · subst e
      obtain rfl := M.cd_left hx hy
      exact M.cd_right hx' hy'
    · subst e
      obtain rfl := α.injective (M.cd_left hx' hy')
      exact M.cd_right hx hy
    · rintro ⟨x1, y1, h1, h2, e⟩
      obtain rfl := M.cd_left hx h1
      obtain rfl := M.cd_left hy h2
      exact ⟨_, _, hx', hy', (hE _ _).mpr e⟩
    · rintro ⟨x1, y1, h1, h2, e⟩
      obtain rfl := M.cd_left hx' h1
      obtain rfl := M.cd_left hy' h2
      exact ⟨_, _, hx, hy, (hE _ _).mp e⟩
  · rintro v y hvc ⟨hv, hy⟩
    exact (hR _ _).mpr ⟨_, hy, by rw [hfix v hv hvc]; exact hy⟩
  · obtain ⟨w', hw'⟩ := M.cd_exists (M.p_natural hp v hv)
    exact ⟨v, w', (hR _ _).mpr ⟨z, hz, by rw [hzv]; exact hw'⟩, hv, hw'⟩
end QSpace
theorem common_of_model (G H : Description) (M : QModel G H) : Common G H := by
  obtain ⟨L, ⟨eT⟩⟩ := Finite.exists_equiv_fin (M.toQSpace.Ty M.N → Prop)
  exact ⟨M.bd + 1, M.N + 1, M.KK, M.EE, M.PP G M.p, M.PP H M.q, M.RR eT, M.dfn_KK, M.dfn_EE, M.dfn_PP M.hp,
    M.dfn_PP M.hq, M.dfn_RR eT, M.emb M.hp, M.emb M.hq, M.move eT M.hp, M.move eT M.hq⟩
def Lab (n J : ℕ) : Type := Fin n × {s : Finset ℚ // s.card ≤ J}
instance (n J : ℕ) : MulAction (ℚ ≃o ℚ) (Lab n J) where
  smul g w := (w.1, ⟨w.2.1.map g.toEquiv.toEmbedding, by rw [Finset.card_map]; exact w.2.2⟩)
  one_smul w := by
    refine Prod.ext rfl (Subtype.ext ?_)
    exact (Finset.map_refl : w.2.1.map (Function.Embedding.refl ℚ) = w.2.1)
  mul_smul g h w := by
    refine Prod.ext rfl (Subtype.ext ?_)
    exact (Finset.map_map h.toEquiv.toEmbedding g.toEquiv.toEmbedding w.2.1).symm
theorem Lab.smul_eq {n J : ℕ} {g : ℚ ≃o ℚ} {w : Lab n J} (h : ∀ a ∈ w.2.1, g a = a) : g • w = w := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show w.2.1.map _ = _
  ext a
  rw [Finset.mem_map]
  constructor
  · rintro ⟨b, hb, e⟩
    have e' : g b = a := e
    rw [← e', h b hb]; exact hb
  · intro ha
    exact ⟨a, ha, h a ha⟩
def Atm (n J : ℕ) : Type := ℚ ⊕ ((ℕ × ℕ) × (Finset ℚ × Lab n J))
instance (n J : ℕ) : MulAction (ℚ ≃o ℚ) (Atm n J) where
  smul g a := match a with
    | .inl q => .inl (g q)
    | .inr (i, s, w) => .inr (i, s.map g.toEquiv.toEmbedding, g • w)
  one_smul a := by
    rcases a with q | ⟨i, s, w⟩
    · rfl
    · refine congrArg Sum.inr (Prod.ext rfl (Prod.ext ?_ (one_smul _ w)))
      exact (Finset.map_refl : s.map (Function.Embedding.refl ℚ) = s)
  mul_smul g h a := by
    rcases a with q | ⟨i, s, w⟩
    · rfl
    · refine congrArg Sum.inr (Prod.ext rfl (Prod.ext ?_ (mul_smul g h w)))
      exact (Finset.map_map h.toEquiv.toEmbedding g.toEquiv.toEmbedding s).symm
def Atm.rats {n J : ℕ} : Atm n J → Finset ℚ
  | .inl q => {q}
  | .inr (_, s, w) => s ∪ w.2.1
def Atm.lvl {n J : ℕ} : Atm n J → ℕ
  | .inl _ => 0
  | .inr (i, _, _) => i.1 + 1
theorem Atm.lvl_smul {n J : ℕ} (g : ℚ ≃o ℚ) (a : Atm n J) : (g • a).lvl = a.lvl := by
  rcases a with q | ⟨i, s, w⟩ <;> rfl
theorem Atm.smul_eq {n J : ℕ} {g : ℚ ≃o ℚ} {a : Atm n J} (h : ∀ q ∈ a.rats, g q = q) : g • a = a := by
  rcases a with q | ⟨i, s, w⟩
  · exact congrArg Sum.inl (h q (Finset.mem_singleton_self q))
  · refine congrArg Sum.inr (Prod.ext rfl (Prod.ext ?_
      (Lab.smul_eq fun a ha => h a (Finset.mem_union_right _ ha))))
    show s.map _ = s
    ext a
    rw [Finset.mem_map]
    constructor
    · rintro ⟨b, hb, e⟩
      have e' : g b = a := e
      rw [← e', h b (Finset.mem_union_left _ hb)]; exact hb
    · intro ha
      exact ⟨a, ha, h a (Finset.mem_union_left _ ha)⟩
theorem Atm.exists_equiv (n J : ℕ) : Nonempty (Atm n J ≃ ℕ) := by
  haveI : Countable (Lab n J) := inferInstanceAs (Countable (Fin n × {s : Finset ℚ // s.card ≤ J}))
  haveI : Countable (Atm n J) := inferInstanceAs (Countable (ℚ ⊕ ((ℕ × ℕ) × (Finset ℚ × Lab n J))))
  haveI : Infinite (Atm n J) := inferInstanceAs (Infinite (ℚ ⊕ ((ℕ × ℕ) × (Finset ℚ × Lab n J))))
  exact nonempty_equiv_of_countable
theorem exists_equivariant_choice {G A S H : Type*} [Group G] [Group H] [MulAction G A] [MulAction H S] (ρ : G →* H)
    (R : A → S → Prop) (hR : ∀ g a s, R a s → R (g • a) (ρ g • s))
    (h : ∀ a, ∃ s, R a s ∧ ∀ g : G, g • a = a → ρ g • s = s) :
    ∃ y : A → S, (∀ a, R a (y a)) ∧ ∀ g a, y (g • a) = ρ g • y a := by
  choose s hs fs using h
  let r : A → A := fun a => (Quotient.mk (MulAction.orbitRel G A) a).out
  have hr : ∀ a, ∃ g : G, g • r a = a := fun a => by
    have h1 : (MulAction.orbitRel G A) (r a) a := Quotient.exact (Quotient.out_eq _)
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp ((MulAction.orbitRel G A).symm h1)
    exact ⟨g, hg⟩
  have rr : ∀ (g : G) a, r (g • a) = r a := fun g a => by
    have h1 : Quotient.mk (MulAction.orbitRel G A) (g • a) = Quotient.mk (MulAction.orbitRel G A) a :=
      Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    show Quotient.out _ = Quotient.out _
    rw [h1]
  choose t ht using hr
  refine ⟨fun a => ρ (t a) • s (r a), fun a => ?_, fun g a => ?_⟩
  · have h1 := hR (t a) _ _ (hs (r a))
    rw [ht] at h1; exact h1
  · show ρ (t (g • a)) • s (r (g • a)) = ρ g • ρ (t a) • s (r a)
    have h1 : ((t (g • a))⁻¹ * (g * t a)) • r a = r a := by
      rw [mul_smul, mul_smul, ht a, inv_smul_eq_iff]
      have h2 := ht (g • a)
      rw [rr] at h2; exact h2.symm
    have h3 := fs _ _ h1
    rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff, map_mul, mul_smul] at h3
    rw [rr]; exact h3.symm
namespace PureAction
variable {V : Type} {E : V → V → Prop}
def rho (P : PureAction V E) {n J : ℕ} (e : Atm n J ≃ ℕ) : (ℚ ≃o ℚ) →* RelIso E E :=
  P.hom.comp (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (ℚ ≃o ℚ) (Atm n J)))
theorem rho_eq (P : PureAction V E) {n J : ℕ} (e : Atm n J ≃ ℕ) (g : ℚ ≃o ℚ) :
    P.rho e g = P.hom (e.permCongr (MulAction.toPerm g)) := rfl
theorem rho_hom (P : PureAction V E) {n J : ℕ} (e : Atm n J ≃ ℕ) (g : ℚ ≃o ℚ) : ∃ π, P.rho e g = P.hom π := ⟨_, rfl⟩
theorem rho_fix (P : PureAction V E) {n J : ℕ} (e : Atm n J ≃ ℕ) {s : Srt E} {g : ℚ ≃o ℚ}
    (h : ∀ a ∈ P.ls (sst s), g • e.symm a = e.symm a) : P.rho e g • s = s := by
  refine P.ls_supports (opn_sst P s) _ fun a ha => ?_
  show e (g • e.symm a) = a
  rw [h a ha, Equiv.apply_symm_apply]
theorem rho_supp (P : PureAction V E) {n J : ℕ} (e : Atm n J ≃ ℕ) (s : Srt E) :
    ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → P.rho e g • s = s := by
  classical
  exact ⟨(P.ls (sst s)).biUnion fun a => (e.symm a).rats, fun g hg => P.rho_fix e fun a ha =>
    Atm.smul_eq fun q hq => hg q (Finset.mem_biUnion.mpr ⟨a, ha, hq⟩)⟩
structure Semi (P : PureAction V E) {n J : ℕ} (e : Atm n J ≃ ℕ) (k : ℕ) (X : Set (Srt E)) (c : Srt E → Lab n J) :
    Prop where
  clo : Clo (RelIso E E) X
  inv : ∀ g, ∀ x ∈ X, P.rho e g • x ∈ X
  equi : ∀ g, ∀ x ∈ X, x.isNd → c (P.rho e g • x) = g • c x
  inj : ∀ x ∈ X, ∀ y ∈ X, x.isNd → y.isNd → x.bs = y.bs → c x = c y → x = y
  low : ∀ s ∈ X, ∀ a ∈ P.ls (sst s), (e.symm a).lvl ≤ k
end PureAction
theorem exists_count_iso (S : Finset ℚ) : ∃ g : ℚ ≃o ℚ, ∀ a ∈ S, g a = ((S.filter (· < a)).card : ℚ) := by
  classical
  let u : Fin S.card → ℚ := S.orderEmbOfFin rfl
  have hu : StrictMono u := (S.orderEmbOfFin rfl).strictMono
  have mu : ∀ i, u i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  obtain ⟨g, hg⟩ := exists_orderIso_extends u (fun i => ((S.filter (· < u i)).card : ℚ)) hu (fun i j hij => by
    refine Nat.cast_lt.mpr (Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.mpr ⟨u i, ?_, ?_⟩))
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨h1, h2.trans (hu hij)⟩
    · exact Finset.mem_filter.mpr ⟨mu i, hu hij⟩
    · exact fun h => lt_irrefl _ (Finset.mem_filter.mp h).2)
  refine ⟨g, fun a ha => ?_⟩
  have h1 : a ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨i, rfl⟩ := h1
  exact hg i
namespace PureAction
variable {V : Type} {E : V → V → Prop}
theorem Down.mem_of_alg (P : PureAction V E) {s : Srt E} (hs : s.isNd) : ∀ {l : List (Srt E)}, Down l →
    AlgOver (RelIso E E) {e | e ∈ l} s → s ∈ l
  | [], _, h => by
    exfalso
    obtain ⟨F, hF, h1⟩ := algOver_iff.mp h
    cases s with
    | pt x => exact hs
    | vs ν h' => exact hs
    | nd J hJ =>
      rw [sst_nd] at h1
      refine hJ.1.2.1 ((Alg.of_le fun γ _ x hx => ?_).trans h1)
      exact absurd (hF hx) (by simp)
  | d :: l, ⟨h1, h2, h3⟩, h => by
    have h4 := P.coord.new {t | AlgOver (RelIso E E) {e | e ∈ l} t} {d} (algOver_clo _)
      (by rintro _ rfl; exact ⟨h1, h2⟩) s hs (h.mono (by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact .inr rfl
        · exact .inl (AlgOver.of_mem he)))
    rcases h4 with h4 | h4
    · exact List.mem_cons_of_mem _ (h3.mem_of_alg P hs h4)
    · rw [show s = d from h4]; exact List.mem_cons_self ..
theorem finite_orbits_nodes (P : PureAction V E) : ∃ D : Set (Srt E), D.Finite ∧
    ∀ s : Srt E, s.isNd → ∃ π, ∃ d ∈ D, P.hom π • d = s := by
  classical
  obtain ⟨R, hR, h⟩ := P.orbits
  choose l h1 h2 h3 using P.exists_down
  refine ⟨⋃ r ∈ R, {d | d ∈ l r}, hR.biUnion fun r _ => List.finite_toSet (l r), fun s hs => ?_⟩
  have h4 : ∃ z : V, AlgOver (RelIso E E) {Srt.pt z} s := by
    cases s with
    | pt x => exact hs.elim
    | vs ν h' => exact hs.elim
    | nd J hJ =>
      obtain ⟨Z, hZ⟩ := hJ.1.1
      obtain ⟨x, hx, h5⟩ := hJ.1.alg_fx P (F := Z.image Srt.pt) (Alg.of_le fun γ hγ => hZ γ fun z hz =>
        Srt.pt.inj (hγ (Srt.pt z) (Finset.mem_image_of_mem _ hz)))
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨z, algOver_one (Set.mem_singleton _) (by rwa [sst_nd])⟩
  obtain ⟨z, hz⟩ := h4
  obtain ⟨π, r, hr, rfl⟩ := h z
  have hn : (P.hom π⁻¹ • s).isNd := P.coord.nd_smul _ s hs
  have h5 : AlgOver (RelIso E E) {Srt.pt r} (P.hom π⁻¹ • s) := by
    refine (hz.smul (P.hom π⁻¹)).mono ?_
    rintro _ ⟨_, rfl, rfl⟩
    exact congrArg Srt.pt (P.act_inv_act π r)
  have h6 := (h1 r).mem_of_alg P hn (algOver_clo _ _ (h5.mono (by rintro _ rfl; exact h2 r)))
  refine ⟨π, P.hom π⁻¹ • s, Set.mem_biUnion hr h6, ?_⟩
  rw [map_inv, smul_inv_smul]
theorem finite_nodes_supported (P : PureAction V E) (N : Finset ℕ) :
    {s : Srt E | s.isNd ∧ P.ls (sst s) ⊆ N}.Finite := by
  classical
  obtain ⟨D, hD, h⟩ := P.finite_orbits_nodes
  refine (hD.biUnion fun d _ => (((P.coset (opn_sst P d)).finite_supported N).image
    fun q => (q.out : RelIso E E) • d)).subset ?_
  rintro s ⟨hs, hN⟩
  obtain ⟨π, d, hd, rfl⟩ := h s hs
  refine Set.mem_biUnion hd ⟨((P.hom π : RelIso E E) : RelIso E E ⧸ sst d), ?_, ?_⟩
  · show (P.coset (opn_sst P d)).msupp _ ⊆ N
    rw [← P.ls_cj (opn_sst P d), show cj (P.hom π) (sst d) = sst (P.hom π • d) from
      (MulAction.stabilizer_smul_eq_stabilizer_map_conj _ d).symm]
    exact hN
  · have h1 : (((P.hom π : RelIso E E) : RelIso E E ⧸ sst d).out : RelIso E E ⧸ sst d) =
        ((P.hom π : RelIso E E) : RelIso E E ⧸ sst d) := Quotient.out_eq _
    have h2 : _ ∈ sst d := QuotientGroup.eq.mp h1
    have h3 := MulAction.mem_stabilizer_iff.mp h2
    rw [mul_smul, inv_smul_eq_iff] at h3
    exact h3.symm
theorem exists_nodes_card (P : PureAction V E) : ∃ b, ∀ s : Srt E, s.isNd → (P.ls (sst s)).card ≤ b := by
  classical
  obtain ⟨D, hD, h⟩ := P.finite_orbits_nodes
  refine ⟨hD.toFinset.sup fun d => (P.ls (sst d)).card, fun s hs => ?_⟩
  obtain ⟨π, d, hd, rfl⟩ := h s hs
  rw [P.ls_smul]
  exact Finset.card_image_le.trans (Finset.le_sup (f := fun d => (P.ls (sst d)).card) (hD.mem_toFinset.mpr hd))
theorem Semi.start (P : PureAction V E) : ∃ n₀ J₀, ∀ n ≥ n₀, ∀ J ≥ J₀, ∀ e : Atm n J ≃ ℕ, ∃ X c, Semi P e 0 X c ∧
    ∀ x, (∀ a ∈ P.msupp x, ∃ q : ℚ, e (Sum.inl q) = a) → Srt.pt x ∈ X := by
  classical
  obtain ⟨b, hb⟩ := P.exists_nodes_card
  refine ⟨(P.finite_nodes_supported (Finset.range b)).toFinset.card + 1, b, fun n hn J hJ e => ?_⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ι : ℚ → ℕ := fun q => e (Sum.inl q)
  have hι : Function.Injective ι := fun p q h => Sum.inl.inj (e.injective h)
  have eι : ∀ q : ℚ, e.symm (ι q) = (Sum.inl q : ℚ ⊕ ((ℕ × ℕ) × (Finset ℚ × Lab n J))) := fun q => e.symm_apply_apply _
  have hπ : ∀ (g : ℚ ≃o ℚ) (q : ℚ), e.permCongr (MulAction.toPerm g) (ι q) = ι (g q) := fun g q => by
    show e (g • e.symm (ι q)) = _
    rw [eι]; rfl
  have hk : Function.Injective fun k : ℕ => ι k := fun k m h => Nat.cast_injective (hι h)
  -- the rational support
  let D : Srt E → Finset ℚ := fun s => (P.ls (sst s)).preimage ι hι.injOn
  have mD : ∀ s q, q ∈ D s ↔ ι q ∈ P.ls (sst s) := fun s q => Finset.mem_preimage
  have cD : ∀ s : Srt E, s.isNd → (D s).card ≤ b := fun s hs => by
    refine le_trans ?_ (hb s hs)
    rw [← Finset.card_image_of_injective _ hι]
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
    exact (mD s q).mp hq
  have sD : ∀ g s, D (P.rho e g • s) = (D s).map g.toEquiv.toEmbedding := fun g s => by
    ext q
    rw [mD, rho_eq, P.ls_smul, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, h⟩
      have h1 : a = ι (g.symm q) := (e.permCongr (MulAction.toPerm g)).injective (by
        rw [h, hπ, OrderIso.apply_symm_apply])
      exact ⟨g.symm q, (mD _ _).mpr (h1 ▸ ha), g.apply_symm_apply q⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨ι p, (mD _ _).mp hp, hπ g p⟩
  have fixD : ∀ s ∈ P.Bs ι Set.univ, ∀ g h : ℚ ≃o ℚ, (∀ a ∈ D s, g a = h a) → P.rho e g • s = P.rho e h • s := by
    intro s hs g h hgh
    have h1 : P.rho e (h⁻¹ * g) • s = s := P.rho_fix e fun a ha => by
      obtain ⟨q, -, rfl⟩ := hs ha
      rw [eι]
      refine congrArg Sum.inl ?_
      show h.symm (g q) = q
      rw [hgh q ((mD _ _).mpr ha), OrderIso.symm_apply_apply]
    rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at h1
    exact h1
  -- the finitely many nodes supported by an initial segment are numbered
  let T : Set (Srt E) := {s | s.isNd ∧ P.ls (sst s) ⊆ (Finset.range b).image fun k : ℕ => ι k}
  have hT : T.Finite := P.finite_nodes_supported _
  obtain ⟨σ, hσ⟩ := exists_perm_on ((Finset.range b).image fun k : ℕ => ι k)
    (Function.invFun fun k : ℕ => ι k) (by
      intro x hx y hy h
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have h1 := Function.leftInverse_invFun hk
      exact congrArg (fun k : ℕ => ι k) ((h1 k).symm.trans (h.trans (h1 m))))
  have cT : hT.toFinset.card ≤ n := by
    refine le_trans ?_ ((Nat.le_succ _).trans hn)
    refine Finset.card_le_card_of_injOn (P.hom σ • ·) (fun s hs => ?_) fun x _ y _ h => smul_left_cancel _ h
    obtain ⟨h1, h2⟩ := hT.mem_toFinset.mp hs
    refine (P.finite_nodes_supported _).mem_toFinset.mpr ⟨P.coord.nd_smul _ s h1, fun a ha => ?_⟩
    rw [P.ls_smul] at ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rw [hσ x (h2 hx)]
    obtain ⟨k, hb, rfl⟩ := Finset.mem_image.mp (h2 hx)
    rw [show Function.invFun (fun k : ℕ => ι k) (ι k) = k from Function.leftInverse_invFun hk k]
    exact hb
  obtain ⟨f, -, hf⟩ := hT.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin n))) (by
    rw [hT.encard_eq_coe_toFinset_card, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast cT)
  choose γ hγ using exists_count_iso
  have mT : ∀ s ∈ P.Bs ι Set.univ, s.isNd → P.rho e (γ (D s)) • s ∈ T := fun s hs ns => by
    refine ⟨P.coord.nd_smul _ s ns, fun a ha => ?_⟩
    rw [rho_eq, P.ls_smul] at ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, -, rfl⟩ := hs hx
    have hq := (mD _ _).mpr hx
    rw [hπ, hγ _ q hq]
    refine Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (lt_of_lt_of_le ?_ (cD s ns)), rfl⟩
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨q, hq, lt_irrefl q⟩)
  let c : Srt E → Lab n J := fun s =>
    (f (P.rho e (γ (D s)) • s), if h : (D s).card ≤ J then ⟨D s, h⟩ else ⟨∅, Nat.zero_le _⟩)
  have c2 : ∀ s : Srt E, s.isNd → (c s).2.1 = D s := fun s hs => by
    show (dite _ _ _ : {s : Finset ℚ // s.card ≤ J}).1 = _
    rw [dif_pos ((cD s hs).trans hJ)]
  have hinv : ∀ g, ∀ x ∈ P.Bs ι Set.univ, P.rho e g • x ∈ P.Bs ι Set.univ := fun g x hx a ha => by
    rw [rho_eq, P.ls_smul] at ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨q, -, rfl⟩ := hx hy
    exact ⟨g q, trivial, (hπ g q).symm⟩
  refine ⟨P.Bs ι Set.univ, c, ⟨P.clo_Bs ι _, hinv, fun g x hx nx => ?_, fun x hx y hy nx ny _ h => ?_,
    fun s hs a ha => ?_⟩, fun x hx a ha => ?_⟩
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · show f _ = f _
      refine congrArg f ?_
      rw [← mul_smul, ← map_mul]
      refine fixD x hx _ _ fun a ha => ?_
      show γ (D (P.rho e g • x)) (g a) = γ (D x) a
      have h5 : g a ∈ (D x).map g.toEquiv.toEmbedding := Finset.mem_map_of_mem g.toEquiv.toEmbedding ha
      rw [sD, hγ _ (g a) h5, hγ _ a ha, Finset.filter_map, Finset.card_map]
      refine congrArg (fun S : Finset ℚ => (S.card : ℚ)) (Finset.filter_congr fun p _ => ?_)
      show g p < g a ↔ p < a
      exact g.lt_iff_lt
    · rw [c2 _ (P.coord.nd_smul _ x nx), sD]
      show _ = (c x).2.1.map _
      rw [c2 x nx]
  · have h1 : D x = D y := by rw [← c2 x nx, ← c2 y ny, h]
    have h2 : f (P.rho e (γ (D x)) • x) = f (P.rho e (γ (D y)) • y) := congrArg Prod.fst h
    have h3 := hf (mT x hx nx) (mT y hy ny) h2
    rw [h1] at h3
    exact smul_left_cancel _ h3
  · obtain ⟨q, -, rfl⟩ := hs ha
    rw [eι]; exact le_rfl
  · have h1 : P.ls (sst (Srt.pt x : Srt E)) ⊆ P.msupp x := P.ls_subset (opn_sst P _) fun π h =>
      congrArg Srt.pt (P.msupp_supports x π h)
    obtain ⟨q, hq⟩ := hx a (h1 ha)
    exact ⟨q, trivial, hq⟩
theorem fix_of_maps {D : Finset ℚ} {g : ℚ ≃o ℚ} (h : ∀ a ∈ D, g a ∈ D) : ∀ a ∈ D, g a = a := by
  classical
  have h1 : D.image g = D := Finset.eq_of_subset_of_card_le (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact h b hb) (by rw [Finset.card_image_of_injective _ g.injective])
  by_contra hc
  have h2 : (D.filter fun a => g a ≠ a).Nonempty := by
    by_contra h3
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h3
    exact hc fun a ha => not_not.mp (h3 ha)
  obtain ⟨a, ha, hm⟩ := Finset.exists_min_image _ id h2
  obtain ⟨haD, hne⟩ := Finset.mem_filter.mp ha
  have low : ∀ b ∈ D, b < a → g b = b := fun b hb hba => by
    by_contra h3
    exact absurd (hm b (Finset.mem_filter.mpr ⟨hb, h3⟩)) (not_le.mpr hba)
  rcases lt_or_gt_of_ne hne with h3 | h3
  · exact hne (g.injective (low _ (h a haD) h3))
  · obtain ⟨b, hb, e⟩ := Finset.mem_image.mp (h1.symm ▸ haD : a ∈ D.image g)
    have h4 : b < a := by rw [← g.lt_iff_lt, e]; exact h3
    exact absurd ((low b hb h4).symm.trans e) h4.ne
theorem rats_smul {n J : ℕ} (g : ℚ ≃o ℚ) (a : Atm n J) {q : ℚ} (h : q ∈ a.rats) : g q ∈ (g • a).rats := by
  rcases a with q' | ⟨i, s, w⟩
  · have h1 : q = q' := Finset.mem_singleton.mp h
    rw [h1]; exact Finset.mem_singleton_self _
  · rcases Finset.mem_union.mp h with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem g.toEquiv.toEmbedding h1)
    · exact Finset.mem_union_right _ (Finset.mem_map_of_mem g.toEquiv.toEmbedding h1)
theorem sst_smul (γ : RelIso E E) (s : Srt E) : sst (γ • s) = cj γ (sst s) :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj γ s
theorem mem_ls_rho (P : PureAction V E) {n J : ℕ} (e : Atm n J ≃ ℕ) (g : ℚ ≃o ℚ) (s : Srt E) (a : ℕ) :
    a ∈ P.ls (sst (P.rho e g • s)) ↔ ∃ b ∈ P.ls (sst s), e (g • e.symm b) = a := by
  rw [rho_eq, sst_smul, P.ls_cj_hom (opn_sst P s), Finset.mem_image]
  rfl
theorem fix_atoms (P : PureAction V E) {n J : ℕ} (e : Atm n J ≃ ℕ) {v : Srt E} {g : ℚ ≃o ℚ}
    (h : P.rho e g • v = v) : ∀ b ∈ P.ls (sst v), ∀ q ∈ (e.symm b).rats, g q = q := by
  classical
  have h1 := fix_of_maps (D := (P.ls (sst v)).biUnion fun b => (e.symm b).rats) (g := g) fun q hq => by
    obtain ⟨b, hb, hq⟩ := Finset.mem_biUnion.mp hq
    refine Finset.mem_biUnion.mpr ⟨e (g • e.symm b), ?_, ?_⟩
    · have h2 := (P.mem_ls_rho e g v _).mpr ⟨b, hb, rfl⟩
      rwa [h] at h2
    · rw [Equiv.symm_apply_apply]; exact rats_smul g _ hq
  exact fun b hb q hq => h1 q (Finset.mem_biUnion.mpr ⟨b, hb, hq⟩)
theorem not_alg_bs (P : PureAction V E) {t : Srt E} (nt : t.isNd) : ¬ Alg (sst t.bs) (sst t) := by
  cases t with
  | pt x => exact nt.elim
  | vs ν h' => exact nt.elim
  | nd J hJ =>
    show ¬ Alg (sst (Srt.vs _ _)) _
    rw [sst_nd, sst_vs]
    exact fun h => (hJ.sm P).2.1 (alg_iff_orb_one.mp h)
theorem Semi.fresh (P : PureAction V E) {n J : ℕ} {e : Atm n J ≃ ℕ} {k : ℕ} {X : Set (Srt E)} {c : Srt E → Lab n J}
    (h : Semi P e k X c) : ∃ y : Srt E × Lab n J → Srt E,
      (∀ (g : ℚ ≃o ℚ) s w, y (P.rho e g • s, g • w) = P.rho e g • y (s, w)) ∧
      ∀ (s : Srt E) w, s.isNd → s.bs ∈ X → (y (s.bs, w)).isNd ∧ (y (s.bs, w)).bs = s.bs ∧
        (∀ a ∈ P.ls (sst (y (s.bs, w))), (e.symm a).lvl ≤ k + 1) ∧ y (s.bs, w) ∉ X ∧
        ∀ w', y (s.bs, w) = y (s.bs, w') → w = w' := by
  classical
  have mv : ∀ (γ : RelIso E E) (d : Srt E), d.isNd → (γ • d).isNd ∧ (γ • d).bs = γ • d.bs := fun γ d nd =>
    ⟨P.coord.nd_smul γ d nd, P.coord.bs_smul γ d nd⟩
  let new : ℕ → Finset ℚ → Lab n J → Atm n J := fun i F w => Sum.inr ((k, i), F, w)
  let R : Srt E × Lab n J → Srt E → Prop := fun p s => (∃ t : Srt E, t.isNd ∧ t.bs = p.1 ∧ p.1 ∈ X) →
    s.isNd ∧ s.bs = p.1 ∧ (∀ a ∈ P.ls (sst s), (e.symm a).lvl ≤ k + 1) ∧
      (∃ a ∈ P.ls (sst s), ∃ i F, e.symm a = new i F p.2) ∧
      ∀ a ∈ P.ls (sst s), ∀ i F w, e.symm a = new i F w → w = p.2
  letI act : MulAction (ℚ ≃o ℚ) (Srt E) := MulAction.compHom (Srt E) (P.rho e)
  obtain ⟨y, hy, ye⟩ := exists_equivariant_choice (A := Srt E × Lab n J) (S := Srt E) (P.rho e) R (by
    rintro g ⟨v, w⟩ s hs ⟨t, nt, bt, ht⟩
    have bt' : t.bs = P.rho e g • v := bt
    have ht' : P.rho e g • v ∈ X := ht
    obtain ⟨h1, h2, h3, ⟨a, ha, i, F, h4⟩, h5⟩ := hs ⟨P.rho e g⁻¹ • t, (mv _ t nt).1, by
      show _ = v
      rw [(mv _ t nt).2, bt', map_inv, inv_smul_smul], by
      have h6 := h.inv g⁻¹ _ ht'
      rwa [map_inv, inv_smul_smul] at h6⟩
    refine ⟨(mv _ s h1).1, by rw [(mv _ s h1).2, h2]; rfl, fun a ha => ?_, ?_, fun a ha i F w' h6 => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := (P.mem_ls_rho e g s a).mp ha
      rw [Equiv.symm_apply_apply, Atm.lvl_smul]; exact h3 b hb
    · refine ⟨_, (P.mem_ls_rho e g s _).mpr ⟨a, ha, rfl⟩, i, F.map g.toEquiv.toEmbedding, ?_⟩
      rw [Equiv.symm_apply_apply, h4]; rfl
    · obtain ⟨b, hb, rfl⟩ := (P.mem_ls_rho e g s a).mp ha
      rw [Equiv.symm_apply_apply, ← eq_inv_smul_iff] at h6
      have h7 : g⁻¹ • w' = w := h5 b hb i (F.map (g⁻¹ : ℚ ≃o ℚ).toEquiv.toEmbedding) (g⁻¹ • w') h6
      exact inv_smul_eq_iff.mp h7) (by
    rintro ⟨v, w⟩
    by_cases hh : ∃ t : Srt E, t.isNd ∧ t.bs = v ∧ v ∈ X
    swap
    · exact ⟨v, fun h1 => absurd h1 hh, fun g hg => congrArg Prod.fst hg⟩
    obtain ⟨t, nt, bt, hv⟩ := hh
    have na := P.not_alg_bs nt
    rw [bt] at na
    obtain ⟨γ, hγ, h1⟩ := P.exists_conj_not_subset (opn_sst P t) na (P.ls (sst v))
    rw [← sst_smul] at h1
    obtain ⟨b₀, hb₀, hb₁⟩ := Finset.not_subset.mp h1
    let A := P.ls (sst v)
    let F : Finset ℚ := A.biUnion fun b => (e.symm b).rats
    let f : ℕ → ℕ := fun b => if b ∈ A then b else e (new b F w)
    have fA : ∀ b ∈ A, f b = b := fun b hb => if_pos hb
    have fN : ∀ b, b ∉ A → f b = e (new b F w) := fun b hb => if_neg hb
    have ne : ∀ a ∈ A, ∀ i F' w', e.symm a ≠ new i F' w' := fun a ha i F' w' h2 => by
      have h3 := h.low v hv a ha
      rw [h2] at h3
      exact absurd h3 (Nat.not_succ_le_self k)
    obtain ⟨π, hπ⟩ := exists_perm_on (A ∪ P.ls (sst (γ • t))) f (by
      intro a _ b _ hab
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
      · rwa [fA a ha, fA b hb] at hab
      · rw [fA a ha, fN b hb] at hab
        exact absurd (by rw [hab, Equiv.symm_apply_apply]) (ne a ha b F w)
      · rw [fN a ha, fA b hb] at hab
        exact absurd (by rw [← hab, Equiv.symm_apply_apply]) (ne b hb a F w)
      · rw [fN a ha, fN b hb] at hab
        have h2 := Sum.inr.inj (e.injective hab)
        exact congrArg (fun z => z.1.2) h2)
    have hv' : P.hom π • v = v := P.ls_supports (opn_sst P v) π fun a ha => by
      rw [hπ a (Finset.mem_union_left _ ha), fA a ha]
    have ls' : ∀ a, a ∈ P.ls (sst (P.hom π • γ • t)) → a ∈ A ∨ ∃ b, a = e (new b F w) := fun a ha => by
      rw [sst_smul, P.ls_cj_hom (opn_sst P _)] at ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      rw [hπ b (Finset.mem_union_right _ hb)]
      by_cases hbA : b ∈ A
      · exact .inl (by rw [fA b hbA]; exact hbA)
      · exact .inr ⟨b, fN b hbA⟩
    refine ⟨P.hom π • γ • t, fun _ => ⟨(mv _ _ (mv γ t nt).1).1, ?_, fun a ha => ?_, ?_, fun a ha i F' w' h2 => ?_⟩,
      fun g hg => ?_⟩
    · show _ = v
      rw [(mv _ _ (mv γ t nt).1).2, (mv γ t nt).2, bt, show γ • v = v from hγ, hv']
    · rcases ls' a ha with h2 | ⟨b, rfl⟩
      · exact (h.low v hv a h2).trans (Nat.le_succ k)
      · rw [Equiv.symm_apply_apply]; exact le_rfl
    · refine ⟨e (new b₀ F w), ?_, b₀, F, Equiv.symm_apply_apply _ _⟩
      rw [sst_smul, P.ls_cj_hom (opn_sst P _), Finset.mem_image]
      exact ⟨b₀, hb₀, by rw [hπ b₀ (Finset.mem_union_right _ hb₀), fN b₀ hb₁]⟩
    · rcases ls' a ha with h3 | ⟨b, rfl⟩
      · exact absurd h2 (ne a h3 i F' w')
      · rw [Equiv.symm_apply_apply] at h2
        exact congrArg (fun z => z.2.2) (Sum.inr.inj h2).symm
    · have g1 : P.rho e g • v = v := congrArg Prod.fst hg
      have g2 : g • w = w := congrArg Prod.snd hg
      have g3 := P.fix_atoms e g1
      refine P.rho_fix e fun a ha => ?_
      rcases ls' a ha with h3 | ⟨b, rfl⟩
      · exact Atm.smul_eq (g3 a h3)
      · rw [Equiv.symm_apply_apply]
        refine Atm.smul_eq fun q hq => ?_
        rcases Finset.mem_union.mp hq with h4 | h4
        · obtain ⟨b', hb', h5⟩ := Finset.mem_biUnion.mp h4
          exact g3 b' hb' q h5
        · refine fix_of_maps (D := w.2.1) (fun a ha => ?_) q h4
          have h5 : w.2.1.map g.toEquiv.toEmbedding = w.2.1 := congrArg (fun z : Lab n J => z.2.1) g2
          rw [← h5]; exact Finset.mem_map_of_mem g.toEquiv.toEmbedding ha)
  refine ⟨y, fun g s w => ye g (s, w), fun s w ns hs => ?_⟩
  obtain ⟨h1, h2, h3, ⟨a, ha, i, F, h4⟩, h5⟩ := hy (s.bs, w) ⟨s, ns, rfl, hs⟩
  refine ⟨h1, h2, h3, fun h6 => ?_, fun w' h6 => ?_⟩
  · have h7 := h.low _ h6 a ha
    rw [h4] at h7
    exact absurd h7 (Nat.not_succ_le_self k)
  · rw [h6] at ha
    exact (hy (s.bs, w') ⟨s, ns, rfl, hs⟩).2.2.2.2 a ha i F w h4
theorem Semi.step (P : PureAction V E) {n J : ℕ} {e : Atm n J ≃ ℕ} {k : ℕ} {X : Set (Srt E)} {c : Srt E → Lab n J}
    (h : Semi P e k X c) : ∃ X' c', Semi P e (k + 1) X' c' ∧ X ⊆ X' ∧ (∀ x ∈ X, c' x = c x) ∧
      ∀ s : Srt E, s.isNd → s.bs ∈ X → ∀ w, ∃ y ∈ X', y.isNd ∧ y.bs = s.bs ∧ c' y = w := by
  classical
  obtain ⟨y, ye, hy⟩ := Semi.fresh P h
  have mv : ∀ (γ : RelIso E E) (d : Srt E), d.isNd → (γ • d).isNd ∧ (γ • d).bs = γ • d.bs := fun γ d nd =>
    ⟨P.coord.nd_smul γ d nd, P.coord.bs_smul γ d nd⟩
  let Fr : Srt E → Lab n J → Prop := fun s w => s.isNd ∧ s.bs ∈ X ∧ ∀ x ∈ X, x.isNd → x.bs = s.bs → c x ≠ w
  let D : Set (Srt E) := {d | ∃ s w, Fr s w ∧ d = y (s.bs, w)}
  let c' : Srt E → Lab n J := fun d => if d ∈ X then c d else if h : ∃ w, d = y (d.bs, w) then h.choose else c d
  have cX : ∀ x ∈ X, c' x = c x := fun x hx => if_pos hx
  have cD : ∀ s w, Fr s w → c' (y (s.bs, w)) = w := fun s w hs => by
    obtain ⟨-, h2, -, h4, h5⟩ := hy s w hs.1 hs.2.1
    have hh : ∃ w', y (s.bs, w) = y ((y (s.bs, w)).bs, w') := ⟨w, by rw [h2]⟩
    show (ite _ _ (dite _ _ _) : Lab n J) = _
    rw [if_neg h4, dif_pos hh]
    have h6 := hh.choose_spec
    exact (h5 _ (h6.trans (congrArg (fun v => y (v, hh.choose)) h2))).symm
  have FrS : ∀ (g : ℚ ≃o ℚ) s w, Fr s w → Fr (P.rho e g • s) (g • w) := fun g s w hs => by
    refine ⟨(mv _ s hs.1).1, by rw [(mv _ s hs.1).2]; exact h.inv g _ hs.2.1, fun x hx nx e1 e2 => ?_⟩
    refine hs.2.2 (P.rho e g⁻¹ • x) (h.inv _ _ hx) (mv _ x nx).1 ?_ ?_
    · rw [(mv _ x nx).2, e1, (mv _ s hs.1).2, map_inv, inv_smul_smul]
    · rw [h.equi _ x hx nx, e2, inv_smul_smul]
  have yS : ∀ (g : ℚ ≃o ℚ) s w, Fr s w → P.rho e g • y (s.bs, w) = y ((P.rho e g • s).bs, g • w) := fun g s w hs => by
    rw [(mv _ s hs.1).2, ye]
  have nodes : ∀ s, AlgOver (RelIso E E) (X ∪ D) s → s.isNd → s ∈ X ∨ s ∈ D := fun s hs ns =>
    P.coord.new X D h.clo (fun d hd => by
      obtain ⟨t, w, ht, rfl⟩ := hd
      obtain ⟨h1, h2, -⟩ := hy t w ht.1 ht.2.1
      exact ⟨h1, by show (y (t.bs, w)).bs ∈ X; rw [h2]; exact ht.2.1⟩) s ns hs
  refine ⟨{s | AlgOver (RelIso E E) (X ∪ D) s}, c', ⟨algOver_clo _, ?_, ?_, ?_, ?_⟩,
    fun x hx => AlgOver.of_mem (.inl hx), cX, ?_⟩
  · intro g s hs
    refine AlgOver.mono ?_ (AlgOver.smul hs (P.rho e g))
    rintro _ ⟨x, hx | ⟨t, w, ht, rfl⟩, rfl⟩
    · exact .inl (h.inv g x hx)
    · exact .inr ⟨_, _, FrS g t w ht, yS g t w ht⟩
  · intro g s hs ns
    rcases nodes s hs ns with hx | ⟨t, w, ht, rfl⟩
    · rw [cX _ hx, cX _ (h.inv g s hx)]; exact h.equi g s hx ns
    · rw [yS g t w ht, cD _ _ (FrS g t w ht), cD _ _ ht]
  · intro s hs s' hs' ns ns' e1 e2
    rcases nodes s hs ns with hx | ⟨t, w, ht, rfl⟩ <;> rcases nodes s' hs' ns' with hx' | ⟨t', w', ht', rfl⟩
    · rw [cX _ hx, cX _ hx'] at e2; exact h.inj s hx s' hx' ns ns' e1 e2
    · rw [cX _ hx, cD _ _ ht'] at e2
      exact absurd e2 (ht'.2.2 s hx ns (e1.trans (hy t' w' ht'.1 ht'.2.1).2.1))
    · rw [cX _ hx', cD _ _ ht] at e2
      exact absurd e2.symm (ht.2.2 s' hx' ns' (e1.symm.trans (hy t w ht.1 ht.2.1).2.1))
    · rw [cD _ _ ht, cD _ _ ht'] at e2
      rw [(hy t w ht.1 ht.2.1).2.1, (hy t' w' ht'.1 ht'.2.1).2.1] at e1
      rw [e1, e2]
  · intro s hs a ha
    obtain ⟨F, hF, h1⟩ := algOver_iff.mp hs
    have h0 : P.SB (F.biUnion fun x => P.ls (sst x)) (fx F) := fun π hπ x hx =>
      P.ls_supports (opn_sst P x) π fun b hb => hπ b (Finset.mem_biUnion.mpr ⟨x, hx, hb⟩)
    have h2 := P.ls_subset_of_alg (opn_sst P s) h0 h1 ha
    obtain ⟨x, hx, hb⟩ := Finset.mem_biUnion.mp h2
    rcases hF hx with h3 | ⟨t, w, ht, rfl⟩
    · exact (h.low x h3 a hb).trans (Nat.le_succ k)
    · exact (hy t w ht.1 ht.2.1).2.2.1 a hb
  · intro s ns hs w
    by_cases hh : ∃ x ∈ X, x.isNd ∧ x.bs = s.bs ∧ c x = w
    · obtain ⟨x, hx, nx, h1, h2⟩ := hh
      exact ⟨x, AlgOver.of_mem (.inl hx), nx, h1, (cX x hx).trans h2⟩
    · have ht : Fr s w := ⟨ns, hs, fun x hx nx h1 h2 => hh ⟨x, hx, nx, h1, h2⟩⟩
      exact ⟨_, AlgOver.of_mem (.inr ⟨s, w, ht, rfl⟩), (hy s w ns hs).1, (hy s w ns hs).2.1, cD s w ht⟩
theorem exists_uniform (P : PureAction V E) : ∃ n₀ J₀, ∀ n ≥ n₀, ∀ J ≥ J₀, ∀ e : Atm n J ≃ ℕ,
    ∃ (U : Set (Srt E)) (c : Srt E → Lab n J), Unif P.coord (P.rho e) U c ∧ Rich U ∧
      ∀ x, (∀ a ∈ P.msupp x, ∃ q : ℚ, e (Sum.inl q) = a) → Srt.pt x ∈ U := by
  classical
  obtain ⟨n₀, J₀, h0⟩ := Semi.start P
  refine ⟨n₀ + 1, J₀, fun n hn J hJ e => ?_⟩
  obtain ⟨X₀, c₀, s₀, hX₀⟩ := h0 n (by omega) J hJ e
  let S : ℕ → Type := fun k => {p : Set (Srt E) × (Srt E → Lab n J) // Semi P e k p.1 p.2}
  have h : ∀ k (p : S k), ∃ q : S (k + 1), p.1.1 ⊆ q.1.1 ∧ (∀ x ∈ p.1.1, q.1.2 x = p.1.2 x) ∧
      ∀ s : Srt E, s.isNd → s.bs ∈ p.1.1 → ∀ w, ∃ y ∈ q.1.1, y.isNd ∧ y.bs = s.bs ∧ q.1.2 y = w := fun k p => by
    obtain ⟨X', c', h1, h2, h3, h4⟩ := Semi.step P p.2
    exact ⟨⟨(X', c'), h1⟩, h2, h3, h4⟩
  choose F h1 h2 h3 using h
  let p : ∀ k, S k := fun k => Nat.rec (motive := S) ⟨(X₀, c₀), s₀⟩ F k
  have mono : ∀ i j, i ≤ j → (p i).1.1 ⊆ (p j).1.1 ∧ ∀ x ∈ (p i).1.1, (p j).1.2 x = (p i).1.2 x := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ j _ ih => exact ⟨ih.1.trans (h1 j (p j)), fun x hx => (h2 j (p j) x (ih.1 hx)).trans (ih.2 x hx)⟩
  let c : Srt E → Lab n J := fun x => if h : ∃ k, x ∈ (p k).1.1 then (p h.choose).1.2 x else c₀ x
  have val : ∀ k, ∀ x ∈ (p k).1.1, c x = (p k).1.2 x := fun k x hx => by
    have hh : ∃ k, x ∈ (p k).1.1 := ⟨k, hx⟩
    show (dite _ _ _ : Lab n J) = _
    rw [dif_pos hh]
    rcases le_total hh.choose k with h4 | h4
    · exact ((mono _ _ h4).2 x hh.choose_spec).symm
    · exact (mono _ _ h4).2 x hx
  have fin : ∀ F : Finset (Srt E), (F : Set (Srt E)) ⊆ {x | ∃ k, x ∈ (p k).1.1} → ∃ k, (F : Set (Srt E)) ⊆ (p k).1.1 := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | insert a F _ ih =>
      intro hF
      rw [Finset.coe_insert, Set.insert_subset_iff] at hF
      obtain ⟨i, hi⟩ := hF.1
      obtain ⟨j, hj⟩ := ih hF.2
      refine ⟨max i j, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨(mono _ _ (le_max_left i j)).1 hi, hj.trans (mono _ _ (le_max_right i j)).1⟩
  refine ⟨{x | ∃ k, x ∈ (p k).1.1}, c, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, fun x hx => ⟨0, hX₀ x hx⟩⟩
  · rintro s ⟨F, hF, h4⟩
    obtain ⟨k, hk⟩ := fin F hF
    exact ⟨k, (p k).2.clo s ⟨F, hk, h4⟩⟩
  · rintro g x ⟨k, hk⟩
    exact ⟨k, (p k).2.inv g x hk⟩
  · rintro g x ⟨k, hk⟩ nx
    rw [val k _ ((p k).2.inv g x hk), val k x hk]
    exact (p k).2.equi g x hk nx
  · rintro x ⟨i, hi⟩ y ⟨j, hj⟩ nx ny e1 e2
    have hi' := (mono _ _ (le_max_left i j)).1 hi
    have hj' := (mono _ _ (le_max_right i j)).1 hj
    rw [val _ _ hi', val _ _ hj'] at e2
    exact (p (max i j)).2.inj x hi' y hj' nx ny e1 e2
  · rintro x ⟨k, hk⟩ nx w
    obtain ⟨y, h4, h5, h6, h7⟩ := h3 k (p k) x nx (P.coord.bs_mem (p k).2.clo hk nx) w
    exact ⟨y, ⟨k + 1, h4⟩, h5, h6, (val (k + 1) y h4).trans h7⟩
  · rintro s ns ⟨k, hk⟩
    obtain ⟨y, h4, h5, h6, -⟩ := h3 k (p k) s ns hk (⟨0, by omega⟩, ⟨∅, Nat.zero_le _⟩)
    exact ⟨y, ⟨k + 1, h4⟩, h5, h6⟩
end PureAction
theorem exists_orderIso_on (T : Finset ℚ) (φ : ℚ → ℚ) (h : StrictMonoOn φ T) :
    ∃ g : ℚ ≃o ℚ, ∀ a ∈ T, g a = φ a := by
  obtain ⟨g, hg⟩ := exists_orderIso_extends (fun i => T.orderEmbOfFin rfl i) (fun i => φ (T.orderEmbOfFin rfl i))
    (T.orderEmbOfFin rfl).strictMono fun i j hij =>
      h (Finset.orderEmbOfFin_mem T rfl i) (Finset.orderEmbOfFin_mem T rfl j) ((T.orderEmbOfFin rfl).strictMono hij)
  refine ⟨g, fun a ha => ?_⟩
  have h1 : a ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨i, rfl⟩ := h1
  exact hg i
theorem exists_push (D D' : Finset ℚ) (a b : ℚ) (hD : ∀ d ∈ D, a < d → b < d) :
    ∃ u : ℚ ≃o ℚ, (∀ d ∈ D, u d = d) ∧ ∀ p ∈ D', a < p → b < u p := by
  classical
  by_cases hne : (D'.filter (a < ·)).Nonempty
  swap
  · exact ⟨1, fun d _ => rfl, fun p hp hap => (hne ⟨p, Finset.mem_filter.mpr ⟨hp, hap⟩⟩).elim⟩
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 = (D'.filter (a < ·)).min' hne := ⟨_, rfl⟩
  have hmin : ∀ p ∈ D', a < p → p1 ≤ p := fun p hp hap => hp1 ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hp, hap⟩)
  by_cases hb : b < p1
  · exact ⟨1, fun d _ => rfl, fun p hp hap => hb.trans_le (hmin p hp hap)⟩
  rw [not_lt] at hb
  obtain ⟨c, hbc, hc⟩ : ∃ c, b < c ∧ ∀ d ∈ D, b < d → c < d := by
    by_cases hn : (D.filter (b < ·)).Nonempty
    · obtain ⟨c, h1, h2⟩ := exists_between (show b < (D.filter (b < ·)).min' hn from
        (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2)
      exact ⟨c, h1, fun d hd hbd => h2.trans_le (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hd, hbd⟩))⟩
    · exact ⟨b + 1, by linarith, fun d hd hbd => (hn ⟨d, Finset.mem_filter.mpr ⟨hd, hbd⟩⟩).elim⟩
  have hap1 : a < p1 := by rw [hp1]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hp1D : p1 ∉ D := fun h => not_lt.mpr hb (hD _ h hap1)
  have hlow : ∀ d ∈ D, d < c → d ≤ a := fun d hd hdc => not_lt.mp fun h => lt_asymm hdc (hc d hd (hD d hd h))
  obtain ⟨u, hu⟩ := exists_orderIso_on (insert p1 D) (fun d => if d = p1 then c else d) (by
    intro x hx y hy hxy
    have hx := Finset.mem_insert.mp (Finset.mem_coe.mp hx)
    have hy := Finset.mem_insert.mp (Finset.mem_coe.mp hy)
    by_cases h1 : x = p1 <;> by_cases h2 : y = p1
    · exact (hxy.ne (h1.trans h2.symm)).elim
    · simp only [if_pos h1, if_neg h2]
      have hyD := hy.resolve_left h2
      exact hc y hyD (hD y hyD (hap1.trans (h1 ▸ hxy)))
    · simp only [if_neg h1, if_pos h2]
      have hxD := hx.resolve_left h1
      exact lt_of_le_of_lt (not_lt.mp fun h => lt_asymm (h2 ▸ hxy) (hb.trans_lt h)) hbc
    · simpa only [if_neg h1, if_neg h2] using hxy)
  refine ⟨u, fun d hd => ?_, fun p hp hap => ?_⟩
  · rw [hu d (Finset.mem_insert_of_mem hd), if_neg (fun h : d = p1 => hp1D (h ▸ hd))]
  · have h1 : u p1 = c := by rw [hu p1 (Finset.mem_insert_self _ _), if_pos rfl]
    exact hbc.trans_le (h1 ▸ u.monotone (hmin p hp hap))
section LeastSupport
variable {K : Type} (act : (ℚ ≃o ℚ) →* Equiv.Perm K)
theorem support_erase (x : K) (D D' : Finset ℚ) (hD : ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → act g x = x)
    (hD' : ∀ g : ℚ ≃o ℚ, (∀ a ∈ D', g a = a) → act g x = x) (a : ℚ) (ha : a ∈ D) (ha' : a ∉ D') :
    ∀ h : ℚ ≃o ℚ, (∀ d ∈ D.erase a, h d = d) → act h x = x := by
  classical
  have up : ∀ h : ℚ ≃o ℚ, (∀ d ∈ D.erase a, h d = d) → a < h a → act h x = x := by
    intro h hh hlt
    have hgap : ∀ d ∈ D, a < d → h a < d := by
      intro d hd had
      have h1 := h.strictMono had
      rwa [hh d (Finset.mem_erase.mpr ⟨had.ne', hd⟩)] at h1
    obtain ⟨u, hu, hu'⟩ := exists_push D D' a (h a) hgap
    obtain ⟨v, hv⟩ := exists_orderIso_on (D ∪ D'.image u) (fun p => if p = a then h a else p) (by
      intro p hp q hq hpq
      by_cases h1 : p = a <;> by_cases h2 : q = a
      · exact (hpq.ne (h1.trans h2.symm)).elim
      · simp only [if_pos h1, if_neg h2]
        have haq : a < q := h1 ▸ hpq
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq | hq
        · exact hgap q hq haq
        · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hq
          refine hu' p' hp' (u.lt_iff_lt.mp ?_)
          rwa [hu a ha]
      · simp only [if_neg h1, if_pos h2]
        exact (h2 ▸ hpq : p < a).trans hlt
      · simpa only [if_neg h1, if_neg h2] using hpq)
    have hux : act u x = x := hD u hu
    have hvx : act v x = x := by
      have h1 : act (u⁻¹ * v * u) x = x := hD' _ fun p hp => by
        have hne : u p ≠ a := fun h => ha' (by
          have h3 : u p = u a := h.trans (hu a ha).symm
          exact u.injective h3 ▸ hp)
        rw [RelIso.mul_apply, RelIso.mul_apply, hv _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)),
          if_neg hne, RelIso.inv_apply_self]
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hux, Equiv.Perm.inv_eq_iff_eq, hux] at h1
      exact h1
    have h2 : act (v⁻¹ * h) x = x := hD _ fun d hd => by
      have h3 : v d = h d := by
        rw [hv d (Finset.mem_union_left _ hd)]
        by_cases hda : d = a
        · rw [if_pos hda, hda]
        · rw [if_neg hda, hh d (Finset.mem_erase.mpr ⟨hda, hd⟩)]
      rw [RelIso.mul_apply, ← h3, RelIso.inv_apply_self]
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hvx] at h2
    exact h2
  intro h hh
  rcases lt_trichotomy a (h a) with h1 | h1 | h1
  · exact up h hh h1
  · refine hD h fun d hd => ?_
    by_cases hda : d = a
    · rw [hda]; exact h1.symm
    · exact hh d (Finset.mem_erase.mpr ⟨hda, hd⟩)
  · have h2 : act h⁻¹ x = x := by
      refine up h⁻¹ (fun d hd => ?_) ?_
      · have h3 : h⁻¹ (h d) = d := RelIso.inv_apply_self h d
        rwa [hh d hd] at h3
      · have h3 := h⁻¹.strictMono h1
        rwa [RelIso.inv_apply_self] at h3
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq] at h2
    exact h2.symm
theorem fix_of_image_eq (D : Finset ℚ) (g : ℚ ≃o ℚ) (h : D.image g = D) : ∀ a ∈ D, g a = a := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a0, ha0, hne0⟩ := hcon
  have hB : (D.filter fun a => g a ≠ a).Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨ha0, hne0⟩⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (D.filter fun a => g a ≠ a).min' hB := ⟨_, rfl⟩
  have haB : a ∈ D.filter fun a => g a ≠ a := ha ▸ Finset.min'_mem _ hB
  obtain ⟨haD, hne⟩ := Finset.mem_filter.mp haB
  have hmin : ∀ c ∈ D, c < a → g c = c := by
    intro c hc hca
    by_contra hcc
    exact not_le.mpr hca (ha ▸ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hc, hcc⟩))
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have h2 : g a ∈ D := h ▸ Finset.mem_image_of_mem _ haD
    exact hne (g.injective (hmin _ h2 h1))
  · have h2 : a ∈ D.image g := h.symm ▸ haD
    obtain ⟨c, hc, hca⟩ := Finset.mem_image.mp h2
    have h3 : c < a := g.lt_iff_lt.mp (hca.symm ▸ h1)
    have h4 := hmin c hc h3
    exact h3.ne (h4.symm.trans hca)
theorem exists_exact_support (x : K) (hx : ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → act g x = x) :
    ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, act g x = x ↔ ∀ a ∈ D, g a = a := by
  classical
  have hex : ∃ k, ∃ D : Finset ℚ, D.card = k ∧ ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → act g x = x := by
    obtain ⟨D, hD⟩ := hx
    exact ⟨_, D, rfl, hD⟩
  obtain ⟨D, hcard, hD⟩ := Nat.find_spec hex
  have least : ∀ D' : Finset ℚ, (∀ g : ℚ ≃o ℚ, (∀ a ∈ D', g a = a) → act g x = x) → D ⊆ D' := by
    intro D' hD' a ha
    by_contra ha'
    refine Nat.find_min hex ?_ ⟨D.erase a, rfl, support_erase act x D D' hD hD' a ha ha'⟩
    rw [← hcard]
    exact Finset.card_erase_lt_of_mem ha
  refine ⟨D, fun g => ⟨fun hg => fix_of_image_eq D g ?_, hD g⟩⟩
  refine (Finset.eq_of_subset_of_card_le (least _ fun k hk => ?_) Finset.card_image_le).symm
  have h1 : act (g⁻¹ * k * g) x = x := hD _ fun a ha => by
    rw [RelIso.mul_apply, RelIso.mul_apply, hk _ (Finset.mem_image_of_mem _ ha), RelIso.inv_apply_self]
  rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg, Equiv.Perm.inv_eq_iff_eq, hg] at h1
  exact h1
end LeastSupport
theorem exists_qspace_data (K : Type) (act : (ℚ ≃o ℚ) →* Equiv.Perm K)
    (hfin : ∀ x, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → act g x = x)
    (horb : ∃ R : Set K, R.Finite ∧ ∀ x, ∃ g, ∃ x₀ ∈ R, act g x₀ = x) :
    ∃ (n : ℕ) (rep : Fin n → K) (supp : K → Finset ℚ), (∀ x, ∃ i g, act g (rep i) = x) ∧
      (∀ i j g, act g (rep i) = rep j → i = j) ∧ ∀ g x, act g x = x ↔ ∀ a ∈ supp x, g a = a := by
  classical
  choose supp hsupp using fun x => exists_exact_support act x (hfin x)
  obtain ⟨R, hR, hRx⟩ := horb
  let s : Setoid K :=
    { r := fun x y => ∃ g, act g x = y
      iseqv := ⟨fun x => ⟨1, by rw [map_one]; rfl⟩, fun {x y} ⟨g, h⟩ => ⟨g⁻¹, by
          rw [map_inv, Equiv.Perm.inv_eq_iff_eq]; exact h.symm⟩, fun {x y z} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by
          rw [map_mul, Equiv.Perm.mul_apply, h, h']⟩⟩ }
  have _ : Finite R := hR
  have _ : Finite (Quotient s) := Finite.of_surjective (fun r : R => Quotient.mk s r.1) fun q => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g, x₀, h₀, h⟩ := hRx x
    exact ⟨⟨x₀, h₀⟩, Quotient.sound ⟨g, h⟩⟩
  let eq := Finite.equivFin (Quotient s)
  refine ⟨Nat.card (Quotient s), fun i => (eq.symm i).out, supp, fun x => ?_, fun i j g h => ?_, fun g x => hsupp x g⟩
  · obtain ⟨g, hg⟩ : ∃ g, act g (Quotient.mk s x).out = x := Quotient.mk_out x
    refine ⟨eq (Quotient.mk s x), g, ?_⟩
    change act g (eq.symm (eq (Quotient.mk s x))).out = x
    rw [Equiv.symm_apply_apply]
    exact hg
  · have h1 : Quotient.mk s (eq.symm i).out = Quotient.mk s (eq.symm j).out := Quotient.sound ⟨g, h⟩
    rw [Quotient.out_eq, Quotient.out_eq] at h1
    exact eq.symm.injective h1
theorem finset_orbits (R : Finset ℚ) (J : ℕ) : ∃ (C : Type) (_ : Finite C) (code : {s : Finset ℚ // s.card ≤ J} → C),
    ∀ s t, code s = code t → ∃ g : ℚ ≃o ℚ, (∀ a ∈ R, g a = a) ∧ s.1.image g = t.1 := by
  classical
  let u : (s : {s : Finset ℚ // s.card ≤ J}) → R ⊕ Fin J → ℚ ⊕ Unit := fun s i => match i with
    | .inl a => .inl a.1
    | .inr i => if h : i.1 < s.1.card then .inl (s.1.orderEmbOfFin rfl ⟨i, h⟩) else .inr ()
  let code : {s : Finset ℚ // s.card ≤ J} → Fin (J + 1) × (R ⊕ Fin J → R ⊕ Fin J → Prop) := fun s =>
    (⟨s.1.card, Nat.lt_succ_of_le s.2⟩, fun i j => ∃ a b, u s i = .inl a ∧ u s j = .inl b ∧ a < b)
  refine ⟨_, inferInstance, code, fun s t hst => ?_⟩
  have hc : s.1.card = t.1.card := congrArg (fun z => (Prod.fst z).1) hst
  have hr : ∀ i j, (∃ a b, u s i = .inl a ∧ u s j = .inl b ∧ a < b) ↔ ∃ a b, u t i = .inl a ∧ u t j = .inl b ∧ a < b :=
    fun i j => iff_of_eq (congrFun (congrFun (congrArg Prod.snd hst) i) j)
  let v : R ⊕ Fin s.1.card → ℚ := Sum.elim (fun a => a.1) (s.1.orderEmbOfFin rfl)
  let w : R ⊕ Fin s.1.card → ℚ := Sum.elim (fun a => a.1) (t.1.orderEmbOfFin hc.symm)
  let m : R ⊕ Fin s.1.card → R ⊕ Fin J := Sum.map id (Fin.castLE s.2)
  have us : ∀ i, u s (m i) = .inl (v i) := by
    rintro (a | i)
    · rfl
    · exact dif_pos i.2
  have ut : ∀ i, u t (m i) = .inl (w i) := by
    rintro (a | i)
    · rfl
    · have h1 : i.1 < t.1.card := hc ▸ i.2
      refine (dif_pos h1).trans (congrArg Sum.inl ?_)
      show t.1.orderEmbOfFin rfl _ = t.1.orderEmbOfFin hc.symm i
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  obtain ⟨g, hg⟩ := exists_orderIso v w fun i j => by
    have h1 := hr (m i) (m j)
    simp only [us, ut, Sum.inl.injEq] at h1
    constructor
    · intro h
      obtain ⟨a, b, rfl, rfl, h2⟩ := h1.mp ⟨_, _, rfl, rfl, h⟩
      exact h2
    · intro h
      obtain ⟨a, b, rfl, rfl, h2⟩ := h1.mpr ⟨_, _, rfl, rfl, h⟩
      exact h2
  refine ⟨g, fun a ha => hg (.inl ⟨a, ha⟩), Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, rfl⟩ : a ∈ Set.range (s.1.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact ha
    rw [show g (s.1.orderEmbOfFin rfl i) = t.1.orderEmbOfFin hc.symm i from hg (.inr i)]
    exact Finset.orderEmbOfFin_mem _ _ _
  · rw [Finset.card_image_of_injective _ g.injective, hc]
namespace PureAction
variable {V : Type} {E : V → V → Prop}
theorem Down.mem (P : PureAction V E) : ∀ {l : List (Srt E)}, Down l → ∀ s : Srt E, s.isNd →
    AlgOver (RelIso E E) {e | e ∈ l} s → s ∈ l
  | [], _, s, ns, h => by
    cases s with
    | pt x => exact ns.elim
    | vs ν h' => exact ns.elim
    | nd J hJ =>
      obtain ⟨F, hF, h1⟩ := algOver_iff.mp h
      rw [sst_nd] at h1
      exact absurd (h1.left fun g _ x hx => absurd (hF hx) (by simp)) hJ.1.2.1
  | d :: l, ⟨nd, bd, hl⟩, s, ns, h => by
    rcases P.coord.new {s | AlgOver (RelIso E E) {e | e ∈ l} s} {d} (algOver_clo _) (by
        rintro _ rfl; exact ⟨nd, bd⟩) s ns (h.mono (by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact .inr rfl
        · exact .inl (AlgOver.of_mem he))) with h1 | h1
    · exact List.mem_cons_of_mem _ (Down.mem P hl s ns h1)
    · rw [h1]; exact List.mem_cons_self ..
theorem node_alg_pt (P : PureAction V E) {J : Subgroup (RelIso E E)} (h : CNode J) :
    ∃ x : V, AlgOver (RelIso E E) {Srt.pt x} (Srt.nd J h) := by
  classical
  obtain ⟨Z, hZ⟩ := h.1.1
  have h1 : fx (Z.image (Srt.pt : V → Srt E)) ≤ J := fun γ hγ => hZ γ fun z hz =>
    Srt.pt.inj (hγ _ (Finset.mem_image_of_mem _ hz))
  obtain ⟨x, hx, h2⟩ := h.1.alg_fx P (Alg.of_le h1)
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨z, algOver_one (Set.mem_singleton _) (by rwa [sst_nd])⟩
theorem node_orbits (P : PureAction V E) : ∃ N : Finset (Srt E), ∀ s : Srt E, s.isNd → ∃ π, ∃ d ∈ N, P.hom π • d = s := by
  classical
  obtain ⟨R, hR, h⟩ := P.orbits
  choose l h1 h2 h3 using P.exists_down
  refine ⟨hR.toFinset.biUnion fun x => (l x).toFinset, fun s ns => ?_⟩
  cases s with
  | pt x => exact ns.elim
  | vs ν h' => exact ns.elim
  | nd J hJ =>
    obtain ⟨x, hx⟩ := P.node_alg_pt hJ
    obtain ⟨π, r, hr, rfl⟩ := h x
    have h4 := hx.smul (P.hom π⁻¹)
    have e : ∀ s : Srt E, P.hom π • P.hom π⁻¹ • s = s := fun s => by
      rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    refine ⟨π, P.hom π⁻¹ • Srt.nd J hJ, Finset.mem_biUnion.mpr ⟨r, hR.mem_toFinset.mpr hr, List.mem_toFinset.mpr ?_⟩, e _⟩
    refine (h1 r).mem P _ (P.coord.nd_smul (P.hom π⁻¹) (Srt.nd J hJ) trivial) (algOver_clo _ _ (h4.mono ?_))
    rintro _ ⟨_, rfl, rfl⟩
    have e2 : P.hom π⁻¹ • (Srt.pt (P.act π r) : Srt E) = Srt.pt r := congrArg Srt.pt (P.act_inv_act π r)
    show AlgOver _ _ (P.hom π⁻¹ • (Srt.pt (P.act π r) : Srt E))
    rw [e2]; exact h2 r
theorem finite_bs (P : PureAction V E) (F : Finset ℕ) :
    {v : Srt E | (∃ s : Srt E, s.isNd ∧ s.bs = v) ∧ P.ls (sst v) ⊆ F}.Finite := by
  classical
  obtain ⟨N, hN⟩ := P.node_orbits
  refine (N.finite_toSet.biUnion fun d _ => ((P.coset (opn_sst P d.bs)).finite_supported F).image fun x =>
    x.out • d.bs).subset ?_
  rintro _ ⟨⟨s, ns, rfl⟩, hv⟩
  obtain ⟨π, d, hd, rfl⟩ := hN s ns
  have nd : d.isNd := by
    have := P.coord.nd_smul (P.hom π)⁻¹ _ ns
    rwa [inv_smul_smul] at this
  have e : (P.hom π • d).bs = P.hom π • d.bs := P.coord.bs_smul _ _ nd
  refine Set.mem_biUnion hd ⟨((P.hom π : RelIso E E) : RelIso E E ⧸ sst d.bs), ?_, ?_⟩
  · show (P.coset _).msupp _ ⊆ F
    rw [← P.ls_cj]
    rwa [e, show sst (P.hom π • d.bs) = cj (P.hom π) (sst d.bs) from
      MulAction.stabilizer_smul_eq_stabilizer_map_conj _ _] at hv
  · show _ • _ = _
    rw [e]
    have h1 : (P.hom π)⁻¹ * (((P.hom π : RelIso E E) : RelIso E E ⧸ sst d.bs)).out ∈ sst d.bs :=
      QuotientGroup.eq.mp (Quotient.out_eq _).symm
    have h2 := MulAction.mem_stabilizer_iff.mp h1
    rwa [mul_smul, inv_smul_eq_iff] at h2
end PureAction
namespace PureAction
variable {V : Type} {E : V → V → Prop}
theorem list_orbits (P : PureAction V E) {n J : ℕ} {ρ : (ℚ ≃o ℚ) →* RelIso E E}
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s) {U : Set (Srt E)}
    {c : Srt E → Lab n J} (hU : Unif P.coord ρ U c) : ∀ N : ℕ, ∃ Λ : Set (List (Srt E)), Λ.Finite ∧
      ∀ l, Down l → (∀ d ∈ l, d ∈ U) → l.length = N → ∃ g, ∃ l₀ ∈ Λ, l₀.map (ρ g • ·) = l := by
  classical
  choose sp hsp using hρ
  have nds : ∀ (γ : RelIso E E) (d : Srt E), d.isNd → (γ • d).isNd ∧ (γ • d).bs = γ • d.bs := fun γ d nd =>
    ⟨P.coord.nd_smul γ d nd, P.coord.bs_smul γ d nd⟩
  intro N
  induction N with
  | zero => exact ⟨{[]}, Set.finite_singleton _, fun l _ _ hl => ⟨1, [], rfl, (List.length_eq_zero_iff.mp hl).symm⟩⟩
  | succ N ih =>
    obtain ⟨Λ, fΛ, hΛ⟩ := ih
    let A : List (Srt E) → Finset ℕ := fun l => l.toFinset.biUnion fun e => P.ls (sst e)
    let Rr : List (Srt E) → Srt E → Finset ℚ := fun l v => l.toFinset.biUnion sp ∪ sp v
    choose C hC code hcode using fun l v => finset_orbits (Rr l v) J
    let cand : List (Srt E) → Srt E → Srt E → Prop := fun l v d => d ∈ U ∧ d.isNd ∧ d.bs = v
    let rep : (l : List (Srt E)) → (v : Srt E) → Fin n × C l v → Srt E := fun l v q =>
      if h : ∃ d, cand l v d ∧ (c d).1 = q.1 ∧ code l v (c d).2 = q.2 then h.choose else v
    refine ⟨⋃ l ∈ Λ, ⋃ v ∈ {v : Srt E | (∃ s : Srt E, s.isNd ∧ s.bs = v) ∧ P.ls (sst v) ⊆ A l},
      Set.range fun q => rep l v q :: l, ?_, ?_⟩
    · exact fΛ.biUnion fun l _ => (P.finite_bs (A l)).biUnion fun v _ => by
        haveI := hC l v; exact Set.finite_range _
    · rintro (_ | ⟨d, l⟩) hl hlU hlen
      · simp at hlen
      obtain ⟨nd, bd, dl⟩ := hl
      obtain ⟨g, l₀, hl₀, rfl⟩ := hΛ l dl (fun e he => hlU e (List.mem_cons_of_mem _ he)) (by simpa using hlen)
      have back : ∀ s : Srt E, ρ g • ρ g⁻¹ • s = s := fun s => by
        rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
      have back' : ∀ s : Srt E, ρ g⁻¹ • ρ g • s = s := fun s => by
        rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      obtain ⟨n1, b1⟩ := nds (ρ g⁻¹) d nd
      have hd' : ρ g⁻¹ • d ∈ U := hU.inv _ d (hlU d (List.mem_cons_self ..))
      set d' := ρ g⁻¹ • d with hdd
      have hv : P.ls (sst d'.bs) ⊆ A l₀ := by
        have h1 : AlgOver (RelIso E E) {e | e ∈ l₀} d'.bs := by
          rw [b1]
          refine (bd.smul (ρ g⁻¹)).mono ?_
          rintro _ ⟨e, he, rfl⟩
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
          show ρ g⁻¹ • ρ g • e' ∈ _
          rw [back']; exact he'
        obtain ⟨F, hF, h2⟩ := algOver_iff.mp h1
        intro a ha
        obtain ⟨x, hx, h3⟩ := Finset.mem_biUnion.mp (P.ls_subset_of_alg (opn_sst P _) (P.sb_fx F) h2 ha)
        exact Finset.mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr (hF hx), h3⟩
      let q : Fin n × C l₀ d'.bs := ((c d').1, code l₀ d'.bs (c d').2)
      have hex : ∃ e, cand l₀ d'.bs e ∧ (c e).1 = q.1 ∧ code l₀ d'.bs (c e).2 = q.2 := ⟨d', ⟨hd', n1, rfl⟩, rfl, rfl⟩
      have hr : rep l₀ d'.bs q = hex.choose := dif_pos hex
      obtain ⟨⟨r1, r2, r3⟩, r4, r5⟩ := hex.choose_spec
      rw [← hr] at r1 r2 r3 r4 r5
      obtain ⟨h, hR, him⟩ := hcode l₀ d'.bs _ _ r5
      have fixl : ∀ e ∈ l₀, ρ h • e = e := fun e he => hsp e h fun a ha =>
        hR a (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, ha⟩))
      have fixv : ρ h • d'.bs = d'.bs := hsp _ h fun a ha => hR a (Finset.mem_union_right _ ha)
      have e1 : ρ h • rep l₀ d'.bs q = d' := by
        obtain ⟨n2, b2⟩ := nds (ρ h) _ r2
        refine hU.inj _ (hU.inv h _ r1) _ hd' n2 n1 (b2.trans ((congrArg (ρ h • ·) r3).trans fixv)) ?_
        rw [hU.equi h _ r1 r2]
        refine Prod.ext r4 (Subtype.ext ?_)
        rw [← him]
        exact Finset.map_eq_image _ _
      refine ⟨g * h, rep l₀ d'.bs q :: l₀, Set.mem_biUnion hl₀ (Set.mem_biUnion ⟨⟨d', n1, rfl⟩, hv⟩ ⟨q, rfl⟩), ?_⟩
      rw [List.map_cons]
      congr 1
      · rw [map_mul, mul_smul, e1, back]
      · exact List.map_congr_left fun e he => by
          show ρ (g * h) • e = ρ g • e
          rw [map_mul, mul_smul, fixl e he]
theorem model_orbits (P : PureAction V E) {n J : ℕ} {ρ : (ℚ ≃o ℚ) →* RelIso E E}
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s) {U : Set (Srt E)}
    {c : Srt E → Lab n J} (hU : Unif P.coord ρ U c) :
    ∃ R : Set V, R.Finite ∧ ∀ x, Srt.pt x ∈ U → ∃ g, ∃ x₀ ∈ R, ρ g x₀ = x := by
  classical
  obtain ⟨N, b, hN⟩ := P.exists_down_bound
  choose Λ fΛ hΛ using P.list_orbits hρ hU
  let A : List (Srt E) → Finset ℕ := fun l => l.toFinset.biUnion fun e => P.ls (sst e)
  refine ⟨⋃ k ∈ Finset.range (N + 1), ⋃ l ∈ Λ k, {x | P.msupp x ⊆ A l}, ?_, fun x hx => ?_⟩
  · exact (Finset.finite_toSet _).biUnion fun k _ => (fΛ k).biUnion fun l _ => P.finite_supported (A l)
  · obtain ⟨l, dl, hl, al, h1⟩ := hN x
    obtain ⟨g, l₀, hl₀, rfl⟩ := hΛ l.length l dl (fun d hd => hU.clo d ((h1 d hd).1.mono (by
      rintro _ rfl; exact hx))) rfl
    refine ⟨g, ρ g⁻¹ x, Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
      (Set.mem_biUnion hl₀ ?_), ?_⟩
    · have h2 : AlgOver (RelIso E E) {e | e ∈ l₀} (Srt.pt (ρ g⁻¹ x) : Srt E) := by
        have h3 := al.smul (ρ g⁻¹)
        refine AlgOver.mono ?_ h3
        rintro _ ⟨e, he, rfl⟩
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        show ρ g⁻¹ • ρ g • e' ∈ _
        rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]; exact he'
      obtain ⟨F, hF, h4⟩ := algOver_iff.mp h2
      refine P.msupp_subset fun π hπ => ?_
      have h5 : P.hom π ∈ sst (Srt.pt (ρ g⁻¹ x) : Srt E) := P.ls_supports (opn_sst P _) π fun a ha => by
        obtain ⟨y, hy, h6⟩ := Finset.mem_biUnion.mp (P.ls_subset_of_alg (opn_sst P _) (P.sb_fx F) h4 ha)
        exact hπ a (Finset.mem_biUnion.mpr ⟨y, List.mem_toFinset.mpr (hF hy), h6⟩)
      exact Srt.pt.inj h5
    · show (ρ g * ρ g⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
end PureAction
theorem exists_move_off (R B : Finset ℚ) (a : ℚ) (ha : a ∉ R) :
    ∃ g : ℚ ≃o ℚ, (∀ x ∈ R, g x = x) ∧ g a ∉ B := by
  classical
  have gap : ∀ S : Finset ℚ, ∃ m > a, ∀ s ∈ S, a < s → m < s := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨a + 1, by linarith, fun s hs => absurd hs (Finset.notMem_empty s)⟩
    | insert s S _ ih =>
      obtain ⟨m, h1, h2⟩ := ih
      by_cases h : a < s
      · obtain ⟨m', h3, h4⟩ := exists_between (lt_min h1 h)
        refine ⟨m', h3, fun t ht hat => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact h4.trans_le (min_le_right _ _)
        · exact (h4.trans_le (min_le_left _ _)).trans (h2 t ht hat)
      · refine ⟨m, h1, fun t ht hat => ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact absurd hat h
        · exact h2 t ht hat
  obtain ⟨m, h1, h2⟩ := gap (R ∪ B)
  obtain ⟨g, hg⟩ := exists_orderIso_on (insert a R) (fun x => if x = a then m else x) (by
    intro x hx y hy hxy
    have hx' := Finset.mem_insert.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_insert.mp (Finset.mem_coe.mp hy)
    show (if x = a then m else x) < if y = a then m else y
    by_cases ex : x = a <;> by_cases ey : y = a
    · exact absurd (ex.trans ey.symm) hxy.ne
    · rw [if_pos ex, if_neg ey]
      exact h2 y (Finset.mem_union_left _ (hy'.resolve_left ey)) (ex ▸ hxy)
    · rw [if_neg ex, if_pos ey]; rw [ey] at hxy; exact hxy.trans h1
    · rw [if_neg ex, if_neg ey]; exact hxy)
  refine ⟨g, fun x hx => ?_, fun hb => ?_⟩
  · rw [hg x (Finset.mem_insert_of_mem hx)]
    have hne : x ≠ a := fun e => ha (e ▸ hx)
    exact if_neg hne
  · rw [hg a (Finset.mem_insert_self a R)] at hb
    have hb' : m ∈ B := by simpa using hb
    exact lt_irrefl m (h2 m (Finset.mem_union_right _ hb') h1)
theorem QSpace.supp_bound (M : QSpace) : ∃ B, ∀ z, (M.supp z).card ≤ B := by
  classical
  refine ⟨Finset.univ.sup fun i => (M.supp (M.rep i)).card, fun z => ?_⟩
  obtain ⟨i, g, rfl⟩ := M.orb z
  refine le_trans ?_ (Finset.le_sup (f := fun i => (M.supp (M.rep i)).card) (Finset.mem_univ i))
  refine (Finset.card_le_card (t := (M.supp (M.rep i)).image g) fun a ha => ?_).trans Finset.card_image_le
  by_contra hn
  obtain ⟨h, h1, h2⟩ := exists_move_off _ {a} a hn
  have h3 : M.act h (M.act g (M.rep i)) = M.act g (M.rep i) := by
    rw [← M.act_trans]
    exact M.act_congr fun b hb => h1 (g b) (Finset.mem_image_of_mem _ hb)
  exact h2 (Finset.mem_singleton.mpr ((M.fix h _).mp h3 a ha))
theorem exists_pad (N : ℕ) (T : Finset ℚ) (h : ∀ a ∈ T, ∃ k : ℕ, (k : ℚ) = a) (hN : T.card ≤ N) :
    ∃ r : Fin N → ℕ, ∀ a ∈ T, ∃ i, (r i : ℚ) = a := by
  classical
  choose f hf using h
  refine ⟨fun i => if hi : i.1 < T.card then f _ (T.equivFin.symm ⟨i.1, hi⟩).2 else 0, fun a ha => ?_⟩
  refine ⟨⟨(T.equivFin ⟨a, ha⟩).1, (T.equivFin ⟨a, ha⟩).2.trans_le hN⟩, ?_⟩
  have h1 : T.equivFin.symm ⟨(T.equivFin ⟨a, ha⟩).1, (T.equivFin ⟨a, ha⟩).2⟩ = ⟨a, ha⟩ := Equiv.symm_apply_apply _ _
  show ((dite _ _ _ : ℕ) : ℚ) = a
  rw [dif_pos (T.equivFin ⟨a, ha⟩).2, hf, h1]
namespace PureAction
def transport {V W : Type} {E : V → V → Prop} {F : W → W → Prop} (P : PureAction W F) (θ : RelIso E F) :
    PureAction V E where
  act π x := θ.symm (P.act π (θ x))
  act_one x := by rw [P.act_one, RelIso.symm_apply_apply]
  act_mul π σ x := by rw [RelIso.apply_symm_apply, P.act_mul]
  rel π x y := by rw [θ.symm.map_rel_iff, P.rel, θ.map_rel_iff]
  symm x y h := θ.map_rel_iff.mp (P.symm _ _ (θ.map_rel_iff.mpr h))
  supp x := by
    obtain ⟨S, hS⟩ := P.supp (θ x)
    exact ⟨S, fun π h => by rw [hS π h, RelIso.symm_apply_apply]⟩
  orbits := by
    obtain ⟨R, hR, h⟩ := P.orbits
    refine ⟨θ.symm '' R, hR.image _, fun x => ?_⟩
    obtain ⟨π, r, hr, e⟩ := h (θ x)
    exact ⟨π, _, ⟨r, hr, rfl⟩, by rw [RelIso.apply_symm_apply, e, RelIso.symm_apply_apply]⟩
variable {V : Type} {E : V → V → Prop}
theorem fixed_of_alg (ρ : (ℚ ≃o ℚ) →* RelIso E E)
    (hρ : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, (∀ a ∈ D, g a = a) → ρ g • s = s) (R : Finset ℚ) {x d : Srt E}
    (hx : ∀ g : ℚ ≃o ℚ, (∀ a ∈ R, g a = a) → ρ g • x = x) (h : AlgOver (RelIso E E) {x} d) :
    ∀ g : ℚ ≃o ℚ, (∀ a ∈ R, g a = a) → ρ g • d = d := by
  classical
  obtain ⟨F, hF, hfin⟩ := h
  let A : (ℚ ≃o ℚ) →* Equiv.Perm (Srt E) := (MulAction.toPermHom (RelIso E E) (Srt E)).comp ρ
  have hA : ∀ s : Srt E, ∃ D : Finset ℚ, ∀ g : ℚ ≃o ℚ, ρ g • s = s ↔ ∀ a ∈ D, g a = a := fun s =>
    exists_exact_support A s (hρ s)
  choose su hsu using hA
  intro g hg
  refine (hsu d g).mpr fun a ha => hg a ?_
  by_contra hn
  obtain ⟨u, h1, h2⟩ := exists_move_off R (hfin.toFinset.biUnion su) a hn
  refine h2 (Finset.mem_biUnion.mpr ⟨ρ u • d, hfin.mem_toFinset.mpr ⟨ρ u, fun y hy => ?_, rfl⟩, ?_⟩)
  · rw [show y = x from hF hy]; exact hx u h1
  · by_contra h3
    obtain ⟨w, h4, h5⟩ := exists_move_off (su (ρ u • d)) {u a} (u a) h3
    have h6 := (hsu _ w).mpr h4
    have h7 : ρ (u⁻¹ * w * u) • d = d := by
      rw [map_mul, map_mul, mul_smul, mul_smul, h6, map_inv, inv_smul_smul]
    have h8 : u.symm (w (u a)) = a := (hsu d _).mp h7 a ha
    exact h5 (Finset.mem_singleton.mpr ((u.apply_symm_apply _).symm.trans (congrArg u h8)))
theorem qemb (P : PureAction V E) (D : Description) (cl : D.Vertex → V) (cls : Function.Surjective cl)
    (cli : ∀ v w, cl v = cl w ↔ D.realizesPair D.identification v.1 w.1)
    (cle : ∀ v w, E (cl v) (cl w) ↔ D.realizesPair D.edge v.1 w.1)
    (cla : ∀ π v, P.act π (cl v) = cl (Vperm D π v)) {n J : ℕ} (e : Atm n J ≃ ℕ) {U : Set (Srt E)}
    {c : Srt E → Lab n J} (hU : Unif P.coord (P.rho e) U c) (rU : Rich U)
    (hpt : ∀ x, (∀ a ∈ P.msupp x, ∃ q : ℚ, e (Sum.inl q) = a) → Srt.pt x ∈ U) (M : QSpace) [Nonempty M.K]
    (j : M.K → V) (ji : Function.Injective j) (jU : ∀ x, Srt.pt (j x) ∈ U) (js : ∀ x, Srt.pt x ∈ U → ∃ y, j y = x)
    (ja : ∀ g x, j (M.act g x) = P.rho e g (j x)) (jE : ∀ x y, M.E x y ↔ E (j x) (j y)) :
    ∃ N₀, ∀ N ≥ N₀, ∃ p, QEmb M D N p := by
  classical
  obtain ⟨ι, hιd⟩ : ∃ ι : ℚ → ℕ, ∀ q, ι q = e (Sum.inl q) := ⟨_, fun _ => rfl⟩
  have hι : Function.Injective ι := fun a b h => by
    rw [hιd, hιd] at h; exact Sum.inl.inj (e.injective h)
  have hπ : ∀ g, ∃ π, P.rho e g = P.hom π ∧ ∀ a, π (ι a) = ι (g a) := fun g => ⟨_, rho_eq P e g, fun a => by
    rw [hιd, hιd]
    show e (g • e.symm (e (Sum.inl a))) = _
    exact congrArg (fun z : Atm n J => e (g • z)) (e.symm_apply_apply (Sum.inl a))⟩
  have hpt' : ∀ x, (P.msupp x : Set ℕ) ⊆ Set.range ι → Srt.pt x ∈ U := fun x h => hpt x fun a ha => by
    obtain ⟨q, hq⟩ := h ha
    exact ⟨q, (hιd q).symm.trans hq⟩
  have csup : ∀ v : D.Vertex, P.msupp (cl v) ⊆ Finset.univ.image v.1 := fun v => P.msupp_subset fun π h => by
    rw [cla]
    exact congrArg cl (Subtype.ext (funext fun i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hdom : ∀ v : Fin D.arity → ℚ, RealQ D.domain v → realizes D.domain fun i => ι (v i) := fun v h =>
    (realizes_of_kernel D.domain _ _ fun i k => by
      rw [(Denumerable.eqv ℚ).injective.eq_iff, hι.eq_iff]).mp h
  have hex : ∀ v : Fin D.arity → ℚ, ∃ y : M.K, ∀ h : RealQ D.domain v, j y = cl ⟨_, hdom v h⟩ := fun v => by
    by_cases h : RealQ D.domain v
    · obtain ⟨y, hy⟩ := js (cl ⟨_, hdom v h⟩) (hpt' _ fun a ha => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (csup _ ha)
        exact ⟨v i, hi⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
  choose p hp using hex
  have hnat : ∀ v : Fin D.arity → ℕ, realizes D.domain v → RealQ D.domain fun i => (v i : ℚ) := fun v h =>
    (realQ_cast _ v).mpr h
  have pair : ∀ (φ : FirstOrder.Language.empty.Formula (Fin (D.arity + D.arity))) (v w : Fin D.arity → ℕ),
      D.realizesPair φ (fun i => ι (v i : ℚ)) (fun i => ι (w i : ℚ)) ↔ D.realizesPair φ v w := fun φ v w => by
    refine realizesPair_of_kernel D φ _ _ _ _ ?_ ?_ ?_ ?_ <;> intro k k' <;> rw [hι.eq_iff, Nat.cast_inj]
  obtain ⟨N₁, b, hl⟩ := P.exists_down_bound
  obtain ⟨B, hB⟩ := M.supp_bound
  refine ⟨B + b * N₁, fun N hN => ⟨p, ⟨fun g v h => ?_, fun v w hv hw => ?_, fun v w hv hw => ?_, fun c₀ z hz => ?_⟩⟩⟩
  · obtain ⟨π, h1, h2⟩ := hπ g
    have h3 : P.rho e g (cl ⟨_, hdom v h⟩) = cl (Vperm D π ⟨_, hdom v h⟩) := by
      rw [h1]; exact cla π _
    refine ji ?_
    rw [ja, hp v h, hp _ ((realQ_iso _ g v).mpr h), h3]
    exact congrArg cl (Subtype.ext (funext fun i => (h2 (v i)).symm))
  · rw [← ji.eq_iff, hp _ (hnat v hv), hp _ (hnat w hw)]
    exact (pair _ v w).symm.trans (cli ⟨_, hdom _ (hnat v hv)⟩ ⟨_, hdom _ (hnat w hw)⟩).symm
  · rw [jE, hp _ (hnat v hv), hp _ (hnat w hw)]
    exact (pair _ v w).symm.trans (cle ⟨_, hdom _ (hnat v hv)⟩ ⟨_, hdom _ (hnat w hw)⟩).symm
  · have hρ := P.rho_supp e
    obtain ⟨l, l1, l2, l3, l4⟩ := hl (j z)
    have fz : ∀ g : ℚ ≃o ℚ, (∀ a ∈ M.supp z, g a = a) → P.rho e g • (Srt.pt (j z) : Srt E) = Srt.pt (j z) :=
      fun g hg => by
        show Srt.pt (P.rho e g (j z)) = _
        rw [← ja, (M.fix g z).mpr hg]
    obtain ⟨t, α, hα, f1, f2, f3, f4⟩ := P.move_all hρ hι hπ hU rU hpt' (M.supp z) c₀ b l l1 fun d hd =>
      ⟨hU.clo _ (AlgOver.mono (Set.singleton_subset_iff.mpr (jU z)) (l4 d hd).1),
        fixed_of_alg _ hρ _ fz (l4 d hd).1, (l4 d hd).2⟩
    have hT : ∀ a ∈ M.supp z ∪ t, ∃ k : ℕ, (k : ℚ) = a := fun a ha => (Finset.mem_union.mp ha).elim (hz a) (f3 a)
    obtain ⟨r, hr⟩ := exists_pad N (M.supp z ∪ t) hT (((Finset.card_union_le _ _).trans
      (Nat.add_le_add (hB z) (f4.trans (Nat.mul_le_mul_left b l2)))).trans hN)
    have two : ∀ x y : M.K, ∃ γ : RelIso E E, α (Srt.pt (j x)) = Srt.pt (γ (j x)) ∧ α (Srt.pt (j y)) = Srt.pt (γ (j y)) :=
      fun x y => by
        obtain ⟨γ, hγ⟩ := hα.elem {Srt.pt (j x), Srt.pt (j y)} (by
          intro s hs
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs
          · exact jU x
          · rw [Finset.mem_singleton.mp hs]; exact jU y)
        exact ⟨γ, hγ _ (Finset.mem_insert_self _ _), hγ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hβ : ∀ x : M.K, ∃ y, α (Srt.pt (j x)) = Srt.pt (j y) := fun x => by
      obtain ⟨γ, h1, -⟩ := two x x
      obtain ⟨y, hy⟩ := js (γ (j x)) (h1 ▸ hα.maps _ (jU x))
      exact ⟨y, by rw [h1, hy]⟩
    choose β hβ using hβ
    have βi : Function.Injective β := fun x y h => by
      have h1 := hα.elem.inj (jU x) (jU y) (by rw [hβ, hβ, h])
      exact ji (Srt.pt.inj h1)
    have βs : Function.Surjective β := fun y => by
      obtain ⟨x, hx, h1⟩ := hα.onto _ (jU y)
      obtain ⟨γ, hγ⟩ := hα.elem {x} (by simpa using hx)
      have h2 := hγ x (Finset.mem_singleton_self x)
      rw [h1] at h2
      cases x with
      | pt x =>
        obtain ⟨x', rfl⟩ := js x hx
        exact ⟨x', ji (Srt.pt.inj ((hβ x').symm.trans h1))⟩
      | nd J h => exact absurd h2 (by intro h3; cases h3)
      | vs ν h => exact absurd h2 (by intro h3; cases h3)
    refine ⟨r, Equiv.ofBijective β ⟨βi, βs⟩, fun x y => ?_, fun g hg x => ?_, fun v hv hc => ?_, ?_⟩
    · obtain ⟨γ, h1, h2⟩ := two x y
      show M.E (β x) (β y) ↔ _
      rw [jE, jE, Srt.pt.inj ((hβ x).symm.trans h1), Srt.pt.inj ((hβ y).symm.trans h2), γ.map_rel_iff]
    · have hg' : ∀ a ∈ M.supp z ∪ t, g a = a := fun a ha => by
        obtain ⟨i, hi⟩ := hr a ha
        rw [← hi]; exact hg i
      show β _ = M.act g (β x)
      refine ji (Srt.pt.inj (E := E) ?_)
      rw [← hβ, ja, ja]
      show α (P.rho e g • Srt.pt (j x)) = P.rho e g • Srt.pt (j (β x))
      rw [← hβ]
      exact hα.equi g hg' _ (jU x)
    · show β _ = _
      refine ji (Srt.pt.inj (E := E) ?_)
      rw [← hβ]
      refine f1 _ ?_
      rw [hp _ (hnat v hv)]
      have h1 : P.ls (sst (Srt.pt (cl ⟨_, hdom _ (hnat v hv)⟩) : Srt E)) ⊆ Finset.univ.image fun i => ι (v i : ℚ) :=
        P.ls_subset (opn_sst P _) fun π h => by
          show Srt.pt (P.act π _) = _
          exact congrArg Srt.pt (P.msupp_supports _ π fun a ha => h a (csup _ ha))
      intro a ha
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (h1 ha)
      exact ⟨(v i : ℚ), by show (v i : ℚ) < c₀; exact_mod_cast hc i, hi⟩
    · -- the image of `z` has natural support, so it is the class of a natural tuple
      show ∃ v, _ ∧ β z = _
      have hx1 : α (Srt.pt (j z)) ∈ P.Bs ι Set.univ := by
        have hlU : {d | d ∈ l} ⊆ U := fun d hd =>
          hU.clo _ (AlgOver.mono (Set.singleton_subset_iff.mpr (jU z)) (l4 d hd).1)
        refine P.clo_Bs ι _ _ ((hα.elem.alg hlU (jU z) l3).mono ?_)
        rintro _ ⟨d, hd, rfl⟩
        exact f2 d hd
      have hls : P.msupp (j (β z)) ⊆ P.ls (sst (α (Srt.pt (j z)))) := P.msupp_subset fun π h => by
        have h1 : P.hom π • α (Srt.pt (j z)) = α (Srt.pt (j z)) := P.ls_supports (opn_sst P _) π h
        rw [hβ] at h1
        exact Srt.pt.inj h1
      set T₀ := P.msupp (j (β z)) with hT₀
      have hnT : ∀ a ∈ T₀, ∃ k : ℕ, ι (k : ℚ) = a := by
        intro a ha
        obtain ⟨x, -, rfl⟩ := hx1 (hls ha)
        have hfx : ∀ g : ℚ ≃o ℚ, (∀ i : ↥(M.supp z ∪ t), g i.1 = i.1) → g x = x := by
          intro g hg
          obtain ⟨π, h1, h2⟩ := hπ g
          have hg' : ∀ a ∈ M.supp z ∪ t, g a = a := fun a ha => hg ⟨a, ha⟩
          have h3 : P.act π (j (β z)) = j (β z) := by
            have h4 := hα.equi g hg' _ (jU z)
            rw [fz g fun a ha => hg' a (Finset.mem_union_left _ ha), hβ, h1] at h4
            exact (Srt.pt.inj h4).symm
          refine fix_of_image (F := T₀.preimage ι hι.injOn) (fun a ha => ?_) x (Finset.mem_preimage.mpr ha)
          rw [Finset.mem_preimage] at ha ⊢
          rw [← h2, hT₀, ← h3, P.msupp_act]
          exact Finset.mem_image_of_mem _ ha
        obtain ⟨i, hi⟩ := mem_of_fixed (fun i : ↥(M.supp z ∪ t) => i.1) x hfx
        obtain ⟨k, hk⟩ := hT i.1 i.2
        exact ⟨k, by rw [hk]; exact congrArg ι hi⟩
      obtain ⟨v₀, hv₀⟩ := cls (j (β z))
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ a : ℕ, ι ((k₀ + a : ℕ) : ℚ) ∉ T₀ := by
        have hinj : Function.Injective fun k : ℕ => ι (k : ℚ) := fun x y h => Nat.cast_injective (hι h)
        obtain ⟨m, hm⟩ := (T₀.finite_toSet.preimage hinj.injOn).bddAbove
        exact ⟨m + 1, fun a ha => by have := hm ha; omega⟩
      obtain ⟨σ, hσ⟩ := exists_perm_on (Finset.univ.image v₀.1 ∪ T₀)
        (fun a => if a ∈ T₀ then a else ι ((k₀ + a : ℕ) : ℚ)) (by
          intro a _ b _ hab
          by_cases h1 : a ∈ T₀ <;> by_cases h2 : b ∈ T₀ <;> simp only [h1, h2, if_true, if_false] at hab
          · exact hab
          · exact absurd h1 (hab ▸ hk₀ b)
          · exact absurd h2 (hab ▸ hk₀ a)
          · have := Nat.cast_injective (hι hab)
            omega)
      have hσT : P.act σ (j (β z)) = j (β z) := P.msupp_supports _ σ fun a ha =>
        (hσ a (Finset.mem_union_right _ ha)).trans (if_pos ha)
      have hvn : ∀ i, ∃ k : ℕ, ι (k : ℚ) = σ (v₀.1 i) := fun i => by
        have h1 := hσ (v₀.1 i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        by_cases h2 : v₀.1 i ∈ T₀
        · obtain ⟨k, hk⟩ := hnT _ h2
          exact ⟨k, hk.trans (h1.trans (if_pos h2)).symm⟩
        · exact ⟨k₀ + v₀.1 i, (h1.trans (if_neg h2)).symm⟩
      choose v hv using hvn
      have hvd : realizes D.domain v := (realizes_of_kernel D.domain _ _ fun i k => by
        rw [← Nat.cast_inj (R := ℚ), ← hι.eq_iff, hv, hv, σ.injective.eq_iff]).mpr v₀.2
      refine ⟨v, hvd, ji ?_⟩
      rw [hp _ (hnat v hvd)]
      exact (hσT.symm.trans ((congrArg (P.act σ) hv₀.symm).trans (cla σ v₀))).trans
        (congrArg cl (Subtype.ext (funext fun i => (hv i).symm)))
end PureAction
theorem common_of_iso (G H : Description) (hG : G.Valid) (hH : H.Valid)
    (h : Nonempty (RelIso (G.quotientAdj hG) (H.quotientAdj hH))) : Common G H := by
  classical
  obtain ⟨θ⟩ := h
  rcases isEmpty_or_nonempty (Quotient (G.vertexSetoid hG)) with hV | hne
  · have eG : ∀ v, ¬ realizes G.domain v := fun v hv => hV.false (Quotient.mk _ ⟨v, hv⟩)
    have eH : ∀ v, ¬ realizes H.domain v := fun v hv => hV.false (θ.symm (Quotient.mk _ ⟨v, hv⟩))
    have dF : ∀ n, Dfn n fun _ => False := fun n => Dfn.false n
    exact ⟨0, 0, fun _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ _ => False, dF _, dF _, dF _,
      dF _, dF _, ⟨fun v hv => (eG v hv).elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩,
      ⟨fun v hv => (eH v hv).elim, fun _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  obtain ⟨v₀, -⟩ := Quotient.exists_rep hne.some
  let P := pureAction G hG
  let P' := (pureAction H hH).transport θ
  obtain ⟨n₀, J₀, h0⟩ := P.exists_uniform
  obtain ⟨n₁, J₁, h1⟩ := P'.exists_uniform
  obtain ⟨e⟩ := Atm.exists_equiv (max n₀ n₁) (max J₀ J₁)
  obtain ⟨U, c, hU, rU, hpt⟩ := h0 _ (le_max_left _ _) _ (le_max_left _ _) e
  obtain ⟨U', c', hU', rU', hpt'⟩ := h1 _ (le_max_right _ _) _ (le_max_right _ _) e
  have hU'' : Unif P.coord (P'.rho e) U' c' := hU'
  obtain ⟨X, f₀, h2, -, -⟩ := P.uniform_unique P' (P.rho_supp e) (P'.rho_supp e) (P.rho_hom e) (P'.rho_hom e) hU hU'' rU rU'
  obtain ⟨f, h3, -, h4⟩ := P.total_all (P.rho_supp e) (P'.rho_supp e) hU hU'' rU rU' h2
  let K := {x : Quotient (G.vertexSetoid hG) // PureAction.Srt.pt x ∈ U}
  let act : (ℚ ≃o ℚ) →* Equiv.Perm K :=
    { toFun := fun g => ⟨fun x => ⟨P.rho e g x.1, hU.inv g _ x.2⟩, fun x => ⟨P.rho e g⁻¹ x.1, hU.inv g⁻¹ _ x.2⟩,
        fun x => Subtype.ext (by show (P.rho e g⁻¹ * P.rho e g) x.1 = x.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl),
        fun x => Subtype.ext (by show (P.rho e g * P.rho e g⁻¹) x.1 = x.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl)⟩
      map_one' := Equiv.ext fun x => Subtype.ext (by show P.rho e 1 x.1 = x.1; rw [map_one]; rfl)
      map_mul' := fun g h => Equiv.ext fun x => Subtype.ext (by
        show P.rho e (g * h) x.1 = (P.rho e g * P.rho e h) x.1; rw [map_mul]) }
  obtain ⟨n, rep, supp, o1, o2, o3⟩ := exists_qspace_data K act (fun x => by
      obtain ⟨D, hD⟩ := P.rho_supp e (PureAction.Srt.pt x.1)
      exact ⟨D, fun g hg => Subtype.ext (PureAction.Srt.pt.inj (hD g hg))⟩) (by
      obtain ⟨R, hR, h5⟩ := P.model_orbits (P.rho_supp e) hU
      refine ⟨{x | x.1 ∈ R}, hR.preimage Subtype.val_injective.injOn, fun x => ?_⟩
      obtain ⟨g, x₀, hx₀, h6⟩ := h5 x.1 x.2
      have h7 : P.rho e g⁻¹ x.1 = x₀ := by
        rw [← h6]; show (P.rho e g⁻¹ * P.rho e g) x₀ = x₀; rw [← map_mul, inv_mul_cancel, map_one]; rfl
      exact ⟨g, ⟨x₀, h7 ▸ hU.inv g⁻¹ _ x.2⟩, hx₀, Subtype.ext h6⟩)
  let M : QSpace :=
    { K := K, act := fun g => act g, act_trans := fun g h x => by
        show act (g * h) x = _; rw [map_mul]; rfl
      E := fun x y => G.quotientAdj hG x.1 y.1, rel := fun g x y => (P.rho e g).map_rel_iff
      n := n, rep := rep, orb := o1, rep_inj := o2, supp := supp, fix := o3 }
  haveI : Nonempty M.K := by
    obtain ⟨σ, hσ⟩ := exists_perm_on (P.msupp (Quotient.mk _ v₀)) (fun a => e (Sum.inl (a : ℚ))) fun a _ b _ h =>
      Nat.cast_injective (Sum.inl.inj (e.injective h))
    refine ⟨⟨P.act σ (Quotient.mk _ v₀), hpt _ fun a ha => ?_⟩⟩
    rw [P.msupp_act] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b, (hσ b hb).symm⟩
  obtain ⟨N₀, hN₀⟩ := P.qemb G (Quotient.mk (G.vertexSetoid hG)) Quotient.mk_surjective (fun v w => Quotient.eq)
    (fun v w => quotientAdj_mk G hG v w) (fun π v => rfl) e hU rU hpt M Subtype.val Subtype.val_injective (fun x => x.2)
    (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun g x => rfl) fun x y => Iff.rfl
  have pts : ∀ x : K, ∃ y, f (.pt x.1) = .pt y := fun x => by
    obtain ⟨γ, h5⟩ := h3.elem {.pt x.1} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact x.2)
    exact ⟨γ x.1, h5 _ (Finset.mem_singleton_self _)⟩
  choose j hj using pts
  obtain ⟨N₁, hN₁⟩ := P'.qemb H (fun v => θ.symm (Quotient.mk (H.vertexSetoid hH) v))
    (θ.symm.surjective.comp Quotient.mk_surjective) (fun v w => θ.symm.injective.eq_iff.trans Quotient.eq)
    (fun v w => θ.symm.map_rel_iff.trans (quotientAdj_mk H hH v w)) (fun π v => by
      show θ.symm ((pureAction H hH).act π (θ (θ.symm _))) = _
      rw [RelIso.apply_symm_apply]; rfl) e hU' rU' hpt' M j (fun x y h => by
      have h5 : f (.pt x.1) = f (.pt y.1) := by rw [hj, hj, h]
      exact Subtype.ext (PureAction.Srt.pt.inj (h3.elem.inj x.2 y.2 h5))) (fun x => hj x ▸ h3.maps _ x.2) (fun x hx => by
      obtain ⟨s, hs, h5⟩ := h4 _ hx
      cases s with
      | pt y => exact ⟨⟨y, hs⟩, PureAction.Srt.pt.inj ((hj ⟨y, hs⟩).symm.trans h5)⟩
      | nd J hJ =>
        obtain ⟨γ, h6⟩ := h3.elem {.nd J hJ} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hs)
        exact absurd ((h6 _ (Finset.mem_singleton_self _)).symm.trans h5) (by intro h; cases h)
      | vs ν hν =>
        obtain ⟨γ, h6⟩ := h3.elem {.vs ν hν} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hs)
        exact absurd ((h6 _ (Finset.mem_singleton_self _)).symm.trans h5) (by intro h; cases h))
    (fun g x => PureAction.Srt.pt.inj (by
      rw [← hj]; exact (h3.equi g (by simp) _ x.2).trans (congrArg (P'.rho e g • ·) (hj x)))) fun x y => by
      obtain ⟨γ, h5⟩ := h3.elem {.pt x.1, .pt y.1} (by
        rw [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨x.2, y.2⟩)
      have e1 : j x = γ x.1 := PureAction.Srt.pt.inj ((hj x).symm.trans (h5 _ (by simp)))
      have e2 : j y = γ y.1 := PureAction.Srt.pt.inj ((hj y).symm.trans (h5 _ (by simp)))
      rw [e1, e2]; exact γ.map_rel_iff.symm
  obtain ⟨p, hp⟩ := hN₀ (max N₀ N₁) (le_max_left _ _)
  obtain ⟨q, hq⟩ := hN₁ (max N₀ N₁) (le_max_right _ _)
  exact common_of_model G H { toQSpace := M, N := max N₀ N₁, p := p, q := q, hp := hp, hq := hq }
end ProofMO231864
open OMA.S_mo_231864 in
theorem OMA.solution : type_of% @OMA.S_mo_231864.main :=
  ProofMO231864.decidable_of_common ProofMO231864.common_of_iso
