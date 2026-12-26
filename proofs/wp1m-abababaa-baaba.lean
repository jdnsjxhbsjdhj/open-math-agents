import OMAStatements.S_wp1m_abababaa_baaba

namespace Wp1mAbababaaBaaba

open OMA.S_wp1m_abababaa_baaba

/-! ### 1. Basic prefixes and decidable `P` -/

def wu1 : List Bool := [a]
def wu2 : List Bool := [a, b]
def wu3 : List Bool := [a, b, a]
def wu4 : List Bool := [a, b, a, b]
def wu5 : List Bool := [a, b, a, b, a]
def wu6 : List Bool := [a, b, a, b, a, b]
def wu7 : List Bool := [a, b, a, b, a, b, a]

def wv1 : List Bool := [b]
def wv2 : List Bool := [b, a]
def wv3 : List Bool := [b, a, a]
def wv4 : List Bool := [b, a, a, b]

def isP (p : List Bool) : Bool :=
  !p.isEmpty && (p.isPrefixOf u || p.isPrefixOf v)

lemma isP_iff (p : List Bool) : isP p = true ↔ P p := by
  unfold isP P
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
  rw [List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
  cases p with
  | nil => simp
  | cons x xs => simp

lemma p_not_uv_of_ext {p : List Bool} {x : Bool} (h : P (p ++ [x])) : p ≠ u ∧ p ≠ v := by
  rw [← isP_iff] at h
  constructor
  · rintro rfl; cases x <;> simp [isP, u, v, a, b] at h
  · rintro rfl; cases x <;> simp [isP, u, v, a, b] at h

/-! ### 2. Multi-step reduction, normal forms, and the 1-step diamond property -/

inductive Steps : Nat → List Letter → List Letter → Prop
  | refl (w : List Letter) : Steps 0 w w
  | head {n : Nat} {w1 w2 w3 : List Letter} : Step w1 w2 → Steps n w2 w3 → Steps (n + 1) w1 w3

def Star (w1 w2 : List Letter) : Prop := ∃ n, Steps n w1 w2
def NF (w : List Letter) : Prop := ∀ w', ¬ Step w w'
def WN (w : List Letter) : Prop := ∃ z, Star w z ∧ NF z

lemma Star.refl (w : List Letter) : Star w w := ⟨0, .refl w⟩

lemma Star.single {w1 w2 : List Letter} (h : Step w1 w2) : Star w1 w2 :=
  ⟨1, .head h (.refl w2)⟩

lemma Steps.trans {n m : Nat} {w1 w2 w3 : List Letter}
    (h1 : Steps n w1 w2) (h2 : Steps m w2 w3) : Steps (n + m) w1 w3 := by
  induction h1 with
  | refl => simpa using h2
  | head hs _ ih =>
    rw [Nat.add_right_comm]
    exact .head hs (ih h2)

lemma Star.trans {w1 w2 w3 : List Letter} (h1 : Star w1 w2) (h2 : Star w2 w3) : Star w1 w3 := by
  rcases h1 with ⟨n, hn⟩
  rcases h2 with ⟨m, hm⟩
  exact ⟨n + m, hn.trans hm⟩

lemma step_context (s t : List Letter) {w1 w2 : List Letter} (h : Step w1 w2) :
    Step (s ++ w1 ++ t) (s ++ w2 ++ t) := by
  rcases h with ⟨s0, t0, l, r, hr, rfl, rfl⟩
  refine ⟨s ++ s0, t0 ++ t, l, r, hr, ?_, ?_⟩ <;> simp [List.append_assoc]

lemma Star.context (s t : List Letter) {w1 w2 : List Letter} (h : Star w1 w2) :
    Star (s ++ w1 ++ t) (s ++ w2 ++ t) := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | refl w => exact Star.refl _
  | head hs _ ih => exact (Star.single (step_context s t hs)).trans ih

lemma Star.append_left (s : List Letter) {w1 w2 : List Letter} (h : Star w1 w2) :
    Star (s ++ w1) (s ++ w2) := by
  simpa using h.context s []

lemma Star.append_right (t : List Letter) {w1 w2 : List Letter} (h : Star w1 w2) :
    Star (w1 ++ t) (w2 ++ t) := by
  simpa using h.context [] t

lemma rule_shape {l r : List Letter} (h : Rule l r) :
    (l = [.inr u] ∧ r = v.map .inl) ∨
    (l = [.inr v] ∧ r = u.map .inl) ∨
    (∃ p x, P p ∧ p ≠ u ∧ p ≠ v ∧ l = [.inr p, .inl x] ∧
      ((P (p ++ [x]) ∧ r = [.inr (p ++ [x])]) ∨ (¬ P (p ++ [x]) ∧ r = [.inr p, .inr [x]]))) := by
  rcases h with ⟨p, x, hp, hpx, rfl, rfl⟩ | ⟨p, x, hp, hpx, hnu, hnv, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ⟨hnu, hnv⟩ := p_not_uv_of_ext hpx
    exact Or.inr (Or.inr ⟨p, x, hp, hnu, hnv, rfl, Or.inl ⟨hpx, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨p, x, hp, hnu, hnv, rfl, Or.inr ⟨hpx, rfl⟩⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

lemma rule_head_inr {l r : List Letter} (h : Rule l r) :
    ∃ p rest, l = .inr p :: rest ∧ P p := by
  rcases rule_shape h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨p, x, hp, _, _, rfl, _⟩
  · exact ⟨u, [], rfl, (isP_iff u).mp (by decide)⟩
  · exact ⟨v, [], rfl, (isP_iff v).mp (by decide)⟩
  · exact ⟨p, [.inl x], rfl, hp⟩

lemma uv_ne : u ≠ v := by decide

lemma rule_prefix_eq {l1 r1 l2 r2 t1 t2 : List Letter}
    (h1 : Rule l1 r1) (h2 : Rule l2 r2) (heq : l1 ++ t1 = l2 ++ t2) :
    l1 = l2 ∧ r1 = r2 ∧ t1 = t2 := by
  rcases rule_shape h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨p1, x1, _, hnu1, hnv1, rfl, hr1⟩ <;>
  rcases rule_shape h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨p2, x2, _, hnu2, hnv2, rfl, hr2⟩
  · simp at heq; exact ⟨rfl, rfl, heq⟩
  · simp at heq; exact absurd heq.1 uv_ne
  · simp at heq; exact absurd heq.1.symm hnu2
  · simp at heq; exact absurd heq.1.symm uv_ne
  · simp at heq; exact ⟨rfl, rfl, heq⟩
  · simp at heq; exact absurd heq.1.symm hnv2
  · simp at heq; exact absurd heq.1 hnu1
  · simp at heq; exact absurd heq.1 hnv1
  · simp at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_, rfl⟩
    rcases hr1 with ⟨hpx1, rfl⟩ | ⟨hpx1, rfl⟩ <;>
    rcases hr2 with ⟨hpx2, rfl⟩ | ⟨hpx2, rfl⟩
    · rfl
    · exact absurd hpx1 hpx2
    · exact absurd hpx2 hpx1
    · rfl

lemma step_disjoint {s1 m l1 r1 l2 r2 t2 : List Letter}
    (h1 : Rule l1 r1) (h2 : Rule l2 r2) :
    ∃ w3, Step (s1 ++ r1 ++ (m ++ l2 ++ t2)) w3 ∧ Step ((s1 ++ l1 ++ m) ++ r2 ++ t2) w3 := by
  refine ⟨s1 ++ r1 ++ m ++ r2 ++ t2, ?_, ?_⟩
  · refine ⟨s1 ++ r1 ++ m, t2, l2, r2, h2, ?_, ?_⟩ <;> simp [List.append_assoc]
  · refine ⟨s1, m ++ r2 ++ t2, l1, r1, h1, ?_, ?_⟩ <;> simp [List.append_assoc]

lemma step_diamond_aux {s1 l1 r1 t1 s2 l2 r2 t2 : List Letter}
    (h1 : Rule l1 r1) (h2 : Rule l2 r2)
    (hm : ∃ m, s2 = s1 ++ m ∧ l1 ++ t1 = m ++ (l2 ++ t2)) :
    s1 ++ r1 ++ t1 = s2 ++ r2 ++ t2 ∨
    ∃ w3, Step (s1 ++ r1 ++ t1) w3 ∧ Step (s2 ++ r2 ++ t2) w3 := by
  rcases hm with ⟨m, rfl, hlt⟩
  cases m with
  | nil =>
    simp at hlt
    rcases rule_prefix_eq h1 h2 hlt with ⟨rfl, rfl, rfl⟩
    exact Or.inl (by simp)
  | cons c m1 =>
    rcases rule_shape h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨p1, x1, _, _, _, rfl, _⟩
    · simp at hlt
      rcases hlt with ⟨rfl, rfl⟩
      right
      simpa [List.append_assoc] using step_disjoint (s1 := s1) (m := m1) h1 h2
    · simp at hlt
      rcases hlt with ⟨rfl, rfl⟩
      right
      simpa [List.append_assoc] using step_disjoint (s1 := s1) (m := m1) h1 h2
    · cases m1 with
      | nil =>
        simp at hlt
        rcases rule_head_inr h2 with ⟨p2, rest2, rfl, _⟩
        simp at hlt
      | cons c2 m2 =>
        simp at hlt
        rcases hlt with ⟨rfl, rfl, rfl⟩
        right
        simpa [List.append_assoc] using step_disjoint (s1 := s1) (m := m2) h1 h2

lemma step_diamond {w w1 w2 : List Letter} (h1 : Step w w1) (h2 : Step w w2) :
    w1 = w2 ∨ ∃ w3, Step w1 w3 ∧ Step w2 w3 := by
  rcases h1 with ⟨s1, t1, l1, r1, hr1, rfl, rfl⟩
  rcases h2 with ⟨s2, t2, l2, r2, hr2, heq, rfl⟩
  have heq' : s1 ++ (l1 ++ t1) = s2 ++ (l2 ++ t2) := by
    simpa [List.append_assoc] using heq
  rcases List.append_eq_append_iff.mp heq' with hm | hm
  · exact step_diamond_aux hr1 hr2 hm
  · rcases step_diamond_aux hr2 hr1 hm with h | ⟨w3, hw2, hw1⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨w3, hw1, hw2⟩

lemma steps_diamond {n : Nat} {w w' z : List Letter}
    (hnf : NF z) (hs : Steps n w z) (hst : Step w w') :
    ∃ m, m < n ∧ Steps m w' z := by
  induction hs generalizing w' with
  | refl =>
    exact absurd hst (hnf w')
  | @head n w0 w1 z h01 h1z ih =>
    rcases step_diamond h01 hst with rfl | ⟨w3, h13, h'3⟩
    · exact ⟨n, Nat.lt_succ_self n, h1z⟩
    · rcases ih hnf h13 with ⟨m, hm, hm3⟩
      exact ⟨m + 1, Nat.succ_lt_succ hm, .head h'3 hm3⟩

lemma acc_of_steps {z : List Letter} (hnf : NF z) :
    ∀ n (w : List Letter), Steps n w z → Acc (fun w' w => Step w w') w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hs
    refine Acc.intro w fun w' hst => ?_
    rcases steps_diamond hnf hs hst with ⟨m, hm, hms⟩
    exact ih m hm w' hms

lemma wf_of_wn (h : ∀ w : List Letter, WN w) : WellFounded (fun w' w => Step w w') := by
  refine ⟨fun w => ?_⟩
  rcases h w with ⟨z, ⟨n, hn⟩, hnf⟩
  exact acc_of_steps hnf n w hn

/-! ### 3. Normal form closure and reduction of `WN` to single-state prefixes -/

def NoLeadingInl (w : List Letter) : Prop := ∀ x t, w ≠ .inl x :: t

lemma noLeadingInl_nil : NoLeadingInl [] := fun _ _ h => by cases h
lemma noLeadingInl_inr (p : List Bool) (t : List Letter) : NoLeadingInl (.inr p :: t) :=
  fun _ _ h => by cases h

lemma nf_nil : NF [] := by
  intro w' ⟨s, t, l, r, hr, heq, _⟩
  rcases rule_head_inr hr with ⟨p, rest, rfl, _⟩
  cases s <;> simp at heq

lemma nf_inl_cons (x : Bool) {z : List Letter} (hz : NF z) : NF (.inl x :: z) := by
  intro w' ⟨s, t, l, r, hr, heq, _⟩
  cases s with
  | nil =>
    rcases rule_head_inr hr with ⟨p, rest, rfl, _⟩
    simp at heq
  | cons c s' =>
    simp at heq
    exact hz (s' ++ r ++ t) ⟨s', t, l, r, hr, by simpa [List.append_assoc] using heq.2, rfl⟩

lemma nf_map_inl (w : List Bool) : NF (w.map .inl) := by
  induction w with
  | nil => exact nf_nil
  | cons x xs ih => exact nf_inl_cons x ih

lemma nf_inert_cons {p : List Bool} (hp : ¬ P p) {z : List Letter} (hz : NF z) :
    NF (.inr p :: z) := by
  intro w' ⟨s, t, l, r, hr, heq, _⟩
  cases s with
  | nil =>
    rcases rule_head_inr hr with ⟨q, rest, rfl, hq⟩
    simp at heq
    exact hp (heq.1 ▸ hq)
  | cons c s' =>
    simp at heq
    exact hz (s' ++ r ++ t) ⟨s', t, l, r, hr, by simpa [List.append_assoc] using heq.2, rfl⟩

lemma nf_single_act {p : List Bool} (hnu : p ≠ u) (hnv : p ≠ v) : NF [.inr p] := by
  intro w' ⟨s, t, l, r, hr, heq, _⟩
  rcases rule_shape hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨q, x, _, _, _, rfl, _⟩
  · cases s with
    | nil => simp at heq; exact hnu heq.1
    | cons c s' => cases s' <;> simp at heq
  · cases s with
    | nil => simp at heq; exact hnv heq.1
    | cons c s' => cases s' <;> simp at heq
  · have hlen := congrArg List.length heq
    simp at hlen
    omega

lemma nf_append_of_noLeadingInl {z1 z2 : List Letter}
    (h1 : NF z1) (h2 : NF z2) (hnl : NoLeadingInl z2) : NF (z1 ++ z2) := by
  intro w' ⟨s, t, l, r, hr, heq, _⟩
  have heq' : z1 ++ z2 = s ++ (l ++ t) := by simpa [List.append_assoc] using heq
  rcases List.append_eq_append_iff.mp heq' with ⟨m, rfl, hz2⟩ | ⟨m, rfl, hm⟩
  · exact h2 (m ++ r ++ t) ⟨m, t, l, r, hr, by simpa [List.append_assoc] using hz2, rfl⟩
  · rcases rule_shape hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨q, x, _, _, _, rfl, _⟩
    · cases m with
      | nil =>
        simp at hm
        exact h2 ([] ++ v.map .inl ++ t) ⟨[], t, [.inr u], v.map .inl, hr, by simpa using hm.symm, rfl⟩
      | cons c m' =>
        simp at hm
        rcases hm with ⟨rfl, _⟩
        exact h1 (s ++ v.map .inl ++ m') ⟨s, m', [.inr u], v.map .inl, hr, by simp, rfl⟩
    · cases m with
      | nil =>
        simp at hm
        exact h2 ([] ++ u.map .inl ++ t) ⟨[], t, [.inr v], u.map .inl, hr, by simpa using hm.symm, rfl⟩
      | cons c m' =>
        simp at hm
        rcases hm with ⟨rfl, _⟩
        exact h1 (s ++ u.map .inl ++ m') ⟨s, m', [.inr v], u.map .inl, hr, by simp, rfl⟩
    · cases m with
      | nil =>
        simp at hm
        exact h2 ([] ++ r ++ t) ⟨[], t, [.inr q, .inl x], r, hr, by simpa using hm.symm, rfl⟩
      | cons c1 m1 =>
        cases m1 with
        | nil =>
          simp at hm
          exact hnl x t hm.2.symm
        | cons c2 m2 =>
          simp at hm
          rcases hm with ⟨rfl, rfl, _⟩
          exact h1 (s ++ r ++ m2) ⟨s, m2, [.inr q, .inl x], r, hr, by simp, rfl⟩

lemma nf_cons_act {p : List Bool} {z : List Letter}
    (hnu : p ≠ u) (hnv : p ≠ v) (hz : NF z) (hnl : NoLeadingInl z) : NF (.inr p :: z) := by
  simpa using nf_append_of_noLeadingInl (nf_single_act hnu hnv) hz hnl

lemma nf_tail_of_cons {c : Letter} {z : List Letter} (h : NF (c :: z)) : NF z := by
  intro w' ⟨s, t, l, r, hr, heq, _⟩
  exact h (c :: s ++ r ++ t) ⟨c :: s, t, l, r, hr, by simp [heq], by simp⟩

lemma split_nf (z : List Letter) (hz : NF z) :
    ∃ (ab : List Bool) (tail : List Letter), z = ab.map .inl ++ tail ∧ NF tail ∧ NoLeadingInl tail := by
  induction z with
  | nil => exact ⟨[], [], rfl, nf_nil, noLeadingInl_nil⟩
  | cons c rest ih =>
    cases c with
    | inl x =>
      rcases ih (nf_tail_of_cons hz) with ⟨ab, tail, hrest, hnf, hnl⟩
      exact ⟨x :: ab, tail, by simp [hrest], hnf, hnl⟩
    | inr p =>
      exact ⟨[], .inr p :: rest, rfl, hz, noLeadingInl_inr p rest⟩

lemma wn_of_single_state
    (h : ∀ p (w : List Bool), P p → WN ([.inr p] ++ w.map .inl)) :
    ∀ W : List Letter, WN W := by
  intro W
  induction W with
  | nil => exact ⟨[], Star.refl [], nf_nil⟩
  | cons c rest ih =>
    rcases ih with ⟨z, hz_star, hz_nf⟩
    rcases split_nf z hz_nf with ⟨ab, tail, rfl, htail_nf, htail_nl⟩
    cases c with
    | inl x =>
      refine ⟨.inl x :: (ab.map .inl ++ tail), ?_, nf_inl_cons x hz_nf⟩
      simpa using hz_star.append_left [.inl x]
    | inr p =>
      by_cases hp : P p
      · rcases h p ab hp with ⟨z', hz'_star, hz'_nf⟩
        refine ⟨z' ++ tail, ?_, nf_append_of_noLeadingInl hz'_nf htail_nf htail_nl⟩
        have h1 : Star (.inr p :: rest) (.inr p :: (ab.map .inl ++ tail)) := by
          simpa using hz_star.append_left [.inr p]
        have h2 : Star (([.inr p] ++ ab.map .inl) ++ tail) (z' ++ tail) :=
          hz'_star.append_right tail
        exact h1.trans (by simpa [List.append_assoc] using h2)
      · refine ⟨.inr p :: (ab.map .inl ++ tail), ?_, nf_inert_cons hp hz_nf⟩
        simpa using hz_star.append_left [.inr p]

/-! ### 4. Computable leftmost-step evaluator and soundness -/

def step1 : List Letter → Option (List Letter)
  | [] => none
  | .inl x :: rest => (step1 rest).map (.inl x :: ·)
  | .inr p :: rest =>
    if p == u then some (v.map .inl ++ rest)
    else if p == v then some (u.map .inl ++ rest)
    else match rest with
      | .inl x :: rest' =>
        if isP p then
          if isP (p ++ [x]) then some (.inr (p ++ [x]) :: rest')
          else some (.inr p :: .inr [x] :: rest')
        else (step1 rest').map (fun r => .inr p :: .inl x :: r)
      | rest => (step1 rest).map (.inr p :: ·)

lemma step1_sound : ∀ {w w' : List Letter}, step1 w = some w' → Step w w'
  | [], _, h => by simp [step1] at h
  | .inl x :: rest, w', h => by
    simp [step1] at h
    rcases h with ⟨r', hr', rfl⟩
    simpa using step_context [.inl x] [] (step1_sound hr')
  | .inr p :: rest, w', h => by
    unfold step1 at h
    split at h
    · rename_i hpu
      have hpu' : p = u := by simpa using hpu
      simp at h
      subst hpu' h
      exact ⟨[], rest, [.inr u], v.map .inl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, rfl⟩
    · rename_i hpu
      have hnu : p ≠ u := by simpa using hpu
      split at h
      · rename_i hpv
        have hpv' : p = v := by simpa using hpv
        simp at h
        subst hpv' h
        exact ⟨[], rest, [.inr v], u.map .inl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl, rfl⟩
      · rename_i hpv
        have hnv : p ≠ v := by simpa using hpv
        cases rest with
        | nil =>
          simp [step1] at h
        | cons c rest' =>
          cases c with
          | inl x =>
            dsimp only at h
            split at h
            · rename_i hpp
              have hp : P p := (isP_iff p).mp hpp
              split at h
              · rename_i hpx
                have hpx' : P (p ++ [x]) := (isP_iff (p ++ [x])).mp hpx
                simp at h; subst h
                exact ⟨[], rest', [.inr p, .inl x], [.inr (p ++ [x])],
                  Or.inl ⟨p, x, hp, hpx', rfl, rfl⟩, rfl, rfl⟩
              · rename_i hpx
                have hpx' : ¬ P (p ++ [x]) := fun hc => hpx ((isP_iff (p ++ [x])).mpr hc)
                simp at h; subst h
                exact ⟨[], rest', [.inr p, .inl x], [.inr p, .inr [x]],
                  Or.inr (Or.inl ⟨p, x, hp, hpx', hnu, hnv, rfl, rfl⟩), rfl, rfl⟩
            · simp at h
              rcases h with ⟨r', hr', rfl⟩
              simpa using step_context [.inr p, .inl x] [] (step1_sound hr')
          | inr q =>
            simp at h
            rcases h with ⟨r', hr', rfl⟩
            simpa using step_context [.inr p] [] (step1_sound hr')

def run : Nat → List Letter → List Letter
  | 0, w => w
  | n + 1, w => match step1 w with
    | none => w
    | some w' => run n w'

lemma run_sound (n : Nat) (w : List Letter) : Star w (run n w) := by
  induction n generalizing w with
  | zero => exact Star.refl w
  | succ n ih =>
    unfold run
    cases h : step1 w with
    | none => exact Star.refl w
    | some w' => exact (Star.single (step1_sound h)).trans (ih w')

lemma star_of_run {w w' : List Letter} (n : Nat) (h : run n w = w') : Star w w' :=
  h ▸ run_sound n w

/-! ### 5. Active states, reachable states, and the 6 prefix-return tokens -/

inductive ActState : Type
  | u1 | u2 | u3 | u4 | u5 | u6 | u7
  | v1 | v2 | v3 | v4
deriving DecidableEq

def ActState.word : ActState → List Bool
  | .u1 => wu1 | .u2 => wu2 | .u3 => wu3 | .u4 => wu4 | .u5 => wu5 | .u6 => wu6 | .u7 => wu7
  | .v1 => wv1 | .v2 => wv2 | .v3 => wv3 | .v4 => wv4

def ActState.side : ActState → List Bool
  | .u1 | .u2 | .u3 | .u4 | .u5 | .u6 | .u7 => v
  | .v1 | .v2 | .v3 | .v4 => u

lemma ActState.not_uv (p : ActState) : p.word ≠ u ∧ p.word ≠ v := by
  cases p <;> decide

lemma ActState.is_P (p : ActState) : P p.word := by
  rw [← isP_iff]; cases p <;> decide

lemma ActState.side_is_uv (p : ActState) : p.side = u ∨ p.side = v := by
  cases p <;> simp [ActState.side]

lemma p_classify {p : List Bool} (hp : P p) :
    p = u ∨ p = v ∨ ∃ pa : ActState, p = pa.word := by
  rcases hp with ⟨hne, hu | hv⟩
  · rcases hu with ⟨t, ht⟩
    cases p with
    | nil => exact absurd rfl hne
    | cons x1 p1 =>
      cases p1 with
      | nil =>
        have hx1 : x1 = a := by
          have := congrArg List.head? ht; simpa [u] using this
        subst hx1; exact Or.inr (Or.inr ⟨.u1, rfl⟩)
      | cons x2 p2 =>
        cases p2 with
        | nil =>
          simp [u] at ht; rcases ht with ⟨rfl, rfl, _⟩
          exact Or.inr (Or.inr ⟨.u2, rfl⟩)
        | cons x3 p3 =>
          cases p3 with
          | nil =>
            simp [u] at ht; rcases ht with ⟨rfl, rfl, rfl, _⟩
            exact Or.inr (Or.inr ⟨.u3, rfl⟩)
          | cons x4 p4 =>
            cases p4 with
            | nil =>
              simp [u] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, _⟩
              exact Or.inr (Or.inr ⟨.u4, rfl⟩)
            | cons x5 p5 =>
              cases p5 with
              | nil =>
                simp [u] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
                exact Or.inr (Or.inr ⟨.u5, rfl⟩)
              | cons x6 p6 =>
                cases p6 with
                | nil =>
                  simp [u] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩
                  exact Or.inr (Or.inr ⟨.u6, rfl⟩)
                | cons x7 p7 =>
                  cases p7 with
                  | nil =>
                    simp [u] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
                    exact Or.inr (Or.inr ⟨.u7, rfl⟩)
                  | cons x8 p8 =>
                    cases p8 with
                    | nil =>
                      simp [u] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
                      exact Or.inl rfl
                    | cons x9 p9 =>
                      have hlen := congrArg List.length ht
                      simp [u] at hlen
  · rcases hv with ⟨t, ht⟩
    cases p with
    | nil => exact absurd rfl hne
    | cons x1 p1 =>
      cases p1 with
      | nil =>
        have hx1 : x1 = b := by
          have := congrArg List.head? ht; simpa [v] using this
        subst hx1; exact Or.inr (Or.inr ⟨.v1, rfl⟩)
      | cons x2 p2 =>
        cases p2 with
        | nil =>
          simp [v] at ht; rcases ht with ⟨rfl, rfl, _⟩
          exact Or.inr (Or.inr ⟨.v2, rfl⟩)
        | cons x3 p3 =>
          cases p3 with
          | nil =>
            simp [v] at ht; rcases ht with ⟨rfl, rfl, rfl, _⟩
            exact Or.inr (Or.inr ⟨.v3, rfl⟩)
          | cons x4 p4 =>
            cases p4 with
            | nil =>
              simp [v] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, _⟩
              exact Or.inr (Or.inr ⟨.v4, rfl⟩)
            | cons x5 p5 =>
              cases p5 with
              | nil =>
                simp [v] at ht; rcases ht with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
                exact Or.inr (Or.inl rfl)
              | cons x6 p6 =>
                have hlen := congrArg List.length ht
                simp [v] at hlen

inductive ReachState : Type
  | u1 | u3 | u5 | u7 | v2 | v3
deriving DecidableEq

@[simp] def ReachState.toAct : ReachState → ActState
  | .u1 => .u1 | .u3 => .u3 | .u5 => .u5 | .u7 => .u7 | .v2 => .v2 | .v3 => .v3

@[simp] def ReachState.word (r : ReachState) : List Bool := r.toAct.word
@[simp] def ReachState.side (r : ReachState) : List Bool := r.toAct.side

def ReachState.slack : ReachState → Nat
  | .u1 => 0 | .u3 => 0 | .v3 => 0
  | .u5 => 1
  | .u7 => 2 | .v2 => 2

inductive Tok : Type
  | a | ba | aba | baa | babaa | bababaa
deriving DecidableEq

def Tok.word : Tok → List Bool
  | .a => [OMA.S_wp1m_abababaa_baaba.a]
  | .ba => [b, OMA.S_wp1m_abababaa_baaba.a]
  | .aba => [OMA.S_wp1m_abababaa_baaba.a, b, OMA.S_wp1m_abababaa_baaba.a]
  | .baa => [b, OMA.S_wp1m_abababaa_baaba.a, OMA.S_wp1m_abababaa_baaba.a]
  | .babaa => [b, OMA.S_wp1m_abababaa_baaba.a, b, OMA.S_wp1m_abababaa_baaba.a, OMA.S_wp1m_abababaa_baaba.a]
  | .bababaa => [b, OMA.S_wp1m_abababaa_baaba.a, b, OMA.S_wp1m_abababaa_baaba.a, b, OMA.S_wp1m_abababaa_baaba.a, OMA.S_wp1m_abababaa_baaba.a]

def toksWord (ts : List Tok) : List Bool := ts.flatMap Tok.word

lemma toksWord_nil : toksWord [] = [] := rfl
lemma toksWord_cons (t : Tok) (ts : List Tok) :
    toksWord (t :: ts) = t.word ++ toksWord ts := rfl
lemma toksWord_append (ts1 ts2 : List Tok) :
    toksWord (ts1 ++ ts2) = toksWord ts1 ++ toksWord ts2 :=
  List.flatMap_append

/-! ### 6. Concrete finite reduction tables (verified by `rfl` on `run`) -/

def feedUVResult : ActState → List Tok ⊕ List ReachState
  | .u5 => .inl [.ba]
  | .u7 => .inl [.bababaa]
  | .v2 => .inl [.babaa]
  | .v3 => .inl [.aba]
  | .v4 => .inl [.bababaa]
  | .u1 => .inr [.u3, .u3]
  | .u2 => .inr [.u7, .v3]
  | .u3 => .inr [.u5, .u3]
  | .u4 => .inr [.u7, .v2, .v3]
  | .u6 => .inr [.u7, .v2, .v2, .v3]
  | .v1 => .inr [.v2, .v2, .v2, .v3]

def feedUVTarget (p : ActState) : List Letter :=
  match feedUVResult p with
  | .inl ts => (p.side ++ toksWord ts).map .inl
  | .inr qs => qs.map (fun q => .inr q.word)

lemma star_feed_uv (p : ActState) {uv : List Bool} (huv : uv = u ∨ uv = v) :
    Star ([.inr p.word] ++ uv.map .inl) (feedUVTarget p) := by
  rcases huv with rfl | rfl <;> cases p <;> exact star_of_run 14 rfl

def tokStepResult : ReachState → Tok → List Tok ⊕ List ReachState
  | .u1, .a       => .inr [.u1, .u1]
  | .u1, .ba      => .inr [.u3]
  | .u1, .aba     => .inr [.u1, .u3]
  | .u1, .baa     => .inr [.u3, .u1]
  | .u1, .babaa   => .inr [.u5, .u1]
  | .u1, .bababaa => .inl []
  | .u3, .a       => .inr [.u3, .u1]
  | .u3, .ba      => .inr [.u5]
  | .u3, .aba     => .inr [.u3, .u3]
  | .u3, .baa     => .inr [.u5, .u1]
  | .u3, .babaa   => .inl []
  | .u3, .bababaa => .inr [.u7, .v3]
  | .u5, .a       => .inr [.u5, .u1]
  | .u5, .ba      => .inr [.u7]
  | .u5, .aba     => .inr [.u5, .u3]
  | .u5, .baa     => .inl []
  | .u5, .babaa   => .inr [.u7, .v3]
  | .u5, .bababaa => .inr [.u7, .v2, .v3]
  | .u7, .a       => .inl []
  | .u7, .ba      => .inr [.u7, .v2]
  | .u7, .aba     => .inl [.ba]
  | .u7, .baa     => .inr [.u7, .v3]
  | .u7, .babaa   => .inr [.u7, .v2, .v3]
  | .u7, .bababaa => .inr [.u7, .v2, .v2, .v3]
  | .v2, .a       => .inr [.v3]
  | .v2, .ba      => .inr [.v2, .v2]
  | .v2, .aba     => .inl []
  | .v2, .baa     => .inr [.v2, .v3]
  | .v2, .babaa   => .inr [.v2, .v2, .v3]
  | .v2, .bababaa => .inr [.v2, .v2, .v2, .v3]
  | .v3, .a       => .inr [.v3, .u1]
  | .v3, .ba      => .inl []
  | .v3, .aba     => .inr [.v3, .u3]
  | .v3, .baa     => .inl [.a]
  | .v3, .babaa   => .inl [.baa]
  | .v3, .bababaa => .inl [.babaa]

def tokStepTarget (p : ReachState) (t : Tok) : List Letter :=
  match tokStepResult p t with
  | .inl ts => (p.side ++ toksWord ts).map .inl
  | .inr qs => qs.map (fun q => .inr q.word)

lemma star_tok_step (p : ReachState) (t : Tok) :
    Star ([.inr p.word] ++ t.word.map .inl) (tokStepTarget p t) := by
  cases p <;> cases t <;> exact star_of_run 10 rfl

/-! ### 7. Prefix-return invariant and lexicographic induction -/

def Stuck (w : List Letter) : Prop :=
  ∃ z, Star w z ∧ NF z ∧ NoLeadingInl z

def RetSmall (p : ActState) (w : List Letter) (n : Nat) : Prop :=
  ∃ ts' rem', Star w ((p.side ++ toksWord ts' ++ rem').map .inl) ∧ rem'.length < n

def RetBound (p : ReachState) (ts : List Tok) (rem : List Bool) : Prop :=
  ∃ ts', Star ([.inr p.word] ++ (toksWord ts ++ rem).map .inl)
              ((p.side ++ toksWord ts' ++ rem).map .inl)
         ∧ ts'.length ≤ ts.length + p.slack

def GoodAct (p : ActState) (rem : List Bool) : Prop :=
  Stuck ([.inr p.word] ++ rem.map .inl) ∨ RetSmall p ([.inr p.word] ++ rem.map .inl) rem.length

def GoodReach (p : ReachState) (ts : List Tok) (rem : List Bool) : Prop :=
  Stuck ([.inr p.word] ++ (toksWord ts ++ rem).map .inl) ∨
  RetSmall p.toAct ([.inr p.word] ++ (toksWord ts ++ rem).map .inl) rem.length ∨
  RetBound p ts rem

lemma stuck_of_star {w1 w2 : List Letter} (hs : Star w1 w2) (h : Stuck w2) : Stuck w1 := by
  rcases h with ⟨z, hz, hnf, hnl⟩
  exact ⟨z, hs.trans hz, hnf, hnl⟩

lemma retSmall_of_star {p : ActState} {w1 w2 : List Letter} {n : Nat}
    (hs : Star w1 w2) (h : RetSmall p w2 n) : RetSmall p w1 n := by
  rcases h with ⟨ts', rem', hz, hlen⟩
  exact ⟨ts', rem', hs.trans hz, hlen⟩

lemma stuck_cons_act (p : ActState) {w : List Letter} (h : Stuck w) :
    Stuck (.inr p.word :: w) := by
  rcases h with ⟨z, hz, hnf, hnl⟩
  have ⟨hnu, hnv⟩ := p.not_uv
  exact ⟨.inr p.word :: z, by simpa using hz.append_left [.inr p.word],
    nf_cons_act hnu hnv hnf hnl, noLeadingInl_inr p.word z⟩

lemma stuck_prepend_reach (qs : List ReachState) {w : List Letter} (h : Stuck w) :
    Stuck (qs.map (fun q => .inr q.word) ++ w) := by
  induction qs with
  | nil => simpa using h
  | cons q qs ih =>
    simpa [ReachState.word] using stuck_cons_act q.toAct ih

lemma star_fast_uv {p : ActState} {tok : Tok} (hfast : feedUVResult p = .inl [tok])
    {uv : List Bool} (huv : uv = u ∨ uv = v) (ts : List Tok) (rem : List Bool) :
    Star ([.inr p.word] ++ (uv ++ toksWord ts ++ rem).map .inl)
         ((p.side ++ toksWord (tok :: ts) ++ rem).map .inl) := by
  have h1 := (star_feed_uv p huv).append_right ((toksWord ts ++ rem).map .inl)
  have h2 : feedUVTarget p = (p.side ++ tok.word).map .inl := by
    simp [feedUVTarget, hfast, toksWord]
  rw [h2] at h1
  simpa [toksWord_cons, List.map_append, List.append_assoc] using h1

lemma star_stack_uv {p : ActState} {qs : List ReachState} (hstk : feedUVResult p = .inr qs)
    {uv : List Bool} (huv : uv = u ∨ uv = v) (ts : List Tok) (rem : List Bool) :
    Star ([.inr p.word] ++ (uv ++ toksWord ts ++ rem).map .inl)
         (qs.map (fun q => .inr q.word) ++ (toksWord ts ++ rem).map .inl) := by
  have h1 := (star_feed_uv p huv).append_right ((toksWord ts ++ rem).map .inl)
  have h2 : feedUVTarget p = qs.map (fun q => .inr q.word) := by
    simp [feedUVTarget, hstk]
  rw [h2] at h1
  simpa [List.map_append, List.append_assoc] using h1

/-- From the outer IH (for all `rem'` of length `< n`), feeding `(uv ++ toksWord ts ++ rem1)`
    with `rem1.length < n` to any `ActState` either gets stuck or returns a prefix with
    remaining suffix length `< n`. -/
lemma feed_act_small {n : Nat}
    (ihR : ∀ rem' : List Bool, rem'.length < n → ∀ q : ReachState, ∀ ts : List Tok, GoodReach q ts rem')
    (p : ActState) {uv : List Bool} (huv : uv = u ∨ uv = v)
    (ts : List Tok) (rem1 : List Bool) (hrem1 : rem1.length < n) :
    Stuck ([.inr p.word] ++ (uv ++ toksWord ts ++ rem1).map .inl) ∨
    RetSmall p ([.inr p.word] ++ (uv ++ toksWord ts ++ rem1).map .inl) n := by
  have handle_reach : ∀ (q : ReachState) (ts0 : List Tok) (r0 : List Bool), r0.length < n →
      Stuck ([.inr q.word] ++ (toksWord ts0 ++ r0).map .inl) ∨
      RetSmall q.toAct ([.inr q.word] ++ (toksWord ts0 ++ r0).map .inl) n := by
    intro q ts0 r0 hr0
    rcases ihR r0 hr0 q ts0 with hst | ⟨ts', rem', hst, hlt⟩ | ⟨ts', hst, _⟩
    · exact Or.inl hst
    · exact Or.inr ⟨ts', rem', hst, lt_trans hlt hr0⟩
    · exact Or.inr ⟨ts', r0, hst, hr0⟩
  cases p with
  | u5 =>
    exact Or.inr ⟨.ba :: ts, rem1, star_fast_uv rfl huv ts rem1, hrem1⟩
  | u7 =>
    exact Or.inr ⟨.bababaa :: ts, rem1, star_fast_uv rfl huv ts rem1, hrem1⟩
  | v2 =>
    exact Or.inr ⟨.babaa :: ts, rem1, star_fast_uv rfl huv ts rem1, hrem1⟩
  | v3 =>
    exact Or.inr ⟨.aba :: ts, rem1, star_fast_uv rfl huv ts rem1, hrem1⟩
  | v4 =>
    exact Or.inr ⟨.bababaa :: ts, rem1, star_fast_uv rfl huv ts rem1, hrem1⟩
  | u3 =>
    have h0 : Star ([.inr ActState.u3.word] ++ (uv ++ toksWord ts ++ rem1).map .inl)
        ([.inr ReachState.u5.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts ++ rem1).map .inl)) := by
      simpa [List.append_assoc] using star_stack_uv (p := .u3) rfl huv ts rem1
    rcases handle_reach .u3 ts rem1 hrem1 with hst | ⟨ts2, rem2, hst, hlt2⟩
    · exact Or.inl (stuck_of_star h0 (stuck_cons_act .u5 hst))
    · have h1 := h0.trans (hst.append_left [.inr ReachState.u5.word])
      have h2 := star_fast_uv (p := .u5) rfl (ActState.side_is_uv .u3) ts2 rem2
      exact Or.inr ⟨.ba :: ts2, rem2, h1.trans (by simpa [ReachState.word, ActState.side] using h2), hlt2⟩
  | u1 =>
    have h0 : Star ([.inr ActState.u1.word] ++ (uv ++ toksWord ts ++ rem1).map .inl)
        ([.inr ReachState.u3.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts ++ rem1).map .inl)) := by
      simpa [List.append_assoc] using star_stack_uv (p := .u1) rfl huv ts rem1
    rcases handle_reach .u3 ts rem1 hrem1 with hst | ⟨ts2, rem2, hst, hlt2⟩
    · exact Or.inl (stuck_of_star h0 (stuck_cons_act .u3 hst))
    · have h1 := h0.trans (hst.append_left [.inr ReachState.u3.word])
      have h2 : Star ([.inr ActState.u3.word] ++ (ActState.u3.side ++ toksWord ts2 ++ rem2).map .inl)
          ([.inr ReachState.u5.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts2 ++ rem2).map .inl)) := by
        simpa [List.append_assoc] using star_stack_uv (p := .u3) rfl (ActState.side_is_uv .u3) ts2 rem2
      have h12 : Star ([.inr ActState.u1.word] ++ (uv ++ toksWord ts ++ rem1).map .inl)
          ([.inr ReachState.u5.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts2 ++ rem2).map .inl)) :=
        h1.trans (by simpa using h2)
      rcases handle_reach .u3 ts2 rem2 hlt2 with hst3 | ⟨ts3, rem3, hst3, hlt3⟩
      · exact Or.inl (stuck_of_star h12 (stuck_cons_act .u5 hst3))
      · have h3 := h12.trans (hst3.append_left [.inr ReachState.u5.word])
        have h4 := star_fast_uv (p := .u5) rfl (ActState.side_is_uv .u3) ts3 rem3
        exact Or.inr ⟨.ba :: ts3, rem3, h3.trans (by simpa [ReachState.word, ActState.side] using h4), hlt3⟩
  | u2 =>
    have h0 : Star ([.inr ActState.u2.word] ++ (uv ++ toksWord ts ++ rem1).map .inl)
        ([.inr ReachState.u7.word] ++ ([.inr ReachState.v3.word] ++ (toksWord ts ++ rem1).map .inl)) := by
      simpa [List.append_assoc] using star_stack_uv (p := .u2) rfl huv ts rem1
    rcases handle_reach .v3 ts rem1 hrem1 with hst | ⟨ts2, rem2, hst, hlt2⟩
    · exact Or.inl (stuck_of_star h0 (stuck_cons_act .u7 hst))
    · have h1 := h0.trans (hst.append_left [.inr ReachState.u7.word])
      have h2 := star_fast_uv (p := .u7) rfl (ActState.side_is_uv .v3) ts2 rem2
      exact Or.inr ⟨.bababaa :: ts2, rem2, h1.trans (by simpa [ReachState.word, ActState.side] using h2), hlt2⟩
  | u4 =>
    have h0 : Star ([.inr ActState.u4.word] ++ (uv ++ toksWord ts ++ rem1).map .inl)
        ([.inr ReachState.u7.word, .inr ReachState.v2.word] ++
          ([.inr ReachState.v3.word] ++ (toksWord ts ++ rem1).map .inl)) := by
      simpa [List.append_assoc] using star_stack_uv (p := .u4) rfl huv ts rem1
    rcases handle_reach .v3 ts rem1 hrem1 with hst | ⟨ts2, rem2, hst, hlt2⟩
    · exact Or.inl (stuck_of_star h0 (stuck_prepend_reach [.u7, .v2] hst))
    · have h1 := h0.trans (hst.append_left [.inr ReachState.u7.word, .inr ReachState.v2.word])
      have h2 := (star_fast_uv (p := .v2) rfl (ActState.side_is_uv .v3) ts2 rem2).append_left [.inr ReachState.u7.word]
      have h3 := star_fast_uv (p := .u7) rfl (ActState.side_is_uv .v2) (.babaa :: ts2) rem2
      refine Or.inr ⟨.bababaa :: .babaa :: ts2, rem2, ?_, hlt2⟩
      exact (h1.trans (by simpa [ReachState.word, List.append_assoc] using h2)).trans
        (by simpa [ReachState.word, ActState.side] using h3)
  | u6 =>
    have h0 : Star ([.inr ActState.u6.word] ++ (uv ++ toksWord ts ++ rem1).map .inl)
        ([.inr ReachState.u7.word, .inr ReachState.v2.word, .inr ReachState.v2.word] ++
          ([.inr ReachState.v3.word] ++ (toksWord ts ++ rem1).map .inl)) := by
      simpa [List.append_assoc] using star_stack_uv (p := .u6) rfl huv ts rem1
    rcases handle_reach .v3 ts rem1 hrem1 with hst | ⟨ts2, rem2, hst, hlt2⟩
    · exact Or.inl (stuck_of_star h0 (stuck_prepend_reach [.u7, .v2, .v2] hst))
    · have h1 := h0.trans (hst.append_left [.inr ReachState.u7.word, .inr ReachState.v2.word, .inr ReachState.v2.word])
      have h2 := (star_fast_uv (p := .v2) rfl (ActState.side_is_uv .v3) ts2 rem2).append_left
        [.inr ReachState.u7.word, .inr ReachState.v2.word]
      have h3 := (star_fast_uv (p := .v2) rfl (ActState.side_is_uv .v2) (.babaa :: ts2) rem2).append_left
        [.inr ReachState.u7.word]
      have h4 := star_fast_uv (p := .u7) rfl (ActState.side_is_uv .v2) (.babaa :: .babaa :: ts2) rem2
      refine Or.inr ⟨.bababaa :: .babaa :: .babaa :: ts2, rem2, ?_, hlt2⟩
      exact ((h1.trans (by simpa [ReachState.word, List.append_assoc] using h2)).trans
        (by simpa [ReachState.word, List.append_assoc] using h3)).trans
        (by simpa [ReachState.word, ActState.side] using h4)
  | v1 =>
    have h0 : Star ([.inr ActState.v1.word] ++ (uv ++ toksWord ts ++ rem1).map .inl)
        ([.inr ReachState.v2.word, .inr ReachState.v2.word, .inr ReachState.v2.word] ++
          ([.inr ReachState.v3.word] ++ (toksWord ts ++ rem1).map .inl)) := by
      simpa [List.append_assoc] using star_stack_uv (p := .v1) rfl huv ts rem1
    rcases handle_reach .v3 ts rem1 hrem1 with hst | ⟨ts2, rem2, hst, hlt2⟩
    · exact Or.inl (stuck_of_star h0 (stuck_prepend_reach [.v2, .v2, .v2] hst))
    · have h1 := h0.trans (hst.append_left [.inr ReachState.v2.word, .inr ReachState.v2.word, .inr ReachState.v2.word])
      have h2 := (star_fast_uv (p := .v2) rfl (ActState.side_is_uv .v3) ts2 rem2).append_left
        [.inr ReachState.v2.word, .inr ReachState.v2.word]
      have h3 := (star_fast_uv (p := .v2) rfl (ActState.side_is_uv .v2) (.babaa :: ts2) rem2).append_left
        [.inr ReachState.v2.word]
      have h4 := star_fast_uv (p := .v2) rfl (ActState.side_is_uv .v2) (.babaa :: .babaa :: ts2) rem2
      refine Or.inr ⟨.babaa :: .babaa :: .babaa :: ts2, rem2, ?_, hlt2⟩
      exact ((h1.trans (by simpa [ReachState.word, List.append_assoc] using h2)).trans
        (by simpa [ReachState.word, List.append_assoc] using h3)).trans
        (by simpa [ReachState.word, ActState.side] using h4)

/-- Step A of outer induction: `GoodAct p rem` for all 11 active states. -/
lemma goodAct_step {rem : List Bool}
    (ihA : ∀ rem' : List Bool, rem'.length < rem.length → ∀ p : ActState, GoodAct p rem')
    (ihR : ∀ rem' : List Bool, rem'.length < rem.length → ∀ q : ReachState, ∀ ts : List Tok, GoodReach q ts rem')
    (p : ActState) : GoodAct p rem := by
  cases rem with
  | nil =>
    left
    have ⟨hnu, hnv⟩ := p.not_uv
    exact ⟨[.inr p.word], Star.refl _, nf_single_act hnu hnv, noLeadingInl_inr p.word []⟩
  | cons x rem1 =>
    have hlt : rem1.length < (x :: rem1).length := Nat.lt_succ_self _
    by_cases hpx : P (p.word ++ [x])
    · have hstep1 : Star ([.inr p.word] ++ (x :: rem1).map .inl)
          ([.inr (p.word ++ [x])] ++ rem1.map .inl) := by
        refine Star.single ⟨[], rem1.map .inl, [.inr p.word, .inl x], [.inr (p.word ++ [x])],
          Or.inl ⟨p.word, x, p.is_P, hpx, rfl, rfl⟩, ?_, ?_⟩ <;> simp
      rcases p_classify hpx with hu | hv | ⟨p', hp'⟩
      · have hside : p.side = v := by
          cases p <;> cases x <;> simp [ActState.word, ActState.side, wu1, wu2, wu3, wu4, wu5, wu6, wu7,
            wv1, wv2, wv3, wv4, u, a, b] at hu ⊢
        have hstep2 : Star ([.inr (p.word ++ [x])] ++ rem1.map .inl) ((v ++ rem1).map .inl) := by
          rw [hu]
          refine Star.single ⟨[], rem1.map .inl, [.inr u], v.map .inl,
            Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp, by simp⟩
        exact Or.inr ⟨[], rem1, hstep1.trans (by simpa [hside, toksWord] using hstep2), hlt⟩
      · have hside : p.side = u := by
          cases p <;> cases x <;> simp [ActState.word, ActState.side, wu1, wu2, wu3, wu4, wu5, wu6, wu7,
            wv1, wv2, wv3, wv4, v, a, b] at hv ⊢
        have hstep2 : Star ([.inr (p.word ++ [x])] ++ rem1.map .inl) ((u ++ rem1).map .inl) := by
          rw [hv]
          refine Star.single ⟨[], rem1.map .inl, [.inr v], u.map .inl,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by simp, by simp⟩
        exact Or.inr ⟨[], rem1, hstep1.trans (by simpa [hside, toksWord] using hstep2), hlt⟩
      · have hside : p'.side = p.side := by
          cases p <;> cases x <;> cases p' <;>
            simp [ActState.word, ActState.side, wu1, wu2, wu3, wu4, wu5, wu6, wu7, wv1, wv2, wv3, wv4, a, b] at hp' ⊢
        rw [hp'] at hstep1
        rcases ihA rem1 hlt p' with hst | ⟨ts', rem', hst, hlt'⟩
        · exact Or.inl (stuck_of_star hstep1 hst)
        · exact Or.inr ⟨ts', rem', hstep1.trans (by simpa [hside] using hst), lt_trans hlt' hlt⟩
    · have ⟨hnu, hnv⟩ := p.not_uv
      let qx : ActState := if x then .v1 else .u1
      have hqx : qx.word = [x] := by cases x <;> rfl
      have hstep1 : Star ([.inr p.word] ++ (x :: rem1).map .inl)
          ([.inr p.word] ++ ([.inr qx.word] ++ rem1.map .inl)) := by
        rw [hqx]
        refine Star.single ⟨[], rem1.map .inl, [.inr p.word, .inl x], [.inr p.word, .inr [x]],
          Or.inr (Or.inl ⟨p.word, x, p.is_P, hpx, hnu, hnv, rfl, rfl⟩), ?_, ?_⟩ <;> simp
      rcases ihA rem1 hlt qx with hst | ⟨ts1, rem1', hst, hlt1⟩
      · exact Or.inl (stuck_of_star hstep1 (stuck_cons_act p hst))
      · have h1 := hstep1.trans (hst.append_left [.inr p.word])
        rcases feed_act_small ihR p qx.side_is_uv ts1 rem1' (lt_trans hlt1 hlt) with hst2 | hret2
        · exact Or.inl (stuck_of_star h1 hst2)
        · exact Or.inr (retSmall_of_star h1 hret2)

/-! ### 8. Inner induction helpers for `GoodReach` (6 reachable states × 6 tokens) -/

/-- Helper when `tokStepResult p t = .inl out_toks` with `out_toks.length ≤ 1`. -/
lemma reach_direct {p : ReachState} {t : Tok} {rest : List Tok} {rem : List Bool}
    {out_toks : List Tok}
    (htok : tokStepResult p t = .inl out_toks) (hlen : out_toks.length ≤ 1) :
    GoodReach p (t :: rest) rem := by
  right; right
  refine ⟨out_toks ++ rest, ?_, ?_⟩
  · have h1 := (star_tok_step p t).append_right ((toksWord rest ++ rem).map .inl)
    have h2 : tokStepTarget p t = (p.side ++ toksWord out_toks).map .inl := by
      simp [tokStepTarget, htok]
    rw [h2] at h1
    simpa [toksWord_cons, toksWord_append, List.map_append, List.append_assoc] using h1
  · simp; omega

/-- Helper when `tokStepResult p t = .inr [bot]` (single state, no upper stack). -/
lemma reach_single {p bot : ReachState} {t : Tok} {rest : List Tok} {rem : List Bool}
    (htok : tokStepResult p t = .inr [bot])
    (hside : bot.side = p.side) (hslack : bot.slack ≤ p.slack + 1)
    (hbot : GoodReach bot rest rem) :
    GoodReach p (t :: rest) rem := by
  simp at hside
  have h0 : Star ([.inr p.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
      ([.inr bot.word] ++ (toksWord rest ++ rem).map .inl) := by
    have h1 := (star_tok_step p t).append_right ((toksWord rest ++ rem).map .inl)
    have h2 : tokStepTarget p t = [.inr bot.word] := by simp [tokStepTarget, htok]
    rw [h2] at h1
    simpa [toksWord_cons, List.map_append, List.append_assoc] using h1
  rcases hbot with hst | ⟨ts', rem', hst, hlt⟩ | ⟨ts', hst, hlen⟩
  · exact Or.inl (stuck_of_star h0 hst)
  · exact Or.inr (Or.inl ⟨ts', rem', h0.trans (by simpa [hside] using hst), hlt⟩)
  · refine Or.inr (Or.inr ⟨ts', h0.trans (by simpa [hside] using hst), ?_⟩)
    simp; omega

/-- Helper when `tokStepResult p t = .inr [f1, bot]` with `f1` fast. -/
lemma reach_fast1 {p f1 bot : ReachState} {tok1 : Tok} {t : Tok} {rest : List Tok} {rem : List Bool}
    (htok : tokStepResult p t = .inr [f1, bot])
    (hfast1 : feedUVResult f1.toAct = .inl [tok1])
    (hside : f1.side = p.side) (hslack : bot.slack ≤ p.slack)
    (hbot : GoodReach bot rest rem) :
    GoodReach p (t :: rest) rem := by
  simp at hside
  have h0 : Star ([.inr p.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
      ([.inr f1.word] ++ ([.inr bot.word] ++ (toksWord rest ++ rem).map .inl)) := by
    have h1 := (star_tok_step p t).append_right ((toksWord rest ++ rem).map .inl)
    have h2 : tokStepTarget p t = [.inr f1.word, .inr bot.word] := by simp [tokStepTarget, htok]
    rw [h2] at h1
    simpa [toksWord_cons, List.map_append, List.append_assoc] using h1
  rcases hbot with hst | ⟨ts', rem', hst, hlt⟩ | ⟨ts', hst, hlen⟩
  · exact Or.inl (stuck_of_star h0 (stuck_cons_act f1.toAct hst))
  · have h1 := h0.trans (hst.append_left [.inr f1.word])
    have h2 := star_fast_uv hfast1 bot.toAct.side_is_uv ts' rem'
    exact Or.inr (Or.inl ⟨tok1 :: ts', rem', h1.trans (by simpa [hside] using h2), hlt⟩)
  · have h1 := h0.trans (hst.append_left [.inr f1.word])
    have h2 := star_fast_uv hfast1 bot.toAct.side_is_uv ts' rem
    refine Or.inr (Or.inr ⟨tok1 :: ts', h1.trans (by simpa [hside] using h2), ?_⟩)
    simp; omega

/-- Helper when `tokStepResult p t = .inr [f1, f2, bot]` with `f1, f2` fast. -/
lemma reach_fast2 {p f1 f2 bot : ReachState} {tok1 tok2 : Tok} {t : Tok}
    {rest : List Tok} {rem : List Bool}
    (htok : tokStepResult p t = .inr [f1, f2, bot])
    (hfast1 : feedUVResult f1.toAct = .inl [tok1])
    (hfast2 : feedUVResult f2.toAct = .inl [tok2])
    (hside : f1.side = p.side) (hslack : bot.slack + 1 ≤ p.slack)
    (hbot : GoodReach bot rest rem) :
    GoodReach p (t :: rest) rem := by
  simp at hside
  have h0 : Star ([.inr p.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
      ([.inr f1.word, .inr f2.word] ++ ([.inr bot.word] ++ (toksWord rest ++ rem).map .inl)) := by
    have h1 := (star_tok_step p t).append_right ((toksWord rest ++ rem).map .inl)
    have h2 : tokStepTarget p t = [.inr f1.word, .inr f2.word, .inr bot.word] := by
      simp [tokStepTarget, htok]
    rw [h2] at h1
    simpa [toksWord_cons, List.map_append, List.append_assoc] using h1
  rcases hbot with hst | ⟨ts', rem', hst, hlt⟩ | ⟨ts', hst, hlen⟩
  · exact Or.inl (stuck_of_star h0 (stuck_prepend_reach [f1, f2] hst))
  · have h1 := h0.trans (hst.append_left [.inr f1.word, .inr f2.word])
    have h2 := (star_fast_uv hfast2 bot.toAct.side_is_uv ts' rem').append_left [.inr f1.word]
    have h3 := star_fast_uv hfast1 f2.toAct.side_is_uv (tok2 :: ts') rem'
    refine Or.inr (Or.inl ⟨tok1 :: tok2 :: ts', rem', ?_, hlt⟩)
    exact (h1.trans (by simpa [List.append_assoc] using h2)).trans
      (by simpa [hside] using h3)
  · have h1 := h0.trans (hst.append_left [.inr f1.word, .inr f2.word])
    have h2 := (star_fast_uv hfast2 bot.toAct.side_is_uv ts' rem).append_left [.inr f1.word]
    have h3 := star_fast_uv hfast1 f2.toAct.side_is_uv (tok2 :: ts') rem
    refine Or.inr (Or.inr ⟨tok1 :: tok2 :: ts', ?_, ?_⟩)
    · exact (h1.trans (by simpa [List.append_assoc] using h2)).trans
        (by simpa [hside] using h3)
    · simp; omega

/-- Helper when `tokStepResult p t = .inr [f1, f2, f3, bot]` with `f1, f2, f3` fast. -/
lemma reach_fast3 {p f1 f2 f3 bot : ReachState} {tok1 tok2 tok3 : Tok} {t : Tok}
    {rest : List Tok} {rem : List Bool}
    (htok : tokStepResult p t = .inr [f1, f2, f3, bot])
    (hfast1 : feedUVResult f1.toAct = .inl [tok1])
    (hfast2 : feedUVResult f2.toAct = .inl [tok2])
    (hfast3 : feedUVResult f3.toAct = .inl [tok3])
    (hside : f1.side = p.side) (hslack : bot.slack + 2 ≤ p.slack)
    (hbot : GoodReach bot rest rem) :
    GoodReach p (t :: rest) rem := by
  simp at hside
  have h0 : Star ([.inr p.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
      ([.inr f1.word, .inr f2.word, .inr f3.word] ++
        ([.inr bot.word] ++ (toksWord rest ++ rem).map .inl)) := by
    have h1 := (star_tok_step p t).append_right ((toksWord rest ++ rem).map .inl)
    have h2 : tokStepTarget p t = [.inr f1.word, .inr f2.word, .inr f3.word, .inr bot.word] := by
      simp [tokStepTarget, htok]
    rw [h2] at h1
    simpa [toksWord_cons, List.map_append, List.append_assoc] using h1
  rcases hbot with hst | ⟨ts', rem', hst, hlt⟩ | ⟨ts', hst, hlen⟩
  · exact Or.inl (stuck_of_star h0 (stuck_prepend_reach [f1, f2, f3] hst))
  · have h1 := h0.trans (hst.append_left [.inr f1.word, .inr f2.word, .inr f3.word])
    have h2 := (star_fast_uv hfast3 bot.toAct.side_is_uv ts' rem').append_left [.inr f1.word, .inr f2.word]
    have h3 := (star_fast_uv hfast2 f3.toAct.side_is_uv (tok3 :: ts') rem').append_left [.inr f1.word]
    have h4 := star_fast_uv hfast1 f2.toAct.side_is_uv (tok2 :: tok3 :: ts') rem'
    refine Or.inr (Or.inl ⟨tok1 :: tok2 :: tok3 :: ts', rem', ?_, hlt⟩)
    exact ((h1.trans (by simpa [List.append_assoc] using h2)).trans
      (by simpa [List.append_assoc] using h3)).trans
      (by simpa [hside] using h4)
  · have h1 := h0.trans (hst.append_left [.inr f1.word, .inr f2.word, .inr f3.word])
    have h2 := (star_fast_uv hfast3 bot.toAct.side_is_uv ts' rem).append_left [.inr f1.word, .inr f2.word]
    have h3 := (star_fast_uv hfast2 f3.toAct.side_is_uv (tok3 :: ts') rem).append_left [.inr f1.word]
    have h4 := star_fast_uv hfast1 f2.toAct.side_is_uv (tok2 :: tok3 :: ts') rem
    refine Or.inr (Or.inr ⟨tok1 :: tok2 :: tok3 :: ts', ?_, ?_⟩)
    · exact ((h1.trans (by simpa [List.append_assoc] using h2)).trans
        (by simpa [List.append_assoc] using h3)).trans
        (by simpa [hside] using h4)
    · simp; omega

/-- Helper when `tokStepResult p t = .inr [.u3, bot]` with `bot.slack = 0` and `p.side = v`. -/
lemma reach_upper_u3 {p bot : ReachState} {t : Tok} {rest : List Tok} {rem : List Bool}
    (ihR : ∀ rem' : List Bool, rem'.length < rem.length → ∀ q : ReachState, ∀ ts : List Tok, GoodReach q ts rem')
    (ihK : ∀ ts' : List Tok, ts'.length < (t :: rest).length → ∀ q : ReachState, GoodReach q ts' rem)
    (htok : tokStepResult p t = .inr [.u3, bot])
    (hside : p.side = v) (hbot_slack : bot.slack = 0) :
    GoodReach p (t :: rest) rem := by
  have hside' : p.toAct.side = v := by simpa using hside
  have h0 : Star ([.inr p.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
      ([.inr ReachState.u3.word] ++ ([.inr bot.word] ++ (toksWord rest ++ rem).map .inl)) := by
    have h1 := (star_tok_step p t).append_right ((toksWord rest ++ rem).map .inl)
    have h2 : tokStepTarget p t = [.inr ReachState.u3.word, .inr bot.word] := by
      simp [tokStepTarget, htok]
    rw [h2] at h1
    simpa [toksWord_cons, List.map_append, List.append_assoc] using h1
  rcases ihK rest (Nat.lt_succ_self _) bot with hst | ⟨ts1, rem1, hst, hlt1⟩ | ⟨ts1, hst, hlen1⟩
  · exact Or.inl (stuck_of_star h0 (stuck_cons_act .u3 hst))
  · have h1 := h0.trans (hst.append_left [.inr ReachState.u3.word])
    rcases feed_act_small ihR .u3 bot.toAct.side_is_uv ts1 rem1 hlt1 with hst2 | ⟨ts2, rem2, hst2, hlt2⟩
    · exact Or.inl (stuck_of_star h1 (by simpa using hst2))
    · exact Or.inr (Or.inl ⟨ts2, rem2, h1.trans (by rw [hside']; simpa [ActState.side] using hst2), hlt2⟩)
  · have h1 := h0.trans (hst.append_left [.inr ReachState.u3.word])
    have h2 : Star ([.inr ActState.u3.word] ++ (bot.side ++ toksWord ts1 ++ rem).map .inl)
        ([.inr ReachState.u5.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts1 ++ rem).map .inl)) := by
      simpa [List.append_assoc] using star_stack_uv (p := .u3) rfl bot.toAct.side_is_uv ts1 rem
    have h12 : Star ([.inr p.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
        ([.inr ReachState.u5.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts1 ++ rem).map .inl)) :=
      h1.trans (by simpa using h2)
    have hlt_ts1 : ts1.length < (t :: rest).length := by simp; omega
    rcases ihK ts1 hlt_ts1 .u3 with hst2 | ⟨ts2, rem2, hst2, hlt2⟩ | ⟨ts2, hst2, hlen2⟩
    · exact Or.inl (stuck_of_star h12 (stuck_cons_act .u5 hst2))
    · have h3 := h12.trans (hst2.append_left [.inr ReachState.u5.word])
      have h4 := star_fast_uv (p := .u5) rfl (ActState.side_is_uv .u3) ts2 rem2
      exact Or.inr (Or.inl ⟨.ba :: ts2, rem2, h3.trans (by rw [hside']; simpa [ActState.side] using h4), hlt2⟩)
    · have h3 := h12.trans (hst2.append_left [.inr ReachState.u5.word])
      have h4 := star_fast_uv (p := .u5) rfl (ActState.side_is_uv .u3) ts2 rem
      refine Or.inr (Or.inr ⟨.ba :: ts2, h3.trans (by rw [hside]; simpa [ActState.side] using h4), ?_⟩)
      simp [ReachState.slack] at hlen2 ⊢; omega

/-- Helper when `tokStepResult .u1 t = .inr [.u1, bot]` with `bot.slack = 0`. -/
lemma reach_upper_u1 {bot : ReachState} {t : Tok} {rest : List Tok} {rem : List Bool}
    (ihR : ∀ rem' : List Bool, rem'.length < rem.length → ∀ q : ReachState, ∀ ts : List Tok, GoodReach q ts rem')
    (ihK : ∀ ts' : List Tok, ts'.length < (t :: rest).length → ∀ q : ReachState, GoodReach q ts' rem)
    (htok : tokStepResult .u1 t = .inr [.u1, bot])
    (hbot_slack : bot.slack = 0) :
    GoodReach .u1 (t :: rest) rem := by
  have h0 : Star ([.inr ReachState.u1.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
      ([.inr ReachState.u1.word] ++ ([.inr bot.word] ++ (toksWord rest ++ rem).map .inl)) := by
    have h1 := (star_tok_step .u1 t).append_right ((toksWord rest ++ rem).map .inl)
    have h2 : tokStepTarget .u1 t = [.inr ReachState.u1.word, .inr bot.word] := by
      simp [tokStepTarget, htok]
    rw [h2] at h1
    simpa [toksWord_cons, List.map_append, List.append_assoc] using h1
  rcases ihK rest (Nat.lt_succ_self _) bot with hst | ⟨ts1, rem1, hst, hlt1⟩ | ⟨ts1, hst, hlen1⟩
  · exact Or.inl (stuck_of_star h0 (stuck_cons_act .u1 hst))
  · have h1 := h0.trans (hst.append_left [.inr ReachState.u1.word])
    rcases feed_act_small ihR .u1 bot.toAct.side_is_uv ts1 rem1 hlt1 with hst2 | ⟨ts2, rem2, hst2, hlt2⟩
    · exact Or.inl (stuck_of_star h1 (by simpa using hst2))
    · exact Or.inr (Or.inl ⟨ts2, rem2, h1.trans (by simpa using hst2), hlt2⟩)
  · have h1 := h0.trans (hst.append_left [.inr ReachState.u1.word])
    have h2 : Star ([.inr ActState.u1.word] ++ (bot.side ++ toksWord ts1 ++ rem).map .inl)
        ([.inr ReachState.u3.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts1 ++ rem).map .inl)) := by
      simpa [List.append_assoc] using star_stack_uv (p := .u1) rfl bot.toAct.side_is_uv ts1 rem
    have h12 : Star ([.inr ReachState.u1.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
        ([.inr ReachState.u3.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts1 ++ rem).map .inl)) :=
      h1.trans (by simpa using h2)
    have hlt_ts1 : ts1.length < (t :: rest).length := by simp; omega
    rcases ihK ts1 hlt_ts1 .u3 with hst2 | ⟨ts2, rem2, hst2, hlt2⟩ | ⟨ts2, hst2, hlen2⟩
    · exact Or.inl (stuck_of_star h12 (stuck_cons_act .u3 hst2))
    · have h3 := h12.trans (hst2.append_left [.inr ReachState.u3.word])
      rcases feed_act_small ihR .u3 (ActState.side_is_uv .u3) ts2 rem2 hlt2 with hst3 | ⟨ts3, rem3, hst3, hlt3⟩
      · exact Or.inl (stuck_of_star h3 (by simpa using hst3))
      · exact Or.inr (Or.inl ⟨ts3, rem3, h3.trans (by simpa [ActState.side] using hst3), hlt3⟩)
    · have h3 := h12.trans (hst2.append_left [.inr ReachState.u3.word])
      have h4 : Star ([.inr ActState.u3.word] ++ (ActState.u3.side ++ toksWord ts2 ++ rem).map .inl)
          ([.inr ReachState.u5.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts2 ++ rem).map .inl)) := by
        simpa [List.append_assoc] using star_stack_uv (p := .u3) rfl (ActState.side_is_uv .u3) ts2 rem
      have h34 : Star ([.inr ReachState.u1.word] ++ (toksWord (t :: rest) ++ rem).map .inl)
          ([.inr ReachState.u5.word] ++ ([.inr ReachState.u3.word] ++ (toksWord ts2 ++ rem).map .inl)) :=
        h3.trans (by simpa using h4)
      have hlt_ts2 : ts2.length < (t :: rest).length := by
        simp [ReachState.slack] at hlen2; simp; omega
      rcases ihK ts2 hlt_ts2 .u3 with hst3 | ⟨ts3, rem3, hst3, hlt3⟩ | ⟨ts3, hst3, hlen3⟩
      · exact Or.inl (stuck_of_star h34 (stuck_cons_act .u5 hst3))
      · have h5 := h34.trans (hst3.append_left [.inr ReachState.u5.word])
        have h6 := star_fast_uv (p := .u5) rfl (ActState.side_is_uv .u3) ts3 rem3
        exact Or.inr (Or.inl ⟨.ba :: ts3, rem3, h5.trans (by simpa [ActState.side] using h6), hlt3⟩)
      · have h5 := h34.trans (hst3.append_left [.inr ReachState.u5.word])
        have h6 := star_fast_uv (p := .u5) rfl (ActState.side_is_uv .u3) ts3 rem
        refine Or.inr (Or.inr ⟨.ba :: ts3, h5.trans (by simpa [ActState.side] using h6), ?_⟩)
        simp [ReachState.slack] at hlen2 hlen3 ⊢; omega

/-- Step B of outer induction: `GoodReach p ts rem` for all 6 reachable states and all token lists. -/
lemma goodReach_step {rem : List Bool}
    (hAct : ∀ p : ActState, GoodAct p rem)
    (ihR : ∀ rem' : List Bool, rem'.length < rem.length → ∀ q : ReachState, ∀ ts : List Tok, GoodReach q ts rem') :
    ∀ k (ts : List Tok), ts.length = k → ∀ p : ReachState, GoodReach p ts rem := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ts hts p
    cases ts with
    | nil =>
      rcases hAct p.toAct with hst | hret
      · exact Or.inl (by simpa [ReachState.word, toksWord] using hst)
      · exact Or.inr (Or.inl (by simpa [ReachState.word, toksWord] using hret))
    | cons t rest =>
      have ihK : ∀ ts' : List Tok, ts'.length < (t :: rest).length →
          ∀ q : ReachState, GoodReach q ts' rem :=
        fun ts' hlt q => ih ts'.length (hts ▸ hlt) ts' rfl q
      have hrest := ihK rest (Nat.lt_succ_self _)
      cases p <;> cases t
      -- u1
      · exact reach_upper_u1 ihR ihK rfl rfl
      · exact reach_single rfl rfl (by decide) (hrest .u3)
      · exact reach_upper_u1 ihR ihK rfl rfl
      · exact reach_upper_u3 ihR ihK rfl rfl rfl
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .u1)
      · exact reach_direct rfl (by decide)
      -- u3
      · exact reach_upper_u3 ihR ihK rfl rfl rfl
      · exact reach_single rfl rfl (by decide) (hrest .u5)
      · exact reach_upper_u3 ihR ihK rfl rfl rfl
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .u1)
      · exact reach_direct rfl (by decide)
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .v3)
      -- u5
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .u1)
      · exact reach_single rfl rfl (by decide) (hrest .u7)
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .u3)
      · exact reach_direct rfl (by decide)
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .v3)
      · exact reach_fast2 rfl rfl rfl rfl (by decide) (hrest .v3)
      -- u7
      · exact reach_direct rfl (by decide)
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .v2)
      · exact reach_direct rfl (by decide)
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .v3)
      · exact reach_fast2 rfl rfl rfl rfl (by decide) (hrest .v3)
      · exact reach_fast3 rfl rfl rfl rfl rfl (by decide) (hrest .v3)
      -- v2
      · exact reach_single rfl rfl (by decide) (hrest .v3)
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .v2)
      · exact reach_direct rfl (by decide)
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .v3)
      · exact reach_fast2 rfl rfl rfl rfl (by decide) (hrest .v3)
      · exact reach_fast3 rfl rfl rfl rfl rfl (by decide) (hrest .v3)
      -- v3
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .u1)
      · exact reach_direct rfl (by decide)
      · exact reach_fast1 rfl rfl rfl (by decide) (hrest .u3)
      · exact reach_direct rfl (by decide)
      · exact reach_direct rfl (by decide)
      · exact reach_direct rfl (by decide)

lemma good_all : ∀ n (rem : List Bool), rem.length = n →
    (∀ p : ActState, GoodAct p rem) ∧ (∀ q : ReachState, ∀ ts : List Tok, GoodReach q ts rem) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rem hrem
    have ihA : ∀ rem' : List Bool, rem'.length < rem.length → ∀ p : ActState, GoodAct p rem' :=
      fun rem' hlt => (ih rem'.length (hrem ▸ hlt) rem' rfl).1
    have ihR : ∀ rem' : List Bool, rem'.length < rem.length →
        ∀ q : ReachState, ∀ ts : List Tok, GoodReach q ts rem' :=
      fun rem' hlt => (ih rem'.length (hrem ▸ hlt) rem' rfl).2
    have hAct : ∀ p : ActState, GoodAct p rem := goodAct_step ihA ihR
    exact ⟨hAct, fun q ts => goodReach_step hAct ihR ts.length ts rfl q⟩

lemma single_state_wn (p : List Bool) (w : List Bool) (hp : P p) :
    WN ([.inr p] ++ w.map .inl) := by
  rcases p_classify hp with rfl | rfl | ⟨pa, rfl⟩
  · refine ⟨(v ++ w).map .inl, ?_, nf_map_inl _⟩
    refine Star.single ⟨[], w.map .inl, [.inr u], v.map .inl,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp, by simp⟩
  · refine ⟨(u ++ w).map .inl, ?_, nf_map_inl _⟩
    refine Star.single ⟨[], w.map .inl, [.inr v], u.map .inl,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), by simp, by simp⟩
  · rcases (good_all w.length w rfl).1 pa with ⟨z, hst, hnf, _⟩ | ⟨ts', rem', hst, _⟩
    · exact ⟨z, hst, hnf⟩
    · exact ⟨(pa.side ++ toksWord ts' ++ rem').map .inl, hst, nf_map_inl _⟩

lemma main_wf : WellFounded (fun w' w => Step w w') :=
  wf_of_wn (wn_of_single_state single_state_wn)

end Wp1mAbababaaBaaba

theorem OMA.solution : type_of% @OMA.S_wp1m_abababaa_baaba.main :=
  Wp1mAbababaaBaaba.main_wf
