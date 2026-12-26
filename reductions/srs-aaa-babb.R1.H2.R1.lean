import OMAReductions.R_srs_aaa_babb_R1
import Mathlib.Data.Finset.Max

/-!
# Ordered cyclic cuts for the unbounded branch of aaa → ε, babb → abbba

Forget the gap states, the tape width, the clock and the firing positions.
Seek a rotation-invariant class of finite words separating the two ends of
the tape. The sole transition replaces an entire cyclic list of blocks
2^z l by 0^r (l+1), with l in {0,1} and z+r congruent to l modulo 3.
Here powers mean repetitions, and a triple b stores (z,r,l).

The first cut after the right wall is either a nonempty string of ones
(H1, the site immediately left of the last active site is silent) or
a cyclic string of ones with positive total padding in runs of 3a zeros
(H2). The two classes may use different invariants. At the opposite
wall we pass through gap 0 as well, obtaining a nonempty string of twos.
This includes the extra reset constraint at that wall.

The cut method of PR #353722 builds on the gap reduction of PR #353618.
The shift and segment proofs below adapt those arguments to explicit block
lists at every gap. An independent Gemini Neon (High) analysis also used
the extra terminal cut.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/073badd404d988b0818b215d8ed0f152f2942a1a/proofs/srs-aaa-babb.R1.H1.lean (via LTS Wiki)
-- Credit: The authors of the original statement, PR #353618 and PR #353722.

namespace OMA.R_srs_aaa_babb_R1_H2_R1

def H1 : Prop :=
  ∃ P : List ℕ → Prop,
    (∀ n : ℕ, 0 < n → P (List.replicate n 1)) ∧
    (∀ u v, P (u ++ v) → P (v ++ u)) ∧
    (∀ q : List (ℕ × ℕ × ℕ), (∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2) →
      P (q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.1 2 ++ [b.2.2])) →
      P (q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.2.1 0 ++ [b.2.2 + 1]))) ∧
    ∀ n : ℕ, 0 < n → ¬P (List.replicate n 2)

def H2 : Prop :=
  ∃ P : List ℕ → Prop,
    (∀ a : List ℕ, (∀ r ∈ a, r % 3 = 0) → (∃ r ∈ a, 0 < r) →
      P (a.flatMap (fun r => List.replicate r 0 ++ [1]))) ∧
    (∀ u v, P (u ++ v) → P (v ++ u)) ∧
    (∀ q : List (ℕ × ℕ × ℕ), (∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2) →
      P (q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.1 2 ++ [b.2.2])) →
      P (q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.2.1 0 ++ [b.2.2 + 1]))) ∧
    ∀ n : ℕ, 0 < n → ¬P (List.replicate n 2)

section

private lemma change_origin (f : ℕ → List ℕ) (p d : ℕ) (hd : d ≤ p) :
    ∃ a b, (List.range p).flatMap f = a ++ b ∧
      (List.range p).flatMap (fun t => f ((t + d) % p)) = b ++ a := by
  refine ⟨(List.range d).flatMap f, (List.range (p - d)).flatMap (fun t => f (d + t)), ?_, ?_⟩
  · have h := @List.range_add d (p - d)
    rw [Nat.add_sub_of_le hd] at h
    rw [h, List.flatMap_append, List.flatMap_map]
  · have h := @List.range_add (p - d) d
    rw [Nat.sub_add_cancel hd] at h
    rw [h, List.flatMap_append, List.flatMap_map]
    congr 1
    · apply List.flatMap_congr
      intro t ht
      have := List.mem_range.mp ht
      rw [Nat.mod_eq_of_lt (by omega : t + d < p), Nat.add_comm]
    · apply List.flatMap_congr
      intro t ht
      have := List.mem_range.mp ht
      change f ((p - d + t + d) % p) = f t
      rw [show p - d + t + d = t + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma shifted_cycle
    (m p d : Nat) (w : Nat → Fin m → Fin 3) (pos : Nat → Nat)
    (hp : 0 < p) (hcyc : w p = w 0)
    (hstep : ∀ t, t < p → pos t + 1 < m ∧
      (∀ i : Fin m, i.1 = pos t → w t i = 1) ∧
      (∀ i : Fin m, i.1 = pos t + 1 → w t i = 0) ∧
      (∀ i : Fin m, w (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then w t i + 1
        else w t i)) :
    (fun t => w ((t + d) % p)) p = (fun t => w ((t + d) % p)) 0 ∧
    ∀ t, t < p → pos ((t + d) % p) + 1 < m ∧
      (∀ i : Fin m, i.1 = pos ((t + d) % p) → w ((t + d) % p) i = 1) ∧
      (∀ i : Fin m, i.1 = pos ((t + d) % p) + 1 → w ((t + d) % p) i = 0) ∧
      (∀ i : Fin m, w (((t + 1) + d) % p) i =
        if i.1 = pos ((t + d) % p) ∨ i.1 = pos ((t + d) % p) + 1 then 0
        else if i.1 + 1 = pos ((t + d) % p) ∨ i.1 = pos ((t + d) % p) + 2 then w ((t + d) % p) i + 1
        else w ((t + d) % p) i) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [Nat.add_mod_left, Nat.zero_add]
  · intro t _
    have hmod : (t + d) % p < p := Nat.mod_lt (t + d) hp
    have hs := hstep ((t + d) % p) hmod
    have hnext : w (((t + 1) + d) % p) = w ((t + d) % p + 1) := by
      have h1 : ((t + 1) + d) % p = ((t + d) % p + 1) % p := by
        have : (t + 1) + d = (t + d) + 1 := by omega
        rw [this]
        simp only [Nat.add_mod, Nat.mod_mod]
      by_cases hlt : (t + d) % p + 1 < p
      · rw [h1, Nat.mod_eq_of_lt hlt]
      · have heq : (t + d) % p + 1 = p := by omega
        rw [h1, heq, Nat.mod_self, hcyc]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, fun i => ?_⟩
    rw [hnext]
    exact hs.2.2.2 i

private lemma fin3_add_one_val (x : Fin 3) : (x + 1).1 = (x.1 + 1) % 3 := by
  rcases x with ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv' with rfl | rfl | rfl <;> rfl

-- Read the two cuts simultaneously. After each finished block, the two
-- unfinished runs have total length equal to the tracked gap modulo three.
private lemma read_blocks
    (m p j : ℕ) (w : ℕ → Fin m → Fin 3) (pos : ℕ → ℕ)
    (hp : 0 < p) (hj : j < m) (hcyc : w p = w 0)
    (hlast : pos (p - 1) = j ∨ pos (p - 1) + 1 = j)
    (hstep : ∀ t, t < p → pos t + 1 < m ∧
      (∀ i : Fin m, i.1 = pos t → w t i = 1) ∧
      (∀ i : Fin m, i.1 = pos t + 1 → w t i = 0) ∧
      (∀ i : Fin m, w (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then w t i + 1
        else w t i)) :
    let e : ℕ → ℕ → List ℕ := fun (j x : ℕ) =>
    if x = j then [2] else if x + 1 = j then [1] else if x + 2 = j then [0] else []
    ∃ q : List (ℕ × ℕ × ℕ), (∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2) ∧
      (List.range p).flatMap (fun t => e (j + 1) (pos t)) = q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.1 2 ++ [b.2.2]) ∧
      (List.range p).flatMap (fun t => e j (pos t)) = q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.2.1 0 ++ [b.2.2 + 1]) := by
  intro e
  let i : Fin m := ⟨j, hj⟩
  have hw0 : w 0 i = 0 := by
    have hu := (hstep (p - 1) (by omega)).2.2.2 i
    rw [show p - 1 + 1 = p by omega, hcyc, if_pos (by dsimp [i]; omega)] at hu
    exact hu
  let src := fun b : ℕ × ℕ × ℕ => List.replicate b.1 2 ++ [b.2.2]
  let dst := fun b : ℕ × ℕ × ℕ => List.replicate b.2.1 0 ++ [b.2.2 + 1]
  have inv : ∀ n : ℕ, n ≤ p → ∃ (q : List (ℕ × ℕ × ℕ)) (z r : ℕ),
      (∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2) ∧
      (List.range n).flatMap (fun t => e (j + 1) (pos t)) = q.flatMap src ++ List.replicate z 2 ∧
      (List.range n).flatMap (fun t => e j (pos t)) = q.flatMap dst ++ List.replicate r 0 ∧
      (w n i).val = (z + r) % 3 ∧
      (∀ t, n = t + 1 → (pos t = j ∨ pos t + 1 = j) → z = 0 ∧ r = 0) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨[], 0, 0, by simp, rfl, rfl, ?_, by simp⟩
      rw [hw0]
      rfl
    | succ t ih =>
      have ht : t < p := by omega
      obtain ⟨q, z, r, hq, hu, hv, hw, _⟩ := ih (by omega)
      have hs := hstep t ht
      have upd := hs.2.2.2 i
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, hu, hv]
      by_cases sh : pos t = j ∨ pos t + 1 = j
      · obtain ⟨l, hl, hz, he, hf⟩ :
            ∃ l : ℕ, l < 2 ∧ (z + r) % 3 = l ∧
              e (j + 1) (pos t) = [l] ∧ e j (pos t) = [l + 1] := by
          rcases sh with h | h
          · refine ⟨1, by decide, ?_, ?_, ?_⟩
            · rw [← hw, hs.2.1 i (by dsimp [i]; omega)]
              rfl
            · dsimp [e]; split_ifs <;> first | rfl | omega
            · dsimp [e]; split_ifs; rfl
          · refine ⟨0, by decide, ?_, ?_, ?_⟩
            · rw [← hw, hs.2.2.1 i (by dsimp [i]; omega)]
              rfl
            · dsimp [e]; split_ifs <;> first | rfl | omega
            · dsimp [e]; split_ifs <;> first | rfl | omega
        refine ⟨q ++ [(z,r,l)], 0, 0, ?_, ?_, ?_, ?_, by simp⟩
        · intro b hb
          rcases List.mem_append.mp hb with hb | hb
          · exact hq b hb
          · obtain rfl := List.mem_singleton.mp hb
            exact ⟨hl, hz⟩
        · simp [src, he, List.append_assoc]
        · simp [dst, hf, List.append_assoc]
        · rw [upd, if_pos (by dsimp [i]; omega)]
          rfl
      have last : ∀ z' r' : ℕ, ∀ s, t + 1 = s + 1 →
          (pos s = j ∨ pos s + 1 = j) → z' = 0 ∧ r' = 0 := by
        intro z' r' s he
        have : t = s := by omega
        subst s
        exact fun h => (sh h).elim
      rw [if_neg (by dsimp [i]; omega)] at upd
      by_cases ha : pos t = j + 1
      · have he : e (j + 1) (pos t) = [2] := by dsimp [e]; split_ifs; rfl
        have hf : e j (pos t) = [] := by dsimp [e]; split_ifs <;> first | rfl | omega
        refine ⟨q, z + 1, r, hq, ?_, ?_, ?_, last _ _⟩
        · rw [he, List.append_assoc, List.replicate_succ']
        · rw [hf, List.append_nil]
        · rw [upd, if_pos (by dsimp [i]; omega), fin3_add_one_val, hw]
          omega
      by_cases hb : pos t + 2 = j
      · have he : e (j + 1) (pos t) = [] := by dsimp [e]; split_ifs <;> first | rfl | omega
        have hf : e j (pos t) = [0] := by dsimp [e]; split_ifs <;> first | rfl | omega
        refine ⟨q, z, r + 1, hq, ?_, ?_, ?_, last _ _⟩
        · rw [he, List.append_nil]
        · rw [hf, List.append_assoc, List.replicate_succ']
        · rw [upd, if_pos (by dsimp [i]; omega), fin3_add_one_val, hw]
          omega
      have he : e (j + 1) (pos t) = [] := by dsimp [e]; split_ifs <;> first | rfl | omega
      have hf : e j (pos t) = [] := by dsimp [e]; split_ifs <;> first | rfl | omega
      refine ⟨q, z, r, hq, ?_, ?_, ?_, last _ _⟩
      · rw [he, List.append_nil]
      · rw [hf, List.append_nil]
      · rw [upd, if_neg (by dsimp [i]; omega), hw]
  obtain ⟨q, z, r, hq, hu, hv, _, hlast'⟩ := inv p le_rfl
  obtain ⟨rfl, rfl⟩ := hlast' (p - 1) (by omega) hlast
  exact ⟨q, hq, by simpa only [List.replicate_zero, List.append_nil] using hu,
    by simpa only [List.replicate_zero, List.append_nil] using hv⟩

-- A shared firing lets us put the origin immediately after it. Use d=p
-- if it was the last firing. There is no exceptional case at j=0.
private lemma cross_gap
    (m p j : ℕ) (w : ℕ → Fin m → Fin 3) (pos : ℕ → ℕ)
    (hp : 0 < p) (hj : j < m) (hcyc : w p = w 0)
    (hcommon : ∃ t, t < p ∧ (pos t = j ∨ pos t + 1 = j))
    (hstep : ∀ t, t < p → pos t + 1 < m ∧
      (∀ i : Fin m, i.1 = pos t → w t i = 1) ∧
      (∀ i : Fin m, i.1 = pos t + 1 → w t i = 0) ∧
      (∀ i : Fin m, w (t + 1) i =
        if i.1 = pos t ∨ i.1 = pos t + 1 then 0
        else if i.1 + 1 = pos t ∨ i.1 = pos t + 2 then w t i + 1
        else w t i)) :
    let e : ℕ → ℕ → List ℕ := fun (j x : ℕ) =>
    if x = j then [2] else if x + 1 = j then [1] else if x + 2 = j then [0] else []
    let C := fun k => (List.range p).flatMap (fun t => e k (pos t))
    ∃ (q : List (ℕ × ℕ × ℕ)) (a b c d : List ℕ),
      (∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2) ∧ C (j + 1) = a ++ b ∧
      q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.1 2 ++ [b.2.2]) = b ++ a ∧
      C j = c ++ d ∧ q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.2.1 0 ++ [b.2.2 + 1]) = d ++ c := by
  intro e C
  obtain ⟨t, ht, htj⟩ := hcommon
  let pos' : ℕ → ℕ := fun s => pos ((s + (t + 1)) % p)
  let w' : ℕ → Fin m → Fin 3 := fun s => w ((s + (t + 1)) % p)
  have last : pos' (p - 1) = pos t := by
    dsimp [pos']
    rw [show p - 1 + (t + 1) = t + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  have hc : pos' (p - 1) = j ∨ pos' (p - 1) + 1 = j := by rw [last]; exact htj
  obtain ⟨hcy, hs⟩ := shifted_cycle m p (t + 1) w pos hp hcyc hstep
  obtain ⟨q, hq, hu, hv⟩ := read_blocks m p j w' pos' hp hj hcy hc hs
  obtain ⟨a, b, ha, hb⟩ := change_origin (fun s => e (j + 1) (pos s)) p (t + 1) ht
  obtain ⟨c, d, hc, hd⟩ := change_origin (fun s => e j (pos s)) p (t + 1) ht
  exact ⟨q, a, b, c, d, hq, ha, hu.symm.trans hb, hc, hv.symm.trans hd⟩

private lemma common_event (pos : ℕ → ℕ) (p j : ℕ) (h0 : pos 0 = 0)
    (hmove : ∀ t, t < p → pos ((t + 1) % p) ≤ pos t + 2)
    (t : ℕ) (ht : t < p) (htj : j ≤ pos t + 1) :
    ∃ s, s < p ∧ (pos s = j ∨ pos s + 1 = j) := by
  induction t with
  | zero => exact ⟨0, ht, by omega⟩
  | succ t ih =>
    by_cases h : j ≤ pos t + 1
    · exact ih (by omega) h
    · have hjump := hmove t (by omega)
      rw [Nat.mod_eq_of_lt ht] at hjump
      exact ⟨t + 1, ht, by omega⟩

private lemma first_step
    (q : List (ℕ × ℕ × ℕ)) (hq : ∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2)
    (hz : ∀ x ∈ q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.1 2 ++ [b.2.2]), x = 0)
    (hne : 0 ∈ q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.1 2 ++ [b.2.2])) :
    ∃ a : List ℕ, a ≠ [] ∧ (∀ r ∈ a, r % 3 = 0) ∧
      q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.2.1 0 ++ [b.2.2 + 1]) =
      a.flatMap (fun r => List.replicate r 0 ++ [1]) := by
  have shape : ∀ b ∈ q, b.2.2 = 0 ∧ b.2.1 % 3 = 0 := by
    intro b hb
    have hl := hz b.2.2 (List.mem_flatMap.mpr ⟨b, hb, by simp⟩)
    have h : b.1 = 0 := by
      by_contra he
      have hbad := hz 2 (List.mem_flatMap.mpr ⟨b, hb,
        List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨he, rfl⟩))⟩)
      omega
    have hmod := (hq b hb).2
    exact ⟨hl, by omega⟩
  refine ⟨q.map (fun b => b.2.1), ?_, ?_, ?_⟩
  · have : q ≠ [] := by intro h; simp [h] at hne
    simpa
  · intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    exact (shape b hb).2
  · rw [List.flatMap_map]
    apply List.flatMap_congr
    intro b hb
    simp [(shape b hb).1]

-- Union the two candidate languages and add the right wall itself.
private lemma join_languages (h1 : H1) (h2 : H2) :
    ∃ P : List ℕ → Prop,
      (∀ u, 0 ∈ u → (∀ x ∈ u, x = 0) → P u) ∧
      (∀ u v, P (u ++ v) → P (v ++ u)) ∧
      (∀ q : List (ℕ × ℕ × ℕ), (∀ b ∈ q, b.2.2 < 2 ∧ (b.1 + b.2.1) % 3 = b.2.2) →
        P (q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.1 2 ++ [b.2.2])) →
        P (q.flatMap (fun b : ℕ × ℕ × ℕ => List.replicate b.2.1 0 ++ [b.2.2 + 1]))) ∧
      ∀ n : ℕ, 0 < n → ¬P (List.replicate n 2) := by
  obtain ⟨A, seedA, rotA, stepA, endA⟩ := h1
  obtain ⟨B, seedB, rotB, stepB, endB⟩ := h2
  let Z : List ℕ → Prop := fun u => 0 ∈ u ∧ ∀ x ∈ u, x = 0
  refine ⟨fun u => Z u ∨ A u ∨ B u, fun _ hm hz => Or.inl ⟨hm, hz⟩, ?_, ?_, ?_⟩
  · intro u v h
    rcases h with hz | ha | hb
    · left
      simpa only [Z, List.mem_append, or_comm] using hz
    · exact Or.inr (Or.inl (rotA u v ha))
    · exact Or.inr (Or.inr (rotB u v hb))
  · intro q hq h
    right
    rcases h with hz | ha | hb
    · obtain ⟨a, hne, hdiv, he⟩ := first_step q hq hz.2 hz.1
      rw [he]
      by_cases hp : ∃ r ∈ a, 0 < r
      · exact Or.inr (seedB a hdiv hp)
      · left
        have hzero : ∀ r ∈ a, r = 0 := by
          intro r hr
          by_contra hn
          exact hp ⟨r, hr, by omega⟩
        have hall : a.flatMap (fun r => List.replicate r 0 ++ [1]) = List.replicate a.length 1 := by
          clear hne hp hdiv he
          induction a with
          | nil => rfl
          | cons r rs ih =>
            have hr := hzero r (by simp)
            have htail := ih (fun x hx => hzero x (by simp [hx]))
            simp [hr, htail, List.replicate_succ]
        rw [hall]
        exact seedA _ (List.length_pos_iff.mpr hne)
    · exact Or.inl (stepA q hq ha)
    · exact Or.inr (stepB q hq hb)
  · intro n hn h
    rcases h with hz | ha | hb
    · have hbad := hz.1
      simp at hbad
    · exact endA n hn ha
    · exact endB n hn hb

end

theorem main : H1 → H2 → OMA.R_srs_aaa_babb_R1.H2 := by
  rintro h1 h2 ⟨m, p, w, pos, _, hp, hcyc, h0, hstep, hmove, _, _, _⟩
  obtain ⟨P, seed, rot, step, final⟩ := join_languages h1 h2
  let sites := (Finset.range p).image pos
  have hne : sites.Nonempty :=
    ⟨pos 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  let R := sites.max' hne
  obtain ⟨s, hs, hsR⟩ := Finset.mem_image.mp (Finset.max'_mem sites hne)
  change pos s = R at hsR
  have hsp := Finset.mem_range.mp hs
  have hR : R + 1 < m := by rw [← hsR]; exact (hstep s hsp).1
  have leR : ∀ t, t < p → pos t ≤ R := by
    intro t ht
    exact Finset.le_max' sites (pos t) (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  let e : ℕ → ℕ → List ℕ := fun (j x : ℕ) =>
    if x = j then [2] else if x + 1 = j then [1] else if x + 2 = j then [0] else []
  let C := fun k => (List.range p).flatMap (fun t => e k (pos t))
  have start : P (C (R + 2)) := by
    apply seed
    · exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hsp, by simp [e, hsR]⟩
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
      have := leR t (List.mem_range.mp ht)
      dsimp [e] at hxt
      split_ifs at hxt <;> simp at hxt <;> omega
  have pass : ∀ j, j ≤ R + 1 → P (C (j + 1)) → P (C j) := by
    intro j hj hpC
    have hc := common_event pos p j h0 hmove s hsp (by omega)
    obtain ⟨q, a, b, c, d, hq, ha, hb, hcd, hd⟩ :=
      cross_gap m p j w pos hp (by omega) hcyc hc hstep
    change C (j + 1) = a ++ b at ha
    change C j = c ++ d at hcd
    rw [ha] at hpC
    rw [hcd]
    apply rot d c
    rw [← hd]
    apply step q hq
    rw [hb]
    exact rot a b hpC
  have descend : ∀ n : ℕ, n ≤ R + 2 → P (C (R + 2 - n)) := by
    intro n hn
    induction n with
    | zero => exact start
    | succ n ih =>
      apply pass _ (by omega)
      rw [show R + 2 - (n + 1) + 1 = R + 2 - n by omega]
      exact ih (by omega)
  have hend := descend (R + 2) le_rfl
  rw [Nat.sub_self] at hend
  have hmem : 2 ∈ C 0 :=
    List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hp, by simp [e, h0]⟩
  have hall : C 0 = List.replicate (C 0).length 2 := by
    apply List.eq_replicate_of_mem
    intro x hx
    obtain ⟨t, _, hxt⟩ := List.mem_flatMap.mp hx
    dsimp [e] at hxt
    split_ifs at hxt <;> simp at hxt
    omega
  exact final _ (List.length_pos_of_mem hmem) (hall ▸ hend)

end OMA.R_srs_aaa_babb_R1_H2_R1
