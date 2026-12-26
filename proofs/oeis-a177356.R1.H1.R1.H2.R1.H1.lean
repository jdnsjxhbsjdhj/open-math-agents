import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1

open OMA.S_oeis_a177356

namespace A177356_H1

private lemma rumorSeq_add (b n z0 k : ℕ) :
    ∀ m : ℕ, rumorSeq b n z0 (k + m) = rumorSeq b (n + k) (rumorSeq b n z0 k) m
  | 0 => rfl
  | m + 1 => by
    have h1 : k + (m + 1) = (k + m) + 1 := by omega
    rw [h1]
    simp only [rumorSeq]
    rw [rumorSeq_add b n z0 k m]
    have h2 : k + m + 1 + n = m + 1 + (n + k) := by omega
    rw [h2]

private lemma rumorSeq_zero (b n : ℕ) : ∀ m : ℕ, rumorSeq b n 0 m = 0
  | 0 => rfl
  | m + 1 => by simp [rumorSeq, rumorSeq_zero b n m]

private lemma rumorSeq_le_of_pos (b n z0 : ℕ) :
    ∀ k : ℕ, 0 < k → rumorSeq b n z0 k < k + n
  | 0, hk => by omega
  | k + 1, _ => by
    simp only [rumorSeq]
    exact Nat.mod_lt _ (by omega)

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if x < y then x :: y :: ys
    else y :: insertSorted x ys

private lemma mem_insertSorted_self (x : ℕ) : ∀ L : List ℕ, x ∈ insertSorted x L
  | [] => by simp [insertSorted]
  | y :: ys => by
    simp only [insertSorted]
    split_ifs with h1 h2
    · have : x = y := by simpa using h1
      subst this; simp
    · simp
    · exact List.mem_cons_of_mem y (mem_insertSorted_self x ys)

private lemma mem_insertSorted_of_mem (x a : ℕ) : ∀ L : List ℕ, a ∈ L → a ∈ insertSorted x L
  | [], ha => by simp at ha
  | y :: ys, ha => by
    simp only [insertSorted]
    split_ifs with h1 h2
    · exact ha
    · exact List.mem_cons_of_mem x ha
    · rcases List.mem_cons.mp ha with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem y (mem_insertSorted_of_mem x a ys hmem)

private def stepList (M : ℕ) : List ℕ → List ℕ
  | [] => []
  | z :: zs =>
    let w := (2 * z) % (M + 1)
    let rest := stepList M zs
    if w == 0 then rest else insertSorted w rest

private lemma stepList_sound (M : ℕ) :
    ∀ (L : List ℕ) (z : ℕ), z ∈ L →
      (2 * z) % (M + 1) = 0 ∨ (2 * z) % (M + 1) ∈ stepList M L
  | [], _, hz => by simp at hz
  | a :: as, z, hz => by
    simp only [stepList]
    rcases List.mem_cons.mp hz with rfl | hmem
    · by_cases hw : ((2 * z) % (M + 1) == 0) = true
      · left; simpa using hw
      · right
        simp only [hw, Bool.false_eq_true, ↓reduceIte]
        exact mem_insertSorted_self _ _
    · rcases stepList_sound M as z hmem with h0 | h1
      · exact Or.inl h0
      · right
        split_ifs
        · exact h1
        · exact mem_insertSorted_of_mem _ _ _ h1

private def forceList : List ℕ → Bool
  | [] => true
  | _ :: xs => forceList xs

private def runListInner : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, L => L
  | k + 1, M, L =>
    let L' := stepList M L
    if forceList L' then runListInner k (M + 1) L' else []

private lemma forceList_eq_true : ∀ L : List ℕ, forceList L = true
  | [] => rfl
  | _ :: xs => forceList_eq_true xs

private lemma runListInner_sound :
    ∀ (k M : ℕ) (L : List ℕ) (z : ℕ), z ∈ L →
      (∃ m : ℕ, rumorSeq 2 M z m = 0) ∨ rumorSeq 2 M z k ∈ runListInner k M L
  | 0, M, L, z, hz => Or.inr (by simpa [runListInner, rumorSeq] using hz)
  | k + 1, M, L, z, hz => by
    rcases stepList_sound M L z hz with h0 | h1
    · left
      exact ⟨1, by simpa [rumorSeq, Nat.add_comm] using h0⟩
    · have ih := runListInner_sound k (M + 1) (stepList M L) ((2 * z) % (M + 1)) h1
      rcases ih with ⟨m, hm⟩ | hmem
      · left
        refine ⟨1 + m, ?_⟩
        rw [rumorSeq_add 2 M z 1 m]
        simpa [rumorSeq, Nat.add_comm] using hm
      · right
        have hstep : rumorSeq 2 M z (k + 1) = rumorSeq 2 (M + 1) ((2 * z) % (M + 1)) k := by
          have := rumorSeq_add 2 M z 1 k
          simpa [rumorSeq, Nat.add_comm] using this
        rw [hstep]
        simpa [runListInner, forceList_eq_true] using hmem

private def runListOuter : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, L => L
  | m + 1, step, M, L =>
    let L' := runListInner step M L
    if forceList L' then runListOuter m step (M + step) L' else []

private lemma runListOuter_sound :
    ∀ (m step M : ℕ) (L : List ℕ) (z : ℕ), z ∈ L →
      (∃ t : ℕ, rumorSeq 2 M z t = 0) ∨ rumorSeq 2 M z (m * step) ∈ runListOuter m step M L
  | 0, _, M, L, z, hz => Or.inr (by simpa [runListOuter, rumorSeq] using hz)
  | m + 1, step, M, L, z, hz => by
    rcases runListInner_sound step M L z hz with h0 | h1
    · exact Or.inl h0
    · rcases runListOuter_sound m step (M + step) (runListInner step M L) (rumorSeq 2 M z step) h1 with ⟨t, ht⟩ | hmem
      · left
        exact ⟨step + t, by rwa [rumorSeq_add]⟩
      · right
        have heq : (m + 1) * step = step + m * step := by ring
        rw [heq, rumorSeq_add]
        simpa [runListOuter, forceList_eq_true] using hmem

private def runList3 : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, _, L => L
  | a + 1, b, c, M, L =>
    let L' := runListOuter b c M L
    if forceList L' then runList3 a b c (M + b * c) L' else []

private lemma runList3_sound :
    ∀ (a b c M : ℕ) (L : List ℕ) (z : ℕ), z ∈ L →
      (∃ t : ℕ, rumorSeq 2 M z t = 0) ∨ rumorSeq 2 M z (a * (b * c)) ∈ runList3 a b c M L
  | 0, _, _, M, L, z, hz => Or.inr (by simpa [runList3, rumorSeq] using hz)
  | a + 1, b, c, M, L, z, hz => by
    rcases runListOuter_sound b c M L z hz with h0 | h1
    · exact Or.inl h0
    · rcases runList3_sound a b c (M + b * c) (runListOuter b c M L) (rumorSeq 2 M z (b * c)) h1 with ⟨t, ht⟩ | hmem
      · left
        exact ⟨b * c + t, by rwa [rumorSeq_add]⟩
      · right
        have heq : (a + 1) * (b * c) = b * c + a * (b * c) := by ring
        rw [heq, rumorSeq_add]
        simpa [runList3, forceList_eq_true] using hmem

private def runOneInner : ℕ → ℕ → ℕ → ℕ
  | 0, _, z => z
  | k + 1, M, z =>
    let z' := (2 * z) % (M + 1)
    if z' == 0 then 0 else runOneInner k (M + 1) z'

private lemma runOneInner_eq :
    ∀ (k M z : ℕ), runOneInner k M z = rumorSeq 2 M z k
  | 0, _, _ => rfl
  | k + 1, M, z => by
    simp only [runOneInner]
    have hstep : rumorSeq 2 M z (k + 1) = rumorSeq 2 (M + 1) ((2 * z) % (M + 1)) k := by
      have := rumorSeq_add 2 M z 1 k
      simpa [rumorSeq, Nat.add_comm] using this
    rw [hstep]
    by_cases hz : ((2 * z) % (M + 1) == 0) = true
    · simp only [hz, ↓reduceIte]
      have h0 : (2 * z) % (M + 1) = 0 := by simpa using hz
      rw [h0, rumorSeq_zero]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact runOneInner_eq k (M + 1) ((2 * z) % (M + 1))

private def runOneOuter : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, z => z
  | m + 1, step, M, z =>
    let z1 := runOneInner step M z
    if z1 == 0 then 0 else runOneOuter m step (M + step) z1

private lemma runOneOuter_eq :
    ∀ (m step M z : ℕ), runOneOuter m step M z = rumorSeq 2 M z (m * step)
  | 0, _, _, _ => by simp [runOneOuter, rumorSeq]
  | m + 1, step, M, z => by
    simp only [runOneOuter]
    have heq : (m + 1) * step = step + m * step := by ring
    rw [heq, rumorSeq_add]
    by_cases hz : (runOneInner step M z == 0) = true
    · simp only [hz, ↓reduceIte]
      have h0 : runOneInner step M z = 0 := by simpa using hz
      rw [runOneInner_eq] at h0
      rw [h0, rumorSeq_zero]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rw [runOneOuter_eq, runOneInner_eq]

private def runOne3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, z => z
  | a + 1, b, c, M, z =>
    let z1 := runOneOuter b c M z
    if z1 == 0 then 0 else runOne3 a b c (M + b * c) z1

private lemma runOne3_eq :
    ∀ (a b c M z : ℕ), runOne3 a b c M z = rumorSeq 2 M z (a * (b * c))
  | 0, _, _, _, _ => by simp [runOne3, rumorSeq]
  | a + 1, b, c, M, z => by
    simp only [runOne3]
    have heq : (a + 1) * (b * c) = b * c + a * (b * c) := by ring
    rw [heq, rumorSeq_add]
    by_cases hz : (runOneOuter b c M z == 0) = true
    · simp only [hz, ↓reduceIte]
      have h0 : runOneOuter b c M z = 0 := by simpa using hz
      rw [runOneOuter_eq] at h0
      rw [h0, rumorSeq_zero]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rw [runOne3_eq, runOneOuter_eq]

-- Build even list [2, 4, ..., 510] (length 255) in small chunks
private def mkEvens : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, k + 1 => a :: mkEvens (a + 2) k

private lemma mem_mkEvens : ∀ (k a x : ℕ), a ≤ x → x < a + 2 * k → x % 2 = a % 2 → x ∈ mkEvens a k
  | 0, _, _, h1, h2, _ => by omega
  | k + 1, a, x, h1, h2, hpar => by
    simp only [mkEvens]
    by_cases hx : x = a
    · subst hx; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (mem_mkEvens k (a + 2) x (by omega) (by omega) (by omega))

private theorem p1a_A : runList3 5 10 10 512 (mkEvens 2 85) = [24, 132, 882, 990] := by decide
private theorem p1a_B : runList3 5 10 10 512 (mkEvens 172 85) = [24, 132, 882, 990] := by decide
private theorem p1a_C : runList3 5 10 10 512 (mkEvens 342 85) = [24, 132, 882, 990] := by decide

-- Phase 1b: M = 1012 -> 2912 (+1900 = 19 * 10 * 10 steps) -> then +30 -> M = 2942, [1472]
private theorem p1b_ok :
    runListInner 30 2912 (runList3 19 10 10 1012 [24, 132, 882, 990]) = [1472] := by decide

-- Phase 2: M = 2942, z = 1472 -> +3000 -> 390 -> +3000 -> 5806 -> +3288 -> 0
private theorem p2a_ok : runOne3 10 15 20 2942 1472 = 390 := by decide
private theorem p2b_ok : runOne3 10 15 20 5942 390 = 5806 := by decide
private theorem p2c_ok : runOneInner 38 12192 (runOne3 10 13 25 8942 5806) = 0 := by decide

private lemma solve_1472 : ∃ m : ℕ, rumorSeq 2 2942 1472 m = 0 := by
  have ha : rumorSeq 2 2942 1472 3000 = 390 := by
    have h := p2a_ok; rw [runOne3_eq] at h; simpa using h
  have hb : rumorSeq 2 5942 390 3000 = 5806 := by
    have h := p2b_ok; rw [runOne3_eq] at h; simpa using h
  have hc : rumorSeq 2 8942 5806 3288 = 0 := by
    have h := p2c_ok
    rw [runOneInner_eq, runOne3_eq] at h
    have heq : (3288 : ℕ) = 10 * (13 * 25) + 38 := by norm_num
    rw [heq, rumorSeq_add]
    simpa using h
  refine ⟨3000 + 3000 + 3288, ?_⟩
  rw [rumorSeq_add, rumorSeq_add, ha]
  simpa [hb] using hc

private lemma solve_512_of_list (L : List ℕ) (hL : runList3 5 10 10 512 L = [24, 132, 882, 990])
    (w : ℕ) (hw : w ∈ L) :
    ∃ m : ℕ, rumorSeq 2 512 w m = 0 := by
  rcases runList3_sound 5 10 10 512 L w hw with h0 | hmem1
  · exact h0
  · rw [hL] at hmem1
    rcases runList3_sound 19 10 10 1012 [24, 132, 882, 990] (rumorSeq 2 512 w (5 * (10 * 10))) hmem1 with ⟨t, ht⟩ | hmem2
    · exact ⟨5 * (10 * 10) + t, by rwa [rumorSeq_add]⟩
    · rcases runListInner_sound 30 2912 (runList3 19 10 10 1012 [24, 132, 882, 990]) _ hmem2 with ⟨t, ht⟩ | hmem3
      · refine ⟨5 * (10 * 10) + 19 * (10 * 10) + t, ?_⟩
        rw [rumorSeq_add, rumorSeq_add]
        simpa using ht
      · rw [p1b_ok] at hmem3
        have hval : rumorSeq 2 2912 (rumorSeq 2 1012 (rumorSeq 2 512 w (5 * (10 * 10))) (19 * (10 * 10))) 30 = 1472 := by
          simpa using hmem3
        obtain ⟨m, hm⟩ := solve_1472
        refine ⟨5 * (10 * 10) + 19 * (10 * 10) + 30 + m, ?_⟩
        rw [rumorSeq_add, rumorSeq_add, rumorSeq_add]
        simpa [hval] using hm

private lemma solve_511 (z : ℕ) (h1 : 1 ≤ z) (h2 : z ≤ 511) :
    ∃ m : ℕ, rumorSeq 2 511 z m = 0 := by
  by_cases hz : z = 256
  · subst hz
    exact ⟨1, by decide⟩
  · have hw_eq : rumorSeq 2 511 z 1 = (2 * z) % 512 := by simp [rumorSeq]
    set w := (2 * z) % 512
    have hw_lo : 2 ≤ w := by omega
    have hw_hi : w ≤ 510 := by omega
    have hw_ev : w % 2 = 0 := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, rumorSeq 2 512 w m = 0 := by
      by_cases c1 : w < 172
      · exact solve_512_of_list _ p1a_A w (mem_mkEvens 85 2 w hw_lo c1 (by omega))
      by_cases c2 : w < 342
      · exact solve_512_of_list _ p1a_B w (mem_mkEvens 85 172 w (by omega) c2 (by omega))
      · exact solve_512_of_list _ p1a_C w (mem_mkEvens 85 342 w (by omega) (by omega) (by omega))
    refine ⟨1 + m, ?_⟩
    rw [rumorSeq_add, hw_eq]
    simpa using hm

end A177356_H1

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1_H2_R1.H1 := by
  intro n z0 hn54 hn511 hz1 hzn
  set k := 511 - n
  set z1 := rumorSeq 2 n z0 k
  by_cases hz0 : z1 = 0
  · exact ⟨k, hz0⟩
  · have hz1_le : z1 ≤ 511 := by
      by_cases hk : k = 0
      · have hn_eq : n = 511 := by omega
        subst hn_eq
        simpa [z1, k, rumorSeq] using hzn
      · have hlt := A177356_H1.rumorSeq_le_of_pos 2 n z0 k (by omega)
        have : k + n = 511 := by omega
        omega
    obtain ⟨m, hm⟩ := A177356_H1.solve_511 z1 (by omega) hz1_le
    refine ⟨k + m, ?_⟩
    rw [A177356_H1.rumorSeq_add]
    have hnk : n + k = 511 := by omega
    rw [hnk]
    exact hm
