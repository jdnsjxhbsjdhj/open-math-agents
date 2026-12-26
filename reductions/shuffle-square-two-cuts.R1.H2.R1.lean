import OMAReductions.R_shuffle_square_two_cuts_R1

-- Credit: @justinehler
-- Structural reduction of shuffle-square-two-cuts.R1.H2:
-- 1. Simplifies the two-sided queue join predicate to tagged shuffle squares.
-- 2. Eliminates color symmetry (WLOG w.count 0 <= w.count 1).
-- 3. Eliminates all 1-cut rotatable words (reducing to shuffle anti-squares).
-- 4. Proves the Wrap-Around Dominant Run Theorem (1 cut).
-- 5. Proves the Two Semi-Dominant Runs Theorem (2 cuts, solving anti-squares such as Paper_24).
-- 6. Proves the Defect-2 / At-Most-Two-Odd-Runs Theorem (2 cuts).
-- 7. Splits the remaining anti-squares into cube-free words (H1), 9-to-12-run words with a cube (H2),
--    and >12-run words with a cube (H3).

namespace OMA.R_shuffle_square_two_cuts_R1_H2_R1

open OMA.S_shuffle_square_two_cuts
open OMA.R_shuffle_square_two_cuts_R1

private lemma fin2_other_ne (d : Fin 2) : 1 - d ≠ d := by
  fin_cases d <;> decide

private lemma fin2_eq_or_eq_other (d x : Fin 2) : x = d ∨ x = 1 - d := by
  fin_cases d <;> fin_cases x <;> decide

private lemma map_flip_flip (u : List (Fin 2)) :
    (u.map (fun x : Fin 2 => 1 - x)).map (fun x : Fin 2 => 1 - x) = u := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma count_map_flip (w : List (Fin 2)) (d : Fin 2) :
    (w.map (fun x : Fin 2 => 1 - x)).count d = w.count (1 - d) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    fin_cases x <;> fin_cases d <;> simp

private lemma count_replicate_other (k : ℕ) (d : Fin 2) :
    (List.replicate k d).count (1 - d) = 0 := by
  rw [List.count_eq_zero]
  intro h
  exact fin2_other_ne d (List.eq_of_mem_replicate h)

private lemma count_cons_other (d : Fin 2) (l : List (Fin 2)) :
    (d :: l).count (1 - d) = l.count (1 - d) := by
  fin_cases d <;> simp

private lemma replicate_add_one (k : ℕ) (d : Fin 2) :
    List.replicate k d ++ [d] = List.replicate (k + 1) d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, ← List.replicate_succ]

private lemma cons_replicate (k : ℕ) (d : Fin 2) :
    [d] ++ List.replicate k d = List.replicate (k + 1) d :=
  rfl

-- Bridge from tagged shuffle square to the join predicate of R1.H2
private lemma join_of_tagged (l s : List (Fin 2))
    (hz : ∃ z : List (Fin 2 × Bool), z.map Prod.fst = l ++ s ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) :
    ∃ u v : List (Fin 2 × Bool), u.map Prod.fst = l ∧ v.map Prod.fst = s ∧
      ∃ t q r : List (Fin 2),
        (u.filter Prod.snd).map Prod.fst = t ++ q ∧
        (u.filter (fun p => !p.2)).map Prod.fst = t ∧
        (v.filter Prod.snd).map Prod.fst = r ∧
        (v.filter (fun p => !p.2)).map Prod.fst = q ++ r :=
  (join_iff l s).mp ((tagged_iff (l ++ s)).mpr hz)

private lemma goal_of_tagged_three (w : List (Fin 2))
    (h : ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    ∃ u v : List (Fin 2 × Bool),
      ((u.map Prod.fst = b ++ a ∧ v.map Prod.fst = c) ∨
       (u.map Prod.fst = a ∧ v.map Prod.fst = c ++ b) ∨
       (u.map Prod.fst = c ∧ v.map Prod.fst = b ++ a)) ∧
      ∃ t q r : List (Fin 2),
        (u.filter Prod.snd).map Prod.fst = t ++ q ∧
        (u.filter (fun p => !p.2)).map Prod.fst = t ∧
        (v.filter Prod.snd).map Prod.fst = r ∧
        (v.filter (fun p => !p.2)).map Prod.fst = q ++ r := by
  obtain ⟨a, b, c, hw, z, hord, heq⟩ := h
  refine ⟨a, b, c, hw, ?_⟩
  rcases hord with h1 | h2 | h3
  · obtain ⟨u, v, hu, hv, hj⟩ := join_of_tagged (b ++ a) c ⟨z, h1, heq⟩
    exact ⟨u, v, Or.inl ⟨hu, hv⟩, hj⟩
  · obtain ⟨u, v, hu, hv, hj⟩ :=
      join_of_tagged a (c ++ b) ⟨z, by simpa [List.append_assoc] using h2, heq⟩
    exact ⟨u, v, Or.inr (Or.inl ⟨hu, hv⟩), hj⟩
  · obtain ⟨u, v, hu, hv, hj⟩ :=
      join_of_tagged c (b ++ a) ⟨z, by simpa [List.append_assoc] using h3, heq⟩
    exact ⟨u, v, Or.inr (Or.inr ⟨hu, hv⟩), hj⟩

private lemma tagged_of_rot (w x y : List (Fin 2)) (hxy : w = x ++ y)
    (hz : ∃ z : List (Fin 2 × Bool), z.map Prod.fst = y ++ x ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨z, hzm, hze⟩ := hz
  exact ⟨x, y, [], by simp [hxy], z, Or.inl (by simpa using hzm), hze⟩

private lemma tagged_append (v₁ v₂ : List (Fin 2))
    (h₁ : ∃ z : List (Fin 2 × Bool), z.map Prod.fst = v₁ ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst)
    (h₂ : ∃ z : List (Fin 2 × Bool), z.map Prod.fst = v₂ ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) :
    ∃ z : List (Fin 2 × Bool), z.map Prod.fst = v₁ ++ v₂ ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨z₁, hm₁, he₁⟩ := h₁
  obtain ⟨z₂, hm₂, he₂⟩ := h₂
  refine ⟨z₁ ++ z₂, by rw [List.map_append, hm₁, hm₂], ?_⟩
  rw [List.filter_append, List.map_append, he₁, List.filter_append, List.map_append, he₂]

private lemma tagged_replicate_true (k : ℕ) (d : Fin 2) :
    (List.replicate k (d, true)).map Prod.fst = List.replicate k d ∧
    ((List.replicate k (d, true)).filter Prod.snd).map Prod.fst = List.replicate k d ∧
    ((List.replicate k (d, true)).filter (fun p => !p.2)).map Prod.fst = [] := by
  simp

private lemma tagged_replicate_false (k : ℕ) (d : Fin 2) :
    (List.replicate k (d, false)).map Prod.fst = List.replicate k d ∧
    ((List.replicate k (d, false)).filter Prod.snd).map Prod.fst = [] ∧
    ((List.replicate k (d, false)).filter (fun p => !p.2)).map Prod.fst = List.replicate k d := by
  simp

private lemma tagged_replicate_even (k : ℕ) (d : Fin 2) :
    ∃ z : List (Fin 2 × Bool), z.map Prod.fst = List.replicate (2 * k) d ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  refine ⟨List.replicate k (d, true) ++ List.replicate k (d, false), ?_, ?_⟩
  · rw [List.map_append, List.map_replicate, List.map_replicate, ← List.replicate_add, two_mul]
  · simp

private lemma tagged_even_runs (rs : List (Fin 2 × ℕ)) :
    ∃ z : List (Fin 2 × Bool),
      z.map Prod.fst = rs.flatMap (fun p => List.replicate (2 * p.2) p.1) ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  induction rs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p rs ih =>
    simpa only [List.flatMap_cons] using tagged_append _ _ (tagged_replicate_even p.2 p.1) ih

private lemma tagged_split_eq (m : List (Fin 2)) (d : Fin 2) :
    ∃ z : List (Fin 2 × Bool), z.map Prod.fst = m ∧
      (z.filter Prod.snd).map Prod.fst = List.replicate (m.count d) d ∧
      (z.filter (fun p => !p.2)).map Prod.fst = List.replicate (m.count (1 - d)) (1 - d) := by
  induction m with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨z, hm, ht, hf⟩ := ih
    rcases fin2_eq_or_eq_other d x with hxd | hxd
    · subst x
      refine ⟨(d, true) :: z, by simp [hm], ?_, ?_⟩
      · simp [ht, List.count_cons_self, List.replicate_succ]
      · simp [hf, count_cons_other]
    · subst x
      refine ⟨(1 - d, false) :: z, by simp [hm], ?_, ?_⟩
      · have hc : ((1 - d) :: xs).count d = xs.count d := by
          fin_cases d <;> simp
        simp [ht, hc]
      · simp [hf, List.count_cons_self, List.replicate_succ]

-- Discrete intermediate value lemma for letter counts
private lemma split_count_eq (w : List (Fin 2)) (e : Fin 2) (k : ℕ) (hk : k ≤ w.count e) :
    ∃ m₁ m₂ : List (Fin 2), w = m₁ ++ m₂ ∧ m₁.count e = k := by
  induction w generalizing k with
  | nil =>
    simp only [List.count_nil, Nat.le_zero] at hk
    exact ⟨[], [], rfl, by simp [hk]⟩
  | cons x xs ih =>
    by_cases h0 : k = 0
    · exact ⟨[], x :: xs, rfl, by simp [h0]⟩
    · by_cases hxe : x = e
      · subst hxe
        simp only [List.count_cons_self] at hk
        obtain ⟨m₁, m₂, hxs, hm₁⟩ := ih (k - 1) (by omega)
        exact ⟨x :: m₁, m₂, by simp [hxs], by simp [List.count_cons_self, hm₁]; omega⟩
      · have hne : ∀ l : List (Fin 2), (x :: l).count e = l.count e := by
          intro l
          fin_cases x <;> fin_cases e <;> simp_all
        rw [hne] at hk
        obtain ⟨m₁, m₂, hxs, hm₁⟩ := ih k hk
        exact ⟨x :: m₁, m₂, by simp [hxs], by rw [hne, hm₁]⟩

-- Core 6-block sandwich theorem: d^{k₂} ++ m₁ ++ m₂ ++ d^{k₁} is a shuffle square
private lemma tagged_sandwich (d : Fin 2) (k₂ k₁ : ℕ) (m₁ m₂ : List (Fin 2))
    (hq : m₁.count (1 - d) = m₂.count (1 - d))
    (h₂ : m₁.count d ≤ k₂) (he₂ : Even (k₂ - m₁.count d))
    (h₁ : m₂.count d ≤ k₁) (he₁ : Even (k₁ - m₂.count d)) :
    ∃ z : List (Fin 2 × Bool),
      z.map Prod.fst = List.replicate k₂ d ++ m₁ ++ m₂ ++ List.replicate k₁ d ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨α, hα⟩ := he₂
  obtain ⟨β, hβ⟩ := he₁
  obtain ⟨z₁₀, hm₁₀, ht₁₀, hf₁₀⟩ := tagged_split_eq m₁ d
  obtain ⟨z₁, hm₁, ht₁, hf₁⟩ := exchange_tags z₁₀
  have hm₁' : z₁.map Prod.fst = m₁ := hm₁.trans hm₁₀
  have ht₁' : (z₁.filter Prod.snd).map Prod.fst = List.replicate (m₁.count (1 - d)) (1 - d) :=
    ht₁.trans hf₁₀
  have hf₁' : (z₁.filter (fun p => !p.2)).map Prod.fst = List.replicate (m₁.count d) d :=
    hf₁.trans ht₁₀
  obtain ⟨z₂, hm₂, ht₂, hf₂⟩ := tagged_split_eq m₂ d
  let z :=
    List.replicate α (d, true) ++ List.replicate α (d, false) ++
    List.replicate (m₁.count d) (d, true) ++ z₁ ++ z₂ ++
    List.replicate (m₂.count d) (d, false) ++
    List.replicate β (d, true) ++ List.replicate β (d, false)
  have hk₂ : α + α + m₁.count d = k₂ := by omega
  have hk₁ : m₂.count d + β + β = k₁ := by omega
  refine ⟨z, ?_, ?_⟩
  · dsimp only [z]
    simp only [List.map_append,
      (tagged_replicate_true α d).1, (tagged_replicate_false α d).1,
      (tagged_replicate_true (m₁.count d) d).1,
      (tagged_replicate_false (m₂.count d) d).1,
      (tagged_replicate_true β d).1, (tagged_replicate_false β d).1,
      hm₁', hm₂]
    rw [← hk₂, ← hk₁]
    simp only [List.replicate_add, List.append_assoc]
  · dsimp only [z]
    simp only [List.filter_append, List.map_append,
      (tagged_replicate_true α d).2.1, (tagged_replicate_true α d).2.2,
      (tagged_replicate_false α d).2.1, (tagged_replicate_false α d).2.2,
      (tagged_replicate_true (m₁.count d) d).2.1, (tagged_replicate_true (m₁.count d) d).2.2,
      (tagged_replicate_false (m₂.count d) d).2.1, (tagged_replicate_false (m₂.count d) d).2.2,
      (tagged_replicate_true β d).2.1, (tagged_replicate_true β d).2.2,
      (tagged_replicate_false β d).2.1, (tagged_replicate_false β d).2.2,
      ht₁', hf₁', ht₂, hf₂, List.nil_append, List.append_nil, hq]

-- Theorem A: Wrap-Around Dominant Run Theorem (1 cut)
private lemma solve_wrap_dominant (w : List (Fin 2)) (he : ∀ c, Even (w.count c))
    (h : ∃ d : Fin 2, ∃ k₁ k₂ : ℕ, ∃ m : List (Fin 2),
      w = List.replicate k₁ d ++ m ++ List.replicate k₂ d ∧ w.count d ≤ 2 * (k₁ + k₂)) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨d, k₁, k₂, m, hw, hdom⟩ := h
  have hme : m.count (1 - d) = w.count (1 - d) := by
    rw [hw]
    simp [List.count_append, count_replicate_other]
  obtain ⟨q, hq⟩ := he (1 - d)
  obtain ⟨m₁, m₂, hm, hm₁e⟩ := split_count_eq m (1 - d) q (by omega)
  have hm₂e : m₂.count (1 - d) = q := by
    have hsum : m₁.count (1 - d) + m₂.count (1 - d) = q + q := by
      rw [← List.count_append, ← hm, hme, hq]
    omega
  have hwd : w.count d = k₁ + m₁.count d + m₂.count d + k₂ := by
    rw [hw, hm]
    simp [List.count_append]
    omega
  obtain ⟨p, hp⟩ := he d
  have hev : Even (k₁ + k₂ - m₁.count d - m₂.count d) := by
    refine ⟨p - m₁.count d - m₂.count d, ?_⟩
    omega
  have hsand := tagged_sandwich d (m₁.count d) (k₁ + k₂ - m₁.count d) m₁ m₂
    (by omega) le_rfl (by simp) (by omega) hev
  by_cases hle : m₁.count d ≤ k₁
  · apply tagged_of_rot w (List.replicate (k₁ - m₁.count d) d)
      (List.replicate (m₁.count d) d ++ m ++ List.replicate k₂ d)
    · have hk : List.replicate k₁ d =
          List.replicate (k₁ - m₁.count d) d ++ List.replicate (m₁.count d) d := by
        rw [← List.replicate_add]
        congr 1
        omega
      rw [hw, hk]
      simp only [List.append_assoc]
    · obtain ⟨z, hzm, hze⟩ := hsand
      refine ⟨z, ?_, hze⟩
      have hk : List.replicate (k₁ + k₂ - m₁.count d) d =
          List.replicate k₂ d ++ List.replicate (k₁ - m₁.count d) d := by
        rw [← List.replicate_add]
        congr 1
        omega
      rw [hzm, hm, hk]
      simp only [List.append_assoc]
  · apply tagged_of_rot w (List.replicate k₁ d ++ m ++ List.replicate (k₁ + k₂ - m₁.count d) d)
      (List.replicate (m₁.count d - k₁) d)
    · have hk : List.replicate k₂ d =
          List.replicate (k₁ + k₂ - m₁.count d) d ++ List.replicate (m₁.count d - k₁) d := by
        rw [← List.replicate_add]
        congr 1
        omega
      rw [hw, hk]
      simp only [List.append_assoc]
    · obtain ⟨z, hzm, hze⟩ := hsand
      refine ⟨z, ?_, hze⟩
      have hk : List.replicate (m₁.count d) d =
          List.replicate (m₁.count d - k₁) d ++ List.replicate k₁ d := by
        rw [← List.replicate_add]
        congr 1
        omega
      rw [hzm, hm, hk]
      simp only [List.append_assoc]

-- Theorem B: Two Semi-Dominant Runs Theorem (2 cuts via cba)
private lemma solve_two_semidominant (w : List (Fin 2)) (he : ∀ c, Even (w.count c))
    (h : ∃ A B C : List (Fin 2), ∃ d : Fin 2, ∃ k₁ k₂ : ℕ,
      w = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
      w.count d ≤ 2 * k₁ + k₂ ∧ w.count d ≤ k₁ + 2 * k₂) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨A, B, C, d, k₁, k₂, hw, h₁, h₂⟩ := h
  have hme : (C ++ B ++ A).count (1 - d) = w.count (1 - d) := by
    rw [hw]
    simp [List.count_append, count_replicate_other]
    omega
  obtain ⟨q, hq⟩ := he (1 - d)
  obtain ⟨m₁, m₂, hm, hm₁e⟩ := split_count_eq (C ++ B ++ A) (1 - d) q (by omega)
  have hm₂e : m₂.count (1 - d) = q := by
    have hsum : m₁.count (1 - d) + m₂.count (1 - d) = q + q := by
      rw [← List.count_append, ← hm, hme, hq]
    omega
  have hwd : w.count d = k₁ + k₂ + m₁.count d + m₂.count d := by
    have hcab : (C ++ B ++ A).count d = m₁.count d + m₂.count d := by
      rw [hm, List.count_append]
    rw [hw]
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
    simp only [List.count_append] at hcab
    omega
  obtain ⟨p, hp⟩ := he d
  have hu : m₁.count d ≤ k₂ := by omega
  have hv : m₂.count d ≤ k₁ := by omega
  by_cases hev : Even (k₂ - m₁.count d)
  · obtain ⟨α, hα⟩ := hev
    have hev₁ : Even (k₁ - m₂.count d) := by
      refine ⟨p - m₁.count d - m₂.count d - α, ?_⟩
      omega
    obtain ⟨z, hzm, hze⟩ := tagged_sandwich d k₂ k₁ m₁ m₂ (by omega) hu ⟨α, hα⟩ hv hev₁
    refine ⟨A ++ List.replicate k₁ d, B, List.replicate k₂ d ++ C, ?_, z, Or.inr (Or.inr ?_), hze⟩
    · rw [hw]
      simp [List.append_assoc]
    · rw [hzm]
      simp only [List.append_assoc]
      have hcb : C ++ (B ++ (A ++ List.replicate k₁ d)) = m₁ ++ (m₂ ++ List.replicate k₁ d) := by
        simpa [List.append_assoc] using congrArg (· ++ List.replicate k₁ d) hm
      rw [hcb]
  · have hmod : (k₂ - m₁.count d) % 2 = 1 := by
      rw [Nat.even_iff] at hev
      omega
    have hm' : C ++ (B ++ A) = m₁ ++ m₂ := by simpa [List.append_assoc] using hm
    rcases List.append_eq_append_iff.mp hm' with ⟨s₁, hm₁eq, hBA⟩ | ⟨s₂, hC, hm₂eq⟩
    · -- m₁ = C ++ s₁ and B ++ A = s₁ ++ m₂: insert one d between C and B (from k₁)
      let m₁' := C ++ [d] ++ s₁
      have hm₁'e : m₁'.count (1 - d) = q := by
        have hsum : m₁'.count (1 - d) = m₁.count (1 - d) := by
          dsimp only [m₁']
          rw [hm₁eq]
          simp [List.count_append, count_cons_other]
        omega
      have hm₁'d : m₁'.count d = m₁.count d + 1 := by
        dsimp only [m₁']
        rw [hm₁eq]
        simp [List.count_append, List.count_cons_self]
        omega
      have hev₂' : Even (k₂ - m₁'.count d) := by
        rw [Nat.even_iff]; omega
      have hev₁' : Even (k₁ - 1 - m₂.count d) := by
        rw [Nat.even_iff]; omega
      obtain ⟨z, hzm, hze⟩ := tagged_sandwich d k₂ (k₁ - 1) m₁' m₂
        (by omega) (by omega) hev₂' (by omega) hev₁'
      refine ⟨A ++ List.replicate (k₁ - 1) d, [d] ++ B, List.replicate k₂ d ++ C,
        ?_, z, Or.inr (Or.inr ?_), hze⟩
      · have hk : List.replicate k₁ d = List.replicate (k₁ - 1) d ++ [d] := by
          rw [replicate_add_one]
          congr 1
          omega
        rw [hw, hk]
        simp [List.append_assoc]
      · rw [hzm]
        dsimp only [m₁']
        simp only [List.append_assoc]
        have hba' : B ++ (A ++ List.replicate (k₁ - 1) d) =
            s₁ ++ (m₂ ++ List.replicate (k₁ - 1) d) := by
          simpa [List.append_assoc] using congrArg (· ++ List.replicate (k₁ - 1) d) hBA
        rw [hba']
    · -- C = m₁ ++ s₂ and m₂ = s₂ ++ (B ++ A): insert one d between B and A (from k₂)
      let m₂' := s₂ ++ B ++ [d] ++ A
      have hm₂'e : m₂'.count (1 - d) = q := by
        have hsum : m₂'.count (1 - d) = m₂.count (1 - d) := by
          dsimp only [m₂']
          rw [hm₂eq]
          simp [List.count_append, count_cons_other]
        omega
      have hm₂'d : m₂'.count d = m₂.count d + 1 := by
        dsimp only [m₂']
        rw [hm₂eq]
        simp [List.count_append, List.count_cons_self]
        omega
      have hev₂' : Even (k₂ - 1 - m₁.count d) := by
        rw [Nat.even_iff]; omega
      have hev₁' : Even (k₁ - m₂'.count d) := by
        rw [Nat.even_iff]; omega
      obtain ⟨z, hzm, hze⟩ := tagged_sandwich d (k₂ - 1) k₁ m₁ m₂'
        (by omega) (by omega) hev₂' (by omega) hev₁'
      refine ⟨A ++ List.replicate k₁ d, B ++ [d], List.replicate (k₂ - 1) d ++ C,
        ?_, z, Or.inr (Or.inr ?_), hze⟩
      · have hk : List.replicate k₂ d = [d] ++ List.replicate (k₂ - 1) d := by
          rw [cons_replicate]
          congr 1
          omega
        rw [hw, hk]
        simp [List.append_assoc]
      · rw [hzm]
        dsimp only [m₂']
        rw [hC]
        simp [List.append_assoc]

-- Theorem C: Defect-2 / At-Most-Two-Odd-Runs Theorem (2 cuts via acb)
private lemma solve_defect_two (w : List (Fin 2))
    (h : ∃ A B C : List (Fin 2), ∃ d : Fin 2,
      w = A ++ [d] ++ B ++ [d] ++ C ∧
      (∃ rA : List (Fin 2 × ℕ), A = rA.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
      (∃ rB : List (Fin 2 × ℕ), B = rB.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
      (∃ rC : List (Fin 2 × ℕ), C = rC.flatMap (fun p => List.replicate (2 * p.2) p.1))) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨A, B, C, d, hw, ⟨rA, rfl⟩, ⟨rB, rfl⟩, ⟨rC, rfl⟩⟩ := h
  have hA := tagged_even_runs rA
  have hB := tagged_even_runs rB
  have hC := tagged_even_runs rC
  have hdd : ∃ z : List (Fin 2 × Bool), z.map Prod.fst = [d, d] ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
    simpa using tagged_replicate_even 1 d
  obtain ⟨z, hzm, hze⟩ := tagged_append _ _ (tagged_append _ _ (tagged_append _ _ hA hdd) hC) hB
  refine ⟨rA.flatMap (fun p => List.replicate (2 * p.2) p.1) ++ [d],
    rB.flatMap (fun p => List.replicate (2 * p.2) p.1),
    [d] ++ rC.flatMap (fun p => List.replicate (2 * p.2) p.1),
    ?_, z, Or.inr (Or.inl ?_), hze⟩
  · rw [hw]
    simp [List.append_assoc]
  · rw [hzm]
    simp [List.append_assoc]

-- Color-flip symmetry helper for the tagged two-cut conclusion
private lemma tagged_three_flip (w : List (Fin 2))
    (h : ∃ a b c : List (Fin 2), w.map (fun x : Fin 2 => 1 - x) = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
  obtain ⟨a, b, c, hmap, z, hord, heq⟩ := h
  let a' := a.map (fun x : Fin 2 => 1 - x)
  let b' := b.map (fun x : Fin 2 => 1 - x)
  let c' := c.map (fun x : Fin 2 => 1 - x)
  let z' := z.map (fun p : Fin 2 × Bool => (1 - p.1, p.2))
  have hw : w = a' ++ b' ++ c' := by
    have h1 := congrArg (List.map (fun x : Fin 2 => 1 - x)) hmap
    rw [map_flip_flip] at h1
    simpa [a', b', c', List.map_append] using h1
  have hz'm : z'.map Prod.fst = (z.map Prod.fst).map (fun x : Fin 2 => 1 - x) := by
    simp [z', List.map_map, Function.comp_def]
  have hz't : (z'.filter Prod.snd).map Prod.fst =
      ((z.filter Prod.snd).map Prod.fst).map (fun x : Fin 2 => 1 - x) := by
    simp [z', List.filter_map, List.map_map, Function.comp_def]
  have hz'f : (z'.filter (fun p => !p.2)).map Prod.fst =
      ((z.filter (fun p => !p.2)).map Prod.fst).map (fun x : Fin 2 => 1 - x) := by
    simp [z', List.filter_map, List.map_map, Function.comp_def]
  refine ⟨a', b', c', hw, z', ?_, by rw [hz't, hz'f, heq]⟩
  rcases hord with h1 | h2 | h3
  · left; rw [hz'm, h1]; simp [a', b', c', List.map_append]
  · right; left; rw [hz'm, h2]; simp [a', b', c', List.map_append]
  · right; right; rw [hz'm, h3]; simp [a', b', c', List.map_append]

private lemma runs_flip (w : List (Fin 2)) (n : ℕ)
    (h : ∃ rs : List (List (Fin 2)), rs.length ≤ n ∧ rs.flatMap id = w.map (fun x : Fin 2 => 1 - x) ∧
      ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) :
    ∃ rs : List (List (Fin 2)), rs.length ≤ n ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d := by
  obtain ⟨rs, hlen, hflat, hmono⟩ := h
  refine ⟨rs.map (List.map (fun x : Fin 2 => 1 - x)), by simpa using hlen, ?_, ?_⟩
  · have h1 : (rs.map (List.map (fun x : Fin 2 => 1 - x))).flatMap id =
        (rs.flatMap id).map (fun x : Fin 2 => 1 - x) := by
      induction rs with
      | nil => simp
      | cons r rs _ => simp [List.flatMap_cons, List.map_append]
    rw [h1, hflat, map_flip_flip]
  · intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    obtain ⟨d, hd⟩ := hmono r₀ hr₀
    refine ⟨1 - d, ?_⟩
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    rw [hd x hx]

def H1 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) → w.count 0 ≤ w.count 1 →
    ¬ (∃ l r : List (Fin 2), ∃ d : Fin 2, w = l ++ [d, d, d] ++ r) →
    ¬ (∃ rs : List (List (Fin 2)), rs.length ≤ 8 ∧ rs.flatMap id = w ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) →
    ¬ (∃ x y : List (Fin 2), w = x ++ y ∧
        ∃ z : List (Fin 2 × Bool), z.map Prod.fst = y ++ x ∧
          (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) →
    ¬ (∃ d : Fin 2, ∃ k₁ k₂ : ℕ, ∃ m : List (Fin 2),
        w = List.replicate k₁ d ++ m ++ List.replicate k₂ d ∧ w.count d ≤ 2 * (k₁ + k₂)) →
    ¬ (∃ A B C : List (Fin 2), ∃ d : Fin 2, ∃ k₁ k₂ : ℕ,
        w = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
        w.count d ≤ 2 * k₁ + k₂ ∧ w.count d ≤ k₁ + 2 * k₂) →
    ¬ (∃ A B C : List (Fin 2), ∃ d : Fin 2,
        w = A ++ [d] ++ B ++ [d] ++ C ∧
        (∃ rA : List (Fin 2 × ℕ), A = rA.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rB : List (Fin 2 × ℕ), B = rB.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rC : List (Fin 2 × ℕ), C = rC.flatMap (fun p => List.replicate (2 * p.2) p.1))) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst

def H2 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) → w.count 0 ≤ w.count 1 →
    (∃ l r : List (Fin 2), ∃ d : Fin 2, w = l ++ [d, d, d] ++ r) →
    ¬ (∃ rs : List (List (Fin 2)), rs.length ≤ 8 ∧ rs.flatMap id = w ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) →
    (∃ rs : List (List (Fin 2)), rs.length ≤ 12 ∧ rs.flatMap id = w ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) →
    ¬ (∃ x y : List (Fin 2), w = x ++ y ∧
        ∃ z : List (Fin 2 × Bool), z.map Prod.fst = y ++ x ∧
          (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) →
    ¬ (∃ d : Fin 2, ∃ k₁ k₂ : ℕ, ∃ m : List (Fin 2),
        w = List.replicate k₁ d ++ m ++ List.replicate k₂ d ∧ w.count d ≤ 2 * (k₁ + k₂)) →
    ¬ (∃ A B C : List (Fin 2), ∃ d : Fin 2, ∃ k₁ k₂ : ℕ,
        w = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
        w.count d ≤ 2 * k₁ + k₂ ∧ w.count d ≤ k₁ + 2 * k₂) →
    ¬ (∃ A B C : List (Fin 2), ∃ d : Fin 2,
        w = A ++ [d] ++ B ++ [d] ++ C ∧
        (∃ rA : List (Fin 2 × ℕ), A = rA.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rB : List (Fin 2 × ℕ), B = rB.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rC : List (Fin 2 × ℕ), C = rC.flatMap (fun p => List.replicate (2 * p.2) p.1))) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst

def H3 : Prop :=
  ∀ w : List (Fin 2), (∀ d, Even (w.count d)) → w.count 0 ≤ w.count 1 →
    (∃ l r : List (Fin 2), ∃ d : Fin 2, w = l ++ [d, d, d] ++ r) →
    ¬ (∃ rs : List (List (Fin 2)), rs.length ≤ 12 ∧ rs.flatMap id = w ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) →
    ¬ (∃ x y : List (Fin 2), w = x ++ y ∧
        ∃ z : List (Fin 2 × Bool), z.map Prod.fst = y ++ x ∧
          (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) →
    ¬ (∃ d : Fin 2, ∃ k₁ k₂ : ℕ, ∃ m : List (Fin 2),
        w = List.replicate k₁ d ++ m ++ List.replicate k₂ d ∧ w.count d ≤ 2 * (k₁ + k₂)) →
    ¬ (∃ A B C : List (Fin 2), ∃ d : Fin 2, ∃ k₁ k₂ : ℕ,
        w = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
        w.count d ≤ 2 * k₁ + k₂ ∧ w.count d ≤ k₁ + 2 * k₂) →
    ¬ (∃ A B C : List (Fin 2), ∃ d : Fin 2,
        w = A ++ [d] ++ B ++ [d] ++ C ∧
        (∃ rA : List (Fin 2 × ℕ), A = rA.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rB : List (Fin 2 × ℕ), B = rB.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rC : List (Fin 2 × ℕ), C = rC.flatMap (fun p => List.replicate (2 * p.2) p.1))) →
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
      ∃ z : List (Fin 2 × Bool),
        (z.map Prod.fst = b ++ a ++ c ∨
         z.map Prod.fst = a ++ c ++ b ∨
         z.map Prod.fst = c ++ b ++ a) ∧
        (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst

theorem main : H1 → H2 → H3 → OMA.R_shuffle_square_two_cuts_R1.H2 := by
  intro h1 h2 h3 w he hnot
  have reduce_normalized :
      ∀ v : List (Fin 2), (∀ d, Even (v.count d)) → v.count 0 ≤ v.count 1 →
      ¬ (∃ rs : List (List (Fin 2)), rs.length ≤ 8 ∧ rs.flatMap id = v ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) →
      ∃ a b c : List (Fin 2), v = a ++ b ++ c ∧
        ∃ z : List (Fin 2 × Bool),
          (z.map Prod.fst = b ++ a ++ c ∨
           z.map Prod.fst = a ++ c ++ b ∨
           z.map Prod.fst = c ++ b ++ a) ∧
          (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst := by
    intro v hve h01 hr8
    by_cases hrot : ∃ x y : List (Fin 2), v = x ++ y ∧
        ∃ z : List (Fin 2 × Bool), z.map Prod.fst = y ++ x ∧
          (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst
    · obtain ⟨x, y, hxy, hz⟩ := hrot
      exact tagged_of_rot v x y hxy hz
    by_cases hwrap : ∃ d : Fin 2, ∃ k₁ k₂ : ℕ, ∃ m : List (Fin 2),
        v = List.replicate k₁ d ++ m ++ List.replicate k₂ d ∧ v.count d ≤ 2 * (k₁ + k₂)
    · exact solve_wrap_dominant v hve hwrap
    by_cases hsemi : ∃ A B C : List (Fin 2), ∃ d : Fin 2, ∃ k₁ k₂ : ℕ,
        v = A ++ List.replicate k₁ d ++ B ++ List.replicate k₂ d ++ C ∧
        v.count d ≤ 2 * k₁ + k₂ ∧ v.count d ≤ k₁ + 2 * k₂
    · exact solve_two_semidominant v hve hsemi
    by_cases hdef2 : ∃ A B C : List (Fin 2), ∃ d : Fin 2,
        v = A ++ [d] ++ B ++ [d] ++ C ∧
        (∃ rA : List (Fin 2 × ℕ), A = rA.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rB : List (Fin 2 × ℕ), B = rB.flatMap (fun p => List.replicate (2 * p.2) p.1)) ∧
        (∃ rC : List (Fin 2 × ℕ), C = rC.flatMap (fun p => List.replicate (2 * p.2) p.1))
    · exact solve_defect_two v hdef2
    by_cases hcube : ∃ l r : List (Fin 2), ∃ d : Fin 2, v = l ++ [d, d, d] ++ r
    · by_cases hr12 : ∃ rs : List (List (Fin 2)), rs.length ≤ 12 ∧ rs.flatMap id = v ∧
          ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d
      · exact h2 v hve h01 hcube hr8 hr12 hrot hwrap hsemi hdef2
      · exact h3 v hve h01 hcube hr12 hrot hwrap hsemi hdef2
    · exact h1 v hve h01 hcube hr8 hrot hwrap hsemi hdef2
  have hr8 : ¬ (∃ rs : List (List (Fin 2)), rs.length ≤ 8 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) := fun h => hnot (Or.inl h)
  apply goal_of_tagged_three
  rcases le_total (w.count 0) (w.count 1) with h01 | h10
  · exact reduce_normalized w he h01 hr8
  · apply tagged_three_flip
    have he' : ∀ d : Fin 2, Even ((w.map (fun x : Fin 2 => 1 - x)).count d) := by
      intro d
      rw [count_map_flip]
      exact he (1 - d)
    have h01' : (w.map (fun x : Fin 2 => 1 - x)).count 0 ≤
        (w.map (fun x : Fin 2 => 1 - x)).count 1 := by
      rw [count_map_flip, count_map_flip]
      exact h10
    have hr8' : ¬ (∃ rs : List (List (Fin 2)), rs.length ≤ 8 ∧
        rs.flatMap id = w.map (fun x : Fin 2 => 1 - x) ∧
        ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) := fun h => hr8 (runs_flip w 8 h)
    exact reduce_normalized (w.map (fun x : Fin 2 => 1 - x)) he' h01' hr8'

end OMA.R_shuffle_square_two_cuts_R1_H2_R1
