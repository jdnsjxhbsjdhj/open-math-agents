import OMAReductions.R_oeis_a210471_R1_H1_R1_H2_R1

-- Adapt the iteration and repetition argument of @kimihiro64’s R1.H1.R1.
private abbrev step (m u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1)

private def run (m : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | k + 1, u => run m k (step m u)

private theorem run_eq (m k u : ℕ) : run m k u = (step m)^[k] u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _

private theorem bound_of_repeat (f : ℕ → ℕ) (u i j : ℕ)
    (hij : i < j) (heq : f^[i] u = f^[j] u) :
    ∃ B : ℕ, ∀ k : ℕ, f^[k] u ≤ B := by
  let B := (Finset.range j).sup (fun t => f^[t] u)
  refine ⟨B, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < j
    · exact Finset.le_sup (f := fun t => f^[t] u) (Finset.mem_range.mpr hk)
    · have hsub : k - (j - i) < k := by omega
      have h1 : k - j + j = k := by omega
      have h2 : k - j + i = k - (j - i) := by omega
      have hh := congrArg (fun x => f^[k - j] x) heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, h1, h2] at hh
      exact hh ▸ ih _ hsub

-- Each pair gives two equal orbit positions for m = 251 + 2*i.
private def positions : List (ℕ × ℕ) :=
  [(8, 68), (108, 408), (0, 11), (2, 59), (271, 375), (48, 252), (29, 34),
   (222, 362), (156, 469), (165, 188), (68, 308), (119, 195), (339, 536), (26, 174),
   (43, 526), (115, 167), (78, 250), (0, 162), (49, 173), (190, 390), (74, 418),
   (43, 140), (0, 524), (2, 298), (76, 130), (53, 137), (409, 711), (7, 70),
   (289, 557), (413, 686), (93, 301), (20, 404), (3, 163), (16, 27), (469, 601),
   (0, 204), (54, 105), (0, 40), (77, 329), (2, 21), (193, 285), (7, 217),
   (72, 164), (37, 307), (0, 268), (61, 133), (11, 279), (101, 515), (0, 210),
   (210, 574), (194, 854), (29, 69), (0, 252), (136, 399), (7, 164), (115, 655),
   (610, 1279), (2, 136), (354, 762), (0, 228), (28, 36), (0, 336), (73, 105),
   (5, 127), (13, 481), (0, 340), (26, 134), (237, 435), (8, 109), (8, 56),
   (329, 533), (0, 268), (37, 192), (180, 546), (5, 46), (24, 344), (23, 117),
   (198, 501), (12, 132), (264, 840), (23, 155), (2, 66), (376, 966), (215, 400),
   (99, 183), (254, 278), (585, 963), (42, 48), (282, 470), (0, 360), (22, 154),
   (118, 430), (100, 757), (166, 274), (286, 400), (5, 665), (8, 218), (241, 501),
   (252, 928), (18, 73), (138, 170), (56, 182), (178, 217), (88, 578), (194, 298),
   (72, 192), (0, 160), (52, 267), (78, 192), (69, 433), (0, 192), (171, 324),
   (34, 134), (137, 194), (116, 131), (69, 249), (36, 105), (9, 274), (208, 460),
   (0, 192), (108, 404), (325, 567), (261, 717), (274, 302), (121, 637), (0, 584),
   (108, 298), (363, 377), (284, 634), (124, 268), (0, 12), (30, 111), (37, 48),
   (73, 837), (81, 141), (64, 256), (70, 154), (28, 313), (201, 255), (50, 574),
   (319, 559), (12, 76), (644, 924), (38, 98), (3, 230), (57, 317), (0, 176),
   (2, 68), (750, 976), (149, 348)]

private def valid (i : ℕ) : Bool :=
  let m := 251 + 2*i
  let (a,b) := positions.getD i (0,0)
  decide (a < b ∧ run m a (m+1) = run m b (m+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range 150).all valid = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a210471_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hodd _
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 150 ∧ m = 251 + 2*i := by
    exact ⟨(m-251)/2, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  rcases hrow : positions.getD i (0,0) with ⟨a,b⟩
  unfold valid at h
  rw [hrow] at h
  obtain ⟨hlt,heq⟩ := of_decide_eq_true h
  rw [run_eq, run_eq] at heq
  obtain ⟨B,hB⟩ := bound_of_repeat _ _ a b hlt heq
  exact ⟨B, fun k _ => hB k⟩
