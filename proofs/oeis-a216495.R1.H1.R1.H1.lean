import OMAReductions.R_oeis_a216495_R1_H1_R1

/-!
Prove `OMA.R_oeis_a216495_R1_H1_R1.H1`:
every prime `p` with `37 < p ≤ 300` admits `d > 0` such that `p - d` and `p - 2 * d` are prime.
-/

private def a216495_witnesses : List (ℕ × ℕ) :=
  [ (41, 12), (43, 6), (47, 18), (53, 6), (59, 6),
    (61, 24), (67, 24), (71, 12), (73, 6), (79, 6),
    (83, 12), (89, 18), (97, 18), (101, 30), (103, 30),
    (107, 18), (109, 6), (113, 6), (127, 24), (131, 24),
    (137, 24), (139, 30), (149, 18), (151, 12), (157, 30),
    (163, 6), (167, 18), (173, 36), (179, 6), (181, 42),
    (191, 12), (193, 42), (197, 24), (199, 18), (211, 30),
    (223, 12), (227, 30), (229, 18), (233, 42), (239, 6),
    (241, 30), (251, 12), (257, 30), (263, 6), (269, 6),
    (271, 30), (277, 48), (281, 12), (283, 6), (293, 12) ]

private def a216495_has_small_factor (p : ℕ) : Bool :=
  p % 2 == 0 || p % 3 == 0 || p % 5 == 0 || p % 7 == 0 ||
  p % 11 == 0 || p % 13 == 0 || p % 17 == 0

private lemma a216495_not_small_factor {p : ℕ} (hp : p.Prime) (h37 : 37 < p) :
    a216495_has_small_factor p = false := by
  unfold a216495_has_small_factor
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  have hnd : ∀ q : ℕ, 1 < q → q < p → p % q ≠ 0 := by
    intro q hq1 hqp hmod
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  exact ⟨⟨⟨⟨⟨⟨hnd 2 (by omega) (by omega), hnd 3 (by omega) (by omega)⟩,
    hnd 5 (by omega) (by omega)⟩, hnd 7 (by omega) (by omega)⟩,
    hnd 11 (by omega) (by omega)⟩, hnd 13 (by omega) (by omega)⟩,
    hnd 17 (by omega) (by omega)⟩

private def a216495_in_list (p : ℕ) : Bool :=
  a216495_witnesses.any fun wd => wd.1 == p

private lemma a216495_all_covered_grid :
    ∀ a ∈ List.range 16, ∀ b ∈ List.range 20,
      let p := 20 * a + b
      p ≤ 300 → 37 < p → a216495_has_small_factor p = false → a216495_in_list p = true := by
  decide

private lemma a216495_mem_witnesses {p : ℕ} (hle : p ≤ 300) (hp : p.Prime) (h37 : 37 < p) :
    ∃ d : ℕ, (p, d) ∈ a216495_witnesses := by
  have hcov : a216495_in_list p = true := by
    have h := a216495_all_covered_grid (p / 20) (List.mem_range.mpr (by omega))
      (p % 20) (List.mem_range.mpr (by omega))
    have heq : 20 * (p / 20) + p % 20 = p := Nat.div_add_mod p 20
    dsimp only at h
    rw [heq] at h
    exact h hle h37 (a216495_not_small_factor hp h37)
  unfold a216495_in_list at hcov
  rw [List.any_eq_true] at hcov
  rcases hcov with ⟨⟨p', d⟩, hmem, heq⟩
  simp only [beq_iff_eq] at heq
  subst heq
  exact ⟨d, hmem⟩

private lemma a216495_witness_valid :
    ∀ wd ∈ a216495_witnesses, 0 < wd.2 ∧ (wd.1 - wd.2).Prime ∧ (wd.1 - 2 * wd.2).Prime := by
  intro wd hmem
  simp only [a216495_witnesses, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a216495_R1_H1_R1.H1 := by
  intro p hle hp h37
  rcases a216495_mem_witnesses hle hp h37 with ⟨d, hmem⟩
  exact ⟨hp, d, a216495_witness_valid (p, d) hmem⟩
