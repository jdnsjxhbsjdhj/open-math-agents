import OMAReductions.R_oeis_a355518_R1_H1_R1

/-!
Prove `OMA.R_oeis_a355518_R1_H1_R1.H1`:
every prime `n ≤ 300` outside `{2, 3, 5, 13, 17, 37, 61, 137}` admits primes `p, q, r`
with `n + q = 2 * p` and `r + q ^ 2 = 2 * p ^ 2`.
-/

private def a355518_witnesses : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (7, 5, 3, 41), (11, 7, 3, 89), (19, 11, 3, 233), (23, 17, 11, 457),
    (29, 23, 17, 769), (31, 17, 3, 569), (41, 23, 5, 1033), (43, 23, 3, 1049),
    (47, 53, 59, 2137), (53, 29, 5, 1657), (59, 31, 3, 1913), (67, 37, 7, 2689),
    (71, 37, 3, 2729), (73, 43, 13, 3529), (79, 109, 139, 4441), (83, 47, 11, 4297),
    (89, 59, 29, 6121), (97, 79, 61, 8761), (101, 59, 17, 6673), (103, 67, 31, 8017),
    (107, 59, 11, 6841), (109, 151, 193, 8353), (113, 71, 29, 9241), (127, 67, 7, 8929),
    (131, 67, 3, 8969), (139, 103, 67, 16729), (149, 233, 317, 8089), (151, 79, 7, 12433),
    (157, 97, 37, 17449), (163, 157, 151, 26497), (167, 149, 131, 27241), (173, 89, 5, 15817),
    (179, 263, 347, 17929), (181, 307, 433, 1009), (191, 107, 23, 22369), (193, 127, 61, 28537),
    (197, 113, 29, 24697), (199, 101, 3, 20393), (211, 271, 331, 37321), (223, 373, 523, 4729),
    (227, 239, 251, 51241), (229, 313, 397, 38329), (233, 263, 293, 52489), (239, 173, 107, 48409),
    (241, 127, 13, 32089), (251, 149, 47, 42193), (257, 131, 5, 34297), (263, 197, 131, 60457),
    (269, 251, 233, 71713), (271, 137, 3, 37529), (277, 193, 109, 62617), (281, 191, 101, 62761),
    (283, 157, 31, 48337), (293, 233, 173, 78649) ]

private def a355518_exc : List ℕ := [2, 3, 5, 13, 17, 37, 61, 137]

private def a355518_has_small_factor (n : ℕ) : Bool :=
  n < 2 ||
  (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) ||
  (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) ||
  (n > 17 && n % 17 == 0)

private lemma a355518_not_small_factor {n : ℕ} (hn : n.Prime) :
    a355518_has_small_factor n = false := by
  unfold a355518_has_small_factor
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  have hnd : ∀ q : ℕ, 1 < q → ¬(q < n ∧ n % q = 0) := by
    intro q hq1 ⟨hqn, hmod⟩
    rcases hn.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  have hpair : ∀ q : ℕ, 1 < q → ¬n > q ∨ n % q ≠ 0 := by
    intro q hq1
    by_cases hgt : q < n
    · exact Or.inr fun hmod => hnd q hq1 ⟨hgt, hmod⟩
    · exact Or.inl hgt
  refine ⟨⟨⟨⟨⟨⟨⟨?_, hpair 2 (by omega)⟩, hpair 3 (by omega)⟩, hpair 5 (by omega)⟩,
    hpair 7 (by omega)⟩, hpair 11 (by omega)⟩, hpair 13 (by omega)⟩, hpair 17 (by omega)⟩
  have := hn.two_le
  omega

private def a355518_covered (n : ℕ) : Bool :=
  a355518_exc.any (· == n) || a355518_witnesses.any (fun w => w.1 == n)

private lemma a355518_all_covered_grid :
    ∀ a ∈ List.range 16, ∀ b ∈ List.range 20,
      let n := 20 * a + b
      n ≤ 300 → a355518_has_small_factor n = false → a355518_covered n = true := by
  decide

private lemma a355518_witness_valid :
    ∀ w ∈ a355518_witnesses,
      let (n, p, q, r) := w
      p.Prime ∧ q.Prime ∧ r.Prime ∧ n + q = 2 * p ∧ r + q ^ 2 = 2 * p ^ 2 := by
  intro w hmem
  simp only [a355518_witnesses, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a355518_R1_H1_R1.H1 := by
  intro n hle ⟨hn, hnr⟩
  have hcov : a355518_covered n = true := by
    have h := a355518_all_covered_grid (n / 20) (List.mem_range.mpr (by omega))
      (n % 20) (List.mem_range.mpr (by omega))
    have heq : 20 * (n / 20) + n % 20 = n := Nat.div_add_mod n 20
    dsimp only at h
    rw [heq] at h
    exact h hle (a355518_not_small_factor hn)
  unfold a355518_covered at hcov
  rw [Bool.or_eq_true] at hcov
  rcases hcov with hexc | hwit
  · rw [List.any_eq_true] at hexc
    rcases hexc with ⟨x, hx, hxe⟩
    simp only [beq_iff_eq] at hxe
    subst hxe
    simp only [a355518_exc, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx
  · rw [List.any_eq_true] at hwit
    rcases hwit with ⟨⟨n', p, q, r⟩, hmem, heq⟩
    simp only [beq_iff_eq] at heq
    subst heq
    exfalso
    exact hnr ⟨p, q, r, a355518_witness_valid (n', p, q, r) hmem⟩
