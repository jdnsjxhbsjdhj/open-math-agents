import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
SCC and tight-cut Pfaffian lifting reduction for
mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.

We prove the full combinatorial and algebraic Pfaffian lifting theory directly
inside this reduction:
- Cycle characterization of Pfaffian signings (`ok_of_cycles`, `ok_norm_diag`)
- Small base cases `n <= 3` (`ok_small_le2`, `ok_small_3`, `not_pfaffian_K33`)
- Brace characterization via 2-strong-connectivity of the directed graph `D(A)`
  (`brace_iff_reachAvoid`)
- Tight-cut child preservation (`tcA1_*`, `tcA2_*`), forward sign lifting
  (`tcLift_ok`), and converse (`tcConverse_1`, `tcConverse_2`)
- Strongly-connected-component block equivalence (`ok_submatrix_of_ok`,
  `ok_of_scc_blocks`)
- End-to-end soundness and completeness of any valid `SCCPlan`
  (`SCCPlan.sound_and_complete`).

Using `OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp`, we decompose
`OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2` into two
independent polynomial-time components:
- H1: oracle-free polynomial-time SCC/tight-cut query emitter and sign assembler.
- H2: polynomial-time delimited block mapper lifting any `TM2ComputableInPolyTime`
  function `f` over a delimited list of bitstrings while preserving a prefix context.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2

section PfaffianTheory

private def ok {n : ℕ} (A : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, (A i j = false → S i j = 0) ∧ (A i j = true → S i j = 1 ∨ S i j = -1)) ∧
  Matrix.det S = (matchings A : ℤ)

private def encS {n : ℕ} (S : Fin n → Fin n → ℤ) : List Bool :=
  encode (fun (i : Fin n) (j : Fin (2 * n)) =>
    if h : j.1 < n then decide (S i ⟨j.1, h⟩ = 1) else decide (S i ⟨j.1 - n, by omega⟩ = -1))

private def delimit (l : List Bool) : List Bool :=
  l.flatMap (fun b => [true, b]) ++ [false]

private def validSign {n : ℕ} (A : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, (A i j = false → S i j = 0) ∧ (A i j = true → S i j = 1 ∨ S i j = -1)

private def isMatching {n : ℕ} (A : Fin n → Fin n → Bool) (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, A i (e i) = true

private instance {n : ℕ} (A : Fin n → Fin n → Bool) (e : Equiv.Perm (Fin n)) :
    Decidable (isMatching A e) := by
  unfold isMatching; infer_instance

private lemma matchings_eq_card_filter {n : ℕ} (A : Fin n → Fin n → Bool) :
    matchings A = (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => isMatching A e)).card := by
  unfold matchings isMatching
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma term_of_not_matching {n : ℕ} {A : Fin n → Fin n → Bool} {S : Fin n → Fin n → ℤ}
    (hS : validSign A S) {e : Equiv.Perm (Fin n)} (he : ¬ isMatching A e) :
    (Equiv.Perm.sign e : ℤ) * ∏ i, S i (e i) = 0 := by
  unfold isMatching at he
  push Not at he
  obtain ⟨i, hi⟩ := he
  have hAf : A i (e i) = false := by cases h : A i (e i) <;> simp_all
  have hSi : S i (e i) = 0 := (hS i (e i)).1 hAf
  have hprod : ∏ j, S j (e j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hSi
  simp [hprod]

private lemma term_le_one_of_matching {n : ℕ} {A : Fin n → Fin n → Bool} {S : Fin n → Fin n → ℤ}
    (hS : validSign A S) {e : Equiv.Perm (Fin n)} (he : isMatching A e) :
    (Equiv.Perm.sign e : ℤ) * ∏ i, S i (e i) = 1 ∨
    (Equiv.Perm.sign e : ℤ) * ∏ i, S i (e i) = -1 := by
  have hprod : (∏ i, S i (e i)) = 1 ∨ (∏ i, S i (e i)) = -1 := by
    have hsq : (∏ i, S i (e i)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_eq_one
      intro i _
      rcases (hS i (e i)).2 (he i) with h | h <;> simp [h]
    have hmul : ((∏ i, S i (e i)) - 1) * ((∏ i, S i (e i)) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with h | h <;> [left; right] <;> omega
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs <;>
    rcases hprod with hp | hp <;> simp [hs, hp]

private lemma det_eq_sum_matchings {n : ℕ} {A : Fin n → Fin n → Bool} {S : Fin n → Fin n → ℤ}
    (hS : validSign A S) :
    Matrix.det S =
      ∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin n) => isMatching A e),
        (Equiv.Perm.sign e : ℤ) * ∏ i, S i (e i) := by
  change Matrix.det (Matrix.of S) = _
  rw [Matrix.det_apply]
  have h1 : ∀ e : Equiv.Perm (Fin n),
      (Equiv.Perm.sign e : ℤ) • (∏ i, S (e i) i) =
        (Equiv.Perm.sign e⁻¹ : ℤ) * ∏ i, S i (e⁻¹ i) := by
    intro e
    rw [zsmul_eq_mul, Equiv.Perm.sign_inv]
    congr 1
    refine Fintype.prod_equiv e (fun i => S (e i) i) (fun i => S i (e⁻¹ i)) ?_
    intro i; simp
  change ∑ e : Equiv.Perm (Fin n), (Equiv.Perm.sign e : ℤ) • (∏ i, S (e i) i) = _
  simp_rw [h1]
  rw [show (∑ e : Equiv.Perm (Fin n), (Equiv.Perm.sign e⁻¹ : ℤ) * ∏ i, S i (e⁻¹ i)) =
      ∑ e : Equiv.Perm (Fin n), (Equiv.Perm.sign e : ℤ) * ∏ i, S i (e i) from
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)]
  rw [← Finset.sum_subset (Finset.filter_subset (fun e : Equiv.Perm (Fin n) => isMatching A e) Finset.univ)]
  intro e _ he
  rw [Finset.mem_filter] at he
  have hnm : ¬ isMatching A e := fun h => he ⟨Finset.mem_univ _, h⟩
  exact term_of_not_matching hS hnm

private lemma ok_iff_all_matchings {n : ℕ} (A : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) :
    ok A S ↔ validSign A S ∧
      ∀ e : Equiv.Perm (Fin n), isMatching A e →
        (Equiv.Perm.sign e : ℤ) * ∏ i, S i (e i) = 1 := by
  constructor
  · rintro ⟨hS, hdet⟩
    refine ⟨hS, ?_⟩
    rw [det_eq_sum_matchings hS, matchings_eq_card_filter] at hdet
    set M := Finset.univ.filter (fun e : Equiv.Perm (Fin n) => isMatching A e)
    have hle : ∀ e ∈ M, (Equiv.Perm.sign e : ℤ) * ∏ i, S i (e i) ≤ 1 := by
      intro e he
      rcases term_le_one_of_matching hS (Finset.mem_filter.mp he).2 with h | h <;> omega
    have hsum : ∑ e ∈ M, (1 - (Equiv.Perm.sign e : ℤ) * ∏ i, S i (e i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      omega
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun e he => by
      have := hle e he; omega)).mp hsum
    intro e he
    have hmem : e ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    have := hzero e hmem
    omega
  · rintro ⟨hS, hall⟩
    refine ⟨hS, ?_⟩
    rw [det_eq_sum_matchings hS, matchings_eq_card_filter]
    rw [Finset.sum_congr rfl (fun e he => hall e (Finset.mem_filter.mp he).2)]
    simp

private lemma ok_norm_diag {n : ℕ} {A : Fin n → Fin n → Bool} {S : Fin n → Fin n → ℤ}
    (hdiag : ∀ i, A i i = true) (hok : ok A S) :
    let S' : Fin n → Fin n → ℤ := fun i j => S i i * S i j
    ok A S' ∧ ∀ i, S' i i = 1 := by
  rw [ok_iff_all_matchings] at hok
  rcases hok with ⟨hS, hall⟩
  have hid : (∏ i, S i i) = 1 := by
    have h := hall 1 (fun i => hdiag i)
    simp at h
    exact h
  have hSdiag : ∀ i, S i i = 1 ∨ S i i = -1 := fun i => (hS i i).2 (hdiag i)
  have hSdiag_sq : ∀ i, S i i * S i i = 1 := by
    intro i; rcases hSdiag i with h | h <;> simp [h]
  refine ⟨(ok_iff_all_matchings A _).mpr ⟨?_, ?_⟩, hSdiag_sq⟩
  · intro i j
    constructor
    · intro hf; simp [(hS i j).1 hf]
    · intro ht
      rcases hSdiag i with h1 | h1 <;> rcases (hS i j).2 ht with h2 | h2 <;> simp [h1, h2]
  · intro e he
    have hprod : (∏ i, S i i * S i (e i)) = (∏ i, S i i) * ∏ i, S i (e i) :=
      Finset.prod_mul_distrib
    rw [hprod, hid, one_mul]
    exact hall e he

private lemma ok_of_cycles {n : ℕ} {A : Fin n → Fin n → Bool} {S : Fin n → Fin n → ℤ}
    (hdiag : ∀ i, A i i = true) (hS : validSign A S) (hSdiag : ∀ i, S i i = 1)
    (hcyc : ∀ c : Equiv.Perm (Fin n), c.IsCycle → isMatching A c →
      (Equiv.Perm.sign c : ℤ) * ∏ i, S i (c i) = 1) :
    ok A S := by
  rw [ok_iff_all_matchings]
  refine ⟨hS, ?_⟩
  intro e
  refine Equiv.Perm.cycle_induction_on
    (P := fun σ => isMatching A σ → (Equiv.Perm.sign σ : ℤ) * ∏ i, S i (σ i) = 1) e ?_ ?_ ?_
  · intro _; simp [hSdiag]
  · intro c hc; exact hcyc c hc
  · intro σ τ hdisj _ ihσ ihτ hmul
    have hσm : isMatching A σ := by
      intro i
      rcases hdisj i with h | h
      · rw [h]; exact hdiag i
      · have hτi : (σ * τ) i = σ i := by simp [Equiv.Perm.mul_apply, h]
        rw [← hτi]; exact hmul i
    have hτm : isMatching A τ := by
      intro i
      rcases hdisj (τ i) with h | h
      · have hσi : (σ * τ) i = τ i := by simp [Equiv.Perm.mul_apply, h]
        rw [← hσi]; exact hmul i
      · have : τ i = i := τ.injective h
        rw [this]; exact hdiag i
    have hprod : (∏ i, S i ((σ * τ) i)) = (∏ i, S i (σ i)) * (∏ i, S i (τ i)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rcases hdisj i with hσi | hτi
      · rcases hdisj (τ i) with hστi | hττi
        · simp [Equiv.Perm.mul_apply, hσi, hστi, hSdiag]
        · have hτi' : τ i = i := τ.injective hττi
          simp [Equiv.Perm.mul_apply, hσi, hτi', hSdiag]
      · simp [Equiv.Perm.mul_apply, hτi, hSdiag]
    rw [map_mul, Units.val_mul, hprod]
    have h1 := ihσ hσm
    have h2 := ihτ hτm
    calc (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
          ((∏ i, S i (σ i)) * (∏ i, S i (τ i)))
        = ((Equiv.Perm.sign σ : ℤ) * ∏ i, S i (σ i)) *
          ((Equiv.Perm.sign τ : ℤ) * ∏ i, S i (τ i)) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1

private lemma not_pfaffian_K33 : ¬ ∃ S : Fin 3 → Fin 3 → ℤ, ok (fun _ _ => true) S := by
  rintro ⟨S0, hok0⟩
  obtain ⟨hok, hdiag⟩ := ok_norm_diag (fun _ => rfl) hok0
  set S : Fin 3 → Fin 3 → ℤ := fun i j => S0 i i * S0 i j
  rw [ok_iff_all_matchings] at hok
  rcases hok with ⟨_, hall⟩
  have h01 := hall (Equiv.swap 0 1) (fun _ => rfl)
  have h02 := hall (Equiv.swap 0 2) (fun _ => rfl)
  have h12 := hall (Equiv.swap 1 2) (fun _ => rfl)
  have h012 := hall (Equiv.swap 0 1 * Equiv.swap 1 2) (fun _ => rfl)
  have h021 := hall (Equiv.swap 1 2 * Equiv.swap 0 1) (fun _ => rfl)
  have hs01 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hs02 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs01_2 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hs01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hs12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hs12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hs02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hs02_2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at h01
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)] at h02
  rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)] at h12
  rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)] at h012 h021
  change (-(1 : ℤ)) * _ = 1 at h01 h02 h12
  change ((-1 : ℤ) * (-1 : ℤ)) * _ = 1 at h012 h021
  simp only [Fin.prod_univ_three, Equiv.Perm.mul_apply, hs01, hs02, hs12,
    hs01_0, hs01_2, hs12_1, hs12_2, hs02_0, hs02_2] at h01 h02 h12 h012 h021
  change -(1 : ℤ) * (S 0 1 * S 1 0 * S 2 2) = 1 at h01
  change -(1 : ℤ) * (S 0 2 * S 1 1 * S 2 0) = 1 at h02
  change -(1 : ℤ) * (S 0 0 * S 1 2 * S 2 1) = 1 at h12
  change ((-1 : ℤ) * (-1 : ℤ)) * (S 0 1 * S 1 2 * S 2 0) = 1 at h012
  change ((-1 : ℤ) * (-1 : ℤ)) * (S 0 2 * S 1 0 * S 2 1) = 1 at h021
  have hd0 : S 0 0 = 1 := hdiag 0
  have hd1 : S 1 1 = 1 := hdiag 1
  have hd2 : S 2 2 = 1 := hdiag 2
  rw [hd2] at h01; rw [hd1] at h02; rw [hd0] at h12
  have p1 : S 0 1 * S 1 0 = -1 := by linarith
  have p2 : S 0 2 * S 2 0 = -1 := by linarith
  have p3 : S 1 2 * S 2 1 = -1 := by linarith
  have p4 : S 0 1 * S 1 2 * S 2 0 = 1 := by linarith
  have p5 : S 0 2 * S 1 0 * S 2 1 = 1 := by linarith
  have hprod : (S 0 1 * S 1 2 * S 2 0) * (S 0 2 * S 1 0 * S 2 1) =
      (S 0 1 * S 1 0) * (S 0 2 * S 2 0) * (S 1 2 * S 2 1) := by ring
  rw [p1, p2, p3, p4, p5] at hprod
  omega

private lemma ok_small_le2 {n : ℕ} (hn : n ≤ 2) (A : Fin n → Fin n → Bool) (hdiag : ∀ i, A i i = true) :
    let S : Fin n → Fin n → ℤ := fun i j =>
      if A i j = false then 0 else if i = j then 1 else if i.1 < j.1 then 1 else -1
    ok A S ∧ ∀ i, S i i = 1 := by
  intro S
  have hSdiag : ∀ i, S i i = 1 := by intro i; simp [S, hdiag i]
  have hSvalid : validSign A S := by
    intro i j; constructor
    · intro h; simp [S, h]
    · intro h; dsimp only [S]; rw [h]; simp only [Bool.true_eq_false, ↓reduceIte]; split_ifs <;> simp
  refine ⟨ok_of_cycles hdiag hSvalid hSdiag ?_, hSdiag⟩
  intro c hc hcm
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exfalso; obtain ⟨x, _⟩ := hc.nonempty_support; exact Fin.elim0 x
  · exfalso
    have h2 := hc.two_le_card_support
    have hle : c.support.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hle; omega
  · have hsupp2 : c.support.card = 2 := by
      have h1 := hc.two_le_card_support
      have h2 : c.support.card ≤ 2 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ c.support
      omega
    have h0 : c 0 = 1 := by
      have hmem : (0 : Fin 2) ∈ c.support := by
        have hfull : c.support = Finset.univ :=
          Finset.eq_univ_of_card c.support (by simp [hsupp2])
        rw [hfull]; exact Finset.mem_univ 0
      have hne : c 0 ≠ 0 := Equiv.Perm.mem_support.mp hmem
      generalize hx : c 0 = x at hne ⊢
      fin_cases x <;> simp_all
    have h1 : c 1 = 0 := by
      have hne : c 1 ≠ 1 := by
        intro h; have := c.injective (h.trans h0.symm); exact absurd this (by decide)
      generalize hx : c 1 = x at hne ⊢
      fin_cases x <;> simp_all
    have hsign : (Equiv.Perm.sign c : ℤ) = -1 := by
      rw [hc.sign, hsupp2]; norm_num
    rw [hsign, Fin.prod_univ_two, h0, h1]
    have hA01 : A 0 1 = true := h0 ▸ hcm 0
    have hA10 : A 1 0 = true := h1 ▸ hcm 1
    simp [S, hA01, hA10]

private lemma perm_fin3_cases (e : Equiv.Perm (Fin 3)) :
    e = 1 ∨ e = Equiv.swap 0 1 ∨ e = Equiv.swap 0 2 ∨ e = Equiv.swap 1 2 ∨
    e = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ e = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  have h01 : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
  have h02 : e 0 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
  have h12 : e 1 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
  generalize he0 : e 0 = x0 at h01 h02
  generalize he1 : e 1 = x1 at h01 h12
  generalize he2 : e 2 = x2 at h02 h12
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
    simp_all only [ne_eq, not_true_eq_false]
  · left; ext i; fin_cases i <;> simp [he0, he1, he2]
  · right; right; right; left; ext i; fin_cases i <;> (simp [he0, he1, he2]; try decide)
  · right; left; ext i; fin_cases i <;> (simp [he0, he1, he2]; try decide)
  · right; right; right; right; left; ext i; fin_cases i <;> (simp [he0, he1, he2]; try decide)
  · right; right; right; right; right; ext i; fin_cases i <;> (simp [he0, he1, he2]; try decide)
  · right; right; left; ext i; fin_cases i <;> (simp [he0, he1, he2]; try decide)

private lemma ok_small_3 (A : Fin 3 → Fin 3 → Bool) (hdiag : ∀ i, A i i = true)
    (a b : Fin 3) (hmiss : A a b = false) :
    let c : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
    let S : Fin 3 → Fin 3 → ℤ := fun i j =>
      if A i j = false then 0
      else if i = j then 1
      else if i = a ∧ j = c then 1
      else if i = c ∧ j = a then -1
      else if i = b ∧ j = c then 1
      else if i = c ∧ j = b then -1
      else -1
    ok A S ∧ ∀ i, S i i = 1 := by
  intro c S
  have hab : a ≠ b := by intro h; subst h; rw [hdiag a] at hmiss; exact Bool.noConfusion hmiss
  have hSdiag : ∀ i, S i i = 1 := by intro i; simp [S, hdiag i]
  have hSvalid : validSign A S := by
    intro i j; constructor
    · intro h; simp [S, h]
    · intro h; dsimp only [S]; rw [h]; simp only [Bool.true_eq_false, ↓reduceIte]; split_ifs <;> simp
  refine ⟨(ok_iff_all_matchings A S).mpr ⟨hSvalid, ?_⟩, hSdiag⟩
  intro e he
  have hAab_ne : e a ≠ b := by
    intro h; have := he a; rw [h, hmiss] at this; exact Bool.noConfusion this
  have hprod_eq : (∏ i, S i (e i)) =
      ∏ i, (if i = e i then (1 : ℤ)
        else if i = a ∧ e i = c then 1
        else if i = c ∧ e i = a then -1
        else if i = b ∧ e i = c then 1
        else if i = c ∧ e i = b then -1
        else -1) := by
    apply Finset.prod_congr rfl
    intro i _
    simp [S, he i]
  rw [hprod_eq]
  rcases perm_fin3_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases a <;> fin_cases b <;>
    simp only [c, Fin.prod_univ_three, Equiv.Perm.sign_one,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
      map_mul, Units.val_one, Units.val_neg, Equiv.Perm.one_apply,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hab hAab_ne ⊢ <;>
    try contradiction
  all_goals decide

private def Reach {n : ℕ} (A : Fin n → Fin n → Bool) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun i j => A i j = true)

private def ReachAvoid {n : ℕ} (A : Fin n → Fin n → Bool) (w u v : Fin n) : Prop :=
  u ≠ w ∧ v ≠ w ∧ Relation.ReflTransGen (fun i j => i ≠ w ∧ j ≠ w ∧ A i j = true) u v

private lemma reach_of_perm_iter {n : ℕ} {A : Fin n → Fin n → Bool} {e : Equiv.Perm (Fin n)}
    (he : isMatching A e) (u : Fin n) : ∀ k : ℕ, Reach A u (e^[k] u) := by
  intro k
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Relation.ReflTransGen.tail ih (he (e^[k] u))

private lemma cycle_support_same_reach {n : ℕ} {A : Fin n → Fin n → Bool} {c : Equiv.Perm (Fin n)}
    (hc : c.IsCycle) (hcm : isMatching A c) {u v : Fin n}
    (hu : u ∈ c.support) (hv : v ∈ c.support) : Reach A u v := by
  have hsc : c.SameCycle u v := hc.sameCycle (Equiv.Perm.mem_support.mp hu) (Equiv.Perm.mem_support.mp hv)
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  rw [← hk, Equiv.Perm.coe_pow]
  exact reach_of_perm_iter hcm u k

private lemma brace_iff_reachAvoid {n : ℕ} {A : Fin n → Fin n → Bool}
    (hn : 4 ≤ n) (hdiag : ∀ i, A i i = true) :
    (∀ X : Finset (Fin n), 1 ≤ X.card → X.card + 2 ≤ n →
      X.card + 2 ≤ (Finset.univ.filter fun j => ∃ i ∈ X, A i j = true).card) ↔
    (∀ w u v : Fin n, u ≠ w → v ≠ w → ReachAvoid A w u v) := by
  constructor
  · intro hbrace w u v huw hvw
    classical
    by_contra hnot
    let X : Finset (Fin n) := Finset.univ.filter fun z => ReachAvoid A w u z
    have huX : u ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, huw, Relation.ReflTransGen.refl⟩
    have hwX : w ∉ X := by
      intro hw; exact (Finset.mem_filter.mp hw).2.2.1 rfl
    have hvX : v ∉ X := by
      intro hv; exact hnot (Finset.mem_filter.mp hv).2
    have hX1 : 1 ≤ X.card := Finset.one_le_card.mpr ⟨u, huX⟩
    have hX2 : X.card + 2 ≤ n := by
      have hsub : X ⊆ (Finset.univ.erase w).erase v := by
        intro z hz
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun h => hvX (h ▸ hz), fun h => hwX (h ▸ hz), Finset.mem_univ _⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hNsub : (Finset.univ.filter fun j => ∃ i ∈ X, A i j = true) ⊆ insert w X := by
      intro j hj
      obtain ⟨i, hiX, hij⟩ := (Finset.mem_filter.mp hj).2
      by_cases hjw : j = w
      · exact Finset.mem_insert.mpr (Or.inl hjw)
      · apply Finset.mem_insert.mpr; right
        rw [Finset.mem_filter] at hiX ⊢
        refine ⟨Finset.mem_univ _, huw, hjw, ?_⟩
        exact Relation.ReflTransGen.tail hiX.2.2.2 ⟨hiX.2.2.1, hjw, hij⟩
    have hNle : (Finset.univ.filter fun j => ∃ i ∈ X, A i j = true).card ≤ X.card + 1 := by
      calc (Finset.univ.filter fun j => ∃ i ∈ X, A i j = true).card
          ≤ (insert w X).card := Finset.card_le_card hNsub
        _ = X.card + 1 := Finset.card_insert_of_notMem hwX
    have hge := hbrace X hX1 hX2
    omega
  · intro h2sc X hX1 hX2
    by_contra hlt
    push Not at hlt
    set N : Finset (Fin n) := Finset.univ.filter fun j => ∃ i ∈ X, A i j = true
    have hXsubN : X ⊆ N := by
      intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hdiag i⟩
    have hdiff_le : (N \ X).card ≤ 1 := by
      have hcard := Finset.card_sdiff_of_subset hXsubN
      omega
    have hcomp_card : 2 ≤ (Finset.univ \ X).card := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ X)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨w, hwX, hNw⟩ : ∃ w : Fin n, w ∉ X ∧ N ⊆ insert w X := by
      rcases Finset.eq_empty_or_nonempty (N \ X) with hemp | ⟨w, hw⟩
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ X).card)
        refine ⟨w, (Finset.mem_sdiff.mp hw).2, ?_⟩
        intro j hj
        by_cases hjX : j ∈ X
        · exact Finset.mem_insert_of_mem hjX
        · exfalso; exact Finset.notMem_empty j (hemp ▸ Finset.mem_sdiff.mpr ⟨hj, hjX⟩)
      · have hsing : N \ X = {w} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hw, fun z hz => Finset.card_le_one.mp hdiff_le z hz w hw⟩
        refine ⟨w, (Finset.mem_sdiff.mp hw).2, ?_⟩
        intro j hj
        by_cases hjX : j ∈ X
        · exact Finset.mem_insert_of_mem hjX
        · have hjmem : j ∈ N \ X := Finset.mem_sdiff.mpr ⟨hj, hjX⟩
          rw [hsing, Finset.mem_singleton] at hjmem
          exact Finset.mem_insert.mpr (Or.inl hjmem)
    have hv_exists : ((Finset.univ \ X).erase w).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwX⟩)]
      omega
    obtain ⟨v, hv⟩ := hv_exists
    have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
    have hvX : v ∉ X := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
    obtain ⟨u, huX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have huw : u ≠ w := fun h => hwX (h ▸ huX)
    have hreach := (h2sc w u v huw hvw).2.2
    have hstay : ∀ z, Relation.ReflTransGen (fun i j => i ≠ w ∧ j ≠ w ∧ A i j = true) u z → z ∈ X := by
      intro z hz
      induction hz with
      | refl => exact huX
      | @tail a b _ hab iha =>
        have hbN : b ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, iha, hab.2.2⟩
        rcases Finset.mem_insert.mp (hNw hbN) with rfl | hbX
        · exact absurd rfl hab.2.1
        · exact hbX
    exact hvX (hstay v hreach)

private lemma isCycle_pow_eq_one_of_fix {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle)
    {u : Fin n} (hu : u ∈ c.support) {t : ℕ} (ht : (c ^ t) u = u) : c ^ t = 1 := by
  ext z
  simp only [Equiv.Perm.coe_one, id_eq]
  by_cases hz : z ∈ c.support
  · have hsc := hc.sameCycle (Equiv.Perm.mem_support.mp hu) (Equiv.Perm.mem_support.mp hz)
    obtain ⟨j, rfl⟩ := hsc.exists_nat_pow_eq
    have hcomm : (c ^ t) ((c ^ j) u) = (c ^ j) ((c ^ t) u) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
    rw [hcomm, ht]
  · have hfix : c z = z := Equiv.Perm.notMem_support.mp hz
    clear ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hz' : (c ^ t) z = z := Fin.ext ih
      rw [hz', hfix]

private lemma cycle_iter_mod {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle) (x : Fin n) (t : ℕ) :
    c^[t % c.support.card] x = c^[t] x := by
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, ← hc.orderOf, pow_mod_orderOf]

private lemma cycle_iter_card {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle) (x : Fin n) :
    c^[c.support.card] x = x := by
  rw [← Equiv.Perm.coe_pow, ← hc.orderOf, pow_orderOf_eq_one]; rfl

private lemma cycle_iter_inj {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle)
    {u : Fin n} (hu : u ∈ c.support) {a b : ℕ}
    (ha : a < c.support.card) (hb : b < c.support.card)
    (heq : c^[a] u = c^[b] u) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfix : (c ^ (b - a)) u = u := by
      have hadd : (c ^ a) ((c ^ (b - a)) u) = (c ^ a) u := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        simpa [Equiv.Perm.coe_pow] using heq.symm
      exact (c ^ a).injective hadd
    have hdvd : c.support.card ∣ (b - a) := by
      rw [← hc.orderOf]; exact orderOf_dvd_of_pow_eq_one (isCycle_pow_eq_one_of_fix hc hu hfix)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  · have hfix : (c ^ (a - b)) u = u := by
      have hadd : (c ^ b) ((c ^ (a - b)) u) = (c ^ b) u := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        simpa [Equiv.Perm.coe_pow] using heq
      exact (c ^ b).injective hadd
    have hdvd : c.support.card ∣ (a - b) := by
      rw [← hc.orderOf]; exact orderOf_dvd_of_pow_eq_one (isCycle_pow_eq_one_of_fix hc hu hfix)
    have := Nat.le_of_dvd (by omega) hdvd; omega

private lemma cycle_iter_mem_support {n : ℕ} {c : Equiv.Perm (Fin n)}
    {u : Fin n} (hu : u ∈ c.support) (t : ℕ) : c^[t] u ∈ c.support := by
  rw [Equiv.Perm.mem_support]; intro hfix
  have h1 : (c ^ t) (c u) = (c ^ t) u := by
    simpa [Equiv.Perm.coe_pow, ← Function.iterate_succ_apply, Function.iterate_succ_apply'] using hfix
  exact Equiv.Perm.mem_support.mp hu ((c ^ t).injective h1)

private lemma cycle_prod_orbit {n : ℕ} {c : Equiv.Perm (Fin n)} (hc : c.IsCycle)
    {u : Fin n} (hu : u ∈ c.support) {S : Fin n → Fin n → ℤ} (hSdiag : ∀ i, S i i = 1) :
    (∏ i, S i (c i)) = ∏ t : Fin c.support.card, S (c^[t.1] u) (c (c^[t.1] u)) := by
  have h1 : (∏ i, S i (c i)) = ∏ i ∈ c.support, S i (c i) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Equiv.Perm.notMem_support.mp hi, hSdiag i]
  rw [h1]
  refine (Finset.prod_bij (fun (t : Fin c.support.card) _ => c^[t.1] u)
    (fun t _ => cycle_iter_mem_support hu t.1)
    (fun t1 _ t2 _ heq => Fin.ext (cycle_iter_inj hc hu t1.2 t2.2 heq))
    ?_ (fun _ _ => rfl)).symm
  intro x hx
  have hsc := hc.sameCycle (Equiv.Perm.mem_support.mp hu) (Equiv.Perm.mem_support.mp hx)
  obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
  refine ⟨⟨m % c.support.card, Nat.mod_lt _ (by have := hc.two_le_card_support; omega)⟩,
    Finset.mem_univ _, ?_⟩
  rw [cycle_iter_mod hc u m, ← Equiv.Perm.coe_pow, hm]

private lemma formPerm_isMatching_of_len {n m : ℕ} {A : Fin n → Fin n → Bool}
    (hdiag : ∀ i, A i i = true) {l : List (Fin n)} (hl : l.Nodup) (hm : l.length = m) (h2 : 2 ≤ m)
    (hedge : ∀ (t : ℕ) (ht : t < m),
      A (l[t]'(by omega)) (l[(t + 1) % m]'(by rw [hm]; exact Nat.mod_lt _ (by omega))) = true) :
    isMatching A l.formPerm := by
  intro i
  by_cases hi : i ∈ l
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
    rw [List.formPerm_apply_getElem l hl t ht]
    have ht' : t < m := hm ▸ ht
    have h := hedge t ht'
    simpa [hm] using h
  · have hnot : i ∉ l.formPerm.support := by
      rw [List.support_formPerm_of_nodup l hl (fun x h => by rw [h] at hm; simp at hm; omega)]
      exact fun h => hi (List.mem_toFinset.mp h)
    rw [Equiv.Perm.notMem_support.mp hnot]
    exact hdiag i

private lemma formPerm_sign_val_of_len {n m : ℕ} {l : List (Fin n)} (hl : l.Nodup) (hm : l.length = m) (h2 : 2 ≤ m) :
    (Equiv.Perm.sign l.formPerm : ℤ) = -(-1 : ℤ) ^ m := by
  have hc : l.formPerm.IsCycle := List.isCycle_formPerm hl (by omega)
  have hsupp : l.formPerm.support = l.toFinset :=
    List.support_formPerm_of_nodup l hl (fun x h => by rw [h] at hm; simp at hm; omega)
  have hcard : l.formPerm.support.card = m := by
    rw [hsupp, List.toFinset_card_of_nodup hl, hm]
  rw [hc.sign, hcard]
  simp

private lemma formPerm_prod_eq_of_len {n m : ℕ} {l : List (Fin n)} (hl : l.Nodup) (hm : l.length = m) (h2 : 2 ≤ m)
    (S : Fin n → Fin n → ℤ) (hSdiag : ∀ i, S i i = 1) :
    (∏ i, S i (l.formPerm i)) =
      ∏ t : Fin m, S (l[t.1]'(by omega)) (l[(t.1 + 1) % m]'(by rw [hm]; exact Nat.mod_lt _ (by omega))) := by
  have hsupp : l.formPerm.support = l.toFinset :=
    List.support_formPerm_of_nodup l hl (fun x h => by rw [h] at hm; simp at hm; omega)
  have h1 : (∏ i, S i (l.formPerm i)) = ∏ i ∈ l.toFinset, S i (l.formPerm i) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have hnot : i ∉ l.formPerm.support := by rwa [hsupp]
    rw [Equiv.Perm.notMem_support.mp hnot, hSdiag i]
  rw [h1]
  refine (Finset.prod_bij (fun (t : Fin m) _ => l[t.1]'(by omega))
    (fun t _ => List.mem_toFinset.mpr (List.getElem_mem (by omega)))
    (fun t1 _ t2 _ heq => Fin.ext ((List.Nodup.getElem_inj_iff hl).mp heq))
    (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      exact ⟨⟨t, hm ▸ ht⟩, Finset.mem_univ _, rfl⟩) ?_).symm
  intro t _
  have hfp : l.formPerm (l[t.1]'(by omega)) = l[(t.1 + 1) % l.length]'(Nat.mod_lt _ (by omega)) :=
    List.formPerm_apply_getElem l hl t.1 (by omega)
  rw [hfp]
  simp [hm]

private lemma cycle_cross_decomp {n : ℕ} (A : Fin n → Fin n → Bool) (inX : Fin n → Bool) (w : Fin n)
    (hw : inX w = false)
    (hcut : ∀ x y : Fin n, inX x = true → y ≠ w → inX y = false → A x y = false)
    {c : Equiv.Perm (Fin n)} (hc : c.IsCycle) (hcm : isMatching A c)
    {x0 y0 : Fin n} (hx0 : x0 ∈ c.support) (hx0X : inX x0 = true)
    (hy0 : y0 ∈ c.support) (hy0w : y0 ≠ w) (hy0Y : inX y0 = false) :
    w ∈ c.support ∧
    ∃ r : ℕ, 1 ≤ r ∧ r + 1 < c.support.card ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ r → c^[t] w ≠ w ∧ inX (c^[t] w) = false) ∧
      (∀ t : ℕ, r + 1 ≤ t → t < c.support.card → inX (c^[t] w) = true) := by
  have hsc_xy : c.SameCycle x0 y0 :=
    hc.sameCycle (Equiv.Perm.mem_support.mp hx0) (Equiv.Perm.mem_support.mp hy0)
  obtain ⟨m0, hm0⟩ := hsc_xy.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hm0
  have hw_in : w ∈ c.support := by
    by_contra hwnot
    have hstay : ∀ t : ℕ, inX (c^[t] x0) = true := by
      intro t
      induction t with
      | zero => exact hx0X
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hstep := hcm (c^[t] x0)
        have hne_w : c (c^[t] x0) ≠ w := by
          intro heq
          have hcmem : c (c^[t] x0) ∈ c.support :=
            Equiv.Perm.apply_mem_support.mpr (cycle_iter_mem_support hx0 t)
          rw [heq] at hcmem; exact hwnot hcmem
        cases h : inX (c (c^[t] x0))
        · exfalso; have := hcut (c^[t] x0) (c (c^[t] x0)) ih hne_w h; rw [hstep] at this; exact Bool.noConfusion this
        · rfl
    have := hstay m0
    rw [hm0, hy0Y] at this
    exact Bool.noConfusion this
  refine ⟨hw_in, ?_⟩
  set k := c.support.card
  have hv_ne_w : ∀ t : ℕ, 1 ≤ t → t < k → c^[t] w ≠ w := by
    intro t ht1 htk heq
    have := cycle_iter_inj hc hw_in htk (by have := hc.two_le_card_support; omega) (by simpa using heq : c^[t] w = c^[0] w)
    omega
  have hstayX : ∀ t0 : ℕ, 1 ≤ t0 → t0 < k → inX (c^[t0] w) = true →
      ∀ t : ℕ, t0 ≤ t → t < k → inX (c^[t] w) = true := by
    intro t0 ht01 _ ht0X t ht0t htk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht0t
    induction d with
    | zero => simpa using ht0X
    | succ d ih =>
      have ih' := ih (by omega) (by omega)
      rw [← add_assoc, Function.iterate_succ_apply']
      have hstep := hcm (c^[t0 + d] w)
      have hnew := hv_ne_w (t0 + d + 1) (by omega) htk
      rw [Function.iterate_succ_apply'] at hnew
      cases h : inX (c (c^[t0 + d] w))
      · exfalso; have := hcut _ _ ih' hnew h; rw [hstep] at this; exact Bool.noConfusion this
      · rfl
  have hexX : ∃ t : ℕ, 1 ≤ t ∧ t < k ∧ inX (c^[t] w) = true := by
    have hsc_wx : c.SameCycle w x0 :=
      hc.sameCycle (Equiv.Perm.mem_support.mp hw_in) (Equiv.Perm.mem_support.mp hx0)
    obtain ⟨t, ht⟩ := hsc_wx.exists_nat_pow_eq
    refine ⟨t % k, ?_, Nat.mod_lt _ (by have := hc.two_le_card_support; omega), ?_⟩
    · by_contra h0
      have hmod0 : t % k = 0 := by omega
      have h1 : c^[t % k] w = x0 := by rw [cycle_iter_mod hc w t, ← Equiv.Perm.coe_pow, ht]
      rw [hmod0] at h1; simp only [Function.iterate_zero_apply] at h1
      rw [← h1, hw] at hx0X; exact Bool.noConfusion hx0X
    · rw [cycle_iter_mod hc w t, ← Equiv.Perm.coe_pow, ht]; exact hx0X
  have hexY : ∃ t : ℕ, 1 ≤ t ∧ t < k ∧ inX (c^[t] w) = false := by
    have hsc_wy : c.SameCycle w y0 :=
      hc.sameCycle (Equiv.Perm.mem_support.mp hw_in) (Equiv.Perm.mem_support.mp hy0)
    obtain ⟨t, ht⟩ := hsc_wy.exists_nat_pow_eq
    refine ⟨t % k, ?_, Nat.mod_lt _ (by have := hc.two_le_card_support; omega), ?_⟩
    · by_contra h0
      have hmod0 : t % k = 0 := by omega
      have h1 : c^[t % k] w = y0 := by rw [cycle_iter_mod hc w t, ← Equiv.Perm.coe_pow, ht]
      rw [hmod0] at h1; simp only [Function.iterate_zero_apply] at h1
      exact hy0w h1.symm
    · rw [cycle_iter_mod hc w t, ← Equiv.Perm.coe_pow, ht]; exact hy0Y
  let tX := Nat.find hexX
  have htX_spec : 1 ≤ tX ∧ tX < k ∧ inX (c^[tX] w) = true := Nat.find_spec hexX
  have htX_gt1 : 2 ≤ tX := by
    by_contra hle
    have htX1 : tX = 1 := by omega
    obtain ⟨ty, hty1, htyk, htyY⟩ := hexY
    have := hstayX 1 (le_refl 1) (by omega) (htX1 ▸ htX_spec.2.2) ty hty1 htyk
    rw [htyY] at this; exact Bool.noConfusion this
  refine ⟨tX - 1, by omega, by omega, ?_, ?_⟩
  · intro t ht1 htr
    refine ⟨hv_ne_w t ht1 (by omega), ?_⟩
    have hlt : t < tX := by omega
    have hnot := Nat.find_min hexX hlt
    cases h : inX (c^[t] w)
    · rfl
    · exfalso; exact hnot ⟨ht1, by omega, h⟩
  · intro t htr htk
    exact hstayX tX htX_spec.1 htX_spec.2.1 htX_spec.2.2 t (by omega) htk

private def tcA1 {n n1 : ℕ} (A : Fin n → Fin n → Bool) (inX : Fin n → Bool) (w : Fin n)
    (idx1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) (w1 : Fin n1) :
    Fin n1 → Fin n1 → Bool :=
  fun a b =>
    if a = w1 then decide (∃ i : Fin n, inX i = false ∧ A i (idx1 b).1 = true)
    else A (idx1 a).1 (idx1 b).1

private def tcA2 {n n2 : ℕ} (A : Fin n → Fin n → Bool) (inX : Fin n → Bool) (w : Fin n)
    (idx2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) (w2 : Fin n2) :
    Fin n2 → Fin n2 → Bool :=
  fun a b =>
    if b = w2 then decide (∃ j : Fin n, (inX j = true ∨ j = w) ∧ A (idx2 a).1 j = true)
    else A (idx2 a).1 (idx2 b).1

private def tcLiftSign {n n1 n2 : ℕ} (A : Fin n → Fin n → Bool) (inX : Fin n → Bool) (w : Fin n)
    (idx1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) (w1 : Fin n1)
    (idx2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) (w2 : Fin n2)
    (S1 : Fin n1 → Fin n1 → ℤ) (S2 : Fin n2 → Fin n2 → ℤ) : Fin n → Fin n → ℤ :=
  fun i j =>
    if A i j = false then 0
    else if i = j then 1
    else if hi1 : inX i = true ∨ i = w then
      if hj1 : inX j = true ∨ j = w then S1 (idx1.symm ⟨i, hi1⟩) (idx1.symm ⟨j, hj1⟩)
      else S2 w2 (idx2.symm ⟨j, Or.inr (by cases h : inX j <;> simp_all)⟩)
    else
      if hj2 : j = w ∨ inX j = false then
        S2 (idx2.symm ⟨i, Or.inr (by cases h : inX i <;> simp_all)⟩) (idx2.symm ⟨j, hj2⟩)
      else
        S1 w1 (idx1.symm ⟨j, Or.inl (by cases h : inX j <;> simp_all)⟩) *
        S2 (idx2.symm ⟨i, Or.inr (by cases h : inX i <;> simp_all)⟩) w2

private lemma tcA1_diag {n n1 : ℕ} {A : Fin n → Fin n → Bool} {inX : Fin n → Bool} {w : Fin n}
    (hdiag : ∀ i, A i i = true) (hw : inX w = false)
    (idx1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) {w1 : Fin n1} (hw1 : (idx1 w1).1 = w) :
    ∀ a : Fin n1, tcA1 A inX w idx1 w1 a a = true := by
  intro a
  unfold tcA1
  split_ifs with h
  · subst h; rw [decide_eq_true_eq]; exact ⟨w, hw, hw1.symm ▸ hdiag w⟩
  · exact hdiag _

private lemma tcA2_diag {n n2 : ℕ} {A : Fin n → Fin n → Bool} {inX : Fin n → Bool} {w : Fin n}
    (hdiag : ∀ i, A i i = true)
    (idx2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) {w2 : Fin n2} (hw2 : (idx2 w2).1 = w) :
    ∀ a : Fin n2, tcA2 A inX w idx2 w2 a a = true := by
  intro a
  unfold tcA2
  split_ifs with h
  · subst h; rw [decide_eq_true_eq]; exact ⟨w, Or.inr rfl, hw2.symm ▸ hdiag w⟩
  · exact hdiag _

private lemma tcA1_matching_covered {n n1 : ℕ} {A : Fin n → Fin n → Bool} {inX : Fin n → Bool} {w : Fin n}
    (hw : inX w = false)
    (hcov : ∀ i j, A i j = true → ∃ e : Equiv.Perm (Fin n), isMatching A e ∧ e i = j)
    (hcut : ∀ x y : Fin n, inX x = true → y ≠ w → inX y = false → A x y = false)
    (idx1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) {w1 : Fin n1} (hw1 : (idx1 w1).1 = w) :
    ∀ a b : Fin n1, tcA1 A inX w idx1 w1 a b = true →
      ∃ e1 : Equiv.Perm (Fin n1), isMatching (tcA1 A inX w idx1 w1) e1 ∧ e1 a = b := by
  intro a b hab
  have hproj : ∀ (e : Equiv.Perm (Fin n)), isMatching A e →
      ∃ e1 : Equiv.Perm (Fin n1), isMatching (tcA1 A inX w idx1 w1) e1 ∧
        (∀ x : Fin n1, x ≠ w1 → (idx1 (e1 x)).1 = e (idx1 x).1) ∧
        (∃ i0 : Fin n, inX i0 = false ∧ e i0 = (idx1 (e1 w1)).1) := by
    intro e he
    have hXmap : ∀ x : Fin n, inX x = true → inX (e x) = true ∨ e x = w := by
      intro x hx
      by_cases hew : e x = w
      · exact Or.inr hew
      · left
        cases h : inX (e x)
        · exfalso; have := hcut x (e x) hx hew h; rw [he x] at this; exact Bool.noConfusion this
        · rfl
    let f : {x : Fin n1 // x ≠ w1} → Fin n1 := fun x =>
      idx1.symm ⟨e (idx1 x.1).1, hXmap (idx1 x.1).1 (by
        rcases (idx1 x.1).2 with h | h
        · exact h
        · exfalso; exact x.2 (idx1.injective (Subtype.ext (h.trans hw1.symm))))⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 := congrArg (fun z => (idx1 z).1) hxy
      simp only [f, Equiv.apply_symm_apply] at h1
      exact Subtype.ext (idx1.injective (Subtype.ext (e.injective h1)))
    have hcard_miss : (Finset.univ \ (Finset.univ.image f)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Finset.card_univ,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      have hw1_lt := w1.isLt
      omega
    obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp hcard_miss
    have hb0_notmem : b0 ∉ Finset.univ.image f := by
      have : b0 ∈ Finset.univ \ Finset.univ.image f := by rw [hb0_eq]; exact Finset.mem_singleton_self b0
      exact (Finset.mem_sdiff.mp this).2
    let toF : Fin n1 → Fin n1 := fun x => if hx : x = w1 then b0 else f ⟨x, hx⟩
    have htoF_inj : Function.Injective toF := by
      intro x y hxy
      dsimp only [toF] at hxy
      split_ifs at hxy with hx hy hy
      · rw [hx, hy]
      · exfalso; exact hb0_notmem (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, hxy.symm⟩)
      · exfalso; exact hb0_notmem (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, hxy⟩)
      · exact congrArg Subtype.val (hf_inj hxy)
    let e1 : Equiv.Perm (Fin n1) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
    have he1_ne : ∀ x : Fin n1, x ≠ w1 → (idx1 (e1 x)).1 = e (idx1 x).1 := by
      intro x hx; simp [e1, toF, hx, f]
    have hi0_notX : inX (e.symm (idx1 b0).1) = false := by
      cases h : inX (e.symm (idx1 b0).1)
      · rfl
      · exfalso
        let x0 : Fin n1 := idx1.symm ⟨e.symm (idx1 b0).1, Or.inl h⟩
        have hx0_ne : x0 ≠ w1 := by
          intro heq
          have hval : (idx1 x0).1 = w := heq ▸ hw1
          simp only [x0, Equiv.apply_symm_apply] at hval
          rw [hval, hw] at h; exact Bool.noConfusion h
        have hfx0 : f ⟨x0, hx0_ne⟩ = b0 := by
          apply idx1.injective; apply Subtype.ext
          simp [f, x0]
        exact hb0_notmem (Finset.mem_image.mpr ⟨⟨x0, hx0_ne⟩, Finset.mem_univ _, hfx0⟩)
    refine ⟨e1, ?_, he1_ne, ⟨e.symm (idx1 b0).1, hi0_notX, by simp [e1, toF]⟩⟩
    intro x
    unfold tcA1
    split_ifs with hx
    · subst hx
      rw [decide_eq_true_eq]
      refine ⟨e.symm (idx1 b0).1, hi0_notX, ?_⟩
      have h1 := he (e.symm (idx1 b0).1)
      simpa [e1, toF] using h1
    · rw [he1_ne x hx]
      exact he (idx1 x).1
  by_cases haw : a = w1
  · subst haw
    unfold tcA1 at hab; simp only [↓reduceIte, decide_eq_true_eq] at hab
    obtain ⟨i0, hi0, hAi0⟩ := hab
    obtain ⟨e, he, hei0⟩ := hcov i0 (idx1 b).1 hAi0
    obtain ⟨e1, he1m, he1_ne, _, _, _⟩ := hproj e he
    refine ⟨e1, he1m, ?_⟩
    by_contra hne
    have hpre : e1.symm b ≠ a := fun h => hne (by simp [← h])
    have h1 := he1_ne (e1.symm b) hpre
    simp only [Equiv.apply_symm_apply] at h1
    have heq : (idx1 (e1.symm b)).1 = i0 := e.injective (h1.symm.trans hei0.symm)
    rcases (idx1 (e1.symm b)).2 with hX | hW
    · rw [heq, hi0] at hX; exact Bool.noConfusion hX
    · exact hpre (idx1.injective (Subtype.ext (hW.trans hw1.symm)))
  · unfold tcA1 at hab; simp only [haw, ↓reduceIte] at hab
    obtain ⟨e, he, hea⟩ := hcov (idx1 a).1 (idx1 b).1 hab
    obtain ⟨e1, he1m, he1_ne, _⟩ := hproj e he
    refine ⟨e1, he1m, idx1.injective (Subtype.ext ((he1_ne a haw).trans hea))⟩

private lemma tcA2_matching_covered {n n2 : ℕ} {A : Fin n → Fin n → Bool} {inX : Fin n → Bool} {w : Fin n}
    (hcov : ∀ i j, A i j = true → ∃ e : Equiv.Perm (Fin n), isMatching A e ∧ e i = j)
    (hcut : ∀ x y : Fin n, inX x = true → y ≠ w → inX y = false → A x y = false)
    (idx2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) {w2 : Fin n2} (hw2 : (idx2 w2).1 = w) :
    ∀ a b : Fin n2, tcA2 A inX w idx2 w2 a b = true →
      ∃ e2 : Equiv.Perm (Fin n2), isMatching (tcA2 A inX w idx2 w2) e2 ∧ e2 a = b := by
  intro a b hab
  have hproj : ∀ (e : Equiv.Perm (Fin n)), isMatching A e →
      ∃ e2 : Equiv.Perm (Fin n2), isMatching (tcA2 A inX w idx2 w2) e2 ∧
        (∀ y : Fin n2, y ≠ w2 → (idx2 (e2.symm y)).1 = e.symm (idx2 y).1) := by
    intro e he
    have hYpre : ∀ y : Fin n, y ≠ w → inX y = false → e.symm y = w ∨ inX (e.symm y) = false := by
      intro y hyw hyY
      cases h : inX (e.symm y)
      · exact Or.inr rfl
      · exfalso
        have hstep := he (e.symm y)
        simp only [Equiv.apply_symm_apply] at hstep
        have := hcut (e.symm y) y h hyw hyY
        rw [hstep] at this; exact Bool.noConfusion this
    let g : {y : Fin n2 // y ≠ w2} → Fin n2 := fun y =>
      idx2.symm ⟨e.symm (idx2 y.1).1, hYpre (idx2 y.1).1
        (fun h => y.2 (idx2.injective (Subtype.ext (h.trans hw2.symm))))
        (by rcases (idx2 y.1).2 with h | h
            · exfalso; exact y.2 (idx2.injective (Subtype.ext (h.trans hw2.symm)))
            · exact h)⟩
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have h1 := congrArg (fun z => (idx2 z).1) hxy
      simp only [g, Equiv.apply_symm_apply] at h1
      exact Subtype.ext (idx2.injective (Subtype.ext (e.symm.injective h1)))
    have hcard_miss : (Finset.univ \ (Finset.univ.image g)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Finset.card_univ,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      have hw2_lt := w2.isLt
      omega
    obtain ⟨a0, ha0_eq⟩ := Finset.card_eq_one.mp hcard_miss
    have ha0_notmem : a0 ∉ Finset.univ.image g := by
      have : a0 ∈ Finset.univ \ Finset.univ.image g := by rw [ha0_eq]; exact Finset.mem_singleton_self a0
      exact (Finset.mem_sdiff.mp this).2
    let invF : Fin n2 → Fin n2 := fun y => if hy : y = w2 then a0 else g ⟨y, hy⟩
    have hinvF_inj : Function.Injective invF := by
      intro x y hxy
      dsimp only [invF] at hxy
      split_ifs at hxy with hx hy hy
      · rw [hx, hy]
      · exfalso; exact ha0_notmem (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, hxy.symm⟩)
      · exfalso; exact ha0_notmem (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, hxy⟩)
      · exact congrArg Subtype.val (hg_inj hxy)
    let e2inv : Equiv.Perm (Fin n2) := Equiv.ofBijective invF (Finite.injective_iff_bijective.mp hinvF_inj)
    let e2 : Equiv.Perm (Fin n2) := e2inv.symm
    have he2_inv_ne : ∀ y : Fin n2, y ≠ w2 → (idx2 (e2.symm y)).1 = e.symm (idx2 y).1 := by
      intro y hy; simp [e2, e2inv, invF, hy, g]
    have he2_a0 : e2 a0 = w2 := by
      apply e2.symm.injective
      simp [e2, e2inv, invF]
    have hj0_inX : inX (e (idx2 a0).1) = true ∨ e (idx2 a0).1 = w := by
      by_cases hew : e (idx2 a0).1 = w
      · exact Or.inr hew
      · left
        cases h : inX (e (idx2 a0).1)
        · exfalso
          let y0 : Fin n2 := idx2.symm ⟨e (idx2 a0).1, Or.inr h⟩
          have hy0_ne : y0 ≠ w2 := by
            intro heq
            have hval : (idx2 y0).1 = w := heq ▸ hw2
            simp only [y0, Equiv.apply_symm_apply] at hval
            exact hew hval
          have hgy0 : g ⟨y0, hy0_ne⟩ = a0 := by
            apply idx2.injective; apply Subtype.ext
            simp [g, y0]
          exact ha0_notmem (Finset.mem_image.mpr ⟨⟨y0, hy0_ne⟩, Finset.mem_univ _, hgy0⟩)
        · rfl
    refine ⟨e2, ?_, he2_inv_ne⟩
    intro x
    unfold tcA2
    split_ifs with hx
    · have hxa0 : x = a0 := e2.injective (hx.trans he2_a0.symm)
      subst hxa0
      rw [decide_eq_true_eq]
      exact ⟨e (idx2 x).1, hj0_inX, he (idx2 x).1⟩
    · have h1 := he2_inv_ne (e2 x) hx
      simp only [Equiv.symm_apply_apply] at h1
      have h2 := he (idx2 x).1
      have h3 : e (idx2 x).1 = (idx2 (e2 x)).1 := by
        rw [h1]; exact Equiv.apply_symm_apply e _
      rwa [← h3]
  by_cases hbw : b = w2
  · subst hbw
    unfold tcA2 at hab; simp only [↓reduceIte, decide_eq_true_eq] at hab
    obtain ⟨j0, hj0, hAj0⟩ := hab
    obtain ⟨e, he, hea⟩ := hcov (idx2 a).1 j0 hAj0
    obtain ⟨e2, he2m, he2_ne⟩ := hproj e he
    refine ⟨e2, he2m, ?_⟩
    by_contra hne
    have h1 := he2_ne (e2 a) hne
    simp only [Equiv.symm_apply_apply] at h1
    have heq : (idx2 (e2 a)).1 = j0 := by rw [← hea, ← Equiv.apply_symm_apply e (idx2 (e2 a)).1, ← h1]
    rcases hj0 with hX | hW
    · rcases (idx2 (e2 a)).2 with h2w | h2Y
      · exact hne (idx2.injective (Subtype.ext (h2w.trans hw2.symm)))
      · rw [heq, hX] at h2Y; exact Bool.noConfusion h2Y
    · exact hne (idx2.injective (Subtype.ext ((heq.trans hW).trans hw2.symm)))
  · unfold tcA2 at hab; simp only [hbw, ↓reduceIte] at hab
    obtain ⟨e, he, hea⟩ := hcov (idx2 a).1 (idx2 b).1 hab
    obtain ⟨e2, he2m, he2_ne⟩ := hproj e he
    refine ⟨e2, he2m, ?_⟩
    have h1 := he2_ne b hbw
    have h2 : e.symm (idx2 b).1 = (idx2 a).1 := by rw [← hea]; exact Equiv.symm_apply_apply e _
    have h3 : e2.symm b = a := idx2.injective (Subtype.ext (h1.trans h2))
    rw [← h3]; exact Equiv.apply_symm_apply e2 b

private lemma tcLift_ok {n n1 n2 : ℕ} {A : Fin n → Fin n → Bool} {inX : Fin n → Bool} {w : Fin n}
    (hdiag : ∀ i, A i i = true) (hw : inX w = false)
    (hcut : ∀ x y : Fin n, inX x = true → y ≠ w → inX y = false → A x y = false)
    (idx1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) {w1 : Fin n1} (hw1 : (idx1 w1).1 = w)
    (idx2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) {w2 : Fin n2} (hw2 : (idx2 w2).1 = w)
    {S1 : Fin n1 → Fin n1 → ℤ} {S2 : Fin n2 → Fin n2 → ℤ}
    (hok1 : ok (tcA1 A inX w idx1 w1) S1) (hd1 : ∀ a, S1 a a = 1)
    (hok2 : ok (tcA2 A inX w idx2 w2) S2) (hd2 : ∀ a, S2 a a = 1) :
    ok A (tcLiftSign A inX w idx1 w1 idx2 w2 S1 S2) ∧
    ∀ i, tcLiftSign A inX w idx1 w1 idx2 w2 S1 S2 i i = 1 := by
  set S := tcLiftSign A inX w idx1 w1 idx2 w2 S1 S2
  have hSdiag : ∀ i, S i i = 1 := by intro i; simp [S, tcLiftSign, hdiag i]
  rw [ok_iff_all_matchings] at hok1 hok2
  have hSvalid : validSign A S := by
    intro i j
    constructor
    · intro hf; simp [S, tcLiftSign, hf]
    · intro ht
      dsimp only [S, tcLiftSign]
      rw [ht]; simp only [Bool.true_eq_false, ↓reduceIte]
      split_ifs with hij hi1 hj1 hj2
      · exact Or.inl rfl
      · have hA1 : tcA1 A inX w idx1 w1 (idx1.symm ⟨i, hi1⟩) (idx1.symm ⟨j, hj1⟩) = true := by
          unfold tcA1
          split_ifs with h1
          · rw [decide_eq_true_eq]
            have hiw : i = w := by
              have := congrArg (fun z => (idx1 z).1) h1
              simpa [hw1] using this
            exact ⟨i, hiw ▸ hw, by simpa using ht⟩
          · simpa using ht
        exact (hok1.1 _ _).2 hA1
      · have hiw : i = w := by
          rcases hi1 with hiX | rfl
          · exfalso
            have hjw : j ≠ w := fun h => hj1 (Or.inr h)
            have hjF : inX j = false := by cases h : inX j <;> simp_all
            have := hcut i j hiX hjw hjF; rw [ht] at this; exact Bool.noConfusion this
          · rfl
        have hjF : inX j = false := by cases h : inX j <;> simp_all
        have hA2 : tcA2 A inX w idx2 w2 w2 (idx2.symm ⟨j, Or.inr hjF⟩) = true := by
          unfold tcA2
          split_ifs with h2
          · rw [decide_eq_true_eq]; exact ⟨w, Or.inr rfl, hw2.symm ▸ hdiag w⟩
          · simpa [hw2, ← hiw] using ht
        exact (hok2.1 _ _).2 hA2
      · have hiF : inX i = false := by cases h : inX i <;> simp_all
        have hA2 : tcA2 A inX w idx2 w2 (idx2.symm ⟨i, Or.inr hiF⟩) (idx2.symm ⟨j, hj2⟩) = true := by
          unfold tcA2
          split_ifs with h2
          · rw [decide_eq_true_eq]
            have hjw : j = w := by
              have := congrArg (fun z => (idx2 z).1) h2
              simpa [hw2] using this
            exact ⟨j, Or.inr hjw, by simpa using ht⟩
          · simpa using ht
        exact (hok2.1 _ _).2 hA2
      · have hiF : inX i = false := by cases h : inX i <;> simp_all
        have hjX : inX j = true := by cases h : inX j <;> simp_all
        have hA1 : tcA1 A inX w idx1 w1 w1 (idx1.symm ⟨j, Or.inl hjX⟩) = true := by
          unfold tcA1; rw [if_pos rfl, decide_eq_true_eq]
          exact ⟨i, hiF, by simpa using ht⟩
        have hA2 : tcA2 A inX w idx2 w2 (idx2.symm ⟨i, Or.inr hiF⟩) w2 = true := by
          unfold tcA2; rw [if_pos rfl, decide_eq_true_eq]
          exact ⟨j, Or.inl hjX, by simpa using ht⟩
        rcases (hok1.1 _ _).2 hA1 with h1 | h1 <;> rcases (hok2.1 _ _).2 hA2 with h2 | h2 <;>
          simp [h1, h2]
  refine ⟨ok_of_cycles hdiag hSvalid hSdiag ?_, hSdiag⟩
  intro c hc hcm
  set k := c.support.card
  have hk2 : 2 ≤ k := hc.two_le_card_support
  have hcsign : (Equiv.Perm.sign c : ℤ) = -(-1 : ℤ) ^ k := by rw [hc.sign]; simp [k]
  by_cases hall1 : ∀ u ∈ c.support, inX u = true ∨ u = w
  · obtain ⟨u0, hu0⟩ := hc.nonempty_support
    let l1 : List (Fin n1) := List.ofFn fun t : Fin k =>
      idx1.symm ⟨c^[t.1] u0, hall1 _ (cycle_iter_mem_support hu0 t.1)⟩
    have hl1_len : l1.length = k := List.length_ofFn
    have hl1_nodup : l1.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have hval := congrArg (fun z => (idx1 z).1) hab
      simp only [l1, List.getElem_ofFn, Equiv.apply_symm_apply] at hval
      exact Fin.ext (cycle_iter_inj hc hu0 (by have := a.2; omega) (by have := b.2; omega) hval)
    have hnext : ∀ t : ℕ, c^[(t + 1) % k] u0 = c (c^[t] u0) := fun t => by
      rw [cycle_iter_mod hc u0 (t + 1), Function.iterate_succ_apply']
    have hl1_match : isMatching (tcA1 A inX w idx1 w1) l1.formPerm := by
      apply formPerm_isMatching_of_len (tcA1_diag hdiag hw idx1 hw1) hl1_nodup hl1_len hk2
      intro t ht
      simp only [l1, List.getElem_ofFn]
      unfold tcA1
      split_ifs with h1
      · rw [decide_eq_true_eq]
        have hiw : c^[t] u0 = w := by
          have := congrArg (fun z => (idx1 z).1) h1; simpa [hw1] using this
        refine ⟨c^[t] u0, hiw ▸ hw, ?_⟩
        simp only [Equiv.apply_symm_apply, hnext t]
        exact hcm _
      · simp only [Equiv.apply_symm_apply, hnext t]
        exact hcm _
    have h1eq := hok1.2 l1.formPerm hl1_match
    rw [formPerm_sign_val_of_len hl1_nodup hl1_len hk2,
        formPerm_prod_eq_of_len hl1_nodup hl1_len hk2 S1 hd1] at h1eq
    rw [hcsign, cycle_prod_orbit hc hu0 hSdiag]
    have hpeq : (∏ t : Fin k, S (c^[t.1] u0) (c (c^[t.1] u0))) =
        ∏ t : Fin k, S1 (l1[t.1]'(by omega)) (l1[(t.1 + 1) % k]'(by rw [hl1_len]; exact Nat.mod_lt _ (by omega))) := by
      apply Finset.prod_congr rfl
      intro t _
      have hu_mem := cycle_iter_mem_support hu0 t.1
      have hne : c^[t.1] u0 ≠ c (c^[t.1] u0) := (Equiv.Perm.mem_support.mp hu_mem).symm
      have hcu_mem : c (c^[t.1] u0) ∈ c.support := Equiv.Perm.apply_mem_support.mpr hu_mem
      dsimp only [S, tcLiftSign]
      rw [hcm _]; simp only [Bool.true_eq_false, ↓reduceIte, hne, hall1 _ hu_mem, hall1 _ hcu_mem,
        dite_true, l1, List.getElem_ofFn]
      congr 2
      apply Subtype.ext; exact (hnext t.1).symm
    rw [hpeq]; exact h1eq
  · by_cases hall2 : ∀ u ∈ c.support, u = w ∨ inX u = false
    · obtain ⟨u0, hu0⟩ := hc.nonempty_support
      let l2 : List (Fin n2) := List.ofFn fun t : Fin k =>
        idx2.symm ⟨c^[t.1] u0, hall2 _ (cycle_iter_mem_support hu0 t.1)⟩
      have hl2_len : l2.length = k := List.length_ofFn
      have hl2_nodup : l2.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have hval := congrArg (fun z => (idx2 z).1) hab
        simp only [l2, List.getElem_ofFn, Equiv.apply_symm_apply] at hval
        exact Fin.ext (cycle_iter_inj hc hu0 (by have := a.2; omega) (by have := b.2; omega) hval)
      have hnext : ∀ t : ℕ, c^[(t + 1) % k] u0 = c (c^[t] u0) := fun t => by
        rw [cycle_iter_mod hc u0 (t + 1), Function.iterate_succ_apply']
      have hl2_match : isMatching (tcA2 A inX w idx2 w2) l2.formPerm := by
        apply formPerm_isMatching_of_len (tcA2_diag hdiag idx2 hw2) hl2_nodup hl2_len hk2
        intro t ht
        simp only [l2, List.getElem_ofFn]
        unfold tcA2
        split_ifs with h2
        · rw [decide_eq_true_eq]
          have hjw : c^[(t + 1) % k] u0 = w := by
            have := congrArg (fun z => (idx2 z).1) h2; simpa [hw2] using this
          refine ⟨c (c^[t] u0), Or.inr ((hnext t).symm.trans hjw), ?_⟩
          simp only [Equiv.apply_symm_apply]
          exact hcm _
        · simp only [Equiv.apply_symm_apply, hnext t]
          exact hcm _
      have h2eq := hok2.2 l2.formPerm hl2_match
      rw [formPerm_sign_val_of_len hl2_nodup hl2_len hk2,
          formPerm_prod_eq_of_len hl2_nodup hl2_len hk2 S2 hd2] at h2eq
      rw [hcsign, cycle_prod_orbit hc hu0 hSdiag]
      have hpeq : (∏ t : Fin k, S (c^[t.1] u0) (c (c^[t.1] u0))) =
          ∏ t : Fin k, S2 (l2[t.1]'(by omega)) (l2[(t.1 + 1) % k]'(by rw [hl2_len]; exact Nat.mod_lt _ (by omega))) := by
        apply Finset.prod_congr rfl
        intro t _
        have hu_mem := cycle_iter_mem_support hu0 t.1
        have hne : c^[t.1] u0 ≠ c (c^[t.1] u0) := (Equiv.Perm.mem_support.mp hu_mem).symm
        have hcu_mem : c (c^[t.1] u0) ∈ c.support := Equiv.Perm.apply_mem_support.mpr hu_mem
        have hu2 := hall2 _ hu_mem
        have hcu2 := hall2 _ hcu_mem
        dsimp only [S, tcLiftSign]
        rw [hcm _]; simp only [Bool.true_eq_false, ↓reduceIte, hne]
        split_ifs with hi1 hj1
        · exfalso
          have huw : c^[t.1] u0 = w := by rcases hi1 with h1 | h1; rcases hu2 with h2 | h2; exact h2; rw [h1] at h2; exact Bool.noConfusion h2; exact h1
          have hcuw : c (c^[t.1] u0) = w := by rcases hj1 with h1 | h1; rcases hcu2 with h2 | h2; exact h2; rw [h1] at h2; exact Bool.noConfusion h2; exact h1
          exact hne (huw.trans hcuw.symm)
        · have huw : c^[t.1] u0 = w := by rcases hi1 with h1 | h1; rcases hu2 with h2 | h2; exact h2; rw [h1] at h2; exact Bool.noConfusion h2; exact h1
          simp only [l2, List.getElem_ofFn]
          congr 1
          · apply idx2.injective; apply Subtype.ext; simp [hw2, huw]
          · apply idx2.injective; apply Subtype.ext; simp [hnext t.1]
        · try rw [dif_pos hcu2]
          simp only [l2, List.getElem_ofFn]
          congr 1
          all_goals (apply idx2.injective; apply Subtype.ext; simp [hnext t.1])
      rw [hpeq]; exact h2eq
    · push Not at hall1 hall2
      obtain ⟨y0, hy0, hy0F, hy0w⟩ := hall1
      obtain ⟨x0, hx0, hx0w, hx0T⟩ := hall2
      have hy0F' : inX y0 = false := by cases h : inX y0 <;> simp_all
      have hx0T' : inX x0 = true := by cases h : inX x0 <;> simp_all
      obtain ⟨hw_in, r, hr1, hrk, hYpart, hXpart⟩ :=
        cycle_cross_decomp A inX w hw hcut hc hcm hx0 hx0T' hy0 hy0w hy0F'
      have hck : c^[k] w = w := cycle_iter_card hc w
      let l2' : List (Fin n2) := List.ofFn fun t : Fin (r + 1) =>
        if h0 : t.1 = 0 then w2
        else idx2.symm ⟨c^[t.1] w, Or.inr (hYpart t.1 (by omega) (by omega)).2⟩
      let l1' : List (Fin n1) := List.ofFn fun t : Fin (k - r) =>
        if h0 : t.1 = 0 then w1
        else idx1.symm ⟨c^[r + t.1] w, Or.inl (hXpart (r + t.1) (by omega) (by omega))⟩
      have hl2'_len : l2'.length = r + 1 := List.length_ofFn
      have hl1'_len : l1'.length = k - r := List.length_ofFn
      have hl2'_val : ∀ (t : ℕ) (ht : t < r + 1), (idx2 (l2'[t]'(by rw [hl2'_len]; exact ht))).1 = c^[t] w := by
        intro t ht; simp only [l2', List.getElem_ofFn]
        split_ifs with h0
        · rw [h0, hw2]; rfl
        · simp
      have hl1'_val : ∀ (t : ℕ) (ht : t < k - r),
          (idx1 (l1'[t]'(by rw [hl1'_len]; exact ht))).1 = if t = 0 then w else c^[r + t] w := by
        intro t ht; simp only [l1', List.getElem_ofFn]
        split_ifs with h0
        · exact hw1
        · simp
      have hl2'_nodup : l2'.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have hval := congrArg (fun z => (idx2 z).1) hab
        have ha : a.1 < r + 1 := hl2'_len ▸ a.2
        have hb : b.1 < r + 1 := hl2'_len ▸ b.2
        rw [hl2'_val a.1 ha, hl2'_val b.1 hb] at hval
        exact Fin.ext (cycle_iter_inj hc hw_in (by omega) (by omega) hval)
      have hl1'_nodup : l1'.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have hval := congrArg (fun z => (idx1 z).1) hab
        have ha : a.1 < k - r := hl1'_len ▸ a.2
        have hb : b.1 < k - r := hl1'_len ▸ b.2
        rw [hl1'_val a.1 ha, hl1'_val b.1 hb] at hval
        split_ifs at hval with ha0 hb0 hb0
        · exact Fin.ext (ha0.trans hb0.symm)
        · exfalso; have := cycle_iter_inj hc hw_in (by omega) (by omega) (by simpa using hval : c^[0] w = c^[r + b.1] w); omega
        · exfalso; have := cycle_iter_inj hc hw_in (by omega) (by omega) (by simpa using hval : c^[r + a.1] w = c^[0] w); omega
        · have := cycle_iter_inj hc hw_in (by omega) (by omega) hval
          exact Fin.ext (by omega)
      have hl2'_match : isMatching (tcA2 A inX w idx2 w2) l2'.formPerm := by
        apply formPerm_isMatching_of_len (tcA2_diag hdiag idx2 hw2) hl2'_nodup hl2'_len (by omega)
        intro t ht
        by_cases htr : t = r
        · have hmod : (t + 1) % (r + 1) = 0 := by rw [htr, Nat.mod_self]
          have hnxt_w2 : l2'[(t + 1) % (r + 1)]'(by rw [hl2'_len]; exact Nat.mod_lt _ (by omega)) = w2 := by
            simp only [hmod, l2', List.getElem_ofFn, ↓reduceDIte]
          rw [hnxt_w2]
          unfold tcA2; rw [if_pos rfl, decide_eq_true_eq]
          refine ⟨c^[r + 1] w, Or.inl (hXpart (r + 1) (le_refl _) (by omega)), ?_⟩
          rw [hl2'_val t ht, htr, Function.iterate_succ_apply']
          exact hcm _
        · have hlt : t + 1 < r + 1 := by omega
          have hmod : (t + 1) % (r + 1) = t + 1 := Nat.mod_eq_of_lt hlt
          have hne_w2 : l2'[(t + 1) % (r + 1)]'(by rw [hl2'_len]; exact Nat.mod_lt _ (by omega)) ≠ w2 := by
            intro heq
            have hval := congrArg (fun z => (idx2 z).1) heq
            rw [hw2] at hval
            simp only [hmod] at hval
            rw [hl2'_val (t + 1) hlt] at hval
            exact (hYpart (t + 1) (by omega) (by omega)).1 hval
          unfold tcA2; rw [if_neg hne_w2]
          simp only [hmod]
          rw [hl2'_val t ht, hl2'_val (t + 1) hlt, Function.iterate_succ_apply']
          exact hcm _
      have hl1'_match : isMatching (tcA1 A inX w idx1 w1) l1'.formPerm := by
        apply formPerm_isMatching_of_len (tcA1_diag hdiag hw idx1 hw1) hl1'_nodup hl1'_len (by omega)
        intro t ht
        by_cases ht0 : t = 0
        · have hcur_w1 : l1'[t]'(by omega) = w1 := by simp only [ht0, l1', List.getElem_ofFn, ↓reduceDIte]
          rw [hcur_w1]
          unfold tcA1; rw [if_pos rfl, decide_eq_true_eq]
          have hmod : (t + 1) % (k - r) = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          rw [hl1'_val 1 (by omega), if_neg (by omega)]
          refine ⟨c^[r] w, (hYpart r hr1 (le_refl _)).2, ?_⟩
          rw [Function.iterate_succ_apply']
          exact hcm _
        · have hne_w1 : l1'[t]'(by omega) ≠ w1 := by
            intro heq
            have hval := congrArg (fun z => (idx1 z).1) heq
            rw [hw1] at hval
            rw [hl1'_val t ht, if_neg ht0] at hval
            have := cycle_iter_inj hc hw_in (by omega) (by omega) (by simpa using hval : c^[r + t] w = c^[0] w); omega
          unfold tcA1; rw [if_neg hne_w1]
          rw [hl1'_val t ht, if_neg ht0]
          by_cases hlast : t + 1 = k - r
          · have hmod : (t + 1) % (k - r) = 0 := by rw [hlast, Nat.mod_self]
            simp only [hmod]
            rw [hl1'_val 0 (by omega), if_pos rfl]
            have hstep : c (c^[r + t] w) = w := by
              have h1 : c (c^[r + t] w) = c^[r + t + 1] w := (Function.iterate_succ_apply' c (r + t) w).symm
              rw [h1, show r + t + 1 = k by omega, hck]
            have hcm' := hcm (c^[r + t] w)
            rwa [hstep] at hcm'
          · have hlt : t + 1 < k - r := by omega
            have hmod : (t + 1) % (k - r) = t + 1 := Nat.mod_eq_of_lt hlt
            simp only [hmod]
            rw [hl1'_val (t + 1) hlt, if_neg (by omega)]
            rw [show r + (t + 1) = (r + t) + 1 by omega, Function.iterate_succ_apply']
            exact hcm _
      have heq2 := hok2.2 l2'.formPerm hl2'_match
      have heq1 := hok1.2 l1'.formPerm hl1'_match
      rw [formPerm_sign_val_of_len hl2'_nodup hl2'_len (by omega),
          formPerm_prod_eq_of_len hl2'_nodup hl2'_len (by omega) S2 hd2] at heq2
      rw [formPerm_sign_val_of_len hl1'_nodup hl1'_len (by omega),
          formPerm_prod_eq_of_len hl1'_nodup hl1'_len (by omega) S1 hd1] at heq1
      rw [hcsign, cycle_prod_orbit hc hw_in hSdiag]
      have hsign_mul : (-(-1 : ℤ) ^ k) = (-(-1 : ℤ) ^ (r + 1)) * (-(-1 : ℤ) ^ (k - r)) := by
        have hadd : (r + 1) + (k - r) = k + 1 := by omega
        symm
        calc (-(-1 : ℤ) ^ (r + 1)) * (-(-1 : ℤ) ^ (k - r))
            = (-1 : ℤ) ^ ((r + 1) + (k - r)) := by rw [neg_mul_neg, ← pow_add]
          _ = (-1 : ℤ) ^ (k + 1) := by rw [hadd]
          _ = -(-1 : ℤ) ^ k := by rw [pow_succ]; ring
      have hP2_eq : (∏ t : Fin (r + 1), S2 (l2'[t.1]'(by omega))
            (l2'[(t.1 + 1) % (r + 1)]'(by rw [hl2'_len]; exact Nat.mod_lt _ (by omega)))) =
          (∏ t : Fin r, S (c^[t.1] w) (c (c^[t.1] w))) *
          S2 (idx2.symm ⟨c^[r] w, Or.inr (hYpart r hr1 (le_refl _)).2⟩) w2 := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · apply Finset.prod_congr rfl; intro t _
          have ht_lt : t.1 + 1 < r + 1 := by omega
          have hmod : (t.1 + 1) % (r + 1) = t.1 + 1 := Nat.mod_eq_of_lt ht_lt
          have hA_t : A (c^[t.1] w) (c (c^[t.1] w)) = true := hcm _
          have hne_t : c^[t.1] w ≠ c (c^[t.1] w) := by
            rw [← Function.iterate_succ_apply' c]
            intro heq; have := cycle_iter_inj hc hw_in (by omega) (by omega) heq; omega
          dsimp only [S, tcLiftSign]
          rw [hA_t]; simp only [Bool.true_eq_false, ↓reduceIte, hne_t]
          by_cases ht0 : t.1 = 0
          · have hcw_Y := hYpart 1 (le_refl _) (by omega)
            have hcw_not1 : ¬ (inX (c (c^[t.1] w)) = true ∨ c (c^[t.1] w) = w) := by
              rw [ht0, Function.iterate_zero_apply]; push Not
              exact ⟨by rw [← Function.iterate_one c, hcw_Y.2]; decide, hcw_Y.1⟩
            have hw_in1 : inX (c^[t.1] w) = true ∨ c^[t.1] w = w := Or.inr (by rw [ht0]; rfl)
            rw [dif_pos hw_in1, dif_neg hcw_not1]
            simp only [Fin.val_castSucc, hmod]
            have hl2_0 : l2'[t.1]'(by omega) = w2 := by simp [l2', ht0]
            have hl2_1 : (idx2 (l2'[t.1 + 1]'(by omega))).1 = c (c^[t.1] w) := by
              rw [hl2'_val (t.1 + 1) ht_lt, ht0]; simp [Function.iterate_one]
            rw [hl2_0]
            congr 1; apply idx2.injective; apply Subtype.ext
            simpa using hl2_1
          · have hcur_Y := hYpart t.1 (by omega) (by omega)
            have hnxt_Y := hYpart (t.1 + 1) (by omega) (by omega)
            have hcur_not1 : ¬ (inX (c^[t.1] w) = true ∨ c^[t.1] w = w) := by
              push Not; exact ⟨by rw [hcur_Y.2]; decide, hcur_Y.1⟩
            have hnxt_in2 : c (c^[t.1] w) = w ∨ inX (c (c^[t.1] w)) = false := by
              right; rw [← Function.iterate_succ_apply' c]; exact hnxt_Y.2
            rw [dif_neg hcur_not1, dif_pos hnxt_in2]
            simp only [Fin.val_castSucc, hmod]
            congr 1
            · apply idx2.injective; apply Subtype.ext; rw [hl2'_val t.1 (by omega), Equiv.apply_symm_apply]
            · apply idx2.injective; apply Subtype.ext
              rw [hl2'_val (t.1 + 1) ht_lt, Function.iterate_succ_apply' c, Equiv.apply_symm_apply]
        · have hmod : (r + 1) % (r + 1) = 0 := Nat.mod_self _
          simp only [Fin.val_last, hmod, l2', List.getElem_ofFn, show ¬ r = 0 by omega, ↓reduceDIte]
      have hP1_eq : (∏ t : Fin (k - r), S1 (l1'[t.1]'(by omega))
            (l1'[(t.1 + 1) % (k - r)]'(by rw [hl1'_len]; exact Nat.mod_lt _ (by omega)))) =
          S1 w1 (idx1.symm ⟨c^[r + 1] w, Or.inl (hXpart (r + 1) (le_refl _) (by omega))⟩) *
          (∏ t : Fin (k - r - 1), S (c^[r + 1 + t.1] w) (c (c^[r + 1 + t.1] w))) := by
        have hbij2 := Finset.prod_bij (s := Finset.univ) (t := Finset.univ)
          (f := fun t : Fin ((k - r - 1) + 1) => S1 (l1'[t.1]'(by omega))
            (l1'[(t.1 + 1) % (k - r)]'(by rw [hl1'_len]; exact Nat.mod_lt _ (by omega))))
          (g := fun t : Fin (k - r) => S1 (l1'[t.1]'(by omega))
            (l1'[(t.1 + 1) % (k - r)]'(by rw [hl1'_len]; exact Nat.mod_lt _ (by omega))))
          (fun t _ => ⟨t.1, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun t _ => ⟨⟨t.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
        rw [← hbij2, Fin.prod_univ_succ]
        congr 1
        · have hmod : (0 + 1) % (k - r) = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [Fin.val_zero, hmod, l1', List.getElem_ofFn, ↓reduceDIte, show ¬ (1 : ℕ) = 0 by omega]
        · apply Finset.prod_congr rfl; intro t _
          have hA_t : A (c^[r + 1 + t.1] w) (c (c^[r + 1 + t.1] w)) = true := hcm _
          have hne_t : c^[r + 1 + t.1] w ≠ c (c^[r + 1 + t.1] w) :=
            (Equiv.Perm.mem_support.mp (cycle_iter_mem_support hw_in (r + 1 + t.1))).symm
          have hcur_X : inX (c^[r + 1 + t.1] w) = true := hXpart (r + 1 + t.1) (by omega) (by omega)
          dsimp only [S, tcLiftSign]
          rw [hA_t]; simp only [Bool.true_eq_false, ↓reduceIte, hne_t]
          by_cases hlast : t.1 + 1 = k - r - 1
          · have hnxt_w : c (c^[r + 1 + t.1] w) = w := by
              have h1 : c (c^[r + 1 + t.1] w) = c^[r + 1 + t.1 + 1] w :=
                (Function.iterate_succ_apply' c (r + 1 + t.1) w).symm
              rw [h1, show r + 1 + t.1 + 1 = k by omega, hck]
            have hmod : (t.1 + 1 + 1) % (k - r) = 0 := by
              rw [show t.1 + 1 + 1 = k - r by omega, Nat.mod_self]
            rw [dif_pos (Or.inl hcur_X), dif_pos (Or.inr hnxt_w)]
            simp only [Fin.val_succ, hmod]
            congr 1
            · apply idx1.injective; apply Subtype.ext
              rw [hl1'_val (t.1 + 1) (by omega), if_neg (by omega)]; simp only [Equiv.apply_symm_apply]
              congr 1; omega
            · apply idx1.injective; apply Subtype.ext
              rw [hl1'_val 0 (by omega), if_pos rfl, Equiv.apply_symm_apply]; exact hnxt_w.symm
          · have hnxt_X : inX (c (c^[r + 1 + t.1] w)) = true := by
              rw [← Function.iterate_succ_apply' c]; exact hXpart (r + 1 + t.1 + 1) (by omega) (by omega)
            have hmod : (t.1 + 1 + 1) % (k - r) = t.1 + 2 := Nat.mod_eq_of_lt (by omega)
            rw [dif_pos (Or.inl hcur_X), dif_pos (Or.inl hnxt_X)]
            simp only [Fin.val_succ, hmod]
            congr 1
            · apply idx1.injective; apply Subtype.ext
              rw [hl1'_val (t.1 + 1) (by omega), if_neg (by omega)]; simp only [Equiv.apply_symm_apply]
              congr 1; omega
            · apply idx1.injective; apply Subtype.ext
              rw [hl1'_val (t.1 + 2) (by omega), if_neg (by omega)]; simp only [Equiv.apply_symm_apply]
              rw [← Function.iterate_succ_apply' c]; congr 1; omega
      have hsplit : (∏ t : Fin k, S (c^[t.1] w) (c (c^[t.1] w))) =
          (∏ t : Fin r, S (c^[t.1] w) (c (c^[t.1] w))) *
          S (c^[r] w) (c (c^[r] w)) *
          (∏ t : Fin (k - r - 1), S (c^[r + 1 + t.1] w) (c (c^[r + 1 + t.1] w))) := by
        have h1 : (∏ t : Fin k, S (c^[t.1] w) (c (c^[t.1] w))) =
            ∏ t : Fin ((r + 1) + (k - r - 1)), S (c^[t.1] w) (c (c^[t.1] w)) :=
          Finset.prod_bij (fun t _ => ⟨t.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun t _ => ⟨⟨t.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [h1, Fin.prod_univ_add, Fin.prod_univ_castSucc]
        rfl
      have hcross : S (c^[r] w) (c (c^[r] w)) =
          S1 w1 (idx1.symm ⟨c^[r + 1] w, Or.inl (hXpart (r + 1) (le_refl _) (by omega))⟩) *
          S2 (idx2.symm ⟨c^[r] w, Or.inr (hYpart r hr1 (le_refl _)).2⟩) w2 := by
        have hAr : A (c^[r] w) (c (c^[r] w)) = true := hcm _
        have hner : c^[r] w ≠ c (c^[r] w) := by
          rw [← Function.iterate_succ_apply' c]
          intro heq; have := cycle_iter_inj hc hw_in (by omega) (by omega) heq; omega
        have hrY := hYpart r hr1 (le_refl _)
        have hr1X := hXpart (r + 1) (le_refl _) (by omega)
        have hnot1 : ¬ (inX (c^[r] w) = true ∨ c^[r] w = w) := by
          push Not; exact ⟨by rw [hrY.2]; decide, hrY.1⟩
        have hnot2 : ¬ (c (c^[r] w) = w ∨ inX (c (c^[r] w)) = false) := by
          rw [← Function.iterate_succ_apply' c]
          push Not
          exact ⟨fun heq => by rw [heq, hw] at hr1X; exact Bool.noConfusion hr1X,
                 by rw [hr1X]; decide⟩
        dsimp only [S, tcLiftSign]
        rw [hAr]; simp only [Bool.true_eq_false, ↓reduceIte, hner]
        rw [dif_neg hnot1, dif_neg hnot2]
        congr 1
        · congr 1; apply idx1.injective; apply Subtype.ext; simp [Function.iterate_succ_apply']
      rw [hP2_eq] at heq2
      rw [hP1_eq] at heq1
      rw [hsign_mul, hsplit, hcross]
      calc (-(-1 : ℤ) ^ (r + 1)) * (-(-1 : ℤ) ^ (k - r)) *
            ((∏ t : Fin r, S (c^[t.1] w) (c (c^[t.1] w))) *
              (S1 w1 (idx1.symm ⟨c^[r + 1] w, Or.inl (hXpart (r + 1) (le_refl _) (by omega))⟩) *
                S2 (idx2.symm ⟨c^[r] w, Or.inr (hYpart r hr1 (le_refl _)).2⟩) w2) *
              (∏ t : Fin (k - r - 1), S (c^[r + 1 + t.1] w) (c (c^[r + 1 + t.1] w))))
          = ((-(-1 : ℤ) ^ (r + 1)) *
              ((∏ t : Fin r, S (c^[t.1] w) (c (c^[t.1] w))) *
                S2 (idx2.symm ⟨c^[r] w, Or.inr (hYpart r hr1 (le_refl _)).2⟩) w2)) *
            ((-(-1 : ℤ) ^ (k - r)) *
              (S1 w1 (idx1.symm ⟨c^[r + 1] w, Or.inl (hXpart (r + 1) (le_refl _) (by omega))⟩) *
                (∏ t : Fin (k - r - 1), S (c^[r + 1 + t.1] w) (c (c^[r + 1 + t.1] w))))) := by ring
        _ = 1 * 1 := by rw [heq2, heq1]
        _ = 1 := one_mul 1

private lemma tcConverse_1 {n n1 : ℕ} {A : Fin n → Fin n → Bool} {inX : Fin n → Bool} {w : Fin n}
    (hdiag : ∀ i, A i i = true) (hw : inX w = false)
    (hcov : ∀ i j, A i j = true → ∃ e : Equiv.Perm (Fin n), isMatching A e ∧ e i = j)
    (hcut : ∀ x y : Fin n, inX x = true → y ≠ w → inX y = false → A x y = false)
    (idx1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) {w1 : Fin n1} (hw1 : (idx1 w1).1 = w)
    (hpf : ∃ S : Fin n → Fin n → ℤ, ok A S) :
    ∃ S1 : Fin n1 → Fin n1 → ℤ, ok (tcA1 A inX w idx1 w1) S1 := by
  classical
  obtain ⟨S0, hok0⟩ := hpf
  obtain ⟨hok, hSdiag⟩ := ok_norm_diag hdiag hok0
  set S : Fin n → Fin n → ℤ := fun i j => S0 i i * S0 i j
  rw [ok_iff_all_matchings] at hok
  have hexPath : ∀ b : Fin n1, b ≠ w1 → tcA1 A inX w idx1 w1 w1 b = true →
      ∃ (P : List (Fin n)), P.Nodup ∧ (∀ u ∈ P, u ≠ w ∧ inX u = false) ∧
        (∀ t : Fin P.length, A (if h : t.1 = 0 then w else P[t.1 - 1]'(by omega)) P[t.1] = true) ∧
        A (if h : P.length = 0 then w else P[P.length - 1]'(by omega)) (idx1 b).1 = true := by
    intro b hbw hab
    unfold tcA1 at hab; rw [if_pos rfl, decide_eq_true_eq] at hab
    obtain ⟨i0, hi0F, hAi0⟩ := hab
    by_cases hi0w : i0 = w
    · subst hi0w
      refine ⟨[], List.nodup_nil, by simp, fun t => Fin.elim0 t, by simpa using hAi0⟩
    · obtain ⟨e, he, hei0⟩ := hcov i0 (idx1 b).1 hAi0
      have hbX : inX (idx1 b).1 = true := by
        rcases (idx1 b).2 with h | h
        · exact h
        · exfalso; exact hbw (idx1.injective (Subtype.ext (h.trans hw1.symm)))
      have hi0_ne : e i0 ≠ i0 := by
        intro h; rw [hei0] at h; rw [h, hi0F] at hbX; exact Bool.noConfusion hbX
      let c := e.cycleOf i0
      have hc : c.IsCycle := Equiv.Perm.isCycle_cycleOf e hi0_ne
      have hcm : isMatching A c := by
        intro u
        by_cases hu : e.SameCycle i0 u
        · rw [Equiv.Perm.cycleOf_apply, if_pos hu]; exact he u
        · rw [Equiv.Perm.cycleOf_apply, if_neg hu]; exact hdiag u
      have hi0_supp : i0 ∈ c.support := Equiv.Perm.mem_support.mpr (by
        rw [Equiv.Perm.cycleOf_apply_self]; exact hi0_ne)
      have hb_eq : c i0 = (idx1 b).1 := by
        rw [Equiv.Perm.cycleOf_apply_self]; exact hei0
      have hb_supp : (idx1 b).1 ∈ c.support := by
        rw [← hb_eq]; exact Equiv.Perm.apply_mem_support.mpr hi0_supp
      obtain ⟨hw_in, r, hr1, hrk, hYpart, hXpart⟩ :=
        cycle_cross_decomp A inX w hw hcut hc hcm hb_supp hbX hi0_supp hi0w hi0F
      set k := c.support.card
      have hi0_r : c^[r] w = i0 := by
        have hsc := hc.sameCycle (Equiv.Perm.mem_support.mp hw_in) (Equiv.Perm.mem_support.mp hi0_supp)
        obtain ⟨t0, ht0⟩ := hsc.exists_nat_pow_eq
        set t := t0 % k
        have ht_lt : t < k := Nat.mod_lt _ (by omega)
        have hct : c^[t] w = i0 := by
          rw [cycle_iter_mod hc w t0, ← Equiv.Perm.coe_pow, ht0]
        have ht_ne0 : t ≠ 0 := by intro h; rw [h] at hct; exact hi0w hct.symm
        have ht_le_r : t ≤ r := by
          by_contra hgt
          have := hXpart t (by omega) ht_lt
          rw [hct, hi0F] at this; exact Bool.noConfusion this
        have ht_eq_r : t = r := by
          by_contra hne
          have h1 := hYpart (t + 1) (by omega) (by omega)
          rw [Function.iterate_succ_apply', hct, hb_eq, hbX] at h1
          exact Bool.noConfusion h1.2
        rwa [← ht_eq_r]
      let P : List (Fin n) := List.ofFn fun t : Fin r => c^[t.1 + 1] w
      have hP_len : P.length = r := List.length_ofFn
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_iff_injective_getElem]
        intro a b hab
        simp only [P, List.getElem_ofFn] at hab
        have ha : a.1 < r := hP_len ▸ a.2
        have hb' : b.1 < r := hP_len ▸ b.2
        have := cycle_iter_inj hc hw_in (by omega) (by omega) hab
        exact Fin.ext (by omega)
      · intro u hu
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu
        simp only [P, List.getElem_ofFn]
        exact hYpart (t + 1) (by omega) (by omega)
      · intro t
        have ht : t.1 < r := hP_len ▸ t.2
        simp only [P, List.getElem_ofFn]
        split_ifs with h0
        · rw [h0]; simpa [Function.iterate_one] using hcm w
        · rw [show t.1 - 1 + 1 = t.1 by omega, Function.iterate_succ_apply']
          exact hcm _
      · simp only [hP_len, show ¬ r = 0 by omega, ↓reduceDIte, P, List.getElem_ofFn,
          show r - 1 + 1 = r by omega, hi0_r]
        exact hAi0
  let pathOf (b : Fin n1) : List (Fin n) :=
    if h : b ≠ w1 ∧ tcA1 A inX w idx1 w1 w1 b = true then
      Classical.choose (hexPath b h.1 h.2)
    else []
  let edgeSignOf (b : Fin n1) (P : List (Fin n)) : ℤ :=
    (-1 : ℤ) ^ P.length *
      (∏ t : Fin P.length, S (if h : t.1 = 0 then w else P[t.1 - 1]'(by omega)) P[t.1]) *
      S (if h : P.length = 0 then w else P[P.length - 1]'(by omega)) (idx1 b).1
  let edgeSign (b : Fin n1) : ℤ := edgeSignOf b (pathOf b)
  let S1 : Fin n1 → Fin n1 → ℤ := fun a b =>
    if tcA1 A inX w idx1 w1 a b = false then 0
    else if a = b then 1
    else if a = w1 then edgeSign b
    else S (idx1 a).1 (idx1 b).1
  have hS1diag : ∀ a, S1 a a = 1 := by
    intro a; simp [S1, tcA1_diag hdiag hw idx1 hw1 a]
  have hS1valid : validSign (tcA1 A inX w idx1 w1) S1 := by
    intro a b; constructor
    · intro hf; simp [S1, hf]
    · intro ht
      dsimp only [S1]; rw [ht]; simp only [Bool.true_eq_false, ↓reduceIte]
      split_ifs with hab haw
      · exact Or.inl rfl
      · subst haw
        have hbw : b ≠ a := Ne.symm hab
        have hspec := Classical.choose_spec (hexPath b hbw ht)
        have hPeq : pathOf b = Classical.choose (hexPath b hbw ht) := dif_pos ⟨hbw, ht⟩
        have hES : edgeSign b = edgeSignOf b (Classical.choose (hexPath b hbw ht)) := by
          dsimp only [edgeSign]; rw [hPeq]
        rw [hES]
        set P := Classical.choose (hexPath b hbw ht)
        have hsq : edgeSignOf b P ^ 2 = 1 := by
          dsimp only [edgeSignOf]
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm P.length 2, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num,
            one_pow, one_mul, ← Finset.prod_pow]
          have hp1 : (∏ t : Fin P.length, S (if h : t.1 = 0 then w else P[t.1 - 1]'(by omega)) P[t.1] ^ 2) = 1 := by
            apply Finset.prod_eq_one; intro t _
            rcases (hok.1 _ _).2 (hspec.2.2.1 t) with h | h <;> rw [h] <;> norm_num
          have hp2 : S (if h : P.length = 0 then w else P[P.length - 1]'(by omega)) (idx1 b).1 ^ 2 = 1 := by
            rcases (hok.1 _ _).2 hspec.2.2.2 with h | h <;> rw [h] <;> norm_num
          rw [hp1, hp2, one_mul]
        have hmul : (edgeSignOf b P - 1) * (edgeSignOf b P + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hmul with h | h <;> [left; right] <;> omega
      · unfold tcA1 at ht; rw [if_neg haw] at ht
        exact (hok.1 _ _).2 ht
  refine ⟨S1, ok_of_cycles (tcA1_diag hdiag hw idx1 hw1) hS1valid hS1diag ?_⟩
  intro c1 hc1 hc1m
  set m1 := c1.support.card
  have hm1 : 2 ≤ m1 := hc1.two_le_card_support
  have hc1sign : (Equiv.Perm.sign c1 : ℤ) = -(-1 : ℤ) ^ m1 := by rw [hc1.sign]; simp [m1]
  by_cases hw1_in : w1 ∈ c1.support
  · set b := c1 w1
    have hbw : b ≠ w1 := Equiv.Perm.mem_support.mp hw1_in
    have hAb : tcA1 A inX w idx1 w1 w1 b = true := hc1m w1
    have hPspec := Classical.choose_spec (hexPath b hbw hAb)
    set P := pathOf b
    have hPeq : P = Classical.choose (hexPath b hbw hAb) := dif_pos ⟨hbw, hAb⟩
    rw [← hPeq] at hPspec
    have horb_ne_w1 : ∀ t : ℕ, 1 ≤ t → t < m1 → c1^[t] w1 ≠ w1 := by
      intro t ht1 htm heq
      have := cycle_iter_inj hc1 hw1_in htm (by omega) (by simpa using heq : c1^[t] w1 = c1^[0] w1); omega
    let Q : List (Fin n) := List.ofFn fun t : Fin (m1 - 1) => (idx1 (c1^[t.1 + 1] w1)).1
    let L : List (Fin n) := [w] ++ P ++ Q
    have hL_len : L.length = P.length + m1 := by simp [L, Q]; omega
    have hL_nodup : L.Nodup := by
      have hQ_nodup : Q.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a1 a2 h
        simp only [Q, List.getElem_ofFn] at h
        have := cycle_iter_inj hc1 hw1_in (by have := a1.2; simp [Q] at this; omega)
          (by have := a2.2; simp [Q] at this; omega) (idx1.injective (Subtype.ext h))
        exact Fin.ext (by omega)
      have hQ_inX : ∀ u ∈ Q, inX u = true := by
        intro u hu
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu
        simp only [Q, List.getElem_ofFn]
        have hne := horb_ne_w1 (t + 1) (by omega) (by simp [Q] at ht; omega)
        rcases (idx1 (c1^[t + 1] w1)).2 with hX | hW
        · exact hX
        · exfalso; exact hne (idx1.injective (Subtype.ext (hW.trans hw1.symm)))
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.nodup_singleton w, hPspec.1, fun x hx y hy heq => ?_⟩, hQ_nodup, ?_⟩
      · rw [List.mem_singleton] at hx; subst hx; exact (hPspec.2.1 y hy).1 heq.symm
      · intro x hx y hy heq
        subst heq
        have hyX := hQ_inX x hy
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hxP
        · rw [hw] at hyX; exact Bool.noConfusion hyX
        · rw [(hPspec.2.1 x hxP).2] at hyX; exact Bool.noConfusion hyX
    have hL_get_lt : ∀ (t : ℕ) (ht : t < P.length),
        L[t]'(by omega) = if h : t = 0 then w else P[t - 1]'(by omega) := by
      intro t ht
      dsimp only [L]
      split_ifs with h0
      · simp [h0]
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp
    have hL_get_P : L[P.length]'(by omega) = if h : P.length = 0 then w else P[P.length - 1]'(by omega) := by
      dsimp only [L]
      split_ifs with h0
      · simp [h0]
      · rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp; omega)]
        simp
    have hL_get_P1 : ∀ (t : ℕ) (ht : t < P.length), L[t + 1]'(by omega) = P[t]'ht := by
      intro t ht
      dsimp only [L]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
      simp
    have hL_get_Q : ∀ (q : ℕ) (hq : q < m1 - 1),
        L[P.length + 1 + q]'(by omega) = (idx1 (c1^[q + 1] w1)).1 := by
      intro q hq
      dsimp only [L]
      rw [List.getElem_append_right (by simp)]
      simp [Q, show P.length + 1 + q - (1 + P.length) = q by omega]
    have hL_match : isMatching A L.formPerm := by
      apply formPerm_isMatching_of_len hdiag hL_nodup hL_len (by omega)
      intro t ht
      by_cases h1 : t < P.length
      · have hmod : (t + 1) % (P.length + m1) = t + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [hL_get_lt t h1, hL_get_P1 t h1]
        exact hPspec.2.2.1 ⟨t, h1⟩
      · by_cases h2 : t = P.length
        · have hmod : (t + 1) % (P.length + m1) = P.length + 1 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          have hcur : L[t]'(by omega) = if h : P.length = 0 then w else P[P.length - 1]'(by omega) := by
            simp only [h2]; exact hL_get_P
          have hnxt : L[P.length + 1]'(by omega) = (idx1 b).1 := by
            simpa [b] using hL_get_Q 0 (by omega)
          rw [hcur, hnxt]
          exact hPspec.2.2.2
        · set q := t - P.length - 1
          have hq : q < m1 - 1 := by omega
          have ht_eq : t = P.length + 1 + q := by omega
          have hcur : L[t]'(by omega) = (idx1 (c1^[q + 1] w1)).1 := by
            simp only [ht_eq]; exact hL_get_Q q hq
          have hne_w1 : c1^[q + 1] w1 ≠ w1 := horb_ne_w1 (q + 1) (by omega) (by omega)
          have hstep1 := hc1m (c1^[q + 1] w1)
          unfold tcA1 at hstep1; rw [if_neg hne_w1] at hstep1
          by_cases hlast : q + 1 = m1 - 1
          · have hmod : (t + 1) % (P.length + m1) = 0 := by
              rw [show t + 1 = P.length + m1 by omega, Nat.mod_self]
            simp only [hmod]
            have hnxt : L[0]'(by omega) = w := by simp [L]
            have hc1_back : c1 (c1^[q + 1] w1) = w1 := by
              have h1 : c1 (c1^[q + 1] w1) = c1^[q + 1 + 1] w1 := (Function.iterate_succ_apply' c1 (q + 1) w1).symm
              rw [h1, show q + 1 + 1 = m1 by omega, cycle_iter_card hc1 w1]
            have hstep1' : A (idx1 (c1^[q + 1] w1)).1 w = true := by
              rwa [hc1_back, hw1] at hstep1
            rw [hcur, hnxt]
            exact hstep1'
          · have hmod : (t + 1) % (P.length + m1) = P.length + 1 + (q + 1) := by
              rw [show t + 1 = P.length + 1 + (q + 1) by omega]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            rw [hcur, hL_get_Q (q + 1) (by omega), show q + 1 + 1 = (q + 1) + 1 by omega,
              Function.iterate_succ_apply' c1 (q + 1) w1]
            exact hstep1
    have hLeq := hok.2 L.formPerm hL_match
    rw [formPerm_sign_val_of_len hL_nodup hL_len (by omega),
        formPerm_prod_eq_of_len hL_nodup hL_len (by omega) S hSdiag] at hLeq
    rw [hc1sign, cycle_prod_orbit hc1 hw1_in hS1diag]
    have hLprod : (∏ t : Fin (P.length + m1),
          S (L[t.1]'(by omega)) (L[(t.1 + 1) % (P.length + m1)]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega)))) =
        (∏ t : Fin P.length, S (if h : t.1 = 0 then w else P[t.1 - 1]'(by omega)) P[t.1]) *
        S (if h : P.length = 0 then w else P[P.length - 1]'(by omega)) (idx1 b).1 *
        (∏ t : Fin (m1 - 1), S1 (c1^[t.1 + 1] w1) (c1 (c1^[t.1 + 1] w1))) := by
      have hbij := Finset.prod_bij (s := Finset.univ) (t := Finset.univ)
        (f := fun t : Fin ((P.length + 1) + (m1 - 1)) =>
          S (L[t.1]'(by omega)) (L[(t.1 + 1) % (P.length + m1)]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))))
        (g := fun t : Fin (P.length + m1) =>
          S (L[t.1]'(by omega)) (L[(t.1 + 1) % (P.length + m1)]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))))
        (fun t _ => ⟨t.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun t _ => ⟨⟨t.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [← hbij, Fin.prod_univ_add, Fin.prod_univ_castSucc]
      congr 1
      · congr 1
        · apply Finset.prod_congr rfl; intro t _
          have hmod : (t.1 + 1) % (P.length + m1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          change S (L[t.1]'(by omega)) (L[(t.1 + 1) % (P.length + m1)]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))) = _
          simp only [hmod]
          rw [hL_get_lt t.1 t.2, hL_get_P1 t.1 t.2]
        · have hmod : (P.length + 1) % (P.length + m1) = P.length + 1 := Nat.mod_eq_of_lt (by omega)
          change S (L[P.length]'(by omega)) (L[(P.length + 1) % (P.length + m1)]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))) = _
          simp only [hmod]
          rw [hL_get_P]
          have hnxt : L[P.length + 1]'(by omega) = (idx1 b).1 := by simpa [b] using hL_get_Q 0 (by omega)
          rw [hnxt]
      · apply Finset.prod_congr rfl; intro t _
        have hne_w1 : c1^[t.1 + 1] w1 ≠ w1 := horb_ne_w1 (t.1 + 1) (by omega) (by omega)
        have hne_c : c1^[t.1 + 1] w1 ≠ c1 (c1^[t.1 + 1] w1) :=
          (Equiv.Perm.mem_support.mp (cycle_iter_mem_support hw1_in (t.1 + 1))).symm
        have hS1_eq : S1 (c1^[t.1 + 1] w1) (c1 (c1^[t.1 + 1] w1)) =
            S (idx1 (c1^[t.1 + 1] w1)).1 (idx1 (c1 (c1^[t.1 + 1] w1))).1 := by
          dsimp only [S1]; rw [hc1m (c1^[t.1 + 1] w1)]
          simp only [Bool.true_eq_false, ↓reduceIte, hne_c, hne_w1]
        rw [hS1_eq]; simp only [Fin.val_natAdd]
        rw [hL_get_Q t.1 t.2]
        congr 1
        by_cases hlast : t.1 + 1 = m1 - 1
        · have hmod : (P.length + 1 + t.1 + 1) % (P.length + m1) = 0 := by
            rw [show P.length + 1 + t.1 + 1 = P.length + m1 by omega, Nat.mod_self]
          have hc1_back : c1 (c1^[t.1 + 1] w1) = w1 := by
            have h1 : c1 (c1^[t.1 + 1] w1) = c1^[t.1 + 1 + 1] w1 := (Function.iterate_succ_apply' c1 (t.1 + 1) w1).symm
            rw [h1, show t.1 + 1 + 1 = m1 by omega, cycle_iter_card hc1 w1]
          simp only [hmod, hc1_back, hw1, L]; simp
        · have hmod : (P.length + 1 + t.1 + 1) % (P.length + m1) = P.length + 1 + (t.1 + 1) :=
            Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          rw [hL_get_Q (t.1 + 1) (by omega), show t.1 + 1 + 1 = (t.1 + 1) + 1 by omega,
            Function.iterate_succ_apply' c1 (t.1 + 1) w1]
    have hc1prod : (∏ t : Fin m1, S1 (c1^[t.1] w1) (c1 (c1^[t.1] w1))) =
        edgeSign b * ∏ t : Fin (m1 - 1), S1 (c1^[t.1 + 1] w1) (c1 (c1^[t.1 + 1] w1)) := by
      have hbij := Finset.prod_bij (s := Finset.univ) (t := Finset.univ)
        (f := fun t : Fin ((m1 - 1) + 1) => S1 (c1^[t.1] w1) (c1 (c1^[t.1] w1)))
        (g := fun t : Fin m1 => S1 (c1^[t.1] w1) (c1 (c1^[t.1] w1)))
        (fun t _ => ⟨t.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun t _ => ⟨⟨t.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [← hbij, Fin.prod_univ_succ]
      congr 1
      simp only [Fin.val_zero, Function.iterate_zero_apply]
      dsimp only [S1]
      rw [hAb]; simp only [Bool.true_eq_false, ↓reduceIte, hbw.symm]
      try exact if_neg (fun h => hbw h.symm)
    rw [hLprod, pow_add] at hLeq
    rw [hc1prod]
    dsimp only [edgeSign, edgeSignOf]
    calc (-(-1 : ℤ) ^ m1) *
          (((-1 : ℤ) ^ P.length *
              (∏ t : Fin P.length, S (if h : t.1 = 0 then w else P[t.1 - 1]'(by omega)) P[t.1]) *
              S (if h : P.length = 0 then w else P[P.length - 1]'(by omega)) (idx1 b).1) *
            ∏ t : Fin (m1 - 1), S1 (c1^[t.1 + 1] w1) (c1 (c1^[t.1 + 1] w1)))
        = -((-1 : ℤ) ^ P.length * (-1 : ℤ) ^ m1) *
          ((∏ t : Fin P.length, S (if h : t.1 = 0 then w else P[t.1 - 1]'(by omega)) P[t.1]) *
            S (if h : P.length = 0 then w else P[P.length - 1]'(by omega)) (idx1 b).1 *
            ∏ t : Fin (m1 - 1), S1 (c1^[t.1 + 1] w1) (c1 (c1^[t.1 + 1] w1))) := by ring
      _ = 1 := hLeq
  · obtain ⟨a0, ha0⟩ := hc1.nonempty_support
    let L : List (Fin n) := List.ofFn fun t : Fin m1 => (idx1 (c1^[t.1] a0)).1
    have hL_len : L.length = m1 := List.length_ofFn
    have hL_nodup : L.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      simp only [L, List.getElem_ofFn] at hab
      exact Fin.ext (cycle_iter_inj hc1 ha0 (by have := a.2; omega) (by have := b.2; omega) (idx1.injective (Subtype.ext hab)))
    have hnext : ∀ t : ℕ, c1^[(t + 1) % m1] a0 = c1 (c1^[t] a0) := fun t => by
      rw [cycle_iter_mod hc1 a0 (t + 1), Function.iterate_succ_apply']
    have hL_match : isMatching A L.formPerm := by
      apply formPerm_isMatching_of_len hdiag hL_nodup hL_len hm1
      intro t ht
      simp only [L, List.getElem_ofFn, hnext t]
      have hne_w1 : c1^[t] a0 ≠ w1 := fun h => hw1_in (h ▸ cycle_iter_mem_support ha0 t)
      have hstep := hc1m (c1^[t] a0)
      unfold tcA1 at hstep; rwa [if_neg hne_w1] at hstep
    have hLeq := hok.2 L.formPerm hL_match
    rw [formPerm_sign_val_of_len hL_nodup hL_len hm1,
        formPerm_prod_eq_of_len hL_nodup hL_len hm1 S hSdiag] at hLeq
    rw [hc1sign, cycle_prod_orbit hc1 ha0 hS1diag]
    have hpeq : (∏ t : Fin m1, S1 (c1^[t.1] a0) (c1 (c1^[t.1] a0))) =
        ∏ t : Fin m1, S (L[t.1]'(by omega)) (L[(t.1 + 1) % m1]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))) := by
      apply Finset.prod_congr rfl; intro t _
      have hne_w1 : c1^[t.1] a0 ≠ w1 := fun h => hw1_in (h ▸ cycle_iter_mem_support ha0 t.1)
      have hne_c : c1^[t.1] a0 ≠ c1 (c1^[t.1] a0) :=
        (Equiv.Perm.mem_support.mp (cycle_iter_mem_support ha0 t.1)).symm
      dsimp only [S1]
      rw [hc1m (c1^[t.1] a0)]
      simp only [Bool.true_eq_false, ↓reduceIte, hne_c, hne_w1, L, List.getElem_ofFn, hnext t.1]
    rw [hpeq]; exact hLeq

private lemma tcConverse_2 {n n2 : ℕ} {A : Fin n → Fin n → Bool} {inX : Fin n → Bool} {w : Fin n}
    (hdiag : ∀ i, A i i = true) (hw : inX w = false)
    (hcov : ∀ i j, A i j = true → ∃ e : Equiv.Perm (Fin n), isMatching A e ∧ e i = j)
    (hcut : ∀ x y : Fin n, inX x = true → y ≠ w → inX y = false → A x y = false)
    (idx2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) {w2 : Fin n2} (hw2 : (idx2 w2).1 = w)
    (hpf : ∃ S : Fin n → Fin n → ℤ, ok A S) :
    ∃ S2 : Fin n2 → Fin n2 → ℤ, ok (tcA2 A inX w idx2 w2) S2 := by
  let A' : Fin n → Fin n → Bool := fun i j => A j i
  let inX' : Fin n → Bool := fun i => if i = w then false else !(inX i)
  have hdiag' : ∀ i, A' i i = true := hdiag
  have hw' : inX' w = false := by simp [inX']
  have hcov' : ∀ i j, A' i j = true → ∃ e : Equiv.Perm (Fin n), isMatching A' e ∧ e i = j := by
    intro i j hij
    obtain ⟨e, he, hej⟩ := hcov j i hij
    refine ⟨e⁻¹, fun u => by simpa [A'] using he (e⁻¹ u), by rw [← hej]; exact Equiv.symm_apply_apply e j⟩
  have hcut' : ∀ x y : Fin n, inX' x = true → y ≠ w → inX' y = false → A' x y = false := by
    intro x y hx hyw hyF
    dsimp only [inX'] at hx hyF
    have hxw : x ≠ w := by intro h; rw [if_pos h] at hx; exact Bool.noConfusion hx
    rw [if_neg hxw] at hx; rw [if_neg hyw] at hyF
    have hxF : inX x = false := by cases h : inX x <;> simp_all
    have hyT : inX y = true := by cases h : inX y <;> simp_all
    exact hcut y x hyT hxw hxF
  have hpf' : ∃ S' : Fin n → Fin n → ℤ, ok A' S' := by
    obtain ⟨S, hok⟩ := hpf
    refine ⟨fun i j => S j i, ?_⟩
    rw [ok_iff_all_matchings] at hok ⊢
    refine ⟨fun i j => hok.1 j i, ?_⟩
    intro e he
    have hem : isMatching A e⁻¹ := fun i => by simpa [A'] using he (e⁻¹ i)
    have h1 := hok.2 e⁻¹ hem
    rw [Equiv.Perm.sign_inv] at h1
    have hprod : (∏ i, S (e i) i) = ∏ j, S j (e⁻¹ j) :=
      Fintype.prod_equiv e (fun i => S (e i) i) (fun j => S j (e⁻¹ j)) (fun i => by simp)
    rw [hprod]; exact h1
  let eSub : {i : Fin n // i = w ∨ inX i = false} ≃ {i : Fin n // inX' i = true ∨ i = w} :=
    { toFun := fun x => ⟨x.1, by
        by_cases hxw : x.1 = w
        · exact Or.inr hxw
        · left; dsimp only [inX']; rw [if_neg hxw]
          rcases x.2 with h | h
          · exact absurd h hxw
          · rw [h]; rfl⟩
      invFun := fun x => ⟨x.1, by
        rcases x.2 with h | h
        · right; dsimp only [inX'] at h
          by_cases hxw : x.1 = w
          · rw [if_pos hxw] at h; exact Bool.noConfusion h
          · rw [if_neg hxw] at h; cases hx : inX x.1 <;> simp_all
        · exact Or.inl h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let idx1' : Fin n2 ≃ {i : Fin n // inX' i = true ∨ i = w} := idx2.trans eSub
  have hw1' : (idx1' w2).1 = w := hw2
  obtain ⟨S1', hok1'⟩ := tcConverse_1 hdiag' hw' hcov' hcut' idx1' hw1' hpf'
  refine ⟨fun a b => S1' b a, ?_⟩
  have hAeq : tcA2 A inX w idx2 w2 = fun a b => tcA1 A' inX' w idx1' w2 b a := by
    funext a b
    unfold tcA2 tcA1
    split_ifs with hbw
    · rw [decide_eq_decide]
      constructor
      · rintro ⟨j, hj, hAj⟩
        refine ⟨j, ?_, hAj⟩
        dsimp only [inX']
        rcases hj with hjX | rfl
        · split_ifs with h
          · rfl
          · rw [hjX]; rfl
        · simp
      · rintro ⟨j, hjF, hAj⟩
        refine ⟨j, ?_, hAj⟩
        dsimp only [inX'] at hjF
        split_ifs at hjF with h
        · exact Or.inr h
        · left; cases hx : inX j <;> simp_all
    · rfl
  rw [hAeq]
  rw [ok_iff_all_matchings] at hok1' ⊢
  refine ⟨fun a b => hok1'.1 b a, ?_⟩
  intro e he
  have hem : isMatching (tcA1 A' inX' w idx1' w2) e⁻¹ := fun a => by simpa using he (e⁻¹ a)
  have h1 := hok1'.2 e⁻¹ hem
  rw [Equiv.Perm.sign_inv] at h1
  have hprod : (∏ a, S1' (e a) a) = ∏ b, S1' b (e⁻¹ b) :=
    Fintype.prod_equiv e (fun a => S1' (e a) a) (fun b => S1' b (e⁻¹ b)) (fun a => by simp)
  rw [hprod]; exact h1

private lemma ok_submatrix_of_ok {n k : ℕ} {A : Fin n → Fin n → Bool} {S : Fin n → Fin n → ℤ}
    (hdiag : ∀ i, A i i = true) (hok : ok A S) (f : Fin k ↪ Fin n) :
    ∃ Ssub : Fin k → Fin k → ℤ, ok (fun a b => A (f a) (f b)) Ssub := by
  obtain ⟨hok', hSdiag⟩ := ok_norm_diag hdiag hok
  set S' : Fin n → Fin n → ℤ := fun i j => S i i * S i j
  rw [ok_iff_all_matchings] at hok'
  refine ⟨fun a b => S' (f a) (f b), ok_of_cycles (fun a => hdiag (f a))
    (fun a b => hok'.1 (f a) (f b)) (fun a => hSdiag (f a)) ?_⟩
  intro c hc hcm
  obtain ⟨a0, ha0⟩ := hc.nonempty_support
  set m := c.support.card
  have hm : 2 ≤ m := hc.two_le_card_support
  let L : List (Fin n) := List.ofFn fun t : Fin m => f (c^[t.1] a0)
  have hL_len : L.length = m := List.length_ofFn
  have hL_nodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    simp only [L, List.getElem_ofFn] at hab
    exact Fin.ext (cycle_iter_inj hc ha0 (by have := a.2; omega) (by have := b.2; omega) (f.injective hab))
  have hnext : ∀ t : ℕ, c^[(t + 1) % m] a0 = c (c^[t] a0) := fun t => by
    rw [cycle_iter_mod hc a0 (t + 1), Function.iterate_succ_apply']
  have hL_match : isMatching A L.formPerm := by
    apply formPerm_isMatching_of_len hdiag hL_nodup hL_len hm
    intro t ht
    simp only [L, List.getElem_ofFn, hnext t]
    exact hcm _
  have hLeq := hok'.2 L.formPerm hL_match
  rw [formPerm_sign_val_of_len hL_nodup hL_len hm,
      formPerm_prod_eq_of_len hL_nodup hL_len hm S' hSdiag] at hLeq
  have hcsign : (Equiv.Perm.sign c : ℤ) = -(-1 : ℤ) ^ m := by rw [hc.sign]; simp [m]
  rw [hcsign, cycle_prod_orbit hc ha0 (S := fun a b => S' (f a) (f b)) (fun a => hSdiag (f a))]
  have hpeq : (∏ t : Fin m, S' (f (c^[t.1] a0)) (f (c (c^[t.1] a0)))) =
      ∏ t : Fin m, S' (L[t.1]'(by omega)) (L[(t.1 + 1) % m]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))) := by
    apply Finset.prod_congr rfl; intro t _
    simp only [L, List.getElem_ofFn, hnext t.1]
  rw [hpeq]; exact hLeq

private lemma ok_of_scc_blocks {n : ℕ} {A : Fin n → Fin n → Bool} {S : Fin n → Fin n → ℤ}
    (hdiag : ∀ i, A i i = true) (hS : validSign A S) (hSdiag : ∀ i, S i i = 1)
    (hblocks : ∀ u : Fin n,
      ∃ (k : ℕ) (f : Fin k ↪ Fin n),
        (∀ v : Fin n, Reach A u v ∧ Reach A v u ↔ v ∈ Set.range f) ∧
        ok (fun a b => A (f a) (f b)) (fun a b => S (f a) (f b))) :
    ok A S := by
  apply ok_of_cycles hdiag hS hSdiag
  intro c hc hcm
  obtain ⟨u0, hu0⟩ := hc.nonempty_support
  obtain ⟨k, f, hrange, hokb⟩ := hblocks u0
  rw [ok_iff_all_matchings] at hokb
  set m := c.support.card
  have hm : 2 ≤ m := hc.two_le_card_support
  have horb_in : ∀ t : ℕ, c^[t] u0 ∈ Set.range f := by
    intro t
    rw [← hrange]
    exact ⟨cycle_support_same_reach hc hcm hu0 (cycle_iter_mem_support hu0 t),
           cycle_support_same_reach hc hcm (cycle_iter_mem_support hu0 t) hu0⟩
  let L : List (Fin k) := List.ofFn fun t : Fin m => Classical.choose (horb_in t.1)
  have hL_len : L.length = m := List.length_ofFn
  have hL_val : ∀ (t : ℕ) (ht : t < m), f (L[t]'(by rw [hL_len]; exact ht)) = c^[t] u0 := by
    intro t ht; simp only [L, List.getElem_ofFn]; exact Classical.choose_spec (horb_in t)
  have hL_nodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have h1 := congrArg f hab
    rw [hL_val a.1 (hL_len ▸ a.2), hL_val b.1 (hL_len ▸ b.2)] at h1
    exact Fin.ext (cycle_iter_inj hc hu0 (by have := a.2; omega) (by have := b.2; omega) h1)
  have hnext : ∀ t : ℕ, c^[(t + 1) % m] u0 = c (c^[t] u0) := fun t => by
    rw [cycle_iter_mod hc u0 (t + 1), Function.iterate_succ_apply']
  have hL_match : isMatching (fun a b => A (f a) (f b)) L.formPerm := by
    apply formPerm_isMatching_of_len (fun a => hdiag (f a)) hL_nodup hL_len hm
    intro t ht
    rw [hL_val t ht, hL_val ((t + 1) % m) (Nat.mod_lt _ (by omega)), hnext t]
    exact hcm _
  have hLeq := hokb.2 L.formPerm hL_match
  rw [formPerm_sign_val_of_len hL_nodup hL_len hm,
      formPerm_prod_eq_of_len hL_nodup hL_len hm (fun a b => S (f a) (f b)) (fun a => hSdiag (f a))] at hLeq
  have hcsign : (Equiv.Perm.sign c : ℤ) = -(-1 : ℤ) ^ m := by rw [hc.sign]; simp [m]
  rw [hcsign, cycle_prod_orbit hc hu0 hSdiag]
  have hpeq : (∏ t : Fin m, S (c^[t.1] u0) (c (c^[t.1] u0))) =
      ∏ t : Fin m, S (f (L[t.1]'(by omega))) (f (L[(t.1 + 1) % m]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega)))) := by
    apply Finset.prod_congr rfl; intro t _
    rw [hL_val t.1 t.2, hL_val ((t.1 + 1) % m) (Nat.mod_lt _ (by omega)), hnext t.1]
  rw [hpeq]; exact hLeq

/-! Injectivity of encS on {-1, 0, 1} matrices -/

private lemma encode_same_dims_inj {l r : ℕ} {A B : Fin l → Fin r → Bool}
    (h : encode A = encode B) : A = B := by
  unfold encode at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h4 := List.append_cancel_left h3
  funext i j
  have hlen : ∀ (M : Fin l → Fin r → Bool) (a : Fin l),
      ((List.ofFn fun x : Fin l => List.ofFn (M x))[a.1]'(by simp)).length = r := by
    intro M a; simp
  have hget : ∀ (M : Fin l → Fin r → Bool),
      ((List.ofFn fun x : Fin l => List.ofFn (M x)).flatten)[i.1 * r + j.1]? = some (M i j) := by
    intro M
    have hflat : ∀ (k : ℕ) (f : Fin k → Fin r → Bool) (a : Fin k) (b : Fin r),
        ((List.ofFn fun x : Fin k => List.ofFn (f x)).flatten)[a.1 * r + b.1]? = some (f a b) := by
      intro k
      induction k with
      | zero => intro _ a; exact Fin.elim0 a
      | succ k ih =>
        intro f a b
        rw [List.ofFn_succ, List.flatten_cons]
        cases a using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, zero_mul, zero_add]
          rw [List.getElem?_append_left (by simp)]
          simp
        | succ a' =>
          simp only [Fin.val_succ, Nat.succ_mul]
          rw [List.getElem?_append_right (by simp; omega)]
          have hsub : a'.1 * r + r + b.1 - (List.ofFn (f 0)).length = a'.1 * r + b.1 := by
            simp; omega
          rw [hsub]
          exact ih (fun x => f x.succ) a' b
    exact hflat l M i j
  have hA := hget A
  have hB := hget B
  rw [h4] at hA
  exact Option.some.inj (hA.symm.trans hB)

private lemma encS_inj {n : ℕ} {S1 S2 : Fin n → Fin n → ℤ}
    (h1 : ∀ i j, S1 i j = 0 ∨ S1 i j = 1 ∨ S1 i j = -1)
    (h2 : ∀ i j, S2 i j = 0 ∨ S2 i j = 1 ∨ S2 i j = -1)
    (heq : encS S1 = encS S2) : S1 = S2 := by
  have hmat := encode_same_dims_inj heq
  funext i j
  have hp1 := congrFun (congrFun hmat i) ⟨j.1, by omega⟩
  have hm1 := congrFun (congrFun hmat i) ⟨j.1 + n, by omega⟩
  simp only [j.2, ↓reduceDIte, show ¬ j.1 + n < n by omega, Nat.add_sub_cancel,
    decide_eq_decide] at hp1 hm1
  rcases h1 i j with hv1 | hv1 | hv1 <;> rcases h2 i j with hv2 | hv2 | hv2 <;> simp_all

private lemma scc_matching_covered {m k : ℕ} {A : Fin m → Fin m → Bool}
    (hcov : ∀ i j, A i j = true → ∃ e : Equiv.Perm (Fin m), isMatching A e ∧ e i = j)
    (emb : Fin k ↪ Fin m)
    (hscc : ∃ u : Fin m, ∀ v : Fin m, Reach A u v ∧ Reach A v u ↔ v ∈ Set.range emb) :
    ∀ a c : Fin k, A (emb a) (emb c) = true →
      ∃ e' : Equiv.Perm (Fin k), isMatching (fun x y => A (emb x) (emb y)) e' ∧ e' a = c := by
  intro a c hac
  obtain ⟨e, he, hea⟩ := hcov (emb a) (emb c) hac
  obtain ⟨u0, hu0⟩ := hscc
  have hmap : ∀ x : Fin k, e (emb x) ∈ Set.range emb := by
    intro x
    have hx : Reach A u0 (emb x) ∧ Reach A (emb x) u0 := (hu0 _).mpr ⟨x, rfl⟩
    have hstep : Reach A (emb x) (e (emb x)) := Relation.ReflTransGen.single (he (emb x))
    have hrev : Reach A (e (emb x)) (emb x) := by
      have hpos : 0 < orderOf e := orderOf_pos e
      have hiter : e^[orderOf e - 1] (e (emb x)) = emb x := by
        have hpow : e^[orderOf e] (emb x) = emb x := by
          rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
        rw [show orderOf e = (orderOf e - 1) + 1 by omega, Function.iterate_succ_apply] at hpow
        exact hpow
      have hr := reach_of_perm_iter he (e (emb x)) (orderOf e - 1)
      rwa [hiter] at hr
    exact (hu0 _).mp ⟨Relation.ReflTransGen.trans hx.1 hstep, Relation.ReflTransGen.trans hrev hx.2⟩
  let toF : Fin k → Fin k := fun x => Classical.choose (hmap x)
  have htoF_val : ∀ x, emb (toF x) = e (emb x) := fun x => Classical.choose_spec (hmap x)
  have htoF_inj : Function.Injective toF := fun x y hxy => by
    have := congrArg emb hxy
    rw [htoF_val x, htoF_val y] at this
    exact emb.injective (e.injective this)
  let e' : Equiv.Perm (Fin k) := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
  refine ⟨e', fun x => ?_, ?_⟩
  · change A (emb x) (emb (toF x)) = true
    rw [htoF_val x]; exact he (emb x)
  · apply emb.injective
    change emb (toF a) = emb c
    rw [htoF_val a, hea]

end PfaffianTheory

private def condComp (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun s =>
    match f s with
    | false :: rest => rest
    | true :: rest => g rest
    | [] => []

private abbrev is2SC {n : ℕ} (B : Fin n → Fin n → Bool) : Prop :=
  4 ≤ n ∧ ∀ w u v : Fin n, u ≠ w → v ≠ w →
    Relation.ReflTransGen (fun i j => i ≠ w ∧ j ≠ w ∧ B i j = true) u v

private abbrev isSplit {n n1 n2 : ℕ} (B : Fin n → Fin n → Bool) (B1 : Fin n1 → Fin n1 → Bool)
    (B2 : Fin n2 → Fin n2 → Bool) (inX : Fin n → Bool) (w : Fin n)
    (e1 : Fin n1 ≃ {i : Fin n // inX i = true ∨ i = w}) (w1 : Fin n1)
    (e2 : Fin n2 ≃ {i : Fin n // i = w ∨ inX i = false}) (w2 : Fin n2) : Prop :=
  inX w = false ∧ (e1 w1).1 = w ∧ (e2 w2).1 = w ∧
  (∀ x y, inX x = true → y ≠ w → inX y = false → B x y = false) ∧
  (B1 = fun a b => if a = w1 then decide (∃ i, inX i = false ∧ B i (e1 b).1 = true) else B (e1 a).1 (e1 b).1) ∧
  (B2 = fun a b => if b = w2 then decide (∃ j, (inX j = true ∨ j = w) ∧ B (e2 a).1 j = true) else B (e2 a).1 (e2 b).1)

private abbrev sgn {n : ℕ} (B : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, (B i j = false → S i j = 0) ∧ (B i j = true → S i j = 1 ∨ S i j = -1)

private abbrev pack (ctx : List Bool) (qs : List (List Bool)) : List Bool :=
  delimit ctx ++ (qs.map delimit).flatten

private abbrev tcCase {N : ℕ} {sz : Fin N → ℕ} (nd : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → Bool)
    (sig : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → ℤ) (t : Fin N) : Prop :=
  ∃ i1 i2 inX w e1 w1 e2 w2, t.1 < i1.1 ∧ t.1 < i2.1 ∧ isSplit (nd t) (nd i1) (nd i2) inX w e1 w1 e2 w2 ∧
    (∀ i j, (nd t i j = false → sig t i j = 0) ∧ (i = j → sig t i j = 1)) ∧
    (∀ a b, nd t (e1 a).1 (e1 b).1 = true → sig t (e1 a).1 (e1 b).1 = sig i1 a b) ∧
    (∀ a b, nd t (e2 a).1 (e2 b).1 = true → sig t (e2 a).1 (e2 b).1 = sig i2 a b) ∧
    (∀ a b, (e2 a).1 ≠ w → (e1 b).1 ≠ w → nd t (e2 a).1 (e1 b).1 = true →
      sig t (e2 a).1 (e1 b).1 = sig i1 w1 b * sig i2 a w2)

def H1 : Prop :=
  ∃ (emit fin : List Bool → List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime id id emit) ∧ Nonempty (Turing.TM2ComputableInPolyTime id id fin) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool), 8 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
      (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      ∃ (N r : ℕ) (sz : Fin N → ℕ) (nd : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → Bool)
        (sid : Fin r → Fin N) (emb : ∀ c : Fin r, Fin (sz (sid c)) ↪ Fin m) (ctx : List Bool),
        (∀ u, ∃ c, u ∈ Set.range (emb c)) ∧
        (∀ c, ∃ u, ∀ v, Relation.ReflTransGen (fun i j => A i j = true) u v ∧
          Relation.ReflTransGen (fun i j => A i j = true) v u ↔ v ∈ Set.range (emb c)) ∧
        (∀ c, nd (sid c) = fun a b => A (emb c a) (emb c b)) ∧
        (∀ t : Fin N, (∃ c, sid c = t) ∨ ∃ p i1 i2 inX w e1 w1 e2 w2,
          p.1 < i1.1 ∧ p.1 < i2.1 ∧ (t = i1 ∨ t = i2) ∧ isSplit (nd p) (nd i1) (nd i2) inX w e1 w1 e2 w2) ∧
        emit (encode A) = true :: pack ctx (List.ofFn fun t : Fin N => encode (nd t)) ∧
        ∀ res : Fin N → List Bool,
          (∀ t, is2SC (nd t) → (∃ S, sgn (nd t) S ∧ res t = true :: encS S) ∨ res t = false :: []) →
          ((∃ t, (sz t = 3 ∧ ∀ a b, nd t a b = true) ∨ (is2SC (nd t) ∧ res t = false :: [])) →
            fin (pack ctx (List.ofFn res)) = false :: true :: encode A) ∧
          ((∀ t, ¬(sz t = 3 ∧ ∀ a b, nd t a b = true) ∧ ¬(is2SC (nd t) ∧ res t = false :: [])) →
            ∃ (sig : ∀ t : Fin N, Fin (sz t) → Fin (sz t) → ℤ) (S : Fin m → Fin m → ℤ),
              (∀ t, (sz t ≤ 3 ∧ sgn (nd t) (sig t) ∧ Matrix.det (sig t) = matchings (nd t) ∧ ∀ i, sig t i i = 1) ∨
                (is2SC (nd t) ∧ ∃ S0, sgn (nd t) S0 ∧ res t = true :: encS S0 ∧ sig t = fun i j => S0 i i * S0 i j) ∨
                tcCase nd sig t) ∧
              (∀ i j, A i j = false → S i j = 0) ∧ (∀ c a b, S (emb c a) (emb c b) = sig (sid c) a b) ∧
              fin (pack ctx (List.ofFn res)) = true :: encS S)

def H2 : Prop :=
  let delimit (l : List Bool) : List Bool := l.flatMap (fun b => [true, b]) ++ [false]
  ∀ (f : List Bool → List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime id id f) →
    ∃ (mf : List Bool → List Bool),
      Nonempty (Turing.TM2ComputableInPolyTime id id mf) ∧
      ∀ (ctx : List Bool) (qs : List (List Bool)),
        mf (delimit ctx ++ (qs.map delimit).flatten) =
          true :: (delimit ctx ++ ((qs.map f).map delimit).flatten)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨emit, finish, ⟨hemit_tm⟩, ⟨hfin_tm⟩, h1_spec⟩ hmap
  intro braceSign hbrace_tm hbrace_spec
  obtain ⟨mf, ⟨hmf_tm⟩, hmf_spec⟩ := hmap braceSign hbrace_tm
  have ⟨h23_tm⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hmf_tm hfin_tm
  have hfull_tm := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hemit_tm h23_tm
  refine ⟨condComp emit (condComp mf finish), hfull_tm, ?_⟩
  intro m A hm8 hdiag hm2 hcov
  obtain ⟨N, r, sz, nd, sccId, sccEmb, ctx, hcover, hscc, hsccMat,
    hparent, hemit_eq, hfin_spec⟩ := h1_spec m A hm8 hdiag hm2 hcov
  have hnode_fwd : ∀ (k : ℕ) (t : Fin N), t.1 = k →
      (∀ i, nd t i i = true) ∧
      (∀ i j, nd t i j = true → ∃ e : Equiv.Perm (Fin (sz t)), isMatching (nd t) e ∧ e i = j) ∧
      ((∃ S, ok A S) → ∃ St, ok (nd t) St) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t htk
      rcases hparent t with ⟨c, rfl⟩ | ⟨p, i1, i2, inX, w, idx1, w1, idx2, w2, hpi1, hpi2, hti, hw, hw1, hw2, hcut, hnd1, hnd2⟩
      · rw [hsccMat c]
        refine ⟨fun a => hdiag (sccEmb c a), scc_matching_covered hcov (sccEmb c) (hscc c), ?_⟩
        rintro ⟨S, hokS⟩
        exact ok_submatrix_of_ok hdiag hokS (sccEmb c)
      · obtain ⟨hp_diag, hp_cov, hp_pf⟩ := ih p.1 (by rcases hti with rfl | rfl <;> omega) p rfl
        rcases hti with rfl | rfl
        · rw [hnd1]
          refine ⟨tcA1_diag hp_diag hw idx1 hw1, tcA1_matching_covered hw hp_cov hcut idx1 hw1, ?_⟩
          intro hpf; exact tcConverse_1 hp_diag hw hp_cov hcut idx1 hw1 (hp_pf hpf)
        · rw [hnd2]
          refine ⟨tcA2_diag hp_diag idx2 hw2, tcA2_matching_covered hp_cov hcut idx2 hw2, ?_⟩
          intro hpf; exact tcConverse_2 hp_diag hw hp_cov hcut idx2 hw2 (hp_pf hpf)
  let res : Fin N → List Bool := fun t => braceSign (encode (nd t))
  have hres_brace : ∀ t : Fin N, 4 ≤ sz t →
      (∀ w u v : Fin (sz t), u ≠ w → v ≠ w →
        Relation.ReflTransGen (fun i j => i ≠ w ∧ j ≠ w ∧ nd t i j = true) u v) →
      (∃ S, ok (nd t) S ∧ res t = true :: encS S) ∨
      ((¬ ∃ S, ok (nd t) S) ∧ res t = false :: []) := by
    intro t h4 h2sc
    obtain ⟨ht_diag, ht_cov, _⟩ := hnode_fwd t.1 t rfl
    have hbrace_cond : ∀ X : Finset (Fin (sz t)), 1 ≤ X.card → X.card + 2 ≤ sz t →
        X.card + 2 ≤ (Finset.univ.filter fun j => ∃ i ∈ X, nd t i j = true).card :=
      (brace_iff_reachAvoid h4 ht_diag).mpr (fun w u v huw hvw => ⟨huw, hvw, h2sc w u v huw hvw⟩)
    exact hbrace_spec (sz t) (nd t) h4 ht_diag ht_cov hbrace_cond
  have hres_ok : ∀ t : Fin N,
      (4 ≤ sz t ∧ ∀ w u v : Fin (sz t), u ≠ w → v ≠ w →
        Relation.ReflTransGen (fun i j => i ≠ w ∧ j ≠ w ∧ nd t i j = true) u v) →
      (∃ S : Fin (sz t) → Fin (sz t) → ℤ,
        (∀ i j, (nd t i j = false → S i j = 0) ∧ (nd t i j = true → S i j = 1 ∨ S i j = -1)) ∧
        res t = true :: encS S) ∨
      res t = false :: [] := by
    intro t ⟨h4, h2sc⟩
    rcases hres_brace t h4 h2sc with ⟨S, hokS, hres⟩ | ⟨_, hres⟩
    · exact Or.inl ⟨S, hokS.1, hres⟩
    · exact Or.inr hres
  have hmap_res : (List.ofFn fun t : Fin N => encode (nd t)).map braceSign = List.ofFn res := by
    rw [List.map_ofFn]; rfl
  have hcomp_eq : condComp emit (condComp mf finish) (encode A) =
      finish (pack ctx (List.ofFn res)) := by
    simp only [condComp, hemit_eq]
    have hmf : mf (delimit ctx ++ ((List.ofFn fun t : Fin N => encode (nd t)).map delimit).flatten) =
        true :: (delimit ctx ++ (((List.ofFn fun t : Fin N => encode (nd t)).map braceSign).map delimit).flatten) :=
      hmf_spec ctx (List.ofFn fun t : Fin N => encode (nd t))
    change (match mf (delimit ctx ++ ((List.ofFn fun t : Fin N => encode (nd t)).map delimit).flatten) with
      | false :: rest => rest | true :: rest => finish rest | [] => []) = _
    rw [hmf, hmap_res]
    try rfl
  obtain ⟨hfail_case, hok_case⟩ := hfin_spec res hres_ok
  by_cases hfail : ∃ t : Fin N,
      (sz t = 3 ∧ ∀ a b : Fin (sz t), nd t a b = true) ∨
      ((4 ≤ sz t ∧ ∀ w u v : Fin (sz t), u ≠ w → v ≠ w →
        Relation.ReflTransGen (fun i j => i ≠ w ∧ j ≠ w ∧ nd t i j = true) u v) ∧
       res t = false :: [])
  · right
    refine ⟨?_, ?_⟩
    · rintro ⟨S, hokS⟩
      obtain ⟨t, ht⟩ := hfail
      obtain ⟨St, hokSt⟩ := (hnode_fwd t.1 t rfl).2.2 ⟨S, hokS⟩
      rcases ht with ⟨h3, hall⟩ | ⟨⟨h4, h2sc⟩, hrf⟩
      · have hfin3 : ∀ (k : ℕ) (B : Fin k → Fin k → Bool) (SB : Fin k → Fin k → ℤ), k = 3 →
            (∀ a b, B a b = true) → ok B SB → ∃ S3 : Fin 3 → Fin 3 → ℤ, ok (fun _ _ => true) S3 := by
          rintro k B SB rfl ha hokB
          have hBeq : B = fun _ _ => true := by funext a b; exact ha a b
          subst hBeq
          exact ⟨SB, hokB⟩
        exact not_pfaffian_K33 (hfin3 (sz t) (nd t) St h3 hall hokSt)
      · rcases hres_brace t h4 h2sc with ⟨_, _, hrt⟩ | ⟨hnopf, _⟩
        · rw [hrf] at hrt; exact Bool.noConfusion (List.cons.inj hrt).1
        · exact hnopf ⟨St, hokSt⟩
    · rw [hcomp_eq]; exact hfail_case hfail
  · left
    obtain ⟨sig, S, hsig_cases, hS_zero, hS_scc, hfin_eq⟩ :=
      hok_case (fun t => ⟨fun h => hfail ⟨t, Or.inl h⟩, fun h => hfail ⟨t, Or.inr h⟩⟩)
    have hsig_ok : ∀ (d : ℕ) (t : Fin N), N - t.1 = d →
        ok (nd t) (sig t) ∧ ∀ i, sig t i i = 1 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro t htd
        obtain ⟨ht_diag, _, _⟩ := hnode_fwd t.1 t rfl
        rcases hsig_cases t with
          ⟨_, hval, hdet, hdg⟩ |
          ⟨⟨h4, h2sc⟩, S0, hS0_valid, hres_eq, hsig_eq⟩ |
          ⟨i1, i2, inX, w, idx1, w1, idx2, w2, hti1, hti2, ⟨hw, hw1, hw2, hcut, hnd1, hnd2⟩,
            hzero_diag, heq1, heq2, hcross⟩
        · exact ⟨⟨hval, hdet⟩, hdg⟩
        · rcases hres_brace t h4 h2sc with ⟨S', hokS', hres'⟩ | ⟨_, hres'⟩
          · rw [hres_eq] at hres'
            have henc : encS S0 = encS S' := (List.cons.inj hres').2
            have hS0_vals : ∀ i j, S0 i j = 0 ∨ S0 i j = 1 ∨ S0 i j = -1 := fun i j => by
              cases h : nd t i j
              · exact Or.inl ((hS0_valid i j).1 h)
              · exact Or.inr ((hS0_valid i j).2 h)
            have hS'_vals : ∀ i j, S' i j = 0 ∨ S' i j = 1 ∨ S' i j = -1 := fun i j => by
              cases h : nd t i j
              · exact Or.inl ((hokS'.1 i j).1 h)
              · exact Or.inr ((hokS'.1 i j).2 h)
            have hS0eq : S0 = S' := encS_inj hS0_vals hS'_vals henc
            rw [hsig_eq, hS0eq]
            exact ok_norm_diag ht_diag hokS'
          · rw [hres_eq] at hres'; exact Bool.noConfusion (List.cons.inj hres').1
        · obtain ⟨hok1, hd1⟩ := ih (N - i1.1) (by omega) i1 rfl
          obtain ⟨hok2, hd2⟩ := ih (N - i2.1) (by omega) i2 rfl
          rw [hnd1] at hok1; rw [hnd2] at hok2
          have hsig_eq : sig t = tcLiftSign (nd t) inX w idx1 w1 idx2 w2 (sig i1) (sig i2) := by
            funext i j
            unfold tcLiftSign
            by_cases hAf : nd t i j = false
            · rw [if_pos hAf]; exact (hzero_diag i j).1 hAf
            · rw [if_neg hAf]
              have hAt : nd t i j = true := by
                cases h : nd t i j
                · exact absurd h hAf
                · rfl
              by_cases hij : i = j
              · rw [if_pos hij]; exact (hzero_diag i j).2 hij
              · rw [if_neg hij]
                split_ifs with hi1 hj1 hj2
                · have h1 := heq1 (idx1.symm ⟨i, hi1⟩) (idx1.symm ⟨j, hj1⟩)
                  simpa [hAt] using h1
                · have hiw : i = w := by
                    rcases hi1 with hiX | rfl
                    · exfalso
                      have hjw : j ≠ w := fun h => hj1 (Or.inr h)
                      have hjF : inX j = false := by
                        cases h : inX j
                        · rfl
                        · exact absurd (Or.inl h) hj1
                      have := hcut i j hiX hjw hjF; rw [hAt] at this; exact Bool.noConfusion this
                    · rfl
                  have hjF : inX j = false := by
                    cases h : inX j
                    · rfl
                    · exact absurd (Or.inl h) hj1
                  have h2 := heq2 w2 (idx2.symm ⟨j, Or.inr hjF⟩)
                  simpa [hw2, ← hiw, hAt] using h2
                · have hiF : inX i = false := by
                    cases h : inX i
                    · rfl
                    · exact absurd (Or.inl h) hi1
                  have h2 := heq2 (idx2.symm ⟨i, Or.inr hiF⟩) (idx2.symm ⟨j, hj2⟩)
                  simpa [hAt] using h2
                · have hiF : inX i = false := by
                    cases h : inX i
                    · rfl
                    · exact absurd (Or.inl h) hi1
                  have hjX : inX j = true := by
                    cases h : inX j
                    · exact absurd (Or.inr h) hj2
                    · rfl
                  have hiw : i ≠ w := fun h => hi1 (Or.inr h)
                  have hjw : j ≠ w := fun h => hj2 (Or.inl h)
                  have h3 := hcross (idx2.symm ⟨i, Or.inr hiF⟩) (idx1.symm ⟨j, Or.inl hjX⟩)
                  simpa [hiw, hjw, hAt] using h3
          rw [hsig_eq]
          exact tcLift_ok ht_diag hw hcut idx1 hw1 idx2 hw2 hok1 hd1 hok2 hd2
    have hS_diag : ∀ i, S i i = 1 := by
      intro i
      obtain ⟨c, a, ha⟩ := hcover i
      rw [← ha, hS_scc c a a]
      exact (hsig_ok (N - (sccId c).1) (sccId c) rfl).2 a
    have hS_valid : validSign A S := by
      intro i j; constructor
      · exact hS_zero i j
      · intro ht
        obtain ⟨c, a, ha⟩ := hcover i
        obtain ⟨u0, hu0⟩ := hscc c
        have hi_scc : Reach A u0 i ∧ Reach A i u0 := (hu0 i).mpr ⟨a, ha⟩
        have hij : Reach A i j ∧ Reach A j i := by
          refine ⟨Relation.ReflTransGen.single ht, ?_⟩
          obtain ⟨e, he, hei⟩ := hcov i j ht
          have hpos : 0 < orderOf e := orderOf_pos e
          have hiter : e^[orderOf e - 1] j = i := by
            have hpow : e^[orderOf e] i = i := by
              rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
            rw [show orderOf e = (orderOf e - 1) + 1 by omega, Function.iterate_succ_apply, hei] at hpow
            exact hpow
          rw [← hiter]; exact reach_of_perm_iter he j (orderOf e - 1)
        have hj_in : j ∈ Set.range (sccEmb c) :=
          (hu0 j).mp ⟨Relation.ReflTransGen.trans hi_scc.1 hij.1,
                      Relation.ReflTransGen.trans hij.2 hi_scc.2⟩
        obtain ⟨b, hb⟩ := hj_in
        rw [← ha, ← hb, hS_scc c a b]
        have hok_c := (hsig_ok (N - (sccId c).1) (sccId c) rfl).1
        have hnd_true : nd (sccId c) a b = true := by
          rw [hsccMat c]; show A (sccEmb c a) (sccEmb c b) = true; rw [ha, hb]; exact ht
        exact (hok_c.1 a b).2 hnd_true
    have hokA : ok A S := by
      apply ok_of_scc_blocks hdiag hS_valid hS_diag
      intro u
      obtain ⟨c, a, ha⟩ := hcover u
      obtain ⟨u0, hu0⟩ := hscc c
      have hu_rel := (hu0 u).mpr ⟨a, ha⟩
      refine ⟨sz (sccId c), sccEmb c, fun v => ?_, ?_⟩
      · rw [← hu0 v]
        exact ⟨fun ⟨h1, h2⟩ => ⟨Relation.ReflTransGen.trans hu_rel.1 h1, Relation.ReflTransGen.trans h2 hu_rel.2⟩,
               fun ⟨h1, h2⟩ => ⟨Relation.ReflTransGen.trans hu_rel.2 h1, Relation.ReflTransGen.trans h2 hu_rel.1⟩⟩
      · have hSeq : (fun x y => S (sccEmb c x) (sccEmb c y)) = sig (sccId c) := by
          funext x y; exact hS_scc c x y
        have hAeq : (fun x y => A (sccEmb c x) (sccEmb c y)) = nd (sccId c) := (hsccMat c).symm
        rw [hSeq, hAeq]
        exact (hsig_ok (N - (sccId c).1) (sccId c) rfl).1
    refine ⟨S, hokA, ?_⟩
    rw [hcomp_eq, hfin_eq]
    rfl

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2
