import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1

-- Step mo-403860.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-403860.R1.H2.R1.H2.R1
-- Credit: @ordinarybob

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H1

open Turing StateTransition Finset OMA.S_mo_403860

/-! ### Part 1: Computable permanent and equivalence with `matchings` -/

def countFrom {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ → (Fin n → Bool) → ℕ
  | k, used =>
    if hk : k < n then
      ((List.finRange n).map fun j =>
        if !used j && A ⟨k, hk⟩ j then
          countFrom A (k + 1) (fun x => used x || decide (x = j))
        else 0).sum
    else 1
termination_by k _ => n - k

abbrev PartialMatch {n : ℕ} (A : Fin n → Fin n → Bool) (k : ℕ) (used : Fin n → Bool) : Type :=
  { e : { i : Fin n // k ≤ i.1 } ≃ { j : Fin n // used j = false } //
    ∀ i, A i.1 (e i).1 = true }

lemma partialMatch_heq {n : ℕ} {A : Fin n → Fin n → Bool} {k : ℕ} {used : Fin n → Bool}
    {j₁ j₂ : Fin n} (hj : j₁ = j₂)
    (p₁ : PartialMatch A k (fun x => used x || decide (x = j₁)))
    (p₂ : PartialMatch A k (fun x => used x || decide (x = j₂)))
    (hval : ∀ i, (p₁.1 i).1 = (p₂.1 i).1) : HEq p₁ p₂ := by
  subst hj
  exact heq_of_eq (Subtype.ext (Equiv.ext (fun i => Subtype.ext (hval i))))

def stepEquiv {n : ℕ} (A : Fin n → Fin n → Bool) {k : ℕ} (hk : k < n) (used : Fin n → Bool) :
    PartialMatch A k used ≃
      Σ j : { j : Fin n // used j = false ∧ A ⟨k, hk⟩ j = true },
        PartialMatch A (k + 1) (fun x => used x || decide (x = j.1)) where
  toFun p :=
    let i0 : { i : Fin n // k ≤ i.1 } := ⟨⟨k, hk⟩, le_rfl⟩
    let j0 : { j : Fin n // used j = false } := p.1 i0
    let j : { j : Fin n // used j = false ∧ A ⟨k, hk⟩ j = true } :=
      ⟨j0.1, j0.2, p.2 i0⟩
    let e' : { i : Fin n // k + 1 ≤ i.1 } ≃
        { x : Fin n // (used x || decide (x = j.1)) = false } :=
      { toFun := fun i =>
          let y := p.1 ⟨i.1, by omega⟩
          have hne : y.1 ≠ j.1 := by
            intro heq
            have hy : y = j0 := Subtype.ext heq
            have hi : (⟨i.1, by omega⟩ : { i : Fin n // k ≤ i.1 }) = i0 := p.1.injective hy
            have hval : i.1.1 = k := congrArg (fun z => z.1.1) hi
            omega
          ⟨y.1, by simp [y.2, hne]⟩
        invFun := fun y =>
          have hyu : used y.1 = false := by
            have h := y.2
            cases hu : used y.1 <;> simp_all
          have hyn : y.1 ≠ j.1 := by
            intro heq
            have h := y.2
            simp [heq] at h
          let x := p.1.symm ⟨y.1, hyu⟩
          have hxne : x ≠ i0 := by
            intro heq
            have h1 : p.1 x = j0 := by rw [heq]
            have h2 : p.1 x = ⟨y.1, hyu⟩ := p.1.apply_symm_apply _
            exact hyn (congrArg Subtype.val (h2.symm.trans h1))
          have hxk : x.1.1 ≠ k := by
            intro heq
            exact hxne (Subtype.ext (Fin.ext heq))
          ⟨x.1, by have := x.2; omega⟩
        left_inv := fun i => by
          dsimp only
          apply Subtype.ext
          exact congrArg (fun z : { i : Fin n // k ≤ i.1 } => z.1)
            (p.1.symm_apply_apply ⟨i.1, by omega⟩)
        right_inv := fun y => by
          dsimp only
          apply Subtype.ext
          have hyu : used y.1 = false := by
            have h := y.2
            cases hu : used y.1 <;> simp_all
          exact congrArg (fun z : { x : Fin n // used x = false } => z.1)
            (p.1.apply_symm_apply ⟨y.1, hyu⟩) }
    ⟨j, ⟨e', fun i => p.2 ⟨i.1, by omega⟩⟩⟩
  invFun s :=
    let i0 : { i : Fin n // k ≤ i.1 } := ⟨⟨k, hk⟩, le_rfl⟩
    let p' := s.2
    let e : { i : Fin n // k ≤ i.1 } ≃ { x : Fin n // used x = false } :=
      { toFun := fun i =>
          if h : i.1.1 = k then ⟨s.1.1, s.1.2.1⟩
          else
            let y := p'.1 ⟨i.1, by have := i.2; omega⟩
            have hyu : used y.1 = false := by
              have h2 := y.2
              cases hu : used y.1 <;> simp_all
            ⟨y.1, hyu⟩
        invFun := fun y =>
          if h : y.1 = s.1.1 then i0
          else
            let x := p'.1.symm ⟨y.1, by simp [y.2, h]⟩
            ⟨x.1, by have := x.2; omega⟩
        left_inv := fun i => by
          dsimp only
          split_ifs with h1 h2 h3
          · exact Subtype.ext (Fin.ext h1.symm)
          · exact absurd rfl h2
          · exfalso
            have hy := (p'.1 ⟨i.1, by have := i.2; omega⟩).2
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hy
            exact hy.2 h3
          · apply Subtype.ext
            dsimp only
            exact congrArg (fun z : { i : Fin n // k + 1 ≤ i.1 } => z.1)
              (p'.1.symm_apply_apply ⟨i.1, by have := i.2; omega⟩)
        right_inv := fun y => by
          dsimp only
          split_ifs with h1 h2 h3
          · exact Subtype.ext h1.symm
          · exact absurd rfl h2
          · exfalso
            have hx := (p'.1.symm ⟨y.1, by simp [y.2, h1]⟩).2
            dsimp only at h3
            omega
          · apply Subtype.ext
            dsimp only
            exact congrArg (fun z : { j : Fin n // (used j || decide (j = s.1.1)) = false } => z.1)
              (p'.1.apply_symm_apply ⟨y.1, by simp [y.2, h1]⟩) }
    ⟨e, fun i => by
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs with h
      · have hi : i.1 = ⟨k, hk⟩ := Fin.ext h
        rw [hi]
        exact s.1.2.2
      · exact p'.2 ⟨i.1, by have := i.2; omega⟩⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    by_cases h : i.1.1 = k
    · simp [h]
      have hi : i = ⟨⟨k, hk⟩, le_rfl⟩ := Subtype.ext (Fin.ext h)
      rw [hi]
    · simp [h]
  right_inv s := by
    rcases s with ⟨j, p'⟩
    apply Sigma.ext
    · apply Subtype.ext
      simp
    · refine partialMatch_heq (by simp) _ _ (fun i => ?_)
      have hne : i.1.1 ≠ k := by have := i.2; omega
      simp [hne]

lemma card_partialMatch {n : ℕ} (A : Fin n → Fin n → Bool) :
    ∀ (d k : ℕ) (used : Fin n → Bool),
      k + d = n →
      (Finset.univ.filter (fun j : Fin n => used j = false)).card = d →
      Nat.card (PartialMatch A k used) = countFrom A k used := by
  intro d
  induction d with
  | zero =>
    intro k used hkd hcard
    have hkeq : k = n := by omega
    have hnotlt : ¬ k < n := by omega
    rw [countFrom, dif_neg hnotlt]
    have hemptyL : IsEmpty { i : Fin n // k ≤ i.1 } :=
      ⟨fun i => by have := i.1.2; have := i.2; omega⟩
    have hemptyR : IsEmpty { j : Fin n // used j = false } := by
      refine ⟨fun j => ?_⟩
      have hmem : j.1 ∈ Finset.univ.filter (fun x : Fin n => used x = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty _ hmem
    have : Unique (PartialMatch A k used) :=
      { default := ⟨Equiv.equivOfIsEmpty _ _, fun i => hemptyL.elim i⟩
        uniq := fun p => by
          apply Subtype.ext
          ext i
          exact hemptyL.elim i }
    exact Nat.card_unique
  | succ d ih =>
    intro k used hkd hcard
    classical
    have hk : k < n := by omega
    rw [countFrom, dif_pos hk]
    rw [Nat.card_congr (stepEquiv A hk used)]
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum_eq :
        (∑ j : { j : Fin n // used j = false ∧ A ⟨k, hk⟩ j = true },
          Fintype.card (PartialMatch A (k + 1) (fun x => used x || decide (x = j.1)))) =
        ∑ j : Fin n,
          if !used j && A ⟨k, hk⟩ j then
            countFrom A (k + 1) (fun x => used x || decide (x = j))
          else 0 := by
      have hsub :
          (∑ j : { j : Fin n // used j = false ∧ A ⟨k, hk⟩ j = true },
            Fintype.card (PartialMatch A (k + 1) (fun x => used x || decide (x = j.1)))) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => used j = false ∧ A ⟨k, hk⟩ j = true),
            Fintype.card (PartialMatch A (k + 1) (fun x => used x || decide (x = j))) := by
        exact (Finset.sum_subtype
          (Finset.univ.filter (fun j : Fin n => used j = false ∧ A ⟨k, hk⟩ j = true))
          (fun j => by simp)
          (fun j => Fintype.card (PartialMatch A (k + 1) (fun x => used x || decide (x = j))))).symm
      rw [hsub, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hcond : used j = false ∧ A ⟨k, hk⟩ j = true
      · have hb : (!used j && A ⟨k, hk⟩ j) = true := by simp [hcond.1, hcond.2]
        rw [if_pos hcond, if_pos hb]
        rw [← Nat.card_eq_fintype_card]
        apply ih (k + 1) (fun x => used x || decide (x = j)) (by omega)
        have hfilt : Finset.univ.filter (fun x : Fin n => (used x || decide (x = j)) = false) =
            (Finset.univ.filter (fun x : Fin n => used x = false)).erase j := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hxj : x = j
          · simp [hxj]
          · simp [hxj]
        have hmem : j ∈ Finset.univ.filter (fun x : Fin n => used x = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcond.1⟩
        rw [hfilt, Finset.card_erase_of_mem hmem, hcard]
        omega
      · have hb : (!used j && A ⟨k, hk⟩ j) = false := by
          cases hu : used j <;> cases ha : A ⟨k, hk⟩ j <;> simp_all
        rw [if_neg hcond, hb]
        rfl
    rw [hsum_eq, Fin.sum_univ_def]

lemma matchings_eq_countFrom {n : ℕ} (A : Fin n → Fin n → Bool) :
    matchings A = countFrom A 0 (fun _ => false) := by
  unfold matchings
  have heq : { e : Fin n ≃ Fin n // ∀ i, A i (e i) = true } ≃
      PartialMatch A 0 (fun _ => false) :=
    { toFun := fun p =>
        ⟨⟨fun i => ⟨p.1 i.1, rfl⟩,
          fun j => ⟨p.1.symm j.1, Nat.zero_le _⟩,
          fun i => Subtype.ext (p.1.symm_apply_apply i.1),
          fun j => Subtype.ext (p.1.apply_symm_apply j.1)⟩,
          fun i => p.2 i.1⟩
      invFun := fun p =>
        ⟨⟨fun i => (p.1 ⟨i, Nat.zero_le _⟩).1,
          fun j => (p.1.symm ⟨j, rfl⟩).1,
          fun i => congrArg Subtype.val (p.1.symm_apply_apply ⟨i, Nat.zero_le _⟩),
          fun j => congrArg Subtype.val (p.1.apply_symm_apply ⟨j, rfl⟩)⟩,
          fun i => p.2 ⟨i, Nat.zero_le _⟩⟩
      left_inv := fun p => by apply Subtype.ext; ext i; rfl
      right_inv := fun p => by apply Subtype.ext; ext i; rfl }
  rw [Nat.card_congr heq]
  exact card_partialMatch A n 0 (fun _ => false) (by omega) (by simp)

lemma matchings_le_24 (A : Fin 4 → Fin 4 → Bool) : matchings A ≤ 24 := by
  classical
  unfold matchings
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card { e : Fin 4 ≃ Fin 4 // ∀ i, A i (e i) = true }
      ≤ Fintype.card (Equiv.Perm (Fin 4)) := Fintype.card_subtype_le _
    _ = (4 : ℕ).factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    _ = 24 := by decide

/-! ### Part 2: Explicit 5x5 witness matrices for permanents 0..25 -/

def witnessRows : ℕ → Fin 5 → ℕ
  | 0, ⟨0, _⟩ => 1 | 0, ⟨1, _⟩ => 0 | 0, ⟨2, _⟩ => 16 | 0, ⟨3, _⟩ => 29 | 0, ⟨4, _⟩ => 16
  | 1, ⟨0, _⟩ => 8 | 1, ⟨1, _⟩ => 3 | 1, ⟨2, _⟩ => 24 | 1, ⟨3, _⟩ => 7 | 1, ⟨4, _⟩ => 1
  | 2, ⟨0, _⟩ => 9 | 2, ⟨1, _⟩ => 9 | 2, ⟨2, _⟩ => 18 | 2, ⟨3, _⟩ => 12 | 2, ⟨4, _⟩ => 24
  | 3, ⟨0, _⟩ => 31 | 3, ⟨1, _⟩ => 1 | 3, ⟨2, _⟩ => 17 | 3, ⟨3, _⟩ => 29 | 3, ⟨4, _⟩ => 7
  | 4, ⟨0, _⟩ => 24 | 4, ⟨1, _⟩ => 9 | 4, ⟨2, _⟩ => 22 | 4, ⟨3, _⟩ => 3 | 4, ⟨4, _⟩ => 27
  | 5, ⟨0, _⟩ => 14 | 5, ⟨1, _⟩ => 25 | 5, ⟨2, _⟩ => 6 | 5, ⟨3, _⟩ => 24 | 5, ⟨4, _⟩ => 3
  | 6, ⟨0, _⟩ => 10 | 6, ⟨1, _⟩ => 16 | 6, ⟨2, _⟩ => 13 | 6, ⟨3, _⟩ => 30 | 6, ⟨4, _⟩ => 7
  | 7, ⟨0, _⟩ => 20 | 7, ⟨1, _⟩ => 18 | 7, ⟨2, _⟩ => 19 | 7, ⟨3, _⟩ => 30 | 7, ⟨4, _⟩ => 15
  | 8, ⟨0, _⟩ => 22 | 8, ⟨1, _⟩ => 22 | 8, ⟨2, _⟩ => 26 | 8, ⟨3, _⟩ => 11 | 8, ⟨4, _⟩ => 14
  | 9, ⟨0, _⟩ => 29 | 9, ⟨1, _⟩ => 9 | 9, ⟨2, _⟩ => 14 | 9, ⟨3, _⟩ => 15 | 9, ⟨4, _⟩ => 17
  | 10, ⟨0, _⟩ => 31 | 10, ⟨1, _⟩ => 31 | 10, ⟨2, _⟩ => 19 | 10, ⟨3, _⟩ => 30 | 10, ⟨4, _⟩ => 16
  | 11, ⟨0, _⟩ => 31 | 11, ⟨1, _⟩ => 27 | 11, ⟨2, _⟩ => 9 | 11, ⟨3, _⟩ => 3 | 11, ⟨4, _⟩ => 29
  | 12, ⟨0, _⟩ => 15 | 12, ⟨1, _⟩ => 14 | 12, ⟨2, _⟩ => 9 | 12, ⟨3, _⟩ => 21 | 12, ⟨4, _⟩ => 27
  | 13, ⟨0, _⟩ => 27 | 13, ⟨1, _⟩ => 20 | 13, ⟨2, _⟩ => 11 | 13, ⟨3, _⟩ => 23 | 13, ⟨4, _⟩ => 22
  | 14, ⟨0, _⟩ => 31 | 14, ⟨1, _⟩ => 5 | 14, ⟨2, _⟩ => 14 | 14, ⟨3, _⟩ => 20 | 14, ⟨4, _⟩ => 31
  | 15, ⟨0, _⟩ => 14 | 15, ⟨1, _⟩ => 30 | 15, ⟨2, _⟩ => 31 | 15, ⟨3, _⟩ => 10 | 15, ⟨4, _⟩ => 29
  | 16, ⟨0, _⟩ => 26 | 16, ⟨1, _⟩ => 5 | 16, ⟨2, _⟩ => 29 | 16, ⟨3, _⟩ => 27 | 16, ⟨4, _⟩ => 26
  | 17, ⟨0, _⟩ => 7 | 17, ⟨1, _⟩ => 30 | 17, ⟨2, _⟩ => 23 | 17, ⟨3, _⟩ => 11 | 17, ⟨4, _⟩ => 22
  | 18, ⟨0, _⟩ => 27 | 18, ⟨1, _⟩ => 3 | 18, ⟨2, _⟩ => 28 | 18, ⟨3, _⟩ => 31 | 18, ⟨4, _⟩ => 22
  | 19, ⟨0, _⟩ => 22 | 19, ⟨1, _⟩ => 31 | 19, ⟨2, _⟩ => 29 | 19, ⟨3, _⟩ => 17 | 19, ⟨4, _⟩ => 27
  | 20, ⟨0, _⟩ => 15 | 20, ⟨1, _⟩ => 29 | 20, ⟨2, _⟩ => 15 | 20, ⟨3, _⟩ => 11 | 20, ⟨4, _⟩ => 20
  | 21, ⟨0, _⟩ => 5 | 21, ⟨1, _⟩ => 29 | 21, ⟨2, _⟩ => 30 | 21, ⟨3, _⟩ => 31 | 21, ⟨4, _⟩ => 11
  | 22, ⟨0, _⟩ => 29 | 22, ⟨1, _⟩ => 31 | 22, ⟨2, _⟩ => 29 | 22, ⟨3, _⟩ => 5 | 22, ⟨4, _⟩ => 30
  | 23, ⟨0, _⟩ => 23 | 23, ⟨1, _⟩ => 7 | 23, ⟨2, _⟩ => 26 | 23, ⟨3, _⟩ => 14 | 23, ⟨4, _⟩ => 31
  | 24, ⟨0, _⟩ => 31 | 24, ⟨1, _⟩ => 14 | 24, ⟨2, _⟩ => 14 | 24, ⟨3, _⟩ => 15 | 24, ⟨4, _⟩ => 31
  | 25, ⟨0, _⟩ => 21 | 25, ⟨1, _⟩ => 11 | 25, ⟨2, _⟩ => 22 | 25, ⟨3, _⟩ => 15 | 25, ⟨4, _⟩ => 31
  | _, _ => 0

def witness (N : ℕ) (i j : Fin 5) : Bool :=
  ((witnessRows N i) >>> j.1) % 2 == 1

lemma witness_count_all :
    ∀ N : Fin 26, countFrom (witness N.1) 0 (fun _ => false) = N.1 := by
  decide +kernel

lemma matchings_witness {N : ℕ} (hN : N < 26) : matchings (witness N) = N := by
  rw [matchings_eq_countFrom]
  exact witness_count_all ⟨N, hN⟩

/-! ### Part 3: Constant-time FinTM2 for h4 -/

abbrev Reg : Type := Fin 26 → Option Bool

def initReg : Reg := fun _ => none

def is4x4 (s : Reg) : Bool :=
  (s ⟨0, by decide⟩ == some true) &&
  (s ⟨1, by decide⟩ == some true) &&
  (s ⟨2, by decide⟩ == some true) &&
  (s ⟨3, by decide⟩ == some true) &&
  (s ⟨4, by decide⟩ == some false) &&
  (s ⟨5, by decide⟩ == some true) &&
  (s ⟨6, by decide⟩ == some true) &&
  (s ⟨7, by decide⟩ == some true) &&
  (s ⟨8, by decide⟩ == some true) &&
  (s ⟨9, by decide⟩ == some false) &&
  (s ⟨10, by decide⟩).isSome && (s ⟨11, by decide⟩).isSome &&
  (s ⟨12, by decide⟩).isSome && (s ⟨13, by decide⟩).isSome &&
  (s ⟨14, by decide⟩).isSome && (s ⟨15, by decide⟩).isSome &&
  (s ⟨16, by decide⟩).isSome && (s ⟨17, by decide⟩).isSome &&
  (s ⟨18, by decide⟩).isSome && (s ⟨19, by decide⟩).isSome &&
  (s ⟨20, by decide⟩).isSome && (s ⟨21, by decide⟩).isSome &&
  (s ⟨22, by decide⟩).isSome && (s ⟨23, by decide⟩).isSome &&
  (s ⟨24, by decide⟩).isSome && (s ⟨25, by decide⟩).isSome

def extractMat (s : Reg) : Fin 4 → Fin 4 → Bool :=
  fun i j => (s ⟨10 + 4 * i.1 + j.1, by omega⟩).getD false

def outList (s : Reg) : List Bool :=
  false :: encode (witness (countFrom (extractMat s) 0 (fun _ => false) + 1))

lemma encode_five_length (B : Fin 5 → Fin 5 → Bool) : (encode B).length = 37 := by
  simp [encode, List.ofFn_succ]

lemma outList_length (s : Reg) : (outList s).length = 38 := by
  simp [outList, encode_five_length]

def prefixReg (x : List Bool) (k : ℕ) : Reg :=
  fun i => if i.1 < k then x[i.1]? else none

def h4 (x : List Bool) : List Bool :=
  if is4x4 (prefixReg x 26) then
    outList (prefixReg x 26) ++ x.drop 26
  else
    true :: x

inductive Label : Type
  | read (i : Fin 26)
  | decide
  | emit4 (j : Fin 38)
  | restore (i : Fin 26)
  deriving DecidableEq

def labelEquiv : Label ≃ Fin 26 ⊕ Unit ⊕ Fin 38 ⊕ Fin 26 where
  toFun
    | .read i => Sum.inl i
    | .decide => Sum.inr (Sum.inl ())
    | .emit4 j => Sum.inr (Sum.inr (Sum.inl j))
    | .restore i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl i => .read i
    | Sum.inr (Sum.inl ()) => .decide
    | Sum.inr (Sum.inr (Sum.inl j)) => .emit4 j
    | Sum.inr (Sum.inr (Sum.inr i)) => .restore i
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with i | (u | j | i)
    · rfl
    · cases u; rfl
    · rfl
    · rfl

instance : Fintype Label := Fintype.ofEquiv _ labelEquiv.symm

def prog : Label → TM2.Stmt (fun _ : Unit => Bool) Label Reg
  | .read i =>
      .pop () (fun s ob => Function.update s i ob) <|
        .goto (fun _ => if h : i.1 + 1 < 26 then .read ⟨i.1 + 1, h⟩ else .decide)
  | .decide =>
      .branch is4x4
        (.goto (fun _ => .emit4 ⟨37, by decide⟩))
        (.goto (fun _ => .restore ⟨25, by decide⟩))
  | .emit4 j =>
      .push () (fun s => (outList s).getD j.1 false) <|
        if h : j.1 = 0 then
          .load (fun _ => initReg) <| .halt
        else
          .goto (fun _ => .emit4 ⟨j.1 - 1, by omega⟩)
  | .restore i =>
      let next : TM2.Stmt (fun _ : Unit => Bool) Label Reg :=
        if h : i.1 = 0 then
          .push () (fun _ => true) <| .load (fun _ => initReg) <| .halt
        else
          .goto (fun _ => .restore ⟨i.1 - 1, by omega⟩)
      .branch (fun s => (s i).isSome)
        (.push () (fun s => (s i).getD false) next)
        next

abbrev h4TM : FinTM2 where
  K := Unit
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Label
  main := .read ⟨0, by decide⟩
  ΛFin := inferInstance
  σ := Reg
  initialState := initReg
  σFin := inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog

lemma h4TM_step (l : Label) (v : Reg) (S : Unit → List Bool) :
    h4TM.step ⟨some l, v, S⟩ = some (TM2.stepAux (prog l) v S) := rfl

lemma update_unit (S : Unit → List Bool) (val : List Bool) :
    Function.update S () val = (fun _ : Unit => val) := by
  funext u
  cases u
  simp

def evalsToInTime_one {α : Type*} {step : α → Option α} {a : α} {b : Option α}
    (h : step a = b) : EvalsToInTime step a b 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

def evalsToInTime_step {α : Type*} {step : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (h1 : step a = some b) (h2 : EvalsToInTime step b c m) :
    EvalsToInTime step a c (m + 1) :=
  EvalsToInTime.trans step 1 m a b c (evalsToInTime_one h1) h2

def evalsToInTime_mono {α : Type*} {step : α → Option α} {a : α} {b : Option α} {m n : ℕ}
    (h : EvalsToInTime step a b m) (hmn : m ≤ n) : EvalsToInTime step a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

lemma head?_drop_eq (x : List Bool) (k : ℕ) : (x.drop k).head? = x[k]? := by
  induction x generalizing k with
  | nil => simp
  | cons a xs ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih]

lemma cons_getD_drop (l : List Bool) (k : ℕ) (hk : k < l.length) :
    l.getD k false :: l.drop (k + 1) = l.drop k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      simpa using ih k hk

lemma prefixReg_update (x : List Bool) (k : ℕ) (hk : k < 26) :
    Function.update (prefixReg x k) ⟨k, hk⟩ x[k]? = prefixReg x (k + 1) := by
  funext i
  by_cases h : i = ⟨k, hk⟩
  · subst h
    simp [prefixReg]
  · have hne : i.1 ≠ k := fun heq => h (Fin.ext heq)
    rw [Function.update_of_ne h]
    simp only [prefixReg]
    by_cases hlt : i.1 < k
    · have hlt2 : i.1 < k + 1 := by omega
      simp [hlt, hlt2]
    · have hlt2 : ¬ i.1 < k + 1 := by omega
      simp [hlt, hlt2]

def eval_read (x : List Bool) :
    ∀ (d k : ℕ), k + d = 26 →
      EvalsToInTime h4TM.step
        ⟨if hk : k < 26 then some (.read ⟨k, hk⟩) else some .decide,
          prefixReg x k, fun _ => x.drop k⟩
        (some ⟨some .decide, prefixReg x 26, fun _ => x.drop 26⟩)
        d
  | 0, k, hd => by
      have hkeq : k = 26 := by omega
      subst hkeq
      simpa using EvalsToInTime.refl h4TM.step _
  | d + 1, k, hd => by
      have hk : k < 26 := by omega
      have hstep : h4TM.step
          ⟨if hk' : k < 26 then some (.read ⟨k, hk'⟩) else some .decide,
            prefixReg x k, fun _ => x.drop k⟩ =
          some ⟨if hk1 : k + 1 < 26 then some (.read ⟨k + 1, hk1⟩) else some .decide,
            prefixReg x (k + 1), fun _ => x.drop (k + 1)⟩ := by
        rw [dif_pos hk, h4TM_step]
        simp only [prog, TM2.stepAux, head?_drop_eq, List.tail_drop, update_unit,
          prefixReg_update x k hk]
        by_cases hk1 : k + 1 < 26
        · simp only [dif_pos hk1]; rfl
        · simp only [dif_neg hk1]; rfl
      let hrest := eval_read x d (k + 1) (by omega)
      exact evalsToInTime_step hstep hrest

def eval_emit4 (s : Reg) (stk : List Bool) :
    ∀ (k : ℕ) (hk : k < 38),
      EvalsToInTime h4TM.step
        ⟨some (.emit4 ⟨k, hk⟩), s, fun _ => (outList s).drop (k + 1) ++ stk⟩
        (some (haltList h4TM (outList s ++ stk)))
        (k + 1)
  | 0, hk => by
      have hstep : h4TM.step ⟨some (.emit4 ⟨0, hk⟩), s, fun _ => (outList s).drop 1 ++ stk⟩ =
          some (haltList h4TM (outList s ++ stk)) := by
        rw [h4TM_step]
        simp only [prog, TM2.stepAux, dite_true, update_unit]
        have hlen : 0 < (outList s).length := by rw [outList_length]; decide
        have hcons : (outList s).getD 0 false :: ((outList s).drop 1 ++ stk) = outList s ++ stk := by
          rw [← List.cons_append, cons_getD_drop (outList s) 0 hlen, List.drop_zero]
        rw [hcons]
        rfl
      exact evalsToInTime_one hstep
  | k + 1, hk => by
      have hstep : h4TM.step
          ⟨some (.emit4 ⟨k + 1, hk⟩), s, fun _ => (outList s).drop (k + 2) ++ stk⟩ =
          some ⟨some (.emit4 ⟨k, by omega⟩), s, fun _ => (outList s).drop (k + 1) ++ stk⟩ := by
        rw [h4TM_step]
        have hne : ¬ (k + 1 = 0) := by omega
        simp only [prog, TM2.stepAux, dif_neg hne, update_unit, Nat.add_sub_cancel]
        have hlen : k + 1 < (outList s).length := by rw [outList_length]; omega
        have hcons : (outList s).getD (k + 1) false :: ((outList s).drop (k + 2) ++ stk) =
            (outList s).drop (k + 1) ++ stk := by
          rw [← List.cons_append, cons_getD_drop (outList s) (k + 1) hlen]
        rw [hcons]
        rfl
      let hrest := eval_emit4 s stk k (by omega)
      exact evalsToInTime_step hstep hrest

def eval_restore (x : List Bool) :
    ∀ (k : ℕ) (hk : k < 26),
      EvalsToInTime h4TM.step
        ⟨some (.restore ⟨k, hk⟩), prefixReg x 26, fun _ => x.drop (k + 1)⟩
        (some (haltList h4TM (true :: x)))
        (k + 1)
  | 0, hk => by
      have hstep : h4TM.step
          ⟨some (.restore ⟨0, hk⟩), prefixReg x 26, fun _ => x.drop 1⟩ =
          some (haltList h4TM (true :: x)) := by
        rw [h4TM_step]
        simp only [prog, TM2.stepAux, dite_true, prefixReg, hk, ite_true]
        cases hx : x with
        | nil =>
          simp only [List.getElem?_nil, Option.isSome_none, Bool.cond_false, List.drop_nil,
            update_unit]
          rfl
        | cons a xs =>
          simp only [List.getElem?_cons_zero, Option.isSome_some, Bool.cond_true,
            Option.getD_some, List.drop_succ_cons, List.drop_zero, update_unit]
          rfl
      exact evalsToInTime_one hstep
  | k + 1, hk => by
      have hstep : h4TM.step
          ⟨some (.restore ⟨k + 1, hk⟩), prefixReg x 26, fun _ => x.drop (k + 2)⟩ =
          some ⟨some (.restore ⟨k, by omega⟩), prefixReg x 26, fun _ => x.drop (k + 1)⟩ := by
        rw [h4TM_step]
        have hne : ¬ (k + 1 = 0) := by omega
        simp only [prog, TM2.stepAux, dif_neg hne, prefixReg, hk, ite_true, Nat.add_sub_cancel]
        by_cases hlt : k + 1 < x.length
        · have hget : x[k + 1]? = some x[k + 1] := List.getElem?_eq_getElem hlt
          rw [hget]
          simp only [Option.isSome_some, Bool.cond_true, Option.getD_some, update_unit]
          have hcons : x[k + 1] :: x.drop (k + 2) = x.drop (k + 1) := by
            have hd := cons_getD_drop x (k + 1) hlt
            rw [List.getD_eq_getElem?_getD, hget, Option.getD_some] at hd
            exact hd
          rw [hcons]
          rfl
        · have hget : x[k + 1]? = none := List.getElem?_eq_none (by omega)
          rw [hget]
          simp only [Option.isSome_none, Bool.cond_false]
          have hd1 : x.drop (k + 2) = [] := List.drop_eq_nil_of_le (by omega)
          have hd2 : x.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hd1, hd2]
          rfl
      let hrest := eval_restore x k (by omega)
      exact evalsToInTime_step hstep hrest

noncomputable def h4PolyTime : TM2ComputableInPolyTime id id h4 where
  tm := h4TM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 65
  outputsFun x := by
    have hfin : EvalsToInTime h4TM.step (initList h4TM x) (some (haltList h4TM (h4 x)))
        ((Polynomial.C 65).eval x.length) := by
      have hinit : initList h4TM x =
          ⟨if hk : 0 < 26 then some (.read ⟨0, hk⟩) else some .decide,
            prefixReg x 0, fun _ => x.drop 0⟩ := by
        have h0 : 0 < 26 := by decide
        rw [dif_pos h0]
        refine congr (congrArg (TM2.Cfg.mk (Γ := h4TM.Γ) (Λ := h4TM.Λ) (σ := h4TM.σ)
          (some (Label.read ⟨0, h0⟩))) ?_) ?_
        · funext i
          simp [prefixReg, initReg]
        · funext u
          cases u
          rfl
      let hread := eval_read x 26 0 rfl
      rw [← hinit] at hread
      have hpoly : (Polynomial.C 65).eval x.length = 65 := Polynomial.eval_C
      rw [hpoly]
      by_cases h4flag : is4x4 (prefixReg x 26) = true
      · have hdec : h4TM.step ⟨some .decide, prefixReg x 26, fun _ => x.drop 26⟩ =
            some ⟨some (.emit4 ⟨37, by decide⟩), prefixReg x 26,
              fun _ => (outList (prefixReg x 26)).drop 38 ++ x.drop 26⟩ := by
          rw [h4TM_step]
          simp only [prog, TM2.stepAux, h4flag, Bool.cond_true]
          have hdrop38 : (outList (prefixReg x 26)).drop 38 = [] :=
            List.drop_eq_nil_of_le (by rw [outList_length])
          rw [hdrop38, List.nil_append]
          rfl
        let hemit := eval_emit4 (prefixReg x 26) (x.drop 26) 37 (by decide)
        let hstep2 := evalsToInTime_step hdec hemit
        let hall := EvalsToInTime.trans h4TM.step 26 (37 + 1 + 1) _ _ _ hread hstep2
        have hh4 : h4 x = outList (prefixReg x 26) ++ x.drop 26 := by simp [h4, h4flag]
        rw [hh4]
        exact evalsToInTime_mono hall (by omega)
      · have h4false : is4x4 (prefixReg x 26) = false := by
          cases hb : is4x4 (prefixReg x 26) <;> simp_all
        have hdec : h4TM.step ⟨some .decide, prefixReg x 26, fun _ => x.drop 26⟩ =
            some ⟨some (.restore ⟨25, by decide⟩), prefixReg x 26, fun _ => x.drop 26⟩ := by
          rw [h4TM_step]
          simp only [prog, TM2.stepAux, h4false, Bool.cond_false]
          rfl
        let hrest := eval_restore x 25 (by decide)
        let hstep2 := evalsToInTime_step hdec hrest
        let hall := EvalsToInTime.trans h4TM.step 26 (25 + 1 + 1) _ _ _ hread hstep2
        have hh4 : h4 x = true :: x := by simp [h4, h4false]
        rw [hh4]
        exact evalsToInTime_mono hall (by omega)
    have hm1 : List.map (Equiv.refl Bool).invFun x = x := List.map_id x
    have hm2 : List.map (Equiv.refl Bool).invFun (h4 x) = h4 x := List.map_id _
    have h1 : initList h4TM (List.map (Equiv.refl Bool).invFun x) = initList h4TM x :=
      congrArg (initList h4TM) hm1
    have h2 : haltList h4TM (List.map (Equiv.refl Bool).invFun (h4 x)) = haltList h4TM (h4 x) :=
      congrArg (haltList h4TM) hm2
    exact cast (by
      show EvalsToInTime h4TM.step (initList h4TM x) (some (haltList h4TM (h4 x)))
          ((Polynomial.C 65).eval x.length) = _
      rw [← h1, ← h2]
      rfl) hfin

/-! ### Part 4: Specification on `encode A` -/

lemma encode_four_eq (A : Fin 4 → Fin 4 → Bool) :
    encode A =
      [true, true, true, true, false, true, true, true, true, false,
       A 0 0, A 0 1, A 0 2, A 0 3,
       A 1 0, A 1 1, A 1 2, A 1 3,
       A 2 0, A 2 1, A 2 2, A 2 3,
       A 3 0, A 3 1, A 3 2, A 3 3] := by
  simp [encode, List.ofFn_succ]

lemma is4x4_encode_four (A : Fin 4 → Fin 4 → Bool) :
    is4x4 (prefixReg (encode A) 26) = true := by
  rw [encode_four_eq]
  simp [is4x4, prefixReg]

lemma extractMat_encode_four (A : Fin 4 → Fin 4 → Bool) :
    extractMat (prefixReg (encode A) 26) = A := by
  funext i j
  rw [encode_four_eq]
  fin_cases i <;> fin_cases j <;> rfl

lemma is4x4_encode_ge_five {m : ℕ} (hm : 5 ≤ m) (A : Fin m → Fin m → Bool) :
    is4x4 (prefixReg (encode A) 26) = false := by
  have hrep : ∃ rest, encode A = true :: true :: true :: true :: true :: rest := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨List.replicate k true ++ [false] ++ List.replicate (5 + k) true ++ [false] ++
      (List.ofFn fun i : Fin (5 + k) => List.ofFn (A i)).flatten, ?_⟩
    unfold encode
    have hr : List.replicate (5 + k) true =
        true :: true :: true :: true :: true :: List.replicate k true := by
      rw [List.replicate_add]
      rfl
    rw [hr]
    simp [List.append_assoc]
  obtain ⟨rest, hrest⟩ := hrep
  rw [hrest]
  simp [is4x4, prefixReg]

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1.H1 := by
  refine ⟨OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.h4,
    ⟨OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.h4PolyTime⟩, ?_⟩
  intro m A hm4 _ _
  by_cases hm : m = 4
  · subst hm
    left
    refine ⟨rfl, 5, 5,
      OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.witness (OMA.S_mo_403860.matchings A + 1), ?_, ?_⟩
    · simp only [OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.h4,
        OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.is4x4_encode_four, ite_true,
        OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.outList,
        OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.extractMat_encode_four,
        ← OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.matchings_eq_countFrom]
      have hdrop : (OMA.S_mo_403860.encode A).drop 26 = [] := by
        rw [OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.encode_four_eq]
        rfl
      rw [hdrop, List.append_nil]
    · have hle := OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.matchings_le_24 A
      exact OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.matchings_witness (by omega)
  · right
    have hm5 : 5 ≤ m := by omega
    refine ⟨hm5, ?_⟩
    simp [OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.h4,
      OMA.P_mo_403860_R1_H2_R1_H2_R1_H1.is4x4_encode_ge_five hm5 A]
