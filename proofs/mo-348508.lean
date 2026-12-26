import OMAStatements.S_mo_348508

/-!
# Disproof of `mo-348508`

We refute `OMA.S_mo_348508.main` by showing that neither equivalence relation (`Kind.localization`
nor `Kind.automorphism`) satisfies `GivesKTheory.{0} t r` for either tower (`Tower.consecutive`
or `Tower.doubling`):

1. For `Kind.localization`: for any ring `A`, `n`, `k > 0`, and idempotent `e : Idem A n`, the
   complement `1 - (pad e k).1` contains a full diagonal unit in the padded block, so the
   two-sided ideal it generates is the whole matrix ring `Mat A (n + k)`. Hence
   `InvertIdempotent (pad e k).1` is a zero ring (`Subsingleton`), making every element of
   `Stable A t .localization` equal to the zero class. Thus `Stable A t .localization` is a
   `Subsingleton`, and its `GrothendieckGroup` cannot be `Nontrivial`.

2. For `Kind.automorphism`: take the 4-element ring `A = F2 × F2`. The corner-ring cardinality
   `x ↦ Fintype.card { m : Mat A n // e * m = m ∧ m * e = m }` is invariant under ring
   automorphisms of `Mat A n` and under zero-padding `pad e k`, so it descends to a well-defined
   invariant on `Stable A t .automorphism`. The 1×1 idempotents `e₁ = (1, 0)` and `e₂ = (0, 1)`
   are related by the coordinate-swap automorphism, hence have the same stable class; if a
   `BlockSumLaw` existed, then `sumIdem e₁ e₁` and `sumIdem e₁ e₂` would have the same stable
   class, contradicting `16 ≠ 4` for their corner-ring cardinalities.
-/

namespace OMA.P_mo_348508

open OMA.S_mo_348508

/-! ### Part 1: `Kind.localization` collapses `Stable` to a `Subsingleton` -/

private lemma tower_allows_one (t : Tower) : t.Allows 1 := by
  cases t with
  | consecutive => exact Nat.zero_lt_one
  | doubling => exact ⟨0, by norm_num⟩

private lemma pad_entry_right {A : Type} [Ring A] {n k : ℕ} (e : Idem A n)
    (i : Fin k) (j : Fin (n + k)) :
    (pad e k).1 (finSumFinEquiv (Sum.inr i)) j = 0 := by
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks e.1 (0 : Matrix (Fin n) (Fin k) A)
      (0 : Matrix (Fin k) (Fin n) A) (0 : Matrix (Fin k) (Fin k) A))
    (finSumFinEquiv (Sum.inr i)) j = 0
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm j <;> rfl

private lemma single_mul_one_sub_pad {A : Type} [Ring A] {n k : ℕ} (hk : 0 < k) (e : Idem A n) :
    let idx : Fin (n + k) := finSumFinEquiv (Sum.inr ⟨0, hk⟩)
    Matrix.single idx idx (1 : A) * (1 - (pad e k).1) = Matrix.single idx idx (1 : A) := by
  intro idx
  have hpad0 : ∀ j : Fin (n + k), (pad e k).1 idx j = 0 :=
    fun j => pad_entry_right e ⟨0, hk⟩ j
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single idx]
  · by_cases hi : i = idx
    · subst hi
      rw [Matrix.single_apply_same, one_mul, Matrix.sub_apply, hpad0 j, sub_zero,
        Matrix.one_apply]
      by_cases hj : idx = j
      · subst hj; simp
      · simp [hj]
    · have hne : idx ≠ i := Ne.symm hi
      simp [hne]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ idx) h

private lemma twoSidedIdeal_sum_mem {R : Type} [Ring R] {ι : Type} [DecidableEq ι]
    (I : TwoSidedIdeal R) (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) :
    ∑ i ∈ s, f i ∈ I := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact I.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact I.add_mem (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma one_mem_span_one_sub_pad {A : Type} [Ring A] {n k : ℕ} (hk : 0 < k) (e : Idem A n) :
    (1 : Mat A (n + k)) ∈ TwoSidedIdeal.span ({1 - (pad e k).1} : Set (Mat A (n + k))) := by
  let I := TwoSidedIdeal.span ({1 - (pad e k).1} : Set (Mat A (n + k)))
  let idx : Fin (n + k) := finSumFinEquiv (Sum.inr ⟨0, hk⟩)
  have hgen : 1 - (pad e k).1 ∈ I := TwoSidedIdeal.subset_span rfl
  have hidx : Matrix.single idx idx (1 : A) ∈ I := by
    rw [← single_mul_one_sub_pad hk e]
    exact I.mul_mem_left _ _ hgen
  have hdiag : ∀ i : Fin (n + k), Matrix.single i i (1 : A) ∈ I := by
    intro i
    have hmul : Matrix.single i idx (1 : A) * Matrix.single idx idx (1 : A) *
        Matrix.single idx i (1 : A) = Matrix.single i i (1 : A) := by
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, mul_one]
    rw [← hmul]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hidx)
  have hone : (1 : Mat A (n + k)) = ∑ i : Fin (n + k), Matrix.single i i (1 : A) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hsum : (∑ i : Fin (n + k), Matrix.single i i (1 : A)) ∈ I :=
    twoSidedIdeal_sum_mem I Finset.univ (fun i => Matrix.single i i (1 : A)) (fun i _ => hdiag i)
  rwa [← hone] at hsum

private lemma subsingleton_quotient_of_one_mem {R : Type} [Ring R] (I : TwoSidedIdeal R)
    (h1 : (1 : R) ∈ I) : Subsingleton I.ringCon.Quotient := by
  refine ⟨fun x y => ?_⟩
  refine Quotient.inductionOn₂ x y fun a b => ?_
  apply Quotient.sound
  change I.ringCon a b
  rw [TwoSidedIdeal.rel_iff]
  have hmem : (a - b) * 1 ∈ I := I.mul_mem_left _ _ h1
  simpa using hmem

private lemma same_localization_pad_zero {A : Type} [Ring A] {n k : ℕ} (hk : 0 < k)
    (e : Idem A n) : Same .localization (pad e k) (zeroIdem A (n + k)) := by
  have _ : Subsingleton (InvertIdempotent (pad e k).1) :=
    subsingleton_quotient_of_one_mem _ (one_mem_span_one_sub_pad hk e)
  have _ : Subsingleton (InvertIdempotent (zeroIdem A (n + k)).1) := by
    refine subsingleton_quotient_of_one_mem _ ?_
    have hgen : 1 - (zeroIdem A (n + k)).1 ∈
        TwoSidedIdeal.span ({1 - (zeroIdem A (n + k)).1} : Set (Mat A (n + k))) :=
      TwoSidedIdeal.subset_span (Set.mem_singleton _)
    simpa [zeroIdem] using hgen
  exact ⟨{
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => Subsingleton.elim _ _
    map_add' := fun _ _ => Subsingleton.elim _ _
  }⟩

private lemma pad_zeroIdem {A : Type} [Ring A] (n k : ℕ) :
    pad (zeroIdem A n) k = zeroIdem A (n + k) := by
  apply Subtype.ext
  change Matrix.reindexRingEquiv A finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) A) 0 0 0) = 0
  have hfb : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) A)
      (0 : Matrix (Fin n) (Fin k) A) (0 : Matrix (Fin k) (Fin n) A)
      (0 : Matrix (Fin k) (Fin k) A) = 0 := by
    ext i j; cases i <;> cases j <;> rfl
  rw [hfb, map_zero]

private lemma stableClass_zero_consecutive {A : Type} [Ring A] (n : ℕ)
    (hn : Tower.consecutive.Allows n) :
    stableClass .localization hn (zeroIdem A n) =
      stableClass .localization (tower_allows_one .consecutive) (zeroIdem A 1) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      have hm : Tower.consecutive.Allows (k + 1) := Nat.succ_pos k
      have hstep : Step A .consecutive .localization
          (atStage hm (zeroIdem A (k + 1)))
          (atStage hn (pad (zeroIdem A (k + 1)) 1)) :=
        Step.pad hm hn (zeroIdem A (k + 1))
      have hq : stableClass .localization hm (zeroIdem A (k + 1)) =
          stableClass .localization hn (zeroIdem A (k + 2)) := by
        unfold stableClass
        simpa [pad_zeroIdem] using Quot.sound hstep
      exact hq.symm.trans (ih hm)

private lemma stableClass_zero_doubling_pow {A : Type} [Ring A] (a : ℕ) :
    ∀ (n : ℕ), n = 2 ^ a → ∀ (hn : Tower.doubling.Allows n),
      stableClass .localization hn (zeroIdem A n) =
        stableClass .localization (tower_allows_one .doubling) (zeroIdem A 1) := by
  induction a with
  | zero =>
    intro n heq hn
    subst heq
    rfl
  | succ b ih =>
    intro n heq hn
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    have heq' : n = 2 ^ b + 2 ^ b := heq.trans hpow
    subst heq'
    have hb : Tower.doubling.Allows (2 ^ b) := ⟨b, rfl⟩
    have hstep : Step A .doubling .localization
        (atStage hb (zeroIdem A (2 ^ b)))
        (atStage hn (pad (zeroIdem A (2 ^ b)) (2 ^ b))) :=
      Step.pad hb hn (zeroIdem A (2 ^ b))
    have hq : stableClass .localization hb (zeroIdem A (2 ^ b)) =
        stableClass .localization hn (zeroIdem A (2 ^ b + 2 ^ b)) := by
      unfold stableClass
      simpa [pad_zeroIdem] using Quot.sound hstep
    exact hq.symm.trans (ih (2 ^ b) rfl hb)

private lemma subsingleton_stable_localization (A : Type) [Ring A] (t : Tower) :
    Subsingleton (Stable A t .localization) := by
  have hbase : ∀ x : Stable A t .localization,
      x = stableClass .localization (tower_allows_one t) (zeroIdem A 1) := by
    intro x
    induction x using Quot.ind with
    | _ y =>
      rcases y with ⟨⟨n, e⟩, hn⟩
      cases t with
      | consecutive =>
        have hn1 : Tower.consecutive.Allows (n + 1) := Nat.succ_pos n
        have h1 : stableClass .localization hn e =
            stableClass .localization hn1 (pad e 1) :=
          Quot.sound (Step.pad hn hn1 e)
        have h2 : stableClass .localization hn1 (pad e 1) =
            stableClass .localization hn1 (zeroIdem A (n + 1)) :=
          Quot.sound (Step.same hn1 (same_localization_pad_zero Nat.zero_lt_one e))
        exact h1.trans (h2.trans (stableClass_zero_consecutive (n + 1) hn1))
      | doubling =>
        have hn' : Tower.doubling.Allows n := hn
        rcases hn' with ⟨a, ha⟩
        have ha_pos : 0 < n := by rw [ha]; exact Nat.two_pow_pos a
        have hn1 : Tower.doubling.Allows (n + n) := ⟨a + 1, by rw [ha]; ring⟩
        have h1 : stableClass .localization hn e =
            stableClass .localization hn1 (pad e n) :=
          Quot.sound (Step.pad hn hn1 e)
        have h2 : stableClass .localization hn1 (pad e n) =
            stableClass .localization hn1 (zeroIdem A (n + n)) :=
          Quot.sound (Step.same hn1 (same_localization_pad_zero ha_pos e))
        exact h1.trans
          (h2.trans (stableClass_zero_doubling_pow (a + 1) (n + n) (by rw [ha]; ring) hn1))
  exact ⟨fun x y => (hbase x).trans (hbase y).symm⟩

private lemma not_givesKTheory_localization (t : Tower) : ¬ GivesKTheory.{0} t .localization := by
  rintro ⟨_, A, ring, monoid, _, hnt⟩
  let _ : Ring A := ring
  let _ : AddCommMonoid (Stable A t .localization) := monoid
  have _ : Subsingleton (Stable A t .localization) := subsingleton_stable_localization A t
  have _ : Subsingleton (Multiplicative (Stable A t .localization)) :=
    Equiv.subsingleton Multiplicative.toAdd
  have _ : Subsingleton (Algebra.GrothendieckGroup (Multiplicative (Stable A t .localization))) := by
    refine ⟨fun x y => ?_⟩
    refine Localization.induction_on₂ x y fun p q => ?_
    have hp : p = q := Subsingleton.elim p q
    rw [hp]
  exact not_nontrivial _ hnt

/-! ### Part 2: `Kind.automorphism` violates `BlockSumLaw` on `F2 × F2` -/

private inductive F2 : Type
  | zero
  | one
  deriving DecidableEq

private instance : Fintype F2 where
  elems := {F2.zero, F2.one}
  complete := fun x => by cases x <;> simp

private lemma card_F2 : Fintype.card F2 = 2 := by
  decide

private instance : Zero F2 := ⟨F2.zero⟩
private instance : One F2 := ⟨F2.one⟩

private instance : Add F2 where
  add a b := match a, b with
    | .zero, x => x
    | x, .zero => x
    | .one, .one => .zero

private instance : Mul F2 where
  mul a b := match a, b with
    | .one, .one => .one
    | _, _ => .zero

private instance : Neg F2 where
  neg a := a

private instance : CommRing F2 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

private lemma f2_one_mul (a : F2) : F2.one * a = a := by cases a <;> rfl
private lemma f2_mul_one (a : F2) : a * F2.one = a := by cases a <;> rfl
private lemma f2_zero_mul (a : F2) : F2.zero * a = F2.zero := by cases a <;> rfl
private lemma f2_mul_zero (a : F2) : a * F2.zero = F2.zero := by cases a <;> rfl
private lemma f2_zero_add (a : F2) : F2.zero + a = a := by cases a <;> rfl
private lemma f2_add_zero (a : F2) : a + F2.zero = a := by cases a <;> rfl

private abbrev PairRing := F2 × F2

private abbrev Corner {n : ℕ} (e : Mat PairRing n) : Type :=
  { x : Mat PairRing n // e * x = x ∧ x * e = x }

private def cornerCard {n : ℕ} (e : Mat PairRing n) : ℕ :=
  Fintype.card (Corner e)

private lemma cornerCard_eq_of_ringEquiv {n : ℕ} {e f : Mat PairRing n}
    (φ : Mat PairRing n ≃+* Mat PairRing n) (hφ : φ e = f) :
    cornerCard e = cornerCard f := by
  unfold cornerCard
  refine Fintype.card_congr
    { toFun := fun x => ⟨φ x.1, by
        constructor
        · rw [← hφ, ← map_mul, x.2.1]
        · rw [← hφ, ← map_mul, x.2.2]⟩
      invFun := fun y => ⟨φ.symm y.1, by
        have hsymm : φ.symm f = e := by rw [← hφ, RingEquiv.symm_apply_apply]
        constructor
        · rw [← hsymm, ← map_mul, y.2.1]
        · rw [← hsymm, ← map_mul, y.2.2]⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }

private lemma cornerCard_pad {n k : ℕ} (e : Idem PairRing n) :
    cornerCard e.1 = cornerCard (pad e k).1 := by
  unfold cornerCard
  let R := Matrix.reindexRingEquiv PairRing (finSumFinEquiv (m := n) (n := k))
  have hpad : (pad e k).1 = R (Matrix.fromBlocks e.1 0 0 0) := rfl
  refine Fintype.card_congr
    { toFun := fun x => ⟨R (Matrix.fromBlocks x.1 0 0 0), by
        rw [hpad]
        constructor
        · rw [← map_mul, Matrix.fromBlocks_multiply]
          simp [x.2.1]
        · rw [← map_mul, Matrix.fromBlocks_multiply]
          simp [x.2.2]⟩
      invFun := fun y => ⟨(R.symm y.1).toBlocks₁₁, by
        let Y : Mat PairRing (n + k) := y.1
        have hyL : (pad e k).1 * Y = Y := y.2.1
        have hyR : Y * (pad e k).1 = Y := y.2.2
        have hL : Matrix.fromBlocks e.1 (0 : Matrix (Fin n) (Fin k) PairRing)
            (0 : Matrix (Fin k) (Fin n) PairRing) (0 : Matrix (Fin k) (Fin k) PairRing) *
            R.symm Y = R.symm Y := by
          have := congrArg R.symm hyL
          rw [hpad, map_mul, RingEquiv.symm_apply_apply] at this
          exact this
        have hR : R.symm Y *
            Matrix.fromBlocks e.1 (0 : Matrix (Fin n) (Fin k) PairRing)
              (0 : Matrix (Fin k) (Fin n) PairRing) (0 : Matrix (Fin k) (Fin k) PairRing) =
            R.symm Y := by
          have := congrArg R.symm hyR
          rw [hpad, map_mul, RingEquiv.symm_apply_apply] at this
          exact this
        rw [← Matrix.fromBlocks_toBlocks (R.symm Y)] at hL hR
        rw [Matrix.fromBlocks_multiply] at hL hR
        simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero] at hL hR
        exact ⟨(Matrix.fromBlocks_inj.mp hL).1, (Matrix.fromBlocks_inj.mp hR).1⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        rw [RingEquiv.symm_apply_apply]
        ext i j <;> rfl
      right_inv := fun y => by
        apply Subtype.ext
        let Y : Mat PairRing (n + k) := y.1
        have hyL : (pad e k).1 * Y = Y := y.2.1
        have hyR : Y * (pad e k).1 = Y := y.2.2
        have hL : Matrix.fromBlocks e.1 (0 : Matrix (Fin n) (Fin k) PairRing)
            (0 : Matrix (Fin k) (Fin n) PairRing) (0 : Matrix (Fin k) (Fin k) PairRing) *
            R.symm Y = R.symm Y := by
          have := congrArg R.symm hyL
          rw [hpad, map_mul, RingEquiv.symm_apply_apply] at this
          exact this
        have hR : R.symm Y *
            Matrix.fromBlocks e.1 (0 : Matrix (Fin n) (Fin k) PairRing)
              (0 : Matrix (Fin k) (Fin n) PairRing) (0 : Matrix (Fin k) (Fin k) PairRing) =
            R.symm Y := by
          have := congrArg R.symm hyR
          rw [hpad, map_mul, RingEquiv.symm_apply_apply] at this
          exact this
        rw [← Matrix.fromBlocks_toBlocks (R.symm Y)] at hL hR
        rw [Matrix.fromBlocks_multiply] at hL hR
        simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero] at hL hR
        have h12 : (R.symm y.1).toBlocks₁₂ = 0 := (Matrix.fromBlocks_inj.mp hR).2.1.symm
        have h21 : (R.symm y.1).toBlocks₂₁ = 0 := (Matrix.fromBlocks_inj.mp hL).2.2.1.symm
        have h22 : (R.symm y.1).toBlocks₂₂ = 0 := (Matrix.fromBlocks_inj.mp hL).2.2.2.symm
        have hblk : Matrix.fromBlocks (R.symm y.1).toBlocks₁₁ 0 0 0 = R.symm y.1 := by
          rw [← h12, ← h21, ← h22, Matrix.fromBlocks_toBlocks]
        dsimp only
        rw [hblk, RingEquiv.apply_symm_apply] }

private def stableCornerCard (t : Tower) :
    Stable PairRing t .automorphism → ℕ :=
  Quot.lift (fun x => cornerCard x.1.2.1) (by
    intro a b hab
    cases hab with
    | same _ hef =>
      rcases hef with ⟨φ, hφ⟩
      exact cornerCard_eq_of_ringEquiv φ hφ
    | pad _ _ e =>
      exact cornerCard_pad e)

private def eOne : Idem PairRing 1 :=
  ⟨Matrix.of (fun _ _ => (F2.one, F2.zero)), by
    show (Matrix.of (fun _ _ => (F2.one, F2.zero)) : Mat PairRing 1) *
      Matrix.of (fun _ _ => (F2.one, F2.zero)) = Matrix.of (fun _ _ => (F2.one, F2.zero))
    ext i j <;> (fin_cases i; fin_cases j; rfl)⟩

private def eTwo : Idem PairRing 1 :=
  ⟨Matrix.of (fun _ _ => (F2.zero, F2.one)), by
    show (Matrix.of (fun _ _ => (F2.zero, F2.one)) : Mat PairRing 1) *
      Matrix.of (fun _ _ => (F2.zero, F2.one)) = Matrix.of (fun _ _ => (F2.zero, F2.one))
    ext i j <;> (fin_cases i; fin_cases j; rfl)⟩

private def swapMatOne : Mat PairRing 1 ≃+* Mat PairRing 1 where
  toFun M := Matrix.of (fun i j => ((M i j).2, (M i j).1))
  invFun M := Matrix.of (fun i j => ((M i j).2, (M i j).1))
  left_inv M := by ext i j <;> rfl
  right_inv M := by ext i j <;> rfl
  map_mul' M N := by
    ext i j <;> (simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]; rfl)
  map_add' M N := by
    ext i j <;> rfl

private lemma same_aut_eOne_eTwo : Same .automorphism eOne eTwo :=
  ⟨swapMatOne, by ext i j <;> rfl⟩

private lemma sumIdem_eOne_eOne_val :
    (sumIdem eOne eOne).1 = Matrix.of (fun i j : Fin 2 =>
      if i = j then (F2.one, F2.zero) else (F2.zero, F2.zero)) := by
  ext i j <;> (fin_cases i <;> fin_cases j <;> rfl)

private lemma sumIdem_eOne_eTwo_val :
    (sumIdem eOne eTwo).1 = Matrix.of (fun i j : Fin 2 =>
      if i = 0 ∧ j = 0 then (F2.one, F2.zero)
      else if i = 1 ∧ j = 1 then (F2.zero, F2.one)
      else (F2.zero, F2.zero)) := by
  ext i j <;> (fin_cases i <;> fin_cases j <;> rfl)

private lemma cornerCard_eOne_eOne : cornerCard (sumIdem eOne eOne).1 = 16 := by
  unfold cornerCard
  have hcard : Fintype.card (Corner (sumIdem eOne eOne).1) =
      Fintype.card (Fin 2 → Fin 2 → F2) := by
    refine Fintype.card_congr
      { toFun := fun x i j => (x.1 i j).1
        invFun := fun M => ⟨Matrix.of (fun i j => (M i j, F2.zero)), by
          rw [sumIdem_eOne_eOne_val]
          constructor <;>
          · ext i j
            · fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two,
                  f2_one_mul, f2_mul_one, f2_zero_mul, f2_mul_zero, f2_zero_add, f2_add_zero]
            · fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two,
                  f2_zero_mul, f2_mul_zero, f2_zero_add]⟩
        left_inv := fun x => by
          apply Subtype.ext
          let M : Mat PairRing 2 := x.1
          have hL : (sumIdem eOne eOne).1 * M = M := x.2.1
          rw [sumIdem_eOne_eOne_val] at hL
          ext i j
          · rfl
          · have hij := congrArg (fun N : Mat PairRing 2 => (N i j).2) hL
            fin_cases i <;> fin_cases j <;>
              (simp [Matrix.mul_apply, Fin.sum_univ_two, f2_zero_mul, f2_zero_add] at hij;
               exact hij)
        right_inv := fun M => by ext i j; rfl }
  rw [hcard]
  simp [card_F2]

private lemma cornerCard_eOne_eTwo : cornerCard (sumIdem eOne eTwo).1 = 4 := by
  unfold cornerCard
  have hcard : Fintype.card (Corner (sumIdem eOne eTwo).1) = Fintype.card (F2 × F2) := by
    refine Fintype.card_congr
      { toFun := fun x => ((x.1 0 0).1, (x.1 1 1).2)
        invFun := fun p => ⟨Matrix.of (fun i j : Fin 2 =>
            if i = 0 ∧ j = 0 then (p.1, F2.zero)
            else if i = 1 ∧ j = 1 then (F2.zero, p.2)
            else (F2.zero, F2.zero)), by
          rcases p with ⟨a, b⟩
          rw [sumIdem_eOne_eTwo_val]
          constructor <;>
          · ext i j
            · fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two,
                  f2_one_mul, f2_mul_one, f2_zero_mul, f2_mul_zero, f2_zero_add, f2_add_zero]
            · fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two,
                  f2_one_mul, f2_mul_one, f2_zero_mul, f2_mul_zero, f2_zero_add, f2_add_zero]⟩
        left_inv := fun x => by
          apply Subtype.ext
          let M : Mat PairRing 2 := x.1
          have hL : (sumIdem eOne eTwo).1 * M = M := x.2.1
          have hR : M * (sumIdem eOne eTwo).1 = M := x.2.2
          rw [sumIdem_eOne_eTwo_val] at hL hR
          ext i j
          · fin_cases i <;> fin_cases j
            · rfl
            · have h := congrArg (fun N : Mat PairRing 2 => (N 0 1).1) hR
              simp [Matrix.mul_apply, Fin.sum_univ_two, f2_mul_zero, f2_zero_add] at h
              exact h
            · have h := congrArg (fun N : Mat PairRing 2 => (N 1 0).1) hL
              simp [Matrix.mul_apply, Fin.sum_univ_two, f2_zero_mul, f2_zero_add] at h
              exact h
            · have h := congrArg (fun N : Mat PairRing 2 => (N 1 1).1) hL
              simp [Matrix.mul_apply, Fin.sum_univ_two, f2_zero_mul, f2_zero_add] at h
              exact h
          · fin_cases i <;> fin_cases j
            · have h := congrArg (fun N : Mat PairRing 2 => (N 0 0).2) hL
              simp [Matrix.mul_apply, Fin.sum_univ_two, f2_zero_mul, f2_zero_add] at h
              exact h
            · have h := congrArg (fun N : Mat PairRing 2 => (N 0 1).2) hL
              simp [Matrix.mul_apply, Fin.sum_univ_two, f2_zero_mul, f2_zero_add] at h
              exact h
            · have h := congrArg (fun N : Mat PairRing 2 => (N 1 0).2) hR
              simp [Matrix.mul_apply, Fin.sum_univ_two, f2_mul_zero, f2_zero_add] at h
              exact h
            · rfl
        right_inv := fun p => by ext <;> rfl }
  rw [hcard]
  simp [card_F2]

private lemma not_givesKTheory_automorphism (t : Tower) :
    ¬ GivesKTheory.{0} t .automorphism := by
  rintro ⟨hAll, _⟩
  obtain ⟨monoid, hlaw⟩ := hAll PairRing
  have h1 : t.Allows 1 := tower_allows_one t
  have h2 : t.Allows 2 := by
    cases t with
    | consecutive => exact Nat.zero_lt_two
    | doubling => exact ⟨1, by norm_num⟩
  have heq_cls : stableClass .automorphism h1 eOne = stableClass .automorphism h1 eTwo :=
    Quot.sound (Step.same h1 same_aut_eOne_eTwo)
  have hsum : stableClass .automorphism h2 (sumIdem eOne eOne) =
      stableClass .automorphism h2 (sumIdem eOne eTwo) := by
    rw [← hlaw h1 h1 h2 eOne eOne, ← hlaw h1 h1 h2 eOne eTwo, heq_cls]
  have hcard := congrArg (stableCornerCard t) hsum
  change cornerCard (sumIdem eOne eOne).1 = cornerCard (sumIdem eOne eTwo).1 at hcard
  rw [cornerCard_eOne_eOne, cornerCard_eOne_eTwo] at hcard
  omega

private theorem prove_disproof : ¬ (type_of% @OMA.S_mo_348508.main) := by
  rintro ⟨_, _, t, r, hGives⟩
  cases r with
  | automorphism => exact not_givesKTheory_automorphism t hGives
  | localization => exact not_givesKTheory_localization t hGives

end OMA.P_mo_348508

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348508.main) :=
  OMA.P_mo_348508.prove_disproof
