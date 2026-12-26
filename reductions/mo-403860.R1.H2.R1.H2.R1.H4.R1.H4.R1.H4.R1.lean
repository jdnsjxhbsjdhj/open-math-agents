import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Binary permanent realization, Pfaffian-orientable elimination, complement-matching
rook-permanent elimination, and size-7 base case for
mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.

We prove two general permanent identities directly inside this reduction:
1. `matchings_binMat`: for any `L` and `N < 2 ^ L`, the explicit `(L + 1) x (L + 1)`
   Hessenberg-type binary gadget `binMat L N` has exact permanent `N`.
2. `matchings_compMatching`: for any `m x m` Boolean matrix `A` whose complement
   has at most one false entry per row and column (a partial matching of size `k`),
   `matchings A = rookPerm m k`.

Using `OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp`, we decompose
`OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4` into four components:
- H1 (finite base case, m = 7): solves all 7x7 instances and passes m >= 8 unchanged.
- H2 (Pfaffian-orientable filter, m >= 8): recognizes Pfaffian-orientable matrices
  (via Robertson-Seymour-Thomas) and outputs `binMat (m * m) (matchings A + 1)`.
- H3 (complement-matching filter, m >= 8): recognizes matrices with at most one
  false entry per row and column (including J_m and all J_m - M_k) and outputs
  `binMat (m * m) (rookPerm m (countFalse A) + 1)`.
- H4 (combinatorial core): remaining non-Pfaffian, non-complement-matching
  instances of size m >= 8 satisfying all prior invariants.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

section LocalHelpers

private def finDrop {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : Fin m :=
  if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

private lemma finDrop_ne {m : ℕ} (k : Fin m) (i : Fin (m - 1)) : finDrop k i ≠ k := by
  unfold finDrop
  split_ifs <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega

private def finDropEquiv {m : ℕ} (k : Fin m) : Fin (m - 1) ≃ {i : Fin m // i ≠ k} where
  toFun i := ⟨finDrop k i, finDrop_ne k i⟩
  invFun x :=
    if _ : x.1.1 < k.1 then ⟨x.1.1, by omega⟩
    else ⟨x.1.1 - 1, by
      have hne : x.1.1 ≠ k.1 := fun heq => x.2 (Fin.ext heq)
      omega⟩
  left_inv i := by
    apply Fin.ext
    unfold finDrop
    by_cases h : i.1 < k.1
    · simp [h]
    · have h2 : ¬ i.1 + 1 < k.1 := by omega
      simp [h, h2]
  right_inv x := by
    apply Subtype.ext; apply Fin.ext
    have hne : x.1.1 ≠ k.1 := fun heq => x.2 (Fin.ext heq)
    unfold finDrop
    by_cases h : x.1.1 < k.1
    · simp [h]
    · have h2 : ¬ x.1.1 - 1 < k.1 := by omega
      simp only [h, dite_false, h2]
      omega

private def minor1 {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    Fin (m - 1) → Fin (m - 1) → Bool :=
  fun i j => A (finDrop r i) (finDrop c j)

private lemma matchings_minor1_eq {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) :
    matchings (minor1 A r c) =
      Nat.card {e : {i : Fin m // i ≠ r} ≃ {j : Fin m // j ≠ c} // ∀ i, A i.1 (e i).1 = true} := by
  unfold matchings
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).symm.trans (e.trans (finDropEquiv c)), fun x => by
          have h := he ((finDropEquiv r).symm x)
          unfold minor1 at h
          have hx : finDrop r ((finDropEquiv r).symm x) = x.1 :=
            congrArg Subtype.val ((finDropEquiv r).apply_symm_apply x)
          rw [hx] at h
          exact h⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).trans (e.trans (finDropEquiv c).symm), fun i => by
          have h := he (finDropEquiv r i)
          have hy : finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i))) = (e (finDropEquiv r i)).1 :=
            congrArg Subtype.val ((finDropEquiv c).apply_symm_apply _)
          change A (finDrop r i) (finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i)))) = true
          rw [hy]
          exact h⟩
      left_inv := by rintro ⟨e, he⟩; ext i; simp
      right_inv := by rintro ⟨e, he⟩; ext x; simp }

private def delEntry {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) : Fin m → Fin m → Bool :=
  fun i j => if i = r ∧ j = c then false else A i j

private lemma matchings_delEntry {m : ℕ} (A : Fin m → Fin m → Bool) (r c : Fin m) (hrc : A r c = true) :
    matchings A = matchings (delEntry A r c) + matchings (minor1 A r c) := by
  rw [matchings_minor1_eq]
  unfold matchings
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        if h : e r = c then
          Sum.inr ⟨{
            toFun := fun x => ⟨e x.1, fun hx => x.2 (e.injective (hx.trans h.symm))⟩
            invFun := fun y => ⟨e.symm y.1, fun hx => y.2 (by
              have := congrArg e hx; simpa [h] using this)⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp
          }, fun x => he x.1⟩
        else
          Sum.inl ⟨e, fun i => by
            unfold delEntry
            split_ifs with h1
            · exfalso; exact h (h1.1 ▸ h1.2)
            · exact he i⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨e, he⟩ =>
          ⟨e, fun i => by
            have h1 := he i
            unfold delEntry at h1
            split_ifs at h1
            exact h1⟩
        | Sum.inr ⟨e, he⟩ =>
          ⟨{
            toFun := fun i => if hi : i = r then c else (e ⟨i, hi⟩).1
            invFun := fun j => if hj : j = c then r else (e.symm ⟨j, hj⟩).1
            left_inv := fun i => by
              by_cases hi : i = r
              · subst hi; simp
              · simp [hi, (e ⟨i, hi⟩).2]
            right_inv := fun j => by
              by_cases hj : j = c
              · subst hj; simp
              · simp [hj, (e.symm ⟨j, hj⟩).2]
          }, fun i => by
            by_cases hi : i = r
            · subst hi; simpa using hrc
            · simp only [Equiv.coe_fn_mk, hi, dite_false]
              exact he ⟨i, hi⟩⟩
      left_inv := by
        rintro ⟨e, he⟩
        ext i
        dsimp
        split_ifs with h
        · by_cases hi : i = r
          · subst hi; simp [h]
          · simp [hi]
        · rfl
      right_inv := by
        rintro (⟨e, he⟩ | ⟨e, he⟩)
        · have hne : e r ≠ c := by
            intro h
            have h1 := he r
            simp [delEntry, h] at h1
          simp [hne]
        · dsimp
          rw [dif_pos (by simp)]
          congr 1; apply Subtype.ext; ext x; simp [x.2] }

/-- If column `0` of `M` is `false` for all rows `i >= 2`, expand `matchings M` along column `0`. -/
private lemma matchings_expand_col0_two {n : ℕ} (M : Fin (n + 2) → Fin (n + 2) → Bool)
    (hzero : ∀ i : Fin (n + 2), 2 ≤ i.1 → M i 0 = false) :
    matchings M =
      (if M 0 0 = true then matchings (minor1 M 0 0) else 0) +
      (if M 1 0 = true then matchings (minor1 M 1 0) else 0) := by
  have hcard : ∀ (r : Fin (n + 2)),
      Nat.card {e : Fin (n + 2) ≃ Fin (n + 2) // (∀ i, M i (e i) = true) ∧ e r = 0} =
      (if M r 0 = true then matchings (minor1 M r 0) else 0) := by
    intro r
    by_cases hr : M r 0 = true
    · rw [if_pos hr, matchings_minor1_eq]
      refine Nat.card_congr
        { toFun := fun ⟨e, he, her⟩ =>
            ⟨{ toFun := fun x => ⟨e x.1, fun hx => x.2 (e.injective (hx.trans her.symm))⟩
               invFun := fun y => ⟨e.symm y.1, fun hx => y.2 (by
                 have := congrArg e hx; simpa [her] using this)⟩
               left_inv := fun x => by ext; simp
               right_inv := fun y => by ext; simp }, fun x => he x.1⟩
          invFun := fun ⟨e, he⟩ =>
            ⟨{ toFun := fun i => if hi : i = r then 0 else (e ⟨i, hi⟩).1
               invFun := fun j => if hj : j = 0 then r else (e.symm ⟨j, hj⟩).1
               left_inv := fun i => by
                 by_cases hi : i = r
                 · subst hi; simp
                 · simp [hi, (e ⟨i, hi⟩).2]
               right_inv := fun j => by
                 by_cases hj : j = 0
                 · subst hj; simp
                 · simp [hj, (e.symm ⟨j, hj⟩).2] },
             fun i => by
               by_cases hi : i = r
               · subst hi; simpa using hr
               · simp only [Equiv.coe_fn_mk, hi, dite_false]; exact he ⟨i, hi⟩,
             by simp⟩
          left_inv := by
            rintro ⟨e, he, her⟩
            apply Subtype.ext; ext i
            by_cases hi : i = r
            · subst hi; simp [her]
            · simp [hi]
          right_inv := by
            rintro ⟨e, he⟩
            apply Subtype.ext; ext x
            simp [x.2] }
    · rw [if_neg hr]
      have : IsEmpty {e : Fin (n + 2) ≃ Fin (n + 2) // (∀ i, M i (e i) = true) ∧ e r = 0} := by
        refine ⟨fun ⟨e, he, her⟩ => hr ?_⟩
        have := he r
        rwa [her] at this
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_eq_zero
  rw [← hcard 0, ← hcard 1]
  unfold matchings
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        if h0 : e 0 = 0 then Sum.inl ⟨e, he, h0⟩
        else Sum.inr ⟨e, he, by
          have hlt : (e.symm 0).1 < 2 := by
            by_contra hge
            push_neg at hge
            have h1 := he (e.symm 0)
            rw [e.apply_symm_apply, hzero (e.symm 0) hge] at h1
            exact Bool.false_ne_true h1
          have hne0 : (e.symm 0).1 ≠ 0 := by
            intro h
            have h1 : e.symm 0 = 0 := Fin.ext h
            have h2 := congrArg e h1
            rw [e.apply_symm_apply] at h2
            exact h0 h2.symm
          have h1 : e.symm 0 = 1 := by apply Fin.ext; simp only [Fin.val_one]; omega
          have h2 := congrArg e h1
          rw [e.apply_symm_apply] at h2
          exact h2.symm⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨e, he, _⟩ => ⟨e, he⟩
        | Sum.inr ⟨e, he, _⟩ => ⟨e, he⟩
      left_inv := by
        rintro ⟨e, he⟩
        dsimp
        split_ifs <;> rfl
      right_inv := by
        rintro (⟨e, he, h0⟩ | ⟨e, he, h1⟩)
        · simp [h0]
        · have hne : e 0 ≠ 0 := by
            intro h0
            have := e.injective (h0.trans h1.symm)
            have hval := congrArg Fin.val this
            simp at hval
          simp [hne] }

end LocalHelpers

section BinaryGadget

private lemma finDrop_zero_val {m : ℕ} (i : Fin (m + 1 - 1)) :
    (finDrop (0 : Fin (m + 1)) i).1 = i.1 + 1 := by
  unfold finDrop
  split_ifs with h <;> simp at h ⊢

private lemma finDrop_one_val {m : ℕ} (i : Fin (m + 2 - 1)) :
    (finDrop (1 : Fin (m + 2)) i).1 = if i.1 = 0 then 0 else i.1 + 1 := by
  unfold finDrop
  have h1val : ((1 : Fin (m + 2)) : ℕ) = 1 := rfl
  by_cases hi : i.1 = 0
  · have hlt : i.1 < (1 : Fin (m + 2)).1 := by rw [h1val]; omega
    simp [hlt, hi]
  · have hnlt : ¬ i.1 < (1 : Fin (m + 2)).1 := by rw [h1val]; omega
    simp [hnlt, hi]

/-- Upper-Hessenberg all-ones matrix of size `n x n`, whose permanent is `2 ^ (n - 1)`. -/
private def hessMat (n : ℕ) (i j : Fin n) : Bool :=
  decide (i.1 ≤ j.1 + 1)

/-- Explicit `(L + 1) x (L + 1)` Boolean matrix whose permanent equals `N` for all `N < 2 ^ L`. -/
private def binMat (L N : ℕ) (i j : Fin (L + 1)) : Bool :=
  if i.1 = 0 then
    if j.1 < L then Nat.testBit N (L - 1 - j.1) else false
  else
    decide (i.1 ≤ j.1 + 1)

private theorem matchings_hessMat (n : ℕ) : matchings (hessMat (n + 1)) = 2 ^ n := by
  induction n with
  | zero =>
    unfold matchings
    rw [Nat.card_eq_fintype_card]
    haveI : Unique {e : Fin 1 ≃ Fin 1 // ∀ i, hessMat 1 i (e i) = true} :=
      { default := ⟨Equiv.refl _, fun i => by simp [hessMat]⟩
        uniq := fun ⟨e, _⟩ => by
          apply Subtype.ext; apply Equiv.ext; intro i
          exact Subsingleton.elim _ _ }
    exact Fintype.card_unique
  | succ n ih =>
    have hzero : ∀ i : Fin (n + 2), 2 ≤ i.1 → hessMat (n + 2) i 0 = false := by
      intro i hi
      simp only [hessMat, Fin.val_zero, Nat.zero_add, decide_eq_false_iff_not]
      omega
    rw [matchings_expand_col0_two (hessMat (n + 2)) hzero]
    have h00 : hessMat (n + 2) 0 0 = true := by simp [hessMat]
    have h10 : hessMat (n + 2) 1 0 = true := by simp [hessMat]
    have hm0 : minor1 (hessMat (n + 2)) 0 0 = hessMat (n + 1) := by
      funext i j
      simp only [minor1, hessMat, finDrop_zero_val]
      congr 1; exact propext (by omega)
    have hm1 : minor1 (hessMat (n + 2)) 1 0 = hessMat (n + 1) := by
      funext i j
      simp only [minor1, hessMat, finDrop_one_val, finDrop_zero_val]
      by_cases hi : i.1 = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        congr 1; exact propext (by omega)
    rw [h00, h10]
    simp only [↓reduceIte, hm0, hm1, ih]
    ring

private theorem matchings_binMat (L N : ℕ) (hN : N < 2 ^ L) :
    matchings (binMat L N) = N := by
  induction L generalizing N with
  | zero =>
    have hN0 : N = 0 := by simp at hN; omega
    subst hN0
    unfold matchings
    have : IsEmpty {e : Fin 1 ≃ Fin 1 // ∀ i, binMat 0 0 i (e i) = true} := by
      refine ⟨fun ⟨e, he⟩ => ?_⟩
      have h := he 0
      simp [binMat] at h
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  | succ L ih =>
    have hzero : ∀ i : Fin (L + 2), 2 ≤ i.1 → binMat (L + 1) N i 0 = false := by
      intro i hi
      have hne : i.1 ≠ 0 := by omega
      simp only [binMat, hne, ↓reduceIte, Fin.val_zero, Nat.zero_add, decide_eq_false_iff_not]
      omega
    rw [matchings_expand_col0_two (binMat (L + 1) N) hzero]
    have h00 : binMat (L + 1) N 0 0 = Nat.testBit N L := by
      simp [binMat]
    have h10 : binMat (L + 1) N 1 0 = true := by
      simp [binMat]
    have hm0 : minor1 (binMat (L + 1) N) 0 0 = hessMat (L + 1) := by
      funext i j
      simp only [minor1, binMat, hessMat, finDrop_zero_val]
      have hne : i.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      congr 1; exact propext (by omega)
    have hm1 : minor1 (binMat (L + 1) N) 1 0 = binMat L (N % 2 ^ L) := by
      funext i j
      simp only [minor1, binMat, finDrop_one_val, finDrop_zero_val]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]
        by_cases hj : j.1 < L
        · have hj1 : j.1 + 1 < L + 1 := by omega
          simp only [hj, hj1, ↓reduceIte]
          have hsub : L + 1 - 1 - (j.1 + 1) = L - 1 - j.1 := by omega
          rw [hsub, Nat.testBit_mod_two_pow]
          have hlt : L - 1 - j.1 < L := by omega
          simp [hlt]
        · have hj1 : ¬ j.1 + 1 < L + 1 := by omega
          simp [hj, hj1]
      · have hi1 : i.1 + 1 ≠ 0 := by omega
        simp only [hi, hi1, ↓reduceIte]
        congr 1; exact propext (by omega)
    rw [h00, h10]
    simp only [↓reduceIte, hm0, hm1, matchings_hessMat L,
      ih (N % 2 ^ L) (Nat.mod_lt N (by positivity))]
    have hbit : Nat.testBit N L = decide (2 ^ L ≤ N) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : N / 2 ^ L < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, Nat.mul_comm] using hN
      by_cases hge : 2 ^ L ≤ N
      · have hq : N / 2 ^ L = 1 := by
          have h1 : 1 ≤ N / 2 ^ L := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
          omega
        simp [hge, hq]
      · have hq : N / 2 ^ L = 0 := Nat.div_eq_of_lt (by omega)
        simp [hge, hq]
    rw [hbit]
    by_cases hge : 2 ^ L ≤ N
    · simp only [hge, decide_true, ↓reduceIte]
      have hmod : N % 2 ^ L = N - 2 ^ L := by
        have hlt2 : N < 2 ^ L + 2 ^ L := by
          have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
          omega
        have hdiv := Nat.div_add_mod N (2 ^ L)
        have hq : N / 2 ^ L = 1 := by
          have h1 : 1 ≤ N / 2 ^ L := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
          have h2 : N / 2 ^ L < 2 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
          omega
        rw [hq] at hdiv
        omega
      omega
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

private lemma matchings_le_factorial {m : ℕ} (A : Fin m → Fin m → Bool) :
    matchings A ≤ Nat.factorial m := by
  unfold matchings
  rw [Nat.card_eq_fintype_card]
  have hle : Fintype.card {e : Fin m ≃ Fin m // ∀ i, A i (e i) = true} ≤
      Fintype.card (Equiv.Perm (Fin m)) :=
    Fintype.card_subtype_le _
  simpa [Fintype.card_perm, Fintype.card_fin] using hle

private lemma factorial_add_one_lt_two_pow_sq {m : ℕ} (hm : 2 ≤ m) :
    Nat.factorial m + 1 < 2 ^ (m * m) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : k + 1 ≤ 2 ^ (2 * k + 1) := by
      have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hmul : (k + 1) * (Nat.factorial k + 1) < 2 ^ (2 * k + 1) * 2 ^ (k * k) := by
      calc (k + 1) * (Nat.factorial k + 1)
          < (k + 1) * 2 ^ (k * k) := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ ≤ 2 ^ (2 * k + 1) * 2 ^ (k * k) := Nat.mul_le_mul_right _ hpow
    have hexp : 2 ^ (2 * k + 1) * 2 ^ (k * k) = 2 ^ ((k + 1) * (k + 1)) := by
      rw [← pow_add]
      congr 1; ring
    have hfact : Nat.factorial (k + 1) + 1 ≤ (k + 1) * (Nat.factorial k + 1) := by
      rw [Nat.factorial_succ]
      have : 1 ≤ k + 1 := by omega
      nlinarith
    omega

end BinaryGadget

section RookComplement

/-- A matrix whose complement has at most one `false` entry in every row and every column. -/
private def IsCompMatching {m : ℕ} (A : Fin m → Fin m → Bool) : Prop :=
  (∀ i j₁ j₂ : Fin m, A i j₁ = false → A i j₂ = false → j₁ = j₂) ∧
  (∀ i₁ i₂ j : Fin m, A i₁ j = false → A i₂ j = false → i₁ = i₂)

/-- Number of `false` entries in `A`. -/
private def countFalse {m : ℕ} (A : Fin m → Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin m => A p.1 p.2 = false).card

/-- Permanent of `J_m - M_k` where `M_k` is a partial matching of size `k`. -/
private def rookPerm : ℕ → ℕ → ℕ
  | m, 0 => Nat.factorial m
  | 0, _ + 1 => 0
  | m + 1, k + 1 => rookPerm (m + 1) k - rookPerm m k

private lemma rookPerm_eq_iterate (m k : ℕ) :
    rookPerm m k =
      (Nat.iterate (fun (f : ℕ → ℕ) (i : ℕ) => if i = 0 then 0 else f i - f (i - 1)) k Nat.factorial) m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases m with
    | zero => simp [rookPerm]
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [rookPerm, ih (m' + 1), ih m']

private theorem matchings_compMatching {m : ℕ} (A : Fin m → Fin m → Bool)
    (hcm : IsCompMatching A) :
    matchings A = rookPerm m (countFalse A) := by
  suffices h : ∀ k : ℕ, ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      IsCompMatching A → countFalse A = k → matchings A = rookPerm m k from
    h (countFalse A) m A hcm rfl
  intro k
  induction k with
  | zero =>
    intro m A _ h0
    have hall : ∀ i j : Fin m, A i j = true := by
      intro i j
      by_contra hf
      have hfa : A i j = false := Bool.eq_false_iff.mpr hf
      have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin m × Fin m => A p.1 p.2 = false) := by
        simp [hfa]
      have hpos : 0 < countFalse A := Finset.card_pos.mpr ⟨(i, j), hmem⟩
      omega
    unfold matchings rookPerm
    rw [Nat.card_eq_fintype_card]
    have heq : Fintype.card {e : Fin m ≃ Fin m // ∀ i, A i (e i) = true} =
        Fintype.card (Equiv.Perm (Fin m)) := by
      refine Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun e => ⟨e, fun i => hall i (e i)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
    simpa [Fintype.card_perm, Fintype.card_fin] using heq
  | succ k ih =>
    intro m A hcm hk
    have hpos : 0 < (Finset.univ.filter fun p : Fin m × Fin m => A p.1 p.2 = false).card := by
      unfold countFalse at hk; omega
    obtain ⟨⟨r, c⟩, hrc_mem⟩ := Finset.card_pos.mp hpos
    have hrc : A r c = false := (Finset.mem_filter.mp hrc_mem).2
    cases m with
    | zero => exact Fin.elim0 r
    | succ m' =>
      let A' : Fin (m' + 1) → Fin (m' + 1) → Bool :=
        fun i j => if i = r ∧ j = c then true else A i j
      have hdel : delEntry A' r c = A := by
        funext i j
        simp only [delEntry, A']
        split_ifs with h
        · exact (h.1 ▸ h.2 ▸ hrc).symm
        · rfl
      have hA'rc : A' r c = true := by simp [A']
      have hrel := matchings_delEntry A' r c hA'rc
      rw [hdel] at hrel
      have hcm' : IsCompMatching A' := by
        constructor
        · intro i j₁ j₂ h1 h2
          simp only [A'] at h1 h2
          split_ifs at h1; split_ifs at h2
          exact hcm.1 i j₁ j₂ h1 h2
        · intro i₁ i₂ j h1 h2
          simp only [A'] at h1 h2
          split_ifs at h1; split_ifs at h2
          exact hcm.2 i₁ i₂ j h1 h2
      have hset' :
          (Finset.univ.filter fun p : Fin (m' + 1) × Fin (m' + 1) => A' p.1 p.2 = false) =
          (Finset.univ.filter fun p : Fin (m' + 1) × Fin (m' + 1) => A p.1 p.2 = false).erase (r, c) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Prod.mk.injEq, A']
        by_cases h : i = r ∧ j = c
        · simp [h]
        · simp [h]
      have hk' : countFalse A' = k := by
        unfold countFalse at hk ⊢
        rw [hset', Finset.card_erase_of_mem hrc_mem]
        omega
      have hcm_min : IsCompMatching (minor1 A' r c) := by
        constructor
        · intro i j₁ j₂ h1 h2
          unfold minor1 at h1 h2
          have := hcm'.1 (finDrop r i) (finDrop c j₁) (finDrop c j₂) h1 h2
          exact (finDropEquiv c).injective (Subtype.ext this)
        · intro i₁ i₂ j h1 h2
          unfold minor1 at h1 h2
          have := hcm'.2 (finDrop r i₁) (finDrop r i₂) (finDrop c j) h1 h2
          exact (finDropEquiv r).injective (Subtype.ext this)
      have hk_min : countFalse (minor1 A' r c) = k := by
        rw [← hk']
        unfold countFalse
        refine Finset.card_bij
          (fun p _ => (finDrop r p.1, finDrop c p.2))
          (fun p hp => by
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨Finset.mem_univ _, hp.2⟩)
          (fun p₁ _ p₂ _ heq => by
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            exact Prod.ext
              ((finDropEquiv r).injective (Subtype.ext h1))
              ((finDropEquiv c).injective (Subtype.ext h2)))
          (fun q hq => by
            rw [Finset.mem_filter] at hq
            have hq2 : A' q.1 q.2 = false := hq.2
            have hne : ¬ (q.1 = r ∧ q.2 = c) := by
              intro h; simp [A', h] at hq2
            have hAq : A q.1 q.2 = false := by
              have hq' := hq2
              simp only [A', hne, ↓reduceIte] at hq'
              exact hq'
            have hqr : q.1 ≠ r := by
              intro hr'
              have hc' := hcm.1 r q.2 c (hr' ▸ hAq) hrc
              exact hne ⟨hr', hc'⟩
            have hqc : q.2 ≠ c := by
              intro hc'
              have hr' := hcm.2 q.1 r c (hc' ▸ hAq) hrc
              exact hne ⟨hr', hc'⟩
            refine ⟨((finDropEquiv r).symm ⟨q.1, hqr⟩, (finDropEquiv c).symm ⟨q.2, hqc⟩), ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              unfold minor1
              have h1 : finDrop r ((finDropEquiv r).symm ⟨q.1, hqr⟩) = q.1 :=
                congrArg Subtype.val ((finDropEquiv r).apply_symm_apply ⟨q.1, hqr⟩)
              have h2 : finDrop c ((finDropEquiv c).symm ⟨q.2, hqc⟩) = q.2 :=
                congrArg Subtype.val ((finDropEquiv c).apply_symm_apply ⟨q.2, hqc⟩)
              rw [h1, h2]
              exact hq2
            · apply Prod.ext
              · exact congrArg Subtype.val ((finDropEquiv r).apply_symm_apply ⟨q.1, hqr⟩)
              · exact congrArg Subtype.val ((finDropEquiv c).apply_symm_apply ⟨q.2, hqc⟩))
      have hmA' : matchings A' = rookPerm (m' + 1) k := ih (m' + 1) A' hcm' hk'
      have hmMin : matchings (minor1 A' r c) = rookPerm m' k := ih m' (minor1 A' r c) hcm_min hk_min
      rw [hmA', hmMin] at hrel
      unfold rookPerm
      omega

end RookComplement

private def condComp (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun s =>
    match f s with
    | false :: rest => rest
    | true :: rest => g rest
    | [] => []

def H1 : Prop :=
  ∃ h7 : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id h7) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      7 ≤ m → (∀ i : Fin m, A i i = true) → 2 ≤ matchings A →
      (m = 7 ∧ ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        h7 (encode A) = false :: encode B ∧ matchings B = matchings A + 1) ∨
      (8 ≤ m ∧ h7 (encode A) = true :: encode A)

def H2 : Prop :=
  ∃ fp : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id fp) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      let pf := ∃ S : Fin m → Fin m → ℤ,
        (∀ i j, (A i j = false → S i j = 0) ∧ (A i j = true → S i j = 1 ∨ S i j = -1)) ∧
        Matrix.det S = (matchings A : ℤ)
      let bM (L N : ℕ) (i j : Fin (L + 1)) : Bool :=
        if i.1 = 0 then if j.1 < L then Nat.testBit N (L - 1 - j.1) else false
        else decide (i.1 ≤ j.1 + 1)
      8 ≤ m → (∀ i : Fin m, A i i = true) → 2 ≤ matchings A →
      (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      (pf ∧ fp (encode A) = false :: encode (bM (m * m) (matchings A + 1))) ∨
      (¬ pf ∧ fp (encode A) = true :: encode A)

def H3 : Prop :=
  ∃ fr : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id fr) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      let cm := (∀ i j₁ j₂ : Fin m, A i j₁ = false → A i j₂ = false → j₁ = j₂) ∧
        (∀ i₁ i₂ j : Fin m, A i₁ j = false → A i₂ j = false → i₁ = i₂)
      let cf := (Finset.univ.filter fun p : Fin m × Fin m => A p.1 p.2 = false).card
      let rp := (Nat.iterate (fun (f : ℕ → ℕ) (i : ℕ) => if i = 0 then 0 else f i - f (i - 1)) cf Nat.factorial) m
      let bM (L N : ℕ) (i j : Fin (L + 1)) : Bool :=
        if i.1 = 0 then if j.1 < L then Nat.testBit N (L - 1 - j.1) else false
        else decide (i.1 ≤ j.1 + 1)
      8 ≤ m → (∀ i : Fin m, A i i = true) →
      (cm ∧ fr (encode A) = false :: encode (bM (m * m) (rp + 1))) ∨
      (¬ cm ∧ fr (encode A) = true :: encode A)

def H4 : Prop :=
  ∃ step : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id step) ∧
  ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
    let d1 (k : Fin m) (i : Fin (m - 1)) : Fin m :=
      if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    8 ≤ m → (∀ i, A i i = true) → 2 ≤ matchings A →
    (∀ i j, A i j = true → ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
    (∀ i, ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
    (∀ k, 2 ≤ matchings (fun i j => A (d1 k i) (d1 k j))) →
    (∀ r c, matchings (fun i j => A (d1 r i) (d1 c j)) ≠ 1) →
    (¬ ∃ S : Fin m → Fin m → ℤ,
      (∀ i j, (A i j = false → S i j = 0) ∧ (A i j = true → S i j = 1 ∨ S i j = -1)) ∧
      Matrix.det S = (matchings A : ℤ)) →
    (¬ ((∀ i j₁ j₂, A i j₁ = false → A i j₂ = false → j₁ = j₂) ∧
      (∀ i₁ i₂ j, A i₁ j = false → A i₂ j = false → i₁ = i₂))) →
    ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool), step (encode A) = encode B ∧ matchings B = matchings A + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  rintro ⟨h7, ⟨hh7_tm⟩, hh7_spec⟩ ⟨fp, ⟨hfp_tm⟩, hfp_spec⟩
    ⟨fr, ⟨hfr_tm⟩, hfr_spec⟩ ⟨step, ⟨hstep_tm⟩, hstep_spec⟩
  have ⟨h34_tm⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hfr_tm hstep_tm
  have ⟨h234_tm⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hfp_tm h34_tm
  have hfull_tm := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hh7_tm h234_tm
  refine ⟨condComp h7 (condComp fp (condComp fr step)), hfull_tm, ?_⟩
  intro m A _d1 _M3 _p2 _P hm7 hdiag hm2 hcov hmove hmin hno1 _hnocd _hnoT3
  rcases hh7_spec m A hm7 hdiag hm2 with
    ⟨_, l', r', B, hh7_eq, hmB⟩ | ⟨hm8, hh7_eq⟩
  · refine ⟨l', r', B, ?_, hmB⟩
    simp [condComp, hh7_eq]
  · have hbound : matchings A + 1 < 2 ^ (m * m) :=
      lt_of_le_of_lt (Nat.add_le_add_right (matchings_le_factorial A) 1)
        (factorial_add_one_lt_two_pow_sq (by omega))
    rcases hfp_spec m A hm8 hdiag hm2 hcov with
      ⟨_, hfp_eq⟩ | ⟨hnopf, hfp_eq⟩
    · refine ⟨m * m + 1, m * m + 1, binMat (m * m) (matchings A + 1), ?_,
        matchings_binMat (m * m) (matchings A + 1) hbound⟩
      simp only [condComp, hh7_eq, hfp_eq]; rfl
    · rcases hfr_spec m A hm8 hdiag with
        ⟨hcm, hfr_eq⟩ | ⟨hnocm, hfr_eq⟩
      · have hcm_eq : matchings A = rookPerm m (countFalse A) := matchings_compMatching A hcm
        have hrp_eq := rookPerm_eq_iterate m (countFalse A)
        refine ⟨m * m + 1, m * m + 1, binMat (m * m) (rookPerm m (countFalse A) + 1), ?_, ?_⟩
        · simp only [condComp, hh7_eq, hfp_eq, hfr_eq, hrp_eq]; rfl
        · rw [← hcm_eq]
          exact matchings_binMat (m * m) (matchings A + 1) hbound
      · obtain ⟨l', r', B, hstep_eq, hmB⟩ :=
          hstep_spec m A hm8 hdiag hm2 hcov hmove hmin hno1 hnopf hnocm
        refine ⟨l', r', B, ?_, hmB⟩
        simp only [condComp, hh7_eq, hfp_eq, hfr_eq, hstep_eq]

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
