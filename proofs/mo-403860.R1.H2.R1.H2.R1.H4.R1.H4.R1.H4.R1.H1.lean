import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_403860

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1

section BinMat7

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
    apply Fin.ext; unfold finDrop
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
      simp only [h, dite_false, h2]; omega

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
          rw [hx] at h; exact h⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨(finDropEquiv r).trans (e.trans (finDropEquiv c).symm), fun i => by
          have h := he (finDropEquiv r i)
          have hy : finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i))) = (e (finDropEquiv r i)).1 :=
            congrArg Subtype.val ((finDropEquiv c).apply_symm_apply _)
          change A (finDrop r i) (finDrop c ((finDropEquiv c).symm (e (finDropEquiv r i)))) = true
          rw [hy]; exact h⟩
      left_inv := by rintro ⟨e, he⟩; ext i; simp
      right_inv := by rintro ⟨e, he⟩; ext x; simp }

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
            rintro ⟨e, he, her⟩; apply Subtype.ext; ext i
            by_cases hi : i = r
            · subst hi; simp [her]
            · simp [hi]
          right_inv := by rintro ⟨e, he⟩; apply Subtype.ext; ext x; simp [x.2] }
    · rw [if_neg hr]
      have : IsEmpty {e : Fin (n + 2) ≃ Fin (n + 2) // (∀ i, M i (e i) = true) ∧ e r = 0} := by
        refine ⟨fun ⟨e, he, her⟩ => hr ?_⟩
        have := he r; rwa [her] at this
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
  rw [← hcard 0, ← hcard 1]; unfold matchings; rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        if h0 : e 0 = 0 then Sum.inl ⟨e, he, h0⟩
        else Sum.inr ⟨e, he, by
          have hlt : (e.symm 0).1 < 2 := by
            by_contra hge; push_neg at hge
            have h1 := he (e.symm 0)
            rw [e.apply_symm_apply, hzero (e.symm 0) hge] at h1
            exact Bool.false_ne_true h1
          have hne0 : (e.symm 0).1 ≠ 0 := by
            intro h
            have h2 := congrArg e (Fin.ext h : e.symm 0 = 0)
            rw [e.apply_symm_apply] at h2; exact h0 h2.symm
          have h1 : e.symm 0 = 1 := by apply Fin.ext; simp only [Fin.val_one]; omega
          have h2 := congrArg e h1
          rw [e.apply_symm_apply] at h2; exact h2.symm⟩
      invFun := fun s => match s with
        | Sum.inl ⟨e, he, _⟩ => ⟨e, he⟩
        | Sum.inr ⟨e, he, _⟩ => ⟨e, he⟩
      left_inv := by rintro ⟨e, he⟩; dsimp; split_ifs <;> rfl
      right_inv := by
        rintro (⟨e, he, h0⟩ | ⟨e, he, h1⟩)
        · simp [h0]
        · have hne : e 0 ≠ 0 := by
            intro h0
            have := congrArg Fin.val (e.injective (h0.trans h1.symm))
            simp at this
          simp [hne] }

private lemma finDrop_zero_val {m : ℕ} (i : Fin (m + 1 - 1)) :
    (finDrop (0 : Fin (m + 1)) i).1 = i.1 + 1 := by
  unfold finDrop; split_ifs with h <;> simp at h ⊢

private lemma finDrop_one_val {m : ℕ} (i : Fin (m + 2 - 1)) :
    (finDrop (1 : Fin (m + 2)) i).1 = if i.1 = 0 then 0 else i.1 + 1 := by
  unfold finDrop
  have h1val : ((1 : Fin (m + 2)) : ℕ) = 1 := rfl
  by_cases hi : i.1 = 0
  · have hlt : i.1 < (1 : Fin (m + 2)).1 := by rw [h1val]; omega
    simp [hlt, hi]
  · have hnlt : ¬ i.1 < (1 : Fin (m + 2)).1 := by rw [h1val]; omega
    simp [hnlt, hi]

private def hessMat (n : ℕ) (i j : Fin n) : Bool := decide (i.1 ≤ j.1 + 1)

private def binMat (L N : ℕ) (i j : Fin (L + 1)) : Bool :=
  if i.1 = 0 then
    if j.1 < L then Nat.testBit N (L - 1 - j.1) else false
  else
    decide (i.1 ≤ j.1 + 1)

private lemma matchings_hessMat (n : ℕ) : matchings (hessMat (n + 1)) = 2 ^ n := by
  induction n with
  | zero =>
    unfold matchings; rw [Nat.card_eq_fintype_card]
    have : Unique {e : Fin 1 ≃ Fin 1 // ∀ i, hessMat 1 i (e i) = true} :=
      { default := ⟨Equiv.refl _, fun i => by simp [hessMat]⟩
        uniq := fun ⟨e, _⟩ => by apply Subtype.ext; apply Equiv.ext; intro i; exact Subsingleton.elim _ _ }
    exact Fintype.card_unique
  | succ n ih =>
    have hzero : ∀ i : Fin (n + 2), 2 ≤ i.1 → hessMat (n + 2) i 0 = false := by
      intro i hi; simp only [hessMat, Fin.val_zero, Nat.zero_add, decide_eq_false_iff_not]; omega
    rw [matchings_expand_col0_two (hessMat (n + 2)) hzero]
    have h00 : hessMat (n + 2) 0 0 = true := by simp [hessMat]
    have h10 : hessMat (n + 2) 1 0 = true := by simp [hessMat]
    have hm0 : minor1 (hessMat (n + 2)) 0 0 = hessMat (n + 1) := by
      funext i j; simp only [minor1, hessMat, finDrop_zero_val]
      congr 1; exact propext (by omega)
    have hm1 : minor1 (hessMat (n + 2)) 1 0 = hessMat (n + 1) := by
      funext i j
      simp only [minor1, hessMat, finDrop_one_val, finDrop_zero_val]
      by_cases hi : i.1 = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte]; congr 1; exact propext (by omega)
    rw [h00, h10]; simp only [↓reduceIte, hm0, hm1, ih]; ring

private lemma matchings_binMat (L N : ℕ) (hN : N < 2 ^ L) : matchings (binMat L N) = N := by
  induction L generalizing N with
  | zero =>
    have hN0 : N = 0 := by simp at hN; omega
    subst hN0; unfold matchings
    have : IsEmpty {e : Fin 1 ≃ Fin 1 // ∀ i, binMat 0 0 i (e i) = true} :=
      ⟨fun ⟨e, he⟩ => by have h := he 0; simp [binMat] at h⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
  | succ L ih =>
    have hzero : ∀ i : Fin (L + 2), 2 ≤ i.1 → binMat (L + 1) N i 0 = false := by
      intro i hi; have hne : i.1 ≠ 0 := by omega
      simp only [binMat, hne, ↓reduceIte, Fin.val_zero, Nat.zero_add, decide_eq_false_iff_not]; omega
    rw [matchings_expand_col0_two (binMat (L + 1) N) hzero]
    have h00 : binMat (L + 1) N 0 0 = Nat.testBit N L := by simp [binMat]
    have h10 : binMat (L + 1) N 1 0 = true := by simp [binMat]
    have hm0 : minor1 (binMat (L + 1) N) 0 0 = hessMat (L + 1) := by
      funext i j; simp only [minor1, binMat, hessMat, finDrop_zero_val]
      have hne : i.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]; congr 1; exact propext (by omega)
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
        simp only [hi, hi1, ↓reduceIte]; congr 1; exact propext (by omega)
    rw [h00, h10]; simp only [↓reduceIte, hm0, hm1, matchings_hessMat L,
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
      have hdiv := Nat.div_add_mod N (2 ^ L)
      have hq : N / 2 ^ L = 1 := by
        have h1 : 1 ≤ N / 2 ^ L := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
        have h2 : N / 2 ^ L < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          simpa [pow_succ, Nat.mul_comm] using hN
        omega
      rw [hq] at hdiv; omega
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

end BinMat7

section TM2Machine

private abbrev St := Fin 66 → Option Bool
private abbrev Prog := Turing.TM2.Stmt (fun _ : Unit => Bool) Unit St

private def initSt : St := fun _ => none

private def popRange : ℕ → ℕ → Prog → Prog
  | _, 0, cont => cont
  | start, n + 1, cont =>
    Turing.TM2.Stmt.pop ()
      (fun v ob => fun j => if j.1 = start then ob else v j)
      (popRange (start + 1) n cont)

private lemma stepAux_popRange (start n : ℕ) (cont : Prog) (v : St) (S : Unit → List Bool) :
    Turing.TM2.stepAux (popRange start n cont) v S =
      Turing.TM2.stepAux cont
        (fun j => if start ≤ j.1 ∧ j.1 < start + n then (S ())[j.1 - start]? else v j)
        (fun _ => (S ()).drop n) := by
  induction n generalizing start v S with
  | zero =>
    simp only [popRange, Nat.add_zero, List.drop_zero]
    have hfun : (fun j : Fin 66 => if start ≤ j.1 ∧ j.1 < start then (S ())[j.1 - start]? else v j) = v := by
      funext j; simp only [ite_eq_right_iff]; intro h; omega
    have hS : (fun _ : Unit => S ()) = S := by funext u; cases u; rfl
    rw [hfun, hS]
  | succ n ih =>
    simp only [popRange, Turing.TM2.stepAux]
    rw [ih]
    congr 1
    · funext j
      simp only [Function.update_self]
      by_cases h1 : start + 1 ≤ j.1 ∧ j.1 < start + 1 + n
      · have h2 : start ≤ j.1 ∧ j.1 < start + (n + 1) := by omega
        simp only [h1, h2, ↓reduceIte]
        have hidx : j.1 - start = (j.1 - (start + 1)) + 1 := by omega
        rw [hidx]
        cases hS : S () with
        | nil => simp
        | cons a tl => simp
      · by_cases h0 : j.1 = start
        · have h2 : start ≤ j.1 ∧ j.1 < start + (n + 1) := by omega
          simp only [h1, h0, h2, ↓reduceIte, Nat.sub_self]
          cases hS : S () with
          | nil => simp
          | cons a tl => simp
        · have h2 : ¬ (start ≤ j.1 ∧ j.1 < start + (n + 1)) := by omega
          rw [if_neg h1, if_neg h0, if_neg h2]
    · funext u; cases u
      simp only [Function.update_self]
      cases hS : S () <;> simp

private def restoreDown : ℕ → Prog → Prog
  | 0, cont => cont
  | n + 1, cont =>
    if h : n < 66 then
      Turing.TM2.Stmt.branch
        (fun v => (v ⟨n, h⟩).isSome)
        (Turing.TM2.Stmt.push () (fun v => (v ⟨n, h⟩).getD false) (restoreDown n cont))
        (restoreDown n cont)
    else
      restoreDown n cont

private lemma stepAux_restoreDown (n : ℕ) (hn : n ≤ 66) (cont : Prog) (L : List Bool) (v : St)
    (hv : ∀ j : Fin 66, j.1 < n → v j = L[j.1]?) :
    Turing.TM2.stepAux (restoreDown n cont) v (fun _ => L.drop n) =
      Turing.TM2.stepAux cont v (fun _ => L) := by
  induction n with
  | zero =>
    simp [restoreDown]
  | succ n ih =>
    have hlt : n < 66 := by omega
    simp only [restoreDown, hlt, dite_true, Turing.TM2.stepAux]
    have hvn : v ⟨n, hlt⟩ = L[n]? := hv ⟨n, hlt⟩ (by dsimp; omega)
    have hv' : ∀ j : Fin 66, j.1 < n → v j = L[j.1]? := fun j hj => hv j (by omega)
    cases hget : L[n]? with
    | none =>
      rw [hvn, hget]
      simp only [Option.isSome_none, Bool.cond_false]
      have hlen : L.length ≤ n := by
        by_contra h
        push_neg at h
        have := List.getElem?_eq_getElem h
        rw [hget] at this
        cases this
      have hdrop : L.drop (n + 1) = L.drop n := by
        rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le hlen]
      rw [hdrop]
      exact ih (by omega) hv'
    | some b =>
      rw [hvn, hget]
      simp only [Option.isSome_some, Bool.cond_true, Turing.TM2.stepAux, Option.getD_some]
      have hltL : n < L.length := by
        by_contra h
        push_neg at h
        rw [List.getElem?_eq_none h] at hget
        cases hget
      have hb : L[n] = b := by
        have := List.getElem?_eq_getElem hltL
        rw [hget] at this
        exact Option.some.inj this.symm
      have hupd : Function.update (fun _ : Unit => L.drop (n + 1)) () (b :: L.drop (n + 1)) =
          (fun _ : Unit => L.drop n) := by
        funext u; cases u
        simp only [Function.update_self]
        rw [← hb, List.cons_getElem_drop_succ]
      rw [hupd]
      exact ih (by omega) hv'

private def pushBits (f : St → List Bool) : ℕ → Prog → Prog
  | 0, cont => cont
  | n + 1, cont =>
    Turing.TM2.Stmt.push () (fun v => (f v).getD n false) (pushBits f n cont)

private lemma stepAux_pushBits (f : St → List Bool) (n : ℕ) (cont : Prog) (v : St)
    (hn : n ≤ (f v).length) :
    Turing.TM2.stepAux (pushBits f n cont) v (fun _ => (f v).drop n) =
      Turing.TM2.stepAux cont v (fun _ => f v) := by
  induction n with
  | zero => simp [pushBits]
  | succ n ih =>
    simp only [pushBits, Turing.TM2.stepAux]
    have hlt : n < (f v).length := by omega
    have hget : (f v).getD n false = (f v)[n] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have hupd : Function.update (fun _ : Unit => (f v).drop (n + 1)) () ((f v).getD n false :: (f v).drop (n + 1)) =
        (fun _ : Unit => (f v).drop n) := by
      funext u; cases u
      simp only [Function.update_self, hget, List.cons_getElem_drop_succ]
    rw [hupd]
    exact ih (by omega)

private def isLen65 (v : St) : Bool :=
  (v (64 : Fin 66)).isSome && !(v (65 : Fin 66)).isSome

private def decode7 (v : St) : Fin 7 → Fin 7 → Bool :=
  fun i j => (v ⟨16 + 7 * i.1 + j.1, by omega⟩).getD false

private noncomputable def out7 (v : St) : List Bool :=
  false :: encode (binMat 13 (matchings (decode7 v) + 1))

private lemma length_encode {l r : ℕ} (A : Fin l → Fin r → Bool) :
    (encode A).length = l + 1 + r + 1 + l * r := by
  unfold encode
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    List.length_flatten, List.map_ofFn, List.length_ofFn]
  have hsum : (List.ofFn (fun _ : Fin l => r)).sum = l * r := by
    rw [List.ofFn_const, List.sum_replicate, smul_eq_mul]
  simpa [Function.comp_def, List.length_ofFn] using congrArg (l + 1 + r + 1 + ·) hsum

private lemma length_out7 (v : St) : (out7 v).length = 227 := by
  unfold out7
  rw [List.length_cons, length_encode]

private noncomputable def prog : Prog :=
  popRange 0 66
    (Turing.TM2.Stmt.branch isLen65
      (pushBits out7 227 (Turing.TM2.Stmt.load (fun _ => initSt) Turing.TM2.Stmt.halt))
      (restoreDown 66
        (Turing.TM2.Stmt.push () (fun _ => true)
          (Turing.TM2.Stmt.load (fun _ => initSt) Turing.TM2.Stmt.halt))))

private noncomputable def tm7 : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := St
  initialState := initSt
  m _ := prog

private noncomputable def h7Fun (s : List Bool) : List Bool :=
  (Turing.TM2.stepAux prog initSt (fun _ => s)).stk ()

private lemma stepAux_prog_eq (s : List Bool) :
    Turing.TM2.stepAux prog initSt (fun _ => s) =
      ⟨none, initSt, fun _ => h7Fun s⟩ := by
  unfold h7Fun
  unfold prog
  rw [stepAux_popRange]
  simp only [Turing.TM2.stepAux]
  set v : St := fun j => if 0 ≤ j.1 ∧ j.1 < 0 + 66 then s[j.1 - 0]? else initSt j
  by_cases h65 : isLen65 v = true
  · simp only [h65, Bool.cond_true]
    have hv65 : v (65 : Fin 66) = none := by
      unfold isLen65 at h65
      cases h : v (65 : Fin 66)
      · rfl
      · simp [h] at h65
    have hlen : s.length ≤ 65 := by
      by_contra h
      push_neg at h
      have hs : s[65]? = some s[65] := List.getElem?_eq_getElem h
      have hv : v (65 : Fin 66) = s[65]? := by simp [v]
      rw [hv, hs] at hv65
      cases hv65
    have hdrop : s.drop 66 = [] := List.drop_eq_nil_of_le (by omega)
    have hdropOut : (out7 v).drop 227 = [] := List.drop_eq_nil_of_le (by rw [length_out7])
    rw [hdrop, ← hdropOut, stepAux_pushBits out7 227 _ v (by rw [length_out7])]
    simp [Turing.TM2.stepAux]
  · simp only [h65, Bool.cond_false]
    have hv : ∀ j : Fin 66, j.1 < 66 → v j = s[j.1]? := by
      intro j _; simp [v]
    rw [stepAux_restoreDown 66 (le_refl 66) _ s v hv]
    simp [Turing.TM2.stepAux]
    funext u; cases u; rfl

private lemma step_tm7_eq (s : List Bool) :
    tm7.step (Turing.initList tm7 s) = some (Turing.haltList tm7 (h7Fun s)) := by
  have hstk : (Turing.initList tm7 s).stk = fun _ : Unit => s := by
    funext u; cases u; rfl
  have hhalt : Turing.haltList tm7 (h7Fun s) = ⟨none, initSt, fun _ : Unit => h7Fun s⟩ := by
    unfold Turing.haltList tm7
    congr 1
  have hstep : tm7.step (Turing.initList tm7 s) =
      some (Turing.TM2.stepAux prog initSt (Turing.initList tm7 s).stk) := rfl
  rw [hstep, hstk, hhalt]
  exact congrArg some (stepAux_prog_eq s)

private noncomputable def h7_poly : Turing.TM2ComputableInPolyTime id id h7Fun where
  tm := tm7
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun s :=
    { steps := 1
      evals_in_steps := by
        have h0 : List.map (Equiv.refl Bool).invFun s = s := List.map_id' s
        have h1 : List.map (Equiv.refl Bool).invFun (h7Fun s) = h7Fun s := List.map_id' (h7Fun s)
        calc (flip bind tm7.step)^[1] (some (Turing.initList tm7 (List.map (Equiv.refl Bool).invFun s)))
            = tm7.step (Turing.initList tm7 (List.map (Equiv.refl Bool).invFun s)) := rfl
          _ = tm7.step (Turing.initList tm7 s) := congrArg (fun l => tm7.step (Turing.initList tm7 l)) h0
          _ = some (Turing.haltList tm7 (h7Fun s)) := step_tm7_eq s
          _ = some (Turing.haltList tm7 (List.map (Equiv.refl Bool).invFun (h7Fun s))) :=
              congrArg (fun l => some (Turing.haltList tm7 l)) h1.symm
      steps_le_m := by simp }

private lemma getElem_flatten_ofFn {m : ℕ} (A : Fin m → Fin m → Bool) (i j : Fin m) :
    ((List.ofFn fun a : Fin m => List.ofFn (A a)).flatten)[m * i.1 + j.1]? = some (A i j) := by
  have h1 : (List.ofFn fun a : Fin m => List.ofFn (A a)).flatten =
      List.ofFn fun k : Fin (m * m) =>
        A ⟨k.1 / m, Nat.div_lt_of_lt_mul k.2⟩ ⟨k.1 % m, Nat.mod_lt _ (by nlinarith [k.2])⟩ := by
    apply List.ext_getElem
    · simp only [List.length_flatten, List.map_ofFn, List.length_ofFn, Function.comp_def]
      rw [List.ofFn_const, List.sum_replicate, smul_eq_mul]
    · intro idx hidx1 hidx2
      simp only [List.length_ofFn] at hidx2
      rw [List.getElem_ofFn]
      -- compute index in flatten of equal-length lists
      have hflat : ∀ (L : List (List Bool)) (r : ℕ),
          (∀ l ∈ L, l.length = r) → ∀ (k : ℕ) (hk : k < L.flatten.length),
          ∃ (h1 : k / r < L.length) (h2 : k % r < (L[k / r]'h1).length),
            L.flatten[k]'hk = (L[k / r]'h1)[k % r]'h2 := by
        intro L r hlen
        induction L with
        | nil => intro k hk; simp at hk
        | cons hd tl ih =>
          intro k hk
          have hhd : hd.length = r := hlen hd (by simp)
          have htl : ∀ l ∈ tl, l.length = r := fun l hl => hlen l (by simp [hl])
          by_cases hkr : k < r
          · have hdiv : k / r = 0 := Nat.div_eq_of_lt hkr
            have hmod : k % r = k := Nat.mod_eq_of_lt hkr
            refine ⟨by simp [hdiv], by simp [hdiv, hmod, hhd, hkr], ?_⟩
            simp only [List.flatten_cons]
            rw [List.getElem_append_left (by omega)]
            simp [hdiv, hmod]
          · have hrpos : 0 < r := by
              by_contra hr0
              have hr0' : r = 0 := by omega
              subst hr0'
              have hnil : (hd :: tl).flatten = [] := by
                rw [List.flatten_eq_nil_iff]
                intro l hl; exact List.eq_nil_of_length_eq_zero (hlen l hl)
              rw [hnil] at hk; simp at hk
            have hk' : k - r < tl.flatten.length := by
              simp only [List.flatten_cons, List.length_append, hhd] at hk; omega
            obtain ⟨h1, h2, heq⟩ := ih htl (k - r) hk'
            have hdiv : k / r = (k - r) / r + 1 := by
              rw [← Nat.add_div_right (k - r) hrpos, Nat.sub_add_cancel (by omega)]
            have hmod : k % r = (k - r) % r := by
              have := Nat.add_mod_right (k - r) r
              rwa [Nat.sub_add_cancel (by omega)] at this
            refine ⟨by simp [hdiv]; omega, by simp [hdiv, hmod]; exact h2, ?_⟩
            simp only [List.flatten_cons]
            rw [List.getElem_append_right (by omega)]
            simp only [hhd]
            rw [heq]
            simp [hdiv, hmod]
      obtain ⟨h1, h2, heq⟩ := hflat (List.ofFn fun a : Fin m => List.ofFn (A a)) m
        (fun l hl => by
          rw [List.mem_ofFn] at hl
          obtain ⟨a, rfl⟩ := hl
          simp)
        idx hidx1
      rw [heq]
      simp [List.getElem_ofFn]
  rw [h1]
  have hlt : m * i.1 + j.1 < m * m := by
    have hi : i.1 + 1 ≤ m := i.2
    have hj : j.1 < m := j.2
    nlinarith
  rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_ofFn]
  have hmpos : 0 < m := by omega
  have hdiv : (m * i.1 + j.1) / m = i.1 := by
    rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt j.2, Nat.add_zero]
  have hmod : (m * i.1 + j.1) % m = j.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  simp [hdiv, hmod]

private lemma encode_getElem_matrix {m : ℕ} (A : Fin m → Fin m → Bool) (i j : Fin m) :
    (encode A)[2 * m + 2 + m * i.1 + j.1]? = some (A i j) := by
  unfold encode
  have hpref : (List.replicate m true ++ [false] ++ List.replicate m true ++ [false]).length = 2 * m + 2 := by
    simp; omega
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  have heq : List.replicate m true ++ ([false] ++ (List.replicate m true ++ ([false] ++
      (List.ofFn fun a : Fin m => List.ofFn (A a)).flatten))) =
      (List.replicate m true ++ [false] ++ List.replicate m true ++ [false]) ++
      (List.ofFn fun a : Fin m => List.ofFn (A a)).flatten := by
    simp [List.append_assoc]
  rw [heq, List.getElem?_append_right (by omega), hpref]
  have hsub : 2 * m + 2 + m * i.1 + j.1 - (2 * m + 2) = m * i.1 + j.1 := by omega
  rw [hsub]
  exact getElem_flatten_ofFn A i j

private lemma h7Fun_eq_ge8 {m : ℕ} (A : Fin m → Fin m → Bool) (hm : 8 ≤ m) :
    h7Fun (encode A) = true :: encode A := by
  unfold h7Fun prog
  rw [stepAux_popRange]
  simp only [Turing.TM2.stepAux]
  set v : St := fun j => if 0 ≤ j.1 ∧ j.1 < 0 + 66 then (encode A)[j.1 - 0]? else initSt j
  have hlen : 66 ≤ (encode A).length := by
    rw [length_encode]; nlinarith
  have hv65 : (v (65 : Fin 66)).isSome = true := by
    have : v (65 : Fin 66) = (encode A)[65]? := by simp [v]
    rw [this, List.getElem?_eq_getElem (by omega)]
    rfl
  have hnot65 : isLen65 v = false := by
    unfold isLen65; simp [hv65]
  rw [hnot65]
  simp only [Bool.cond_false]
  have hv : ∀ j : Fin 66, j.1 < 66 → v j = (encode A)[j.1]? := by
    intro j _; simp [v]
  rw [stepAux_restoreDown 66 (le_refl 66) _ (encode A) v hv]
  simp [Turing.TM2.stepAux]

private lemma h7Fun_eq_7 (A : Fin 7 → Fin 7 → Bool) :
    h7Fun (encode A) = false :: encode (binMat 13 (matchings A + 1)) := by
  unfold h7Fun prog
  rw [stepAux_popRange]
  simp only [Turing.TM2.stepAux]
  set v : St := fun j => if 0 ≤ j.1 ∧ j.1 < 0 + 66 then (encode A)[j.1 - 0]? else initSt j
  have hlen : (encode A).length = 65 := by rw [length_encode]
  have h64 : (v (64 : Fin 66)).isSome = true := by
    have : v (64 : Fin 66) = (encode A)[64]? := by simp [v]
    rw [this, List.getElem?_eq_getElem (by omega)]
    rfl
  have h65 : (v (65 : Fin 66)).isSome = false := by
    have : v (65 : Fin 66) = (encode A)[65]? := by simp [v]
    rw [this, List.getElem?_eq_none (by omega)]
    rfl
  have his65 : isLen65 v = true := by
    unfold isLen65; simp [h64, h65]
  rw [his65]
  simp only [Bool.cond_true]
  have hdrop : (encode A).drop 66 = [] := List.drop_eq_nil_of_le (by omega)
  have hdropOut : (out7 v).drop 227 = [] := List.drop_eq_nil_of_le (by rw [length_out7])
  rw [hdrop, ← hdropOut, stepAux_pushBits out7 227 _ v (by rw [length_out7])]
  simp only [Turing.TM2.stepAux]
  have hdec : decode7 v = A := by
    funext i j
    unfold decode7
    have hvij : v ⟨16 + 7 * i.1 + j.1, by omega⟩ = (encode A)[16 + 7 * i.1 + j.1]? := by
      simp [v]
    rw [hvij]
    have hidx : 16 + 7 * i.1 + j.1 = 2 * 7 + 2 + 7 * i.1 + j.1 := by omega
    rw [hidx, encode_getElem_matrix A i j]
    rfl
  unfold out7
  rw [hdec]

private lemma matchings_le_factorial7 (A : Fin 7 → Fin 7 → Bool) :
    matchings A + 1 < 2 ^ 13 := by
  have hle : matchings A ≤ Nat.factorial 7 := by
    unfold matchings; rw [Nat.card_eq_fintype_card]
    have h := Fintype.card_subtype_le (fun e : Equiv.Perm (Fin 7) => ∀ i, A i (e i) = true)
    simpa [Fintype.card_perm, Fintype.card_fin] using h
  have h7 : Nat.factorial 7 + 1 < 2 ^ 13 := by decide
  omega

end TM2Machine

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  refine ⟨OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.h7Fun,
    ⟨OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.h7_poly⟩, ?_⟩
  intro m A hm7 _hdiag _hm2
  by_cases h7 : m = 7
  · subst h7
    left
    refine ⟨rfl, 14, 14,
      OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.binMat 13 (matchings A + 1),
      OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.h7Fun_eq_7 A,
      OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.matchings_binMat 13 (matchings A + 1)
        (OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.matchings_le_factorial7 A)⟩
  · right
    have hm8 : 8 ≤ m := by omega
    exact ⟨hm8, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.h7Fun_eq_ge8 A hm8⟩
