import OMAReductions.R_mo_50022_R1

-- Step mo-50022.R1.H1: semi-decidability of the positive witness predicate
-- Credit: @leonardofz

namespace Mo50022H1

open OMA.S_mo_50022 Polynomial

private lemma coeff_polyOfCoeffs (a : List ℤ) :
    ∀ k : ℕ, (polynomialOfCoefficients a).coeff k = a.getD k 0 := by
  induction a with
  | nil =>
    intro k
    simp [polynomialOfCoefficients]
  | cons x a ih =>
    intro k
    change (Polynomial.C x + Polynomial.X * polynomialOfCoefficients a).coeff k = (x :: a).getD k 0
    cases k with
    | zero =>
      simp [Polynomial.coeff_C, Polynomial.coeff_X_mul_zero]
    | succ k =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (Nat.succ_ne_zero k), zero_add,
        Polynomial.coeff_X_mul, ih k]
      rfl

private lemma polyOfCoeffs_of_poly (p : Polynomial ℤ) :
    ∃ q : List ℤ, polynomialOfCoefficients q = p := by
  refine ⟨(List.range (p.natDegree + 1)).map (fun k => p.coeff k), ?_⟩
  ext k
  rw [coeff_polyOfCoeffs]
  by_cases hk : k < p.natDegree + 1
  · simp [List.getD_eq_getElem?_getD, hk]
  · have hge : p.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hge]
    have hlen : ((List.range (p.natDegree + 1)).map (fun k => p.coeff k)).length ≤ k := by
      simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

private def zAddCode (k₁ k₂ : ℕ) : ℕ :=
  if k₁ % 2 = 0 then
    if k₂ % 2 = 0 then 2 * (k₁ / 2 + k₂ / 2)
    else if k₂ / 2 < k₁ / 2 then 2 * (k₁ / 2 - (k₂ / 2 + 1))
    else 2 * (k₂ / 2 - k₁ / 2) + 1
  else
    if k₂ % 2 = 0 then
      if k₁ / 2 < k₂ / 2 then 2 * (k₂ / 2 - (k₁ / 2 + 1))
      else 2 * (k₁ / 2 - k₂ / 2) + 1
    else 2 * (k₁ / 2 + k₂ / 2 + 1) + 1

private def zMulCode (k₁ k₂ : ℕ) : ℕ :=
  let m₁ := if k₁ % 2 = 0 then k₁ / 2 else k₁ / 2 + 1
  let m₂ := if k₂ % 2 = 0 then k₂ / 2 else k₂ / 2 + 1
  let p := m₁ * m₂
  if p = 0 ∨ k₁ % 2 = k₂ % 2 then 2 * p else 2 * (p - 1) + 1

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Nat.bit false n = 2 * n
  rw [Nat.bit_val]; simp

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Nat.bit true n = 2 * n + 1
  rw [Nat.bit_val]; simp

private lemma encode_int_add (x y : ℤ) :
    Encodable.encode (x + y) = zAddCode (Encodable.encode x) (Encodable.encode y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      rw [show Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) from rfl,
        encode_int_ofNat, encode_int_ofNat, encode_int_ofNat]
      unfold zAddCode
      have h1 : 2 * a % 2 = 0 := by omega
      have h2 : 2 * b % 2 = 0 := by omega
      have h3 : 2 * a / 2 = a := by omega
      have h4 : 2 * b / 2 = b := by omega
      simp [h1, h2, h3, h4]
    | negSucc b =>
      rw [encode_int_ofNat, encode_int_negSucc]
      unfold zAddCode
      have h1 : 2 * a % 2 = 0 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      have h3 : 2 * a / 2 = a := by omega
      have h4 : (2 * b + 1) / 2 = b := by omega
      by_cases hba : b < a
      · have hsum : Int.ofNat a + Int.negSucc b = Int.ofNat (a - (b + 1)) := by
          change (a : ℤ) + (-(b + 1 : ℕ) : ℤ) = ((a - (b + 1) : ℕ) : ℤ); omega
        rw [hsum, encode_int_ofNat]
        simp [h1, h2, h3, h4, hba]
      · have hsum : Int.ofNat a + Int.negSucc b = Int.negSucc (b - a) := by
          change (a : ℤ) + (-(b + 1 : ℕ) : ℤ) = -((b - a + 1 : ℕ) : ℤ); omega
        rw [hsum, encode_int_negSucc]
        simp [h1, h2, h3, h4, hba]
  | negSucc a =>
    cases y with
    | ofNat b =>
      rw [encode_int_negSucc, encode_int_ofNat]
      unfold zAddCode
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : 2 * b % 2 = 0 := by omega
      have h3 : (2 * a + 1) / 2 = a := by omega
      have h4 : 2 * b / 2 = b := by omega
      by_cases hab : a < b
      · have hsum : Int.negSucc a + Int.ofNat b = Int.ofNat (b - (a + 1)) := by
          change (-(a + 1 : ℕ) : ℤ) + (b : ℤ) = ((b - (a + 1) : ℕ) : ℤ); omega
        rw [hsum, encode_int_ofNat]
        simp [h1, h2, h3, h4, hab]
      · have hsum : Int.negSucc a + Int.ofNat b = Int.negSucc (a - b) := by
          change (-(a + 1 : ℕ) : ℤ) + (b : ℤ) = -((a - b + 1 : ℕ) : ℤ); omega
        rw [hsum, encode_int_negSucc]
        simp [h1, h2, h3, h4, hab]
    | negSucc b =>
      have hsum : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
        change (-(a + 1 : ℕ) : ℤ) + (-(b + 1 : ℕ) : ℤ) = -((a + b + 1 + 1 : ℕ) : ℤ); omega
      rw [hsum, encode_int_negSucc, encode_int_negSucc, encode_int_negSucc]
      unfold zAddCode
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      have h3 : (2 * a + 1) / 2 = a := by omega
      have h4 : (2 * b + 1) / 2 = b := by omega
      simp [h1, h2, h3, h4]

private lemma encode_int_mul (x y : ℤ) :
    Encodable.encode (x * y) = zMulCode (Encodable.encode x) (Encodable.encode y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      have hprod : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl
      rw [hprod, encode_int_ofNat, encode_int_ofNat, encode_int_ofNat]
      unfold zMulCode
      have h1 : 2 * a % 2 = 0 := by omega
      have h2 : 2 * b % 2 = 0 := by omega
      have h3 : 2 * a / 2 = a := by omega
      have h4 : 2 * b / 2 = b := by omega
      simp [h1, h2, h3, h4]
    | negSucc b =>
      rw [encode_int_ofNat, encode_int_negSucc]
      unfold zMulCode
      have h1 : 2 * a % 2 = 0 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      have h3 : 2 * a / 2 = a := by omega
      have h4 : (2 * b + 1) / 2 = b := by omega
      by_cases ha : a = 0
      · subst ha
        rw [show Int.ofNat 0 * Int.negSucc b = Int.ofNat 0 from zero_mul _, encode_int_ofNat]
        simp [h1, h2, h3, h4]
      · have hpos : 1 ≤ a * (b + 1) := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.succ_pos b)
        have hprod : Int.ofNat a * Int.negSucc b = Int.negSucc (a * (b + 1) - 1) := by
          change (a : ℤ) * (-(b + 1 : ℕ) : ℤ) = -((a * (b + 1) - 1 + 1 : ℕ) : ℤ)
          rw [Nat.sub_add_cancel hpos]
          push_cast; ring
        rw [hprod, encode_int_negSucc]
        have hne : a * (b + 1) ≠ 0 := by omega
        simp [h1, h2, h3, h4, hne]
  | negSucc a =>
    cases y with
    | ofNat b =>
      rw [encode_int_negSucc, encode_int_ofNat]
      unfold zMulCode
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : 2 * b % 2 = 0 := by omega
      have h3 : (2 * a + 1) / 2 = a := by omega
      have h4 : 2 * b / 2 = b := by omega
      by_cases hb : b = 0
      · subst hb
        rw [show Int.negSucc a * Int.ofNat 0 = Int.ofNat 0 from mul_zero _, encode_int_ofNat]
        simp [h1, h2, h3, h4]
      · have hpos : 1 ≤ (a + 1) * b := Nat.mul_pos (Nat.succ_pos a) (Nat.pos_of_ne_zero hb)
        have hprod : Int.negSucc a * Int.ofNat b = Int.negSucc ((a + 1) * b - 1) := by
          change (-(a + 1 : ℕ) : ℤ) * (b : ℤ) = -(((a + 1) * b - 1 + 1 : ℕ) : ℤ)
          rw [Nat.sub_add_cancel hpos]
          push_cast; ring
        rw [hprod, encode_int_negSucc]
        have hne : (a + 1) * b ≠ 0 := by omega
        simp [h1, h2, h3, h4, hne]
    | negSucc b =>
      have hprod : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        change (-(a + 1 : ℕ) : ℤ) * (-(b + 1 : ℕ) : ℤ) = ((a + 1) * (b + 1) : ℕ)
        push_cast; ring
      rw [hprod, encode_int_ofNat, encode_int_negSucc, encode_int_negSucc]
      unfold zMulCode
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      have h3 : (2 * a + 1) / 2 = a := by omega
      have h4 : (2 * b + 1) / 2 = b := by omega
      simp [h1, h2, h3, h4]

private lemma primrec_zAddCode : Primrec₂ zAddCode := by
  open Primrec in
  unfold zAddCode
  have hmod1 : Primrec (fun p : ℕ × ℕ => p.1 % 2) := nat_mod.comp fst (const 2)
  have hmod2 : Primrec (fun p : ℕ × ℕ => p.2 % 2) := nat_mod.comp snd (const 2)
  have hdiv1 : Primrec (fun p : ℕ × ℕ => p.1 / 2) := nat_div.comp fst (const 2)
  have hdiv2 : Primrec (fun p : ℕ × ℕ => p.2 / 2) := nat_div.comp snd (const 2)
  have h2mul : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec (fun p => 2 * f p) :=
    fun hf => nat_mul.comp (const 2) hf
  exact Primrec.ite (Primrec.eq.comp hmod1 (const 0))
    (Primrec.ite (Primrec.eq.comp hmod2 (const 0))
      (h2mul (nat_add.comp hdiv1 hdiv2))
      (Primrec.ite (nat_lt.comp hdiv2 hdiv1)
        (h2mul (nat_sub.comp hdiv1 (nat_add.comp hdiv2 (const 1))))
        (nat_add.comp (h2mul (nat_sub.comp hdiv2 hdiv1)) (const 1))))
    (Primrec.ite (Primrec.eq.comp hmod2 (const 0))
      (Primrec.ite (nat_lt.comp hdiv1 hdiv2)
        (h2mul (nat_sub.comp hdiv2 (nat_add.comp hdiv1 (const 1))))
        (nat_add.comp (h2mul (nat_sub.comp hdiv1 hdiv2)) (const 1)))
      (nat_add.comp (h2mul (nat_add.comp (nat_add.comp hdiv1 hdiv2) (const 1))) (const 1)))

private lemma primrec_zMulCode : Primrec₂ zMulCode := by
  open Primrec in
  unfold zMulCode
  have hmod1 : Primrec (fun p : ℕ × ℕ => p.1 % 2) := nat_mod.comp fst (const 2)
  have hmod2 : Primrec (fun p : ℕ × ℕ => p.2 % 2) := nat_mod.comp snd (const 2)
  have hdiv1 : Primrec (fun p : ℕ × ℕ => p.1 / 2) := nat_div.comp fst (const 2)
  have hdiv2 : Primrec (fun p : ℕ × ℕ => p.2 / 2) := nat_div.comp snd (const 2)
  have hm1 : Primrec (fun p : ℕ × ℕ => if p.1 % 2 = 0 then p.1 / 2 else p.1 / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp hmod1 (const 0)) hdiv1 (nat_add.comp hdiv1 (const 1))
  have hm2 : Primrec (fun p : ℕ × ℕ => if p.2 % 2 = 0 then p.2 / 2 else p.2 / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp hmod2 (const 0)) hdiv2 (nat_add.comp hdiv2 (const 1))
  have hp : Primrec (fun p : ℕ × ℕ =>
      (if p.1 % 2 = 0 then p.1 / 2 else p.1 / 2 + 1) *
      (if p.2 % 2 = 0 then p.2 / 2 else p.2 / 2 + 1)) :=
    nat_mul.comp hm1 hm2
  have hcond : PrimrecPred (fun p : ℕ × ℕ =>
      (if p.1 % 2 = 0 then p.1 / 2 else p.1 / 2 + 1) *
        (if p.2 % 2 = 0 then p.2 / 2 else p.2 / 2 + 1) = 0 ∨ p.1 % 2 = p.2 % 2) :=
    (Primrec.eq.comp hp (const 0)).or (Primrec.eq.comp hmod1 hmod2)
  exact Primrec.ite hcond
    (nat_mul.comp (const 2) hp)
    (nat_add.comp (nat_mul.comp (const 2) (nat_sub.comp hp (const 1))) (const 1))

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  change Primrec (fun p : ℤ × ℤ => p.1 + p.2)
  rw [← Primrec.encode_iff]
  have heq : (fun p : ℤ × ℤ => Encodable.encode (p.1 + p.2)) =
      fun p => zAddCode (Encodable.encode p.1) (Encodable.encode p.2) := by
    ext ⟨x, y⟩; exact encode_int_add x y
  rw [heq]
  exact primrec_zAddCode.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  change Primrec (fun p : ℤ × ℤ => p.1 * p.2)
  rw [← Primrec.encode_iff]
  have heq : (fun p : ℤ × ℤ => Encodable.encode (p.1 * p.2)) =
      fun p => zMulCode (Encodable.encode p.1) (Encodable.encode p.2) := by
    ext ⟨x, y⟩; exact encode_int_mul x y
  rw [heq]
  exact primrec_zMulCode.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)

private def listMemNat (k : ℕ) (L : List ℕ) : Bool :=
  L.foldr (fun x acc => decide (x = k) || acc) false

private lemma listMemNat_eq_true (k : ℕ) (L : List ℕ) :
    listMemNat k L = true ↔ k ∈ L := by
  induction L with
  | nil => simp [listMemNat]
  | cons x L ih =>
    simp only [listMemNat, List.foldr_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons] at ih ⊢
    rw [ih, eq_comm]

private lemma primrec_listMemNat : Primrec₂ listMemNat := by
  open Primrec in
  unfold listMemNat
  exact list_foldr snd (const false)
    (Primrec.or.comp (Primrec.eq.comp (fst.comp snd) (fst.comp fst)).decide (snd.comp snd)).to₂

private def listMaxNat (L : List ℕ) : ℕ :=
  L.foldr (fun x acc => if x ≤ acc then acc else x) 0

private lemma le_listMaxNat {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ listMaxNat L := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    simp only [listMaxNat, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split_ifs <;> omega
    · have hih : x ≤ listMaxNat L := ih hx'
      split_ifs with h
      · exact hih
      · exact hih.trans (le_of_not_ge h)

private lemma primrec_listMaxNat : Primrec listMaxNat := by
  open Primrec in
  unfold listMaxNat
  exact list_foldr Primrec.id (const 0)
    (Primrec.ite (nat_le.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd) (fst.comp snd)).to₂

private def polyMulCoeff (a q : List ℤ) (k : ℕ) : ℤ :=
  (List.range (k + 1)).foldr (fun i acc => a.getD i 0 * q.getD (k - i) 0 + acc) 0

private lemma polyMulCoeff_eq (a q : List ℤ) (k : ℕ) :
    polyMulCoeff a q k = (polynomialOfCoefficients a * polynomialOfCoefficients q).coeff k := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (polynomialOfCoefficients a).coeff i * (polynomialOfCoefficients q).coeff j)]
  simp_rw [coeff_polyOfCoeffs]
  unfold polyMulCoeff
  have hfold : ∀ (m : ℕ) (f : ℕ → ℤ),
      (List.range m).foldr (fun i acc => f i + acc) 0 = ∑ i ∈ Finset.range m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, add_zero,
        Finset.sum_range_succ]
      have hshift : ∀ (l : List ℕ) (c : ℤ),
          l.foldr (fun i acc => f i + acc) c = l.foldr (fun i acc => f i + acc) 0 + c := by
        intro l c
        induction l with
        | nil => simp
        | cons x l ihl => simp [ihl, add_assoc]
      rw [hshift, ih]
  exact hfold (k + 1) (fun i => a.getD i 0 * q.getD (k - i) 0)

private lemma primrec_polyMulCoeff : Primrec (fun p : (List ℤ × List ℤ) × ℕ =>
    polyMulCoeff p.1.1 p.1.2 p.2) := by
  open Primrec in
  unfold polyMulCoeff
  have ha : Primrec (fun x : ((List ℤ × List ℤ) × ℕ) × (ℕ × ℤ) => x.1.1.1) :=
    fst.comp (fst.comp fst)
  have hq : Primrec (fun x : ((List ℤ × List ℤ) × ℕ) × (ℕ × ℤ) => x.1.1.2) :=
    snd.comp (fst.comp fst)
  have hk : Primrec (fun x : ((List ℤ × List ℤ) × ℕ) × (ℕ × ℤ) => x.1.2) :=
    snd.comp fst
  have hi : Primrec (fun x : ((List ℤ × List ℤ) × ℕ) × (ℕ × ℤ) => x.2.1) :=
    fst.comp snd
  have hacc : Primrec (fun x : ((List ℤ × List ℤ) × ℕ) × (ℕ × ℤ) => x.2.2) :=
    snd.comp snd
  have hgetA : Primrec (fun x : ((List ℤ × List ℤ) × ℕ) × (ℕ × ℤ) => x.1.1.1.getD x.2.1 0) :=
    (list_getD (0 : ℤ)).comp ha hi
  have hgetQ : Primrec (fun x : ((List ℤ × List ℤ) × ℕ) × (ℕ × ℤ) =>
      x.1.1.2.getD (x.1.2 - x.2.1) 0) :=
    (list_getD (0 : ℤ)).comp hq (nat_sub.comp hk hi)
  exact list_foldr (list_range.comp (nat_add.comp snd (const 1))) (const (0 : ℤ))
    (primrec_int_add.comp (primrec_int_mul.comp hgetA hgetQ) hacc).to₂

private def targetCoeff (L : List ℕ) (k : ℕ) : ℤ :=
  (if k = 0 then (1 : ℤ) else 0) + (if listMemNat k L = true then (-1 : ℤ) else 0)

private lemma targetCoeff_eq (L : List ℕ) (k : ℕ) :
    targetCoeff L k = (1 - ∑ n ∈ L.toFinset, (X : Polynomial ℤ) ^ n).coeff k := by
  simp only [targetCoeff, listMemNat_eq_true, coeff_sub, coeff_one, finsetSum_coeff, coeff_X_pow]
  have hsum : (∑ n ∈ L.toFinset, if k = n then (1 : ℤ) else 0) = if k ∈ L then 1 else 0 := by
    by_cases hk : k ∈ L
    · have hk' : k ∈ L.toFinset := List.mem_toFinset.mpr hk
      rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [Ne.symm hnk]
      · intro h; exact (h hk').elim
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hne : k ≠ n := fun h => hk (h ▸ List.mem_toFinset.mp hn)
      simp [hne]
  rw [hsum]
  split_ifs <;> ring

private lemma primrec_targetCoeff : Primrec₂ targetCoeff := by
  open Primrec in
  unfold targetCoeff
  have h1 : Primrec (fun p : List ℕ × ℕ => if p.2 = 0 then (1 : ℤ) else 0) :=
    Primrec.ite (Primrec.eq.comp snd (const 0)) (const 1) (const 0)
  have h2 : Primrec (fun p : List ℕ × ℕ => if listMemNat p.2 p.1 = true then (-1 : ℤ) else 0) :=
    Primrec.ite (Primrec.eq.comp (primrec_listMemNat.comp snd fst) (const true))
      (const (-1)) (const 0)
  exact primrec_int_add.comp h1 h2

private def checkWitness (a : List ℤ) (w : List ℕ × List ℤ) : Bool :=
  let L := w.1
  let q := w.2
  let bound := a.length + q.length + listMaxNat L + 2
  (!decide (L = [])) &&
  (!listMemNat 0 L) &&
  (List.range bound).foldr (fun k acc => decide (polyMulCoeff a q k = targetCoeff L k) && acc) true

private lemma checkWitness_iff (a : List ℤ) (L : List ℕ) (q : List ℤ) :
    checkWitness a (L, q) = true ↔
      L ≠ [] ∧ 0 ∉ L ∧
      polynomialOfCoefficients a * polynomialOfCoefficients q =
        1 - ∑ n ∈ L.toFinset, (X : Polynomial ℤ) ^ n := by
  have hfold_all : ∀ (m : ℕ) (P : ℕ → Bool),
      (List.range m).foldr (fun k acc => P k && acc) true = true ↔ ∀ k < m, P k = true := by
    intro m P
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, Bool.and_true]
      have hshift : ∀ (l : List ℕ) (b : Bool),
          l.foldr (fun k acc => P k && acc) b = (l.foldr (fun k acc => P k && acc) true && b) := by
        intro l b
        induction l with
        | nil => simp
        | cons x l ihl => simp [ihl, Bool.and_assoc]
      rw [hshift, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact h1 k hlt
        · exact h2
      · intro h
        exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩
  simp only [checkWitness, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    hfold_all, decide_eq_true_eq]
  have hmem0 : listMemNat 0 L = false ↔ 0 ∉ L := by
    rw [← Bool.not_eq_true, listMemNat_eq_true]
  rw [hmem0, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hdeg_poly : ∀ (c : List ℤ) (k : ℕ), c.length ≤ k → (polynomialOfCoefficients c).coeff k = 0 := by
    intro c k hk
    rw [coeff_polyOfCoeffs]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  have hmul_zero : ∀ k : ℕ, a.length + q.length ≤ k →
      (polynomialOfCoefficients a * polynomialOfCoefficients q).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : a.length ≤ x.1
    · rw [hdeg_poly a x.1 h1, zero_mul]
    · have h2 : q.length ≤ x.2 := by omega
      rw [hdeg_poly q x.2 h2, mul_zero]
  have htarget_zero : ∀ k : ℕ, listMaxNat L + 1 ≤ k →
      (1 - ∑ n ∈ L.toFinset, (X : Polynomial ℤ) ^ n).coeff k = 0 := by
    intro k hk
    rw [← targetCoeff_eq]
    unfold targetCoeff
    have hk0 : k ≠ 0 := by omega
    have hkL : k ∉ L := fun h => by have := le_listMaxNat h; omega
    have hmem : listMemNat k L ≠ true := fun h => hkL ((listMemNat_eq_true k L).mp h)
    simp [hk0, hmem]
  constructor
  · intro hall
    ext k
    by_cases hk : k < a.length + q.length + listMaxNat L + 2
    · rw [← polyMulCoeff_eq, ← targetCoeff_eq]
      exact hall k hk
    · rw [hmul_zero k (by omega), htarget_zero k (by omega)]
  · intro heq k _
    rw [polyMulCoeff_eq, targetCoeff_eq, heq]

private lemma primrec_checkWitness : Primrec₂ checkWitness := by
  open Primrec in
  unfold checkWitness
  have hL : Primrec (fun p : List ℤ × (List ℕ × List ℤ) => p.2.1) := fst.comp snd
  have hq : Primrec (fun p : List ℤ × (List ℕ × List ℤ) => p.2.2) := snd.comp snd
  have hbound : Primrec (fun p : List ℤ × (List ℕ × List ℤ) =>
      p.1.length + p.2.2.length + listMaxNat p.2.1 + 2) :=
    nat_add.comp
      (nat_add.comp (nat_add.comp (list_length.comp fst) (list_length.comp hq))
        (primrec_listMaxNat.comp hL))
      (const 2)
  have hne : Primrec (fun p : List ℤ × (List ℕ × List ℤ) => !decide (p.2.1 = [])) :=
    Primrec.not.comp (Primrec.eq.comp hL (const [])).decide
  have hnot0 : Primrec (fun p : List ℤ × (List ℕ × List ℤ) => !listMemNat 0 p.2.1) :=
    Primrec.not.comp (primrec_listMemNat.comp (const 0) hL)
  have hfold : Primrec (fun p : List ℤ × (List ℕ × List ℤ) =>
      (List.range (p.1.length + p.2.2.length + listMaxNat p.2.1 + 2)).foldr
        (fun k acc => decide (polyMulCoeff p.1 p.2.2 k = targetCoeff p.2.1 k) && acc) true) := by
    have hA : Primrec (fun x : (List ℤ × (List ℕ × List ℤ)) × (ℕ × Bool) => x.1.1) :=
      fst.comp fst
    have hL' : Primrec (fun x : (List ℤ × (List ℕ × List ℤ)) × (ℕ × Bool) => x.1.2.1) :=
      fst.comp (snd.comp fst)
    have hq' : Primrec (fun x : (List ℤ × (List ℕ × List ℤ)) × (ℕ × Bool) => x.1.2.2) :=
      snd.comp (snd.comp fst)
    have hk' : Primrec (fun x : (List ℤ × (List ℕ × List ℤ)) × (ℕ × Bool) => x.2.1) :=
      fst.comp snd
    have hacc' : Primrec (fun x : (List ℤ × (List ℕ × List ℤ)) × (ℕ × Bool) => x.2.2) :=
      snd.comp snd
    have hmul : Primrec (fun x : (List ℤ × (List ℕ × List ℤ)) × (ℕ × Bool) =>
        polyMulCoeff x.1.1 x.1.2.2 x.2.1) :=
      primrec_polyMulCoeff.comp (pair (pair hA hq') hk')
    have htgt : Primrec (fun x : (List ℤ × (List ℕ × List ℤ)) × (ℕ × Bool) =>
        targetCoeff x.1.2.1 x.2.1) :=
      primrec_targetCoeff.comp hL' hk'
    exact list_foldr (list_range.comp hbound) (const true)
      (Primrec.and.comp (Primrec.eq.comp hmul htgt).decide hacc').to₂
  exact Primrec.and.comp (Primrec.and.comp hne hnot0) hfold

private def checkCode (a : List ℤ) (n : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := List ℕ × List ℤ) n) false (fun w => checkWitness a w)

private lemma primrec_checkCode : Primrec₂ checkCode := by
  unfold checkCode
  exact Primrec.option_casesOn (Primrec.decode.comp Primrec.snd)
    (Primrec.const false)
    (primrec_checkWitness.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

end Mo50022H1

theorem OMA.solution : OMA.R_mo_50022_R1.H1 := by
  have hpart : Partrec (fun a : List ℤ =>
      Nat.rfind (fun n : ℕ => (Part.some (Mo50022H1.checkCode a n) : Part Bool))) :=
    Partrec.rfind (Mo50022H1.primrec_checkCode.to_comp.to₂)
  refine hpart.dom_re.of_eq fun a => ?_
  have hrdom : (Nat.rfind (fun n : ℕ => (Part.some (Mo50022H1.checkCode a n) : Part Bool))).Dom ↔
      ∃ n : ℕ, true ∈ (Part.some (Mo50022H1.checkCode a n) : Part Bool) ∧
        ∀ m < n, (Part.some (Mo50022H1.checkCode a m) : Part Bool).Dom :=
    Nat.rfind_dom (p := fun n : ℕ => Part.some (Mo50022H1.checkCode a n))
  rw [hrdom]
  constructor
  · rintro ⟨n, hn, _⟩
    simp only [Part.mem_some_iff] at hn
    unfold Mo50022H1.checkCode at hn
    cases hdec : Encodable.decode (α := List ℕ × List ℤ) n with
    | none => rw [hdec] at hn; simp at hn
    | some w =>
      rw [hdec] at hn
      rcases w with ⟨L, q⟩
      obtain ⟨hLne, h0not, hmul⟩ := (Mo50022H1.checkWitness_iff a L q).mp hn.symm
      refine ⟨L.toFinset, ?_, ?_, ⟨OMA.S_mo_50022.polynomialOfCoefficients q, hmul.symm⟩⟩
      · cases L with
        | nil => exact (hLne rfl).elim
        | cons x xs => exact ⟨x, List.mem_toFinset.mpr List.mem_cons_self⟩
      · simpa [List.mem_toFinset] using h0not
  · rintro ⟨s, hsne, h0not, p, hp⟩
    obtain ⟨q, hq⟩ := Mo50022H1.polyOfCoeffs_of_poly p
    let L : List ℕ := s.toList
    have hL_toFinset : L.toFinset = s := by ext x; simp [L]
    have hLne : L ≠ [] := by
      intro hnil
      obtain ⟨x, hx⟩ := hsne
      have hx' : x ∈ L := Finset.mem_toList.mpr hx
      rw [hnil] at hx'
      exact List.not_mem_nil hx'
    have h0notL : 0 ∉ L := fun h => h0not (Finset.mem_toList.mp h)
    have hchk : Mo50022H1.checkWitness a (L, q) = true := by
      rw [Mo50022H1.checkWitness_iff, hL_toFinset, hq]
      exact ⟨hLne, h0notL, hp.symm⟩
    refine ⟨Encodable.encode (L, q), ?_, fun m _ => trivial⟩
    simp only [Part.mem_some_iff, Mo50022H1.checkCode, Encodable.encodek]
    exact hchk.symm
