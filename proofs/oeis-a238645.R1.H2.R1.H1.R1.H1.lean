import OMAReductions.R_oeis_a238645_R1_H2_R1_H1_R1

/-!
Prove `OMA.R_oeis_a238645_R1_H2_R1_H1_R1.H1`:
for all 150 odd `n` with `40 < n ≤ 340`, there exists a prime `p < 2 * n` with `p % 4 = 3`
such that the squarefree count `Q (((p - 1) / 2) * n)` is prime.

We compute `Q x` via Möbius inversion `Q x = ∑_{d=1}^{184} μ(d) ⌊x / d²⌋` (exact for
all `x < 185² = 34225`; max witness argument is `x = 33625`).
-/

namespace OMA_a238645_R1_H2_R1_H1_R1_H1

open OMA.S_oeis_a238645
open ArithmeticFunction

private def B : ℕ := 184

private def muA : List ℤ :=
  [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1, -1, 0, 0, 1]
private def muB : List ℤ :=
  [-1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 1, -1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, 1, 1, 1, 0, -1, 0, 1, 0]
private def muC : List ℤ :=
  [1, 1, 1, 0, -1, 0, 0, 0, -1, -1, -1, 0, -1, 1, -1, 0, -1, -1, 1, 0, -1, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, -1, -1]
private def muD : List ℤ :=
  [-1, 0, 1, 1, 1, 0, 1, 1, 0, 0, -1, 0, -1, 0, 0, -1, 1, 0, -1, 1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 0, 0, -1, 0, 0, -1, -1, 0, 0, 1, 1, -1, 0, -1, -1, 1, 0]

private def muFull : List ℤ := muA ++ (muB ++ (muC ++ muD))

private def muVal (d : ℕ) : ℤ := muFull.getD (d - 1) 0

private def muSumAux (d c : ℕ) : List ℤ → ℤ
  | [] => 0
  | v :: vs => if Nat.blt d c then 0 else (if d % c == 0 then v else 0) + muSumAux d (c + 1) vs

private lemma muSumAux_eq (d c : ℕ) (l : List ℤ) :
    muSumAux d c l = ∑ i ∈ Finset.range l.length,
      if c + i ≤ d ∧ d % (c + i) = 0 then l.getD i 0 else 0 := by
  induction l generalizing c with
  | nil => simp [muSumAux]
  | cons v vs ih =>
    simp only [muSumAux, List.length_cons, Finset.sum_range_succ']
    by_cases hlt : d < c
    · have hb : Nat.blt d c = true := Nat.blt_eq.mpr hlt
      simp only [hb, ite_true]
      symm
      rw [Finset.sum_eq_zero (fun k _ => by simp [show ¬ c + (k + 1) ≤ d by omega])]
      simp [show ¬ c ≤ d by omega]
    · have hb : Nat.blt d c = false := by rw [Bool.eq_false_iff]; intro h; exact hlt (Nat.blt_eq.mp h)
      simp only [hb, Bool.false_eq_true, ite_false, ih (c + 1)]
      have hcongr : ∑ i ∈ Finset.range vs.length,
          (if c + 1 + i ≤ d ∧ d % (c + 1 + i) = 0 then vs.getD i 0 else 0) =
          ∑ i ∈ Finset.range vs.length,
          (if c + (i + 1) ≤ d ∧ d % (c + (i + 1)) = 0 then (v :: vs).getD (i + 1) 0 else 0) := by
        apply Finset.sum_congr rfl; intro i _
        have : c + 1 + i = c + (i + 1) := by omega
        simp [this]
      rw [hcongr]
      have hhead : (if d % c == 0 then v else 0) = (if c + 0 ≤ d ∧ d % (c + 0) = 0 then (v :: vs).getD 0 0 else 0) := by
        have hle : c ≤ d := by omega
        simp [hle]
      rw [hhead, add_comm]

private lemma muSumAux_append (d c : ℕ) (l1 l2 : List ℤ) :
    muSumAux d c (l1 ++ l2) = muSumAux d c l1 + muSumAux d (c + l1.length) l2 := by
  induction l1 generalizing c with
  | nil => simp [muSumAux]
  | cons v vs ih =>
    simp only [List.cons_append, muSumAux, List.length_cons]
    by_cases hlt : d < c
    · have hb : Nat.blt d c = true := Nat.blt_eq.mpr hlt
      have h0 : muSumAux d (c + (vs.length + 1)) l2 = 0 := by
        cases l2 with
        | nil => rfl
        | cons w ws => simp [muSumAux, Nat.blt_eq.mpr (by omega : d < c + (vs.length + 1))]
      simp [hb, h0]
    · have hb : Nat.blt d c = false := by rw [Bool.eq_false_iff]; intro h; exact hlt (Nat.blt_eq.mp h)
      simp only [hb, Bool.false_eq_true, ite_false, ih (c + 1)]
      rw [show c + 1 + vs.length = c + (vs.length + 1) by omega]
      ring

private lemma muFull_parts : muFull = muA ++ (muB ++ (muC ++ muD)) := rfl

private lemma muFull_len : muFull.length = B := by
  have h1 : muA.length = 46 := rfl
  have h2 : muB.length = 46 := rfl
  have h3 : muC.length = 46 := rfl
  have h4 : muD.length = 46 := rfl
  rw [muFull_parts]
  simp only [List.length_append, h1, h2, h3, h4, B]

private lemma muA_len : muA.length = 46 := rfl
private lemma muB_len : muB.length = 46 := rfl
private lemma muC_len : muC.length = 46 := rfl

private def muSumQ (d : ℕ) : Bool :=
  muSumAux d 1 muA + muSumAux d 47 muB + muSumAux d 93 muC + muSumAux d 139 muD ==
  (if d == 1 then 1 else 0)

private lemma muSumQ_eq (d : ℕ) :
    (muSumQ d = true) ↔ (muSumAux d 1 muFull = if d == 1 then 1 else 0) := by
  unfold muSumQ
  rw [muFull_parts, muSumAux_append, muA_len, muSumAux_append, muB_len, muSumAux_append, muC_len]
  simp [add_assoc]

private lemma muSumQ_1_30 : (List.range' 1 30).all muSumQ = true := by decide
private lemma muSumQ_31_60 : (List.range' 31 30).all muSumQ = true := by decide
private lemma muSumQ_61_90 : (List.range' 61 30).all muSumQ = true := by decide
private lemma muSumQ_91_120 : (List.range' 91 30).all muSumQ = true := by decide
private lemma muSumQ_121_150 : (List.range' 121 30).all muSumQ = true := by decide
private lemma muSumQ_151_184 : (List.range' 151 34).all muSumQ = true := by decide

private lemma muSum_eq {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ B) :
    ∑ c ∈ d.divisors, muVal c = if d = 1 then 1 else 0 := by
  have hdB : d ≤ 184 := hd2
  have hq : muSumQ d = true := by
    by_cases h1 : d ≤ 30
    · exact List.all_eq_true.mp muSumQ_1_30 d (by rw [List.mem_range']; exact ⟨d - 1, by omega, by omega⟩)
    by_cases h2 : d ≤ 60
    · exact List.all_eq_true.mp muSumQ_31_60 d (by rw [List.mem_range']; exact ⟨d - 31, by omega, by omega⟩)
    by_cases h3 : d ≤ 90
    · exact List.all_eq_true.mp muSumQ_61_90 d (by rw [List.mem_range']; exact ⟨d - 61, by omega, by omega⟩)
    by_cases h4 : d ≤ 120
    · exact List.all_eq_true.mp muSumQ_91_120 d (by rw [List.mem_range']; exact ⟨d - 91, by omega, by omega⟩)
    by_cases h5 : d ≤ 150
    · exact List.all_eq_true.mp muSumQ_121_150 d (by rw [List.mem_range']; exact ⟨d - 121, by omega, by omega⟩)
    · exact List.all_eq_true.mp muSumQ_151_184 d (by rw [List.mem_range']; exact ⟨d - 151, by omega, by omega⟩)
  have hc : muSumAux d 1 muFull = if d == 1 then 1 else 0 := (muSumQ_eq d).mp hq
  rw [muSumAux_eq, muFull_len] at hc
  have hlhs : ∑ c ∈ d.divisors, muVal c = ∑ i ∈ Finset.range B,
      if 1 + i ≤ d ∧ d % (1 + i) = 0 then muFull.getD i 0 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ => c - 1) ?_ ?_ ?_ ?_
    · intro c hc
      rcases Nat.mem_divisors.mp hc with ⟨hdvd, _⟩
      have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hcd : c ≤ d := Nat.le_of_dvd (by omega) hdvd
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by rw [show 1 + (c - 1) = c by omega]; exact Nat.dvd_iff_mod_eq_zero.mp hdvd⟩
    · intro c1 h1 c2 h2 heq
      rcases Nat.mem_divisors.mp h1 with ⟨d1, _⟩
      rcases Nat.mem_divisors.mp h2 with ⟨d2, _⟩
      have := Nat.pos_of_dvd_of_pos d1 (by omega)
      have := Nat.pos_of_dvd_of_pos d2 (by omega)
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨1 + i, Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr hi.2.2, by omega⟩, by omega⟩
    · intro c _; rfl
  rw [hlhs, hc]
  simp

private lemma sum_divisors_moebius (n : ℕ) :
    ∑ c ∈ n.divisors, (moebius c : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe moebius_mul_coe_zeta) n
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℤ) * ((zeta : ArithmeticFunction ℤ) b))] at h
  have hlhs : ∑ i ∈ n.divisors, (moebius i : ℤ) * ((zeta : ArithmeticFunction ℤ) (n / i)) = ∑ i ∈ n.divisors, (moebius i : ℤ) := by
    apply Finset.sum_congr rfl; intro i hi
    have hpos : 0 < n / i := by
      rcases Nat.mem_divisors.mp hi with ⟨hdvd, hne⟩
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne))
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt hpos)]
  rw [hlhs] at h
  by_cases h1 : n = 1
  · subst h1; simp at h ⊢
  · simpa [h1, ArithmeticFunction.one_apply_ne h1] using h

private lemma muVal_eq_moebius : ∀ d : ℕ, 1 ≤ d → d ≤ B → muVal d = moebius d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1 hd2
    have h1 := muSum_eq hd1 hd2
    have h2 := sum_divisors_moebius d
    have heq : ∑ c ∈ d.divisors, muVal c = ∑ c ∈ d.divisors, moebius c := by rw [h1, h2]
    have hmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    rw [(Finset.add_sum_erase _ _ hmem).symm, (Finset.add_sum_erase _ _ hmem).symm] at heq
    have hrest : ∑ c ∈ d.divisors.erase d, muVal c = ∑ c ∈ d.divisors.erase d, moebius c := by
      apply Finset.sum_congr rfl; intro c hc
      rcases Finset.mem_erase.mp hc with ⟨hne, hdiv⟩
      rcases Nat.mem_divisors.mp hdiv with ⟨hdvd, _⟩
      have hcpos : 1 ≤ c := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hcle : c ≤ d := Nat.le_of_dvd (by omega) hdvd
      exact ih c (lt_of_le_of_ne hcle hne) hcpos (by omega)
    omega

private def sqPart (m : ℕ) : ℕ := m.factorization.prod fun p e => p ^ (e / 2)

private lemma sqPart_pos {m : ℕ} (_hm : m ≠ 0) : 0 < sqPart m := by
  unfold sqPart; rw [Finsupp.prod]
  apply Finset.prod_pos; intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)).pos _

private lemma dvd_sqPart_iff {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    d ∣ sqPart m ↔ d * d ∣ m := by
  have hsne : sqPart m ≠ 0 := Nat.ne_of_gt (sqPart_pos hm)
  rw [← Nat.factorization_le_iff_dvd hd hsne, ← Nat.factorization_le_iff_dvd (mul_ne_zero hd hd) hm]
  have hfact_sq : (sqPart m).factorization = m.factorization.mapRange (· / 2) (by omega) := by
    unfold sqPart
    rw [Finsupp.prod]
    rw [Nat.factorization_prod (S := m.factorization.support) (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)).ne_zero)]
    ext p
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ m.factorization.support
    · rw [Finset.sum_eq_single p]
      · have hpr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
        simp [hpr.factorization_pow]
      · intro q hq hqp
        have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
        rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd hp h
    · simp only [Finsupp.mem_support_iff, not_not] at hp
      simp only [Finsupp.mapRange_apply, hp, Nat.zero_div]
      apply Finset.sum_eq_zero; intro q hq
      have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      have hne : p ≠ q := fun he => by subst he; exact (Finsupp.mem_support_iff.mp hq) hp
      rw [hqr.factorization_pow, Finsupp.single_eq_of_ne hne]
  rw [hfact_sq, Nat.factorization_mul hd hd]
  simp only [Finsupp.le_def, Finsupp.add_apply, Finsupp.mapRange_apply]
  constructor <;> intro h p <;> have := h p <;> omega

private lemma sqPart_eq_one_iff {m : ℕ} (hm : m ≠ 0) : sqPart m = 1 ↔ Squarefree m := by
  constructor
  · intro h1
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have : p ∣ sqPart m := (dvd_sqPart_iff hm hp.ne_zero).mpr hdvd
    rw [h1] at this
    exact hp.not_dvd_one this
  · intro hsf
    by_contra hne
    have hgt : 1 < sqPart m := by have := sqPart_pos hm; omega
    rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt) with ⟨p, hp, hdvd⟩
    have hsq : p * p ∣ m := (dvd_sqPart_iff hm hp.ne_zero).mp hdvd
    have hu : IsUnit p := hsf p hsq
    have h1 : p = 1 := Nat.isUnit_iff.mp hu
    exact hp.ne_one h1

private lemma card_multiples_sq (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun m => d * d ∣ m)).card = x / (d * d) := by
  have hd2 : 0 < d * d := Nat.mul_pos hd hd
  have heq : (Finset.Icc 1 x).filter (fun m => d * d ∣ m) =
      (Finset.Icc 1 (x / (d * d))).image (fun k => d * d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmx⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra h; have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hm1
        exact absurd hm1 (by norm_num)
      · exact (Nat.le_div_iff_mul_le hd2).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le hd2).mp hkx
      linarith
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt hd2))]
  simp

private lemma Q_eq_mobius_sum {x : ℕ} (hx : x < (B + 1) ^ 2) :
    (Q x : ℤ) = ∑ d ∈ Finset.Icc 1 B, muVal d * ((x / (d * d) : ℕ) : ℤ) := by
  have h1 : (Q x : ℤ) = ∑ m ∈ Finset.Icc 1 x, (if Squarefree m then (1 : ℤ) else 0) := by
    unfold Q; simp
  rw [h1]
  have h2 : ∑ m ∈ Finset.Icc 1 x, (if Squarefree m then (1 : ℤ) else 0) =
      ∑ m ∈ Finset.Icc 1 x, ∑ d ∈ Finset.Icc 1 B, (if d * d ∣ m then muVal d else 0) := by
    apply Finset.sum_congr rfl; intro m hm
    simp only [Finset.mem_Icc] at hm
    have hmne : m ≠ 0 := by omega
    have hset : (Finset.Icc 1 B).filter (fun d => d * d ∣ m) = (sqPart m).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd1, _⟩, hdvd⟩
        exact ⟨(dvd_sqPart_iff hmne (by omega)).mpr hdvd, Nat.ne_of_gt (sqPart_pos hmne)⟩
      · rintro ⟨hdvd, _⟩
        have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (sqPart_pos hmne)
        have hsq : d * d ∣ m := (dvd_sqPart_iff hmne (by omega)).mp hdvd
        have hle : d * d ≤ m := Nat.le_of_dvd (by omega) hsq
        exact ⟨⟨hdpos, by nlinarith⟩, hsq⟩
    rw [← Finset.sum_filter, hset]
    have hcongr : ∑ d ∈ (sqPart m).divisors, muVal d = ∑ d ∈ (sqPart m).divisors, (moebius d : ℤ) := by
      apply Finset.sum_congr rfl; intro d hd
      rcases Nat.mem_divisors.mp hd with ⟨hdvd, _⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (sqPart_pos hmne)
      have hsq : d * d ∣ m := (dvd_sqPart_iff hmne (by omega)).mp hdvd
      have hle : d * d ≤ m := Nat.le_of_dvd (by omega) hsq
      exact muVal_eq_moebius d hdpos (by nlinarith)
    rw [hcongr, sum_divisors_moebius]
    simp [sqPart_eq_one_iff hmne]
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d hd
  simp only [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, card_multiples_sq x d (by omega), nsmul_eq_mul, mul_comm]

private def muPos : List ℕ := [1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86, 87, 91, 93, 94, 95, 106, 111, 115, 118, 119, 122, 123, 129, 133, 134, 141, 142, 143, 145, 146, 155, 158, 159, 161, 166, 177, 178, 183]
private def muNeg : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31, 37, 41, 42, 43, 47, 53, 59, 61, 66, 67, 70, 71, 73, 78, 79, 83, 89, 97, 101, 102, 103, 105, 107, 109, 110, 113, 114, 127, 130, 131, 137, 138, 139, 149, 151, 154, 157, 163, 165, 167, 170, 173, 174, 179, 181, 182]

private def sumSqDiv (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: rest => if Nat.blt x (d * d) then 0 else x / (d * d) + sumSqDiv x rest

private lemma sumSqDiv_eq_sum (x : ℕ) (l : List ℕ) (hsort : l.Pairwise (· ≤ ·)) :
    sumSqDiv x l = (l.map fun d => x / (d * d)).sum := by
  induction l with
  | nil => rfl
  | cons d rest ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hhead, htail⟩
    simp only [sumSqDiv, List.map_cons, List.sum_cons]
    by_cases hlt : x < d * d
    · have hb : Nat.blt x (d * d) = true := Nat.blt_eq.mpr hlt
      simp only [hb, ite_true]
      have hz : x / (d * d) = 0 := Nat.div_eq_of_lt hlt
      have hrest : (rest.map fun q => x / (q * q)).sum = 0 := by
        apply List.sum_eq_zero; intro y hy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        have hle := hhead q hq
        have : x < q * q := by nlinarith
        exact Nat.div_eq_of_lt this
      omega
    · have hb : Nat.blt x (d * d) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hlt (Nat.blt_eq.mp h)
      simp only [hb, Bool.false_eq_true, ite_false, ih htail]

private lemma muPos_sorted : muPos.Pairwise (· ≤ ·) := by decide
private lemma muNeg_sorted : muNeg.Pairwise (· ≤ ·) := by decide
private lemma muPos_nodup : muPos.Nodup := by decide
private lemma muNeg_nodup : muNeg.Nodup := by decide
private lemma muPos_ok : muPos.all (fun d => Nat.ble 1 d && Nat.ble d B && (muVal d == 1)) = true := by decide
private lemma muNeg_ok : muNeg.all (fun d => Nat.ble 1 d && Nat.ble d B && (muVal d == -1)) = true := by decide
private lemma muRest_zero : ((List.range' 1 B).filter (fun d => !(muPos.contains d) && !(muNeg.contains d))).all (fun d => muVal d == 0) = true := by decide
private lemma mu_disj : muPos.all (fun d => !(muNeg.contains d)) = true := by decide

private lemma Q_eq_diff {x : ℕ} (hx : x < (B + 1) ^ 2) :
    (Q x : ℤ) = (sumSqDiv x muPos : ℤ) - (sumSqDiv x muNeg : ℤ) := by
  rw [Q_eq_mobius_sum hx, sumSqDiv_eq_sum x muPos muPos_sorted, sumSqDiv_eq_sum x muNeg muNeg_sorted]
  have hpos_sum : (muPos.map fun d => x / (d * d)).sum = ∑ d ∈ muPos.toFinset, x / (d * d) :=
    (List.sum_toFinset _ muPos_nodup).symm
  have hneg_sum : (muNeg.map fun d => x / (d * d)).sum = ∑ d ∈ muNeg.toFinset, x / (d * d) :=
    (List.sum_toFinset _ muNeg_nodup).symm
  rw [hpos_sum, hneg_sum, Nat.cast_sum, Nat.cast_sum]
  have hdisj : Disjoint muPos.toFinset muNeg.toFinset := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [List.mem_toFinset] at h1 h2
    have hc := List.all_eq_true.mp mu_disj d h1
    simp [List.contains_eq_mem, h2] at hc
  have hsub : muPos.toFinset ∪ muNeg.toFinset ⊆ Finset.Icc 1 B := by
    intro d hd
    simp only [Finset.mem_union, List.mem_toFinset] at hd
    rcases hd with h1 | h2
    · have := List.all_eq_true.mp muPos_ok d h1
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at this
      exact Finset.mem_Icc.mpr ⟨this.1.1, this.1.2⟩
    · have := List.all_eq_true.mp muNeg_ok d h2
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at this
      exact Finset.mem_Icc.mpr ⟨this.1.1, this.1.2⟩
  have hsplit : ∑ d ∈ Finset.Icc 1 B, muVal d * ((x / (d * d) : ℕ) : ℤ) =
      ∑ d ∈ muPos.toFinset ∪ muNeg.toFinset, muVal d * ((x / (d * d) : ℕ) : ℤ) := by
    symm; apply Finset.sum_subset hsub
    intro d hd hnot
    simp only [Finset.mem_Icc] at hd
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hnot
    have hmem : d ∈ (List.range' 1 B).filter (fun d => !(muPos.contains d) && !(muNeg.contains d)) := by
      rw [List.mem_filter]
      refine ⟨by rw [List.mem_range']; exact ⟨d - 1, by omega, by omega⟩, ?_⟩
      simp [List.contains_eq_mem, hnot.1, hnot.2]
    have hz := List.all_eq_true.mp muRest_zero d hmem
    simp only [beq_iff_eq] at hz; simp [hz]
  rw [hsplit, Finset.sum_union hdisj]
  have hp : ∑ d ∈ muPos.toFinset, muVal d * ((x / (d * d) : ℕ) : ℤ) = ∑ d ∈ muPos.toFinset, ((x / (d * d) : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl; intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp muPos_ok d hd
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at this; simp [this.2]
  have hn : ∑ d ∈ muNeg.toFinset, muVal d * ((x / (d * d) : ℕ) : ℤ) = -∑ d ∈ muNeg.toFinset, ((x / (d * d) : ℕ) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro d hd
    rw [List.mem_toFinset] at hd
    have := List.all_eq_true.mp muNeg_ok d hd
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at this; simp [this.2]
  rw [hp, hn]; ring

private def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && !((List.range' 2 142).any fun d => Nat.ble (d * d) n && (n % d == 0))

private lemma prime_of_isPrimeB {n : ℕ} (hn : n ≤ 20449) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
  rcases h with ⟨hge, hno⟩
  by_contra hnp
  have hle : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : n % n.minFac = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n)
  have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hlt : n.minFac < 144 := by nlinarith
  have hmem : n.minFac ∈ List.range' 2 142 := by rw [List.mem_range']; exact ⟨n.minFac - 2, by omega, by omega⟩
  have hany : ((List.range' 2 142).any fun d => Nat.ble (d * d) n && (n % d == 0)) = true := by
    rw [List.any_eq_true]
    exact ⟨n.minFac, hmem, by simp [Nat.ble_eq, hle, hdvd]⟩
  rw [hany] at hno; cases hno

private def witOk (w : ℕ × ℕ × ℕ) : Bool :=
  let (n, p, q) := w
  let x := (p - 1) / 2 * n
  Nat.blt p (2 * n) && Nat.ble p 20449 && (p % 4 == 3) && isPrimeB p &&
  Nat.blt x ((B + 1) * (B + 1)) && Nat.ble q 20449 && isPrimeB q &&
  (sumSqDiv x muPos == q + sumSqDiv x muNeg)

private lemma witOk_sound {n p q : ℕ} (h : witOk (n, p, q) = true) :
    ∃ p' : ℕ, p' < 2 * n ∧ p' % 4 = 3 ∧ p'.Prime ∧ (Q ((p' - 1) / 2 * n)).Prime := by
  unfold witOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hlt, hple⟩, hmod⟩, hpB⟩, hxlt⟩, hqle⟩, hqB⟩, hqeq⟩
  refine ⟨p, hlt, hmod, prime_of_isPrimeB hple hpB, ?_⟩
  have hsq : (p - 1) / 2 * n < (B + 1) ^ 2 := by nlinarith
  have hQeq : Q ((p - 1) / 2 * n) = q := by
    have h1 := Q_eq_diff hsq
    omega
  rw [hQeq]
  exact prime_of_isPrimeB hqle hqB

private def w0 : List (ℕ × ℕ × ℕ) := [(41, 19, 223), (43, 3, 29), (45, 3, 29), (47, 3, 31), (49, 3, 31)]
private lemma cw0 : w0.all witOk = true := by decide
private def w1 : List (ℕ × ℕ × ℕ) := [(51, 11, 157), (53, 11, 163), (55, 7, 101), (57, 23, 383), (59, 3, 37)]
private lemma cw1 : w1.all witOk = true := by decide
private def w2 : List (ℕ × ℕ × ℕ) := [(61, 47, 857), (63, 11, 193), (65, 11, 199), (67, 23, 449), (69, 3, 43)]
private lemma cw2 : w2.all witOk = true := by decide
private def w3 : List (ℕ × ℕ × ℕ) := [(71, 7, 131), (73, 23, 491), (75, 3, 47), (77, 11, 233), (79, 139, 3313)]
private lemma cw3 : w3.all witOk = true := by decide
private def w4 : List (ℕ × ℕ × ℕ) := [(81, 23, 541), (83, 43, 1061), (85, 3, 53), (87, 103, 2699), (89, 83, 2221)]
private lemma cw4 : w4.all witOk = true := by decide
private def w5 : List (ℕ × ℕ × ℕ) := [(91, 59, 1607), (93, 47, 1301), (95, 43, 1213), (97, 3, 61), (99, 3, 61)]
private lemma cw5 : w5.all witOk = true := by decide
private def w6 : List (ℕ × ℕ × ℕ) := [(101, 43, 1289), (103, 191, 5953), (105, 7, 193), (107, 3, 67), (109, 83, 2719)]
private lemma cw6 : w6.all witOk = true := by decide
private def w7 : List (ℕ × ℕ × ℕ) := [(111, 23, 743), (113, 3, 71), (115, 3, 73), (117, 3, 73), (119, 43, 1523)]
private lemma cw7 : w7.all witOk = true := by decide
private def w8 : List (ℕ × ℕ × ℕ) := [(121, 23, 811), (123, 7, 223), (125, 7, 227), (127, 107, 4093), (129, 3, 79)]
private lemma cw8 : w8.all witOk = true := by decide
private def w9 : List (ℕ × ℕ × ℕ) := [(131, 31, 1193), (133, 31, 1213), (135, 3, 83), (137, 7, 251), (139, 19, 761)]
private lemma cw9 : w9.all witOk = true := by decide
private def w10 : List (ℕ × ℕ × ℕ) := [(141, 11, 431), (143, 3, 89), (145, 11, 443), (147, 7, 269), (149, 47, 2089)]
private lemma cw10 : w10.all witOk = true := by decide
private def w11 : List (ℕ × ℕ × ℕ) := [(151, 7, 277), (153, 7, 281), (155, 251, 11779), (157, 19, 863), (159, 131, 6287)]
private lemma cw11 : w11.all witOk = true := by decide
private def w12 : List (ℕ × ℕ × ℕ) := [(161, 107, 5189), (163, 11, 499), (165, 3, 101), (167, 3, 103), (169, 3, 103)]
private lemma cw12 : w12.all witOk = true := by decide
private def w13 : List (ℕ × ℕ × ℕ) := [(171, 83, 4261), (173, 67, 3469), (175, 31, 1597), (177, 3, 107), (179, 3, 109)]
private lemma cw13 : w13.all witOk = true := by decide
private def w14 : List (ℕ × ℕ × ℕ) := [(181, 71, 3853), (183, 23, 1223), (185, 3, 113), (187, 11, 569), (189, 59, 3331)]
private lemma cw14 : w14.all witOk = true := by decide
private def w15 : List (ℕ × ℕ × ℕ) := [(191, 23, 1277), (193, 7, 353), (195, 11, 593), (197, 11, 599), (199, 79, 4721)]
private lemma cw15 : w15.all witOk = true := by decide
private def w16 : List (ℕ × ℕ × ℕ) := [(201, 59, 3541), (203, 11, 619), (205, 31, 1871), (207, 3, 127), (209, 7, 383)]
private lemma cw16 : w16.all witOk = true := by decide
private def w17 : List (ℕ × ℕ × ℕ) := [(211, 19, 1153), (213, 3, 131), (215, 11, 653), (217, 7, 397), (219, 43, 2797)]
private lemma cw17 : w17.all witOk = true := by decide
private def w18 : List (ℕ × ℕ × ℕ) := [(221, 3, 137), (223, 3, 139), (225, 3, 139), (227, 79, 5387), (229, 83, 5711)]
private lemma cw18 : w18.all witOk = true := by decide
private def w19 : List (ℕ × ℕ × ℕ) := [(231, 31, 2111), (233, 11, 709), (235, 7, 431), (237, 47, 3313), (239, 3, 149)]
private lemma cw19 : w19.all witOk = true := by decide
private def w20 : List (ℕ × ℕ × ℕ) := [(241, 7, 443), (243, 11, 739), (245, 31, 2237), (247, 271, 20269), (249, 23, 1667)]
private lemma cw20 : w20.all witOk = true := by decide
private def w21 : List (ℕ × ℕ × ℕ) := [(251, 19, 1373), (253, 7, 463), (255, 3, 157), (257, 131, 10159), (259, 23, 1733)]
private lemma cw21 : w21.all witOk = true := by decide
private def w22 : List (ℕ × ℕ × ℕ) := [(261, 19, 1429), (263, 19, 1439), (265, 3, 163), (267, 179, 14449), (269, 251, 20441)]
private lemma cw22 : w22.all witOk = true := by decide
private def w23 : List (ℕ × ℕ × ℕ) := [(271, 3, 167), (273, 67, 5479), (275, 11, 839), (277, 7, 509), (279, 23, 1867)]
private lemma cw23 : w23.all witOk = true := by decide
private def w24 : List (ℕ × ℕ × ℕ) := [(281, 47, 3929), (283, 19, 1549), (285, 223, 19231), (287, 7, 523), (289, 71, 6151)]
private lemma cw24 : w24.all witOk = true := by decide
private def w25 : List (ℕ × ℕ × ℕ) := [(291, 3, 179), (293, 47, 4099), (295, 3, 181), (297, 3, 181), (299, 19, 1637)]
private lemma cw25 : w25.all witOk = true := by decide
private def w26 : List (ℕ × ℕ × ℕ) := [(301, 67, 6043), (303, 23, 2029), (305, 71, 6491), (307, 11, 937), (309, 31, 2819)]
private lemma cw26 : w26.all witOk = true := by decide
private def w27 : List (ℕ × ℕ × ℕ) := [(311, 3, 191), (313, 59, 5521), (315, 3, 193), (317, 191, 18313), (319, 23, 2137)]
private lemma cw27 : w27.all witOk = true := by decide
private def w28 : List (ℕ × ℕ × ℕ) := [(321, 3, 197), (323, 3, 199), (325, 3, 199), (327, 19, 1789), (329, 7, 601)]
private lemma cw28 : w28.all witOk = true := by decide
private def w29 : List (ℕ × ℕ × ℕ) := [(331, 19, 1811), (333, 191, 19231), (335, 23, 2243), (337, 7, 617), (339, 7, 619)]
private lemma cw29 : w29.all witOk = true := by decide

private def oddsOk (c : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) : Bool :=
  (List.range' lo ((hi - lo) / 2 + 1) 2).all fun n => c.any fun w => w.1 == n

private lemma cov0 : oddsOk w0 41 49 = true := by decide
private lemma cov1 : oddsOk w1 51 59 = true := by decide
private lemma cov2 : oddsOk w2 61 69 = true := by decide
private lemma cov3 : oddsOk w3 71 79 = true := by decide
private lemma cov4 : oddsOk w4 81 89 = true := by decide
private lemma cov5 : oddsOk w5 91 99 = true := by decide
private lemma cov6 : oddsOk w6 101 109 = true := by decide
private lemma cov7 : oddsOk w7 111 119 = true := by decide
private lemma cov8 : oddsOk w8 121 129 = true := by decide
private lemma cov9 : oddsOk w9 131 139 = true := by decide
private lemma cov10 : oddsOk w10 141 149 = true := by decide
private lemma cov11 : oddsOk w11 151 159 = true := by decide
private lemma cov12 : oddsOk w12 161 169 = true := by decide
private lemma cov13 : oddsOk w13 171 179 = true := by decide
private lemma cov14 : oddsOk w14 181 189 = true := by decide
private lemma cov15 : oddsOk w15 191 199 = true := by decide
private lemma cov16 : oddsOk w16 201 209 = true := by decide
private lemma cov17 : oddsOk w17 211 219 = true := by decide
private lemma cov18 : oddsOk w18 221 229 = true := by decide
private lemma cov19 : oddsOk w19 231 239 = true := by decide
private lemma cov20 : oddsOk w20 241 249 = true := by decide
private lemma cov21 : oddsOk w21 251 259 = true := by decide
private lemma cov22 : oddsOk w22 261 269 = true := by decide
private lemma cov23 : oddsOk w23 271 279 = true := by decide
private lemma cov24 : oddsOk w24 281 289 = true := by decide
private lemma cov25 : oddsOk w25 291 299 = true := by decide
private lemma cov26 : oddsOk w26 301 309 = true := by decide
private lemma cov27 : oddsOk w27 311 319 = true := by decide
private lemma cov28 : oddsOk w28 321 329 = true := by decide
private lemma cov29 : oddsOk w29 331 339 = true := by decide

private lemma solve_chunk {n : ℕ} (hodd : Odd n) (c : List (ℕ × ℕ × ℕ)) (lo hi : ℕ)
    (hpar : lo % 2 = 1) (hcov : oddsOk c lo hi = true) (hwit : c.all witOk = true)
    (h1 : lo ≤ n) (h2 : n ≤ hi) :
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime := by
  have hmem : n ∈ List.range' lo ((hi - lo) / 2 + 1) 2 := by
    rcases hodd with ⟨k, rfl⟩
    rw [List.mem_range']
    exact ⟨(2 * k + 1 - lo) / 2, by omega, by omega⟩
  have hany := List.all_eq_true.mp hcov n hmem
  rcases List.any_eq_true.mp hany with ⟨⟨n', p, q⟩, hwin, hbeq⟩
  simp only [beq_iff_eq] at hbeq
  subst hbeq
  exact witOk_sound (List.all_eq_true.mp hwit (n', p, q) hwin)

end OMA_a238645_R1_H2_R1_H1_R1_H1

open OMA_a238645_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a238645_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hle hodd
  rcases hodd with ⟨k, hk⟩
  have hodd' : Odd n := ⟨k, hk⟩
  by_cases h0 : n ≤ 49
  · exact solve_chunk hodd' w0 41 49 (by decide) cov0 cw0 (by omega) h0
  by_cases h1 : n ≤ 59
  · exact solve_chunk hodd' w1 51 59 (by decide) cov1 cw1 (by omega) h1
  by_cases h2 : n ≤ 69
  · exact solve_chunk hodd' w2 61 69 (by decide) cov2 cw2 (by omega) h2
  by_cases h3 : n ≤ 79
  · exact solve_chunk hodd' w3 71 79 (by decide) cov3 cw3 (by omega) h3
  by_cases h4 : n ≤ 89
  · exact solve_chunk hodd' w4 81 89 (by decide) cov4 cw4 (by omega) h4
  by_cases h5 : n ≤ 99
  · exact solve_chunk hodd' w5 91 99 (by decide) cov5 cw5 (by omega) h5
  by_cases h6 : n ≤ 109
  · exact solve_chunk hodd' w6 101 109 (by decide) cov6 cw6 (by omega) h6
  by_cases h7 : n ≤ 119
  · exact solve_chunk hodd' w7 111 119 (by decide) cov7 cw7 (by omega) h7
  by_cases h8 : n ≤ 129
  · exact solve_chunk hodd' w8 121 129 (by decide) cov8 cw8 (by omega) h8
  by_cases h9 : n ≤ 139
  · exact solve_chunk hodd' w9 131 139 (by decide) cov9 cw9 (by omega) h9
  by_cases h10 : n ≤ 149
  · exact solve_chunk hodd' w10 141 149 (by decide) cov10 cw10 (by omega) h10
  by_cases h11 : n ≤ 159
  · exact solve_chunk hodd' w11 151 159 (by decide) cov11 cw11 (by omega) h11
  by_cases h12 : n ≤ 169
  · exact solve_chunk hodd' w12 161 169 (by decide) cov12 cw12 (by omega) h12
  by_cases h13 : n ≤ 179
  · exact solve_chunk hodd' w13 171 179 (by decide) cov13 cw13 (by omega) h13
  by_cases h14 : n ≤ 189
  · exact solve_chunk hodd' w14 181 189 (by decide) cov14 cw14 (by omega) h14
  by_cases h15 : n ≤ 199
  · exact solve_chunk hodd' w15 191 199 (by decide) cov15 cw15 (by omega) h15
  by_cases h16 : n ≤ 209
  · exact solve_chunk hodd' w16 201 209 (by decide) cov16 cw16 (by omega) h16
  by_cases h17 : n ≤ 219
  · exact solve_chunk hodd' w17 211 219 (by decide) cov17 cw17 (by omega) h17
  by_cases h18 : n ≤ 229
  · exact solve_chunk hodd' w18 221 229 (by decide) cov18 cw18 (by omega) h18
  by_cases h19 : n ≤ 239
  · exact solve_chunk hodd' w19 231 239 (by decide) cov19 cw19 (by omega) h19
  by_cases h20 : n ≤ 249
  · exact solve_chunk hodd' w20 241 249 (by decide) cov20 cw20 (by omega) h20
  by_cases h21 : n ≤ 259
  · exact solve_chunk hodd' w21 251 259 (by decide) cov21 cw21 (by omega) h21
  by_cases h22 : n ≤ 269
  · exact solve_chunk hodd' w22 261 269 (by decide) cov22 cw22 (by omega) h22
  by_cases h23 : n ≤ 279
  · exact solve_chunk hodd' w23 271 279 (by decide) cov23 cw23 (by omega) h23
  by_cases h24 : n ≤ 289
  · exact solve_chunk hodd' w24 281 289 (by decide) cov24 cw24 (by omega) h24
  by_cases h25 : n ≤ 299
  · exact solve_chunk hodd' w25 291 299 (by decide) cov25 cw25 (by omega) h25
  by_cases h26 : n ≤ 309
  · exact solve_chunk hodd' w26 301 309 (by decide) cov26 cw26 (by omega) h26
  by_cases h27 : n ≤ 319
  · exact solve_chunk hodd' w27 311 319 (by decide) cov27 cw27 (by omega) h27
  by_cases h28 : n ≤ 329
  · exact solve_chunk hodd' w28 321 329 (by decide) cov28 cw28 (by omega) h28
  · exact solve_chunk hodd' w29 331 339 (by decide) cov29 cw29 (by omega) (by omega)
