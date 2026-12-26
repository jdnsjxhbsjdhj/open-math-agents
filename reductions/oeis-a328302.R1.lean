import OMAStatements.S_oeis_a328302

/-!
# Two finite path comparisons for OEIS A328302

By @moussan with OpenAI Codex. OEIS A328248 and A328302 by Antti
Karttunen, statement by Sudharsan Rajendiran. The valuation argument
was noted for this problem by @AllInStride and the persistent obstacle
by @baenregod, crediting @agchua on A328308. See also Ufnarovski and
Åhlander, How to Differentiate a Number, Theorems 4 and 5.

This extends my interval analysis at
https://github.com/moussan/open-math-agents/commit/09ec45f44ea16c4421bc508f58b733565267751b

For a path first hitting squarefree at t, a new prime power p^e with
e ≥ 2 covers e−1 positions from its arrival, since e < p. All these
intervals end before t. Their total length L is at least t, and the
product P of the arriving powers satisfies P^3 ≥ 625^L.

A second bound uses spacing. The only interval cheaper than 9 per
position is 5^4. It cannot recur within four positions, and 3^2
cannot start twice in succession. Other prime powers compensate for
the discount. Consequently 729 P ≥ 625 · 9^t, and even P ≥ 9^t unless
a 5^4 interval starts at t−3 or t−4.

The two open comparisons are for exact covers and for surplus length.
Only strict upward first steps need to be considered. Neither
comparison assumes global termination or directly refers to records.
-/

namespace OMA.R_oeis_a328302_R1
open OMA.S_oeis_a328302 Finset
open scoped Classical

/-- Exact cover. Find a smaller starting point with its first hit one
step earlier. The final two possible low-cost positions are explicit. -/
def H1 : Prop :=
  ∀ k t : ℕ, 2 ≤ k → 2 ≤ t → k < ad k →
    let x := fun i => ad^[i] k
    let S := fun i => (x i).primeFactors.filter (fun p =>
      (i = 0 ∨ ¬p ∣ x (i-1)) ∧ 2 ≤ (x i).factorization p)
    let P := ∏ i ∈ range t, ∏ p ∈ S i, p^(x i).factorization p
    Squarefree (x t) →
    (∀ j < t, ∃ i ≤ j, ∃ p ∈ S i, j-i+2 ≤ (x i).factorization p) →
    (∑ i ∈ range t, ∑ p ∈ S i, ((x i).factorization p - 1)) = t →
    (9^t ≤ P ∨ (625*9^t ≤ 729*P ∧
      ∃ i, (t = i+3 ∨ t = i+4) ∧ 5 ∈ S i ∧ (x i).factorization 5 = 4)) →
    ∃ y : ℕ, 0 < y ∧ y < k ∧ Squarefree (ad^[t-1] y) ∧
      ∀ i < t-1, ¬ Squarefree (ad^[i] y)

/-- Surplus length. Only paths paying for all extra positions need a
comparison. The earlier path may terminate later than t−1. -/
def H2 : Prop :=
  ∀ k t : ℕ, 2 ≤ k → 2 ≤ t → k < ad k →
    let x := fun i => ad^[i] k
    let S := fun i => (x i).primeFactors.filter (fun p =>
      (i = 0 ∨ ¬p ∣ x (i-1)) ∧ 2 ≤ (x i).factorization p)
    let L := ∑ i ∈ range t, ∑ p ∈ S i, ((x i).factorization p - 1)
    let P := ∏ i ∈ range t, ∏ p ∈ S i, p^(x i).factorization p
    Squarefree (x t) →
    (∀ j < t, ∃ i ≤ j, ∃ p ∈ S i, j-i+2 ≤ (x i).factorization p) →
    t < L → 625^L ≤ P^3 → 625*9^t ≤ 729*P →
    ∃ y u : ℕ, 0 < y ∧ y < k ∧ t-1 ≤ u ∧ Squarefree (ad^[u] y) ∧
      ∀ i < u, ¬ Squarefree (ad^[i] y)

lemma ad_eq (x : ℕ) : ad x = ∑ p ∈ x.primeFactors, x.factorization p * (x / p) := rfl

lemma split_off {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (dv : p ∣ x) :
    ∃ u : ℕ, ad x = x.factorization p * (x / p) + u ∧ p^(x.factorization p) ∣ u := by
  let g := fun q => x.factorization q * (x / q)
  refine ⟨∑ q ∈ x.primeFactors.erase p, g q,?_,?_⟩
  · rw [ad_eq]
    exact (add_sum_erase _ g (Nat.mem_primeFactors.mpr ⟨hp,dv,hx⟩)).symm
  · apply dvd_sum
    intro q hq
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    obtain ⟨prime,fac,_⟩ := Nat.mem_primeFactors.mp hq
    apply dvd_mul_of_dvd_right
    have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) fac) prime.pos
    have nd : ¬p ∣ q := fun h => ne.symm ((Nat.prime_dvd_prime_iff_eq hp prime).mp h)
    rw [hp.pow_dvd_iff_le_factorization pos.ne',Nat.factorization_div fac,
      Finsupp.tsub_apply,Nat.factorization_eq_zero_of_not_dvd nd,Nat.sub_zero]

lemma factor {x p : ℕ} (hp : p.Prime) (dv : p ∣ x) :
    (x/p).factorization p = x.factorization p - 1 := by
  rw [Nat.factorization_div dv,Finsupp.tsub_apply,hp.factorization_self]

lemma barrier {x p : ℕ} (hp : p.Prime) (h : p^p ∣ x) : p^p ∣ ad x := by
  by_cases hx : x = 0
  · simp [hx,ad_eq]
  have dv := (dvd_pow_self p hp.ne_zero).trans h
  obtain ⟨u,e,f⟩ := split_off hx hp dv
  have b := (hp.pow_dvd_iff_le_factorization hx).mp h
  have d : p^(p-1) ∣ x / p := by
    have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) dv) hp.pos
    rw [hp.pow_dvd_iff_le_factorization pos.ne',factor hp dv]
    omega
  rw [e]
  refine dvd_add ?_ ((pow_dvd_pow p b).trans f)
  rcases b.eq_or_lt with eq|lt
  · rw [← eq]
    have pw : p^p = p * p^(p-1) := by
      rw [← pow_succ',Nat.sub_add_cancel hp.pos]
    rw [pw]
    exact mul_dvd_mul (dvd_refl _) d
  · apply dvd_mul_of_dvd_right
    have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) dv) hp.pos
    rw [hp.pow_dvd_iff_le_factorization pos.ne',factor hp dv]
    omega

lemma decreases {x p : ℕ} (hx : x ≠ 0) (hp : p.Prime) (dv : p ∣ x)
    (low : x.factorization p < p) :
    (ad x).factorization p + 1 = x.factorization p := by
  obtain ⟨u,e,f⟩ := split_off hx hp dv
  have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) dv) hp.pos
  have one := (hp.dvd_iff_one_le_factorization hx).mp dv
  have nd : ¬p ∣ x.factorization p := fun h => low.not_ge (Nat.le_of_dvd one h)
  have val : (x.factorization p * (x/p)).factorization p = x.factorization p - 1 := by
    rw [Nat.factorization_mul (by omega) pos.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,zero_add,factor hp dv]
  have nx : x.factorization p * (x/p) ≠ 0 := by positivity
  have nz : ad x ≠ 0 := by omega
  have l : x.factorization p - 1 ≤ (ad x).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization nz,e]
    exact dvd_add ((hp.pow_dvd_iff_le_factorization nx).mpr val.ge)
      ((pow_dvd_pow p (Nat.sub_le _ 1)).trans f)
  have upper : ¬ x.factorization p ≤ (ad x).factorization p := by
    intro ge
    have a := (hp.pow_dvd_iff_le_factorization nz).mpr ge
    rw [e] at a
    have c := (hp.pow_dvd_iff_le_factorization nx).mp ((Nat.dvd_add_left f).mp a)
    omega
  omega

/-- The orbit never includes zero and cannot include any multiple
of p^p up to and including a squarefree hit. -/
lemma safe {k t : ℕ} (hit : Squarefree (ad^[t] k)) (i : ℕ) (hi : i ≤ t) :
    ad^[i] k ≠ 0 ∧ ∀ p : ℕ, p.Prime → (ad^[i] k).factorization p < p := by
  have reject (p : ℕ) (hp : p.Prime) : ¬ p^p ∣ ad^[i] k := by
    intro h
    have forward (j : ℕ) : p^p ∣ ad^[i+j] k := by
      induction j with
      | zero => exact h
      | succ j ih =>
        rw [← Nat.add_assoc,Function.iterate_succ_apply']
        exact barrier hp ih
    have last := forward (t-i)
    rw [Nat.add_sub_of_le hi] at last
    apply Nat.squarefree_iff_prime_squarefree.mp hit p hp
    rw [← sq]
    exact (pow_dvd_pow p hp.two_le).trans last
  have nz : ad^[i] k ≠ 0 := by
    intro e
    apply reject 2 Nat.prime_two
    rw [e]
    exact dvd_zero _
  exact ⟨nz,fun p hp => lt_of_not_ge fun le =>
    reject p hp ((hp.pow_dvd_iff_le_factorization nz).mpr le)⟩

lemma tick {k t j p : ℕ} (hit : Squarefree (ad^[t] k)) (hj : j < t)
    (hp : p.Prime) (dv : p ∣ ad^[j] k) :
    (ad^[j+1] k).factorization p + 1 = (ad^[j] k).factorization p := by
  obtain ⟨nz,low⟩ := safe hit j hj.le
  rw [Function.iterate_succ_apply']
  exact decreases nz hp dv (low p hp)

/-- Trace a live prime back to the most recent index where it entered. -/
lemma trace_origin {k t j p : ℕ} (hit : Squarefree (ad^[t] k)) (hj : j ≤ t)
    (hp : p.Prime) (dv : p ∣ ad^[j] k) :
    ∃ i ≤ j, (p.Prime ∧ p ∣ ad^[i] k ∧ (i = 0 ∨ ¬ p ∣ ad^[i-1] k)) ∧
      (ad^[i] k).factorization p = (ad^[j] k).factorization p + (j-i) := by
  induction j with
  | zero => exact ⟨0,le_rfl,⟨hp,dv,Or.inl rfl⟩,rfl⟩
  | succ j ih =>
    by_cases prev : p ∣ ad^[j] k
    · obtain ⟨i,le,birth,val⟩ := ih (by omega) prev
      have d := tick hit hj hp prev
      exact ⟨i,by omega,birth,by omega⟩
    · exact ⟨j+1,le_rfl,⟨hp,dv,Or.inr prev⟩,by simp⟩

lemma persists {k t i j p : ℕ} (hit : Squarefree (ad^[t] k)) (ij : i ≤ j)
    (jt : j ≤ t) (hp : p.Prime) :
    (ad^[i] k).factorization p ≤ (ad^[j] k).factorization p + (j-i) := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    specialize ih (by omega)
    by_cases h : p ∣ ad^[j] k
    · have := tick hit jt hp h
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd h] at ih
      omega

lemma cost {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (big : d+1 < p) :
    625^d ≤ (p^(d+1))^3 := by
  by_cases h : p < 9
  · have pp : p = 3 ∨ p = 5 ∨ p = 7 := by
      have : p ≥ 3 := by omega
      interval_cases p <;> first | decide | norm_num at hp
    rcases pp with rfl|rfl|rfl
    · have : d = 1 := by omega
      subst d; decide
    · have : d ≤ 3 := by omega
      interval_cases d <;> decide
    · have : d ≤ 5 := by omega
      interval_cases d <;> decide
  · have b : 625 ≤ p^3 := (by decide : 625 ≤ (9:ℕ)^3).trans
      (Nat.pow_le_pow_left (by omega) 3)
    calc
      _ ≤ (p^3)^d := Nat.pow_le_pow_left b d
      _ = (p^d)^3 := by rw [← pow_mul,← pow_mul,mul_comm 3 d]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos (by omega)) _

lemma price {p d e : ℕ} (hp : p.Prime) (hd : 0 < d) (de : d+1 ≤ e) (ep : e < p) :
    729*9^d ≤ 625*p^e ∨ (d = 1 ∧ p = 3 ∧ e = 2) ∨ (d = 3 ∧ p = 5 ∧ e = 4) := by
  by_cases h : p < 9
  · have pp : p = 3 ∨ p = 5 ∨ p = 7 := by
      have : p ≥ 3 := by omega
      interval_cases p <;> first | decide | norm_num at hp
    have dd : d < e := de
    rcases pp with rfl|rfl|rfl <;> interval_cases e <;> interval_cases d <;> decide
  left
  calc
    _ ≤ 729*p^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ ≤ (625*p)*p^d := Nat.mul_le_mul_right _ (by omega)
    _ = 625*p^(d+1) := by rw [pow_succ',mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos de)

lemma fit_cost (t : ℕ) (F : ℕ → ℕ) (A B : ℕ → Prop)
    (pos : ∀ i, 0 < F i)
    (gap : ∀ i j, A i → A j → i < j → 5 ≤ j-i)
    (sep : ∀ i j, B i → B j → i < j → 2 ≤ j-i)
    (pay : ∀ j < t, ∃ i ≤ j, 729*9^(j+1-i) ≤ 625*F i ∨
      (j = i ∧ B i ∧ 9 ≤ F i) ∨ (j = i+2 ∧ A i ∧ 625 ≤ F i)) :
    let P := fun n => ∏ i ∈ range n, F i
    9^t ≤ P t ∨ (625*9^t ≤ 729*P t ∧
      ∃ i, (t = i+3 ∨ (t = i+4 ∧ B (i+3))) ∧ A i) := by
  let P := fun n => ∏ i ∈ range n, F i
  have more (i j : ℕ) (ij : i ≤ j) : P i * F i ≤ P (j+1) := by
    rw [show P i * F i = P (i+1) by simp [P,prod_range_succ]]
    exact Nat.le_of_dvd (prod_pos (fun i _ => pos i))
      (prod_dvd_prod_of_subset _ _ _ (range_mono (by omega)))
  induction t using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ j =>
      obtain ⟨i,ij,pr⟩ := pay j (by omega)
      have prev := ih i (by omega) (fun u hu => pay u (by omega))
      have extn := more i j ij
      have split : (9:ℕ)^(j+1) = 9^i * 9^(j+1-i) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      rcases pr with high|⟨eq,bi,low⟩|⟨rfl,ai,low⟩
      · left
        have earlier : 625*9^i ≤ 729*P i := by
          rcases prev with h|h
          · change 9^i ≤ P i at h
            omega
          · exact h.1
        change 9^(j+1) ≤ P (j+1)
        apply le_trans _ extn
        rw [split]
        have cmp := Nat.mul_le_mul earlier high
        nlinarith only [cmp]
      · subst i
        change 9^(j+1) ≤ P (j+1) ∨ _
        rw [pow_succ]
        rcases prev with h|⟨h,u,hu,au⟩
        · exact Or.inl ((Nat.mul_le_mul h low).trans extn)
        · right
          have c := Nat.mul_le_mul h low
          refine ⟨?_,u,?_,au⟩
          · change 625*9^(j+1) ≤ 729*P (j+1)
            rw [pow_succ]
            change 625*9^j * 9 ≤ 729*P j * F j at c
            nlinarith only [c,extn]
          · rcases hu with e|⟨e,hb⟩
            · right; exact ⟨by omega,e ▸ bi⟩
            · have := sep _ _ hb bi (by omega)
              omega
      · have earlier : 9^i ≤ P i := by
          rcases prev with h|⟨_,u,hu,au⟩
          · exact h
          · have := gap _ _ au ai (by omega)
            omega
        have c := Nat.mul_le_mul earlier low
        right
        refine ⟨?_,i,Or.inl rfl,ai⟩
        change 625*9^(i+3) ≤ 729*P (i+3)
        rw [pow_add]
        norm_num
        nlinarith only [c,extn]

lemma length_lower (S : ℕ → Finset ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ)
    (cover : ∀ j < t, ∃ i ≤ j, ∃ p ∈ S i, j-i+2 ≤ e i p) :
    t ≤ ∑ i ∈ range t, ∑ p ∈ S i, (e i p - 1) := by
  induction t using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ j =>
      obtain ⟨i,ij,p,mem,high⟩ := cover j (by omega)
      have prev := ih i (by omega) (fun u hu => cover u (by omega))
      have part : e i p - 1 ≤ ∑ q ∈ S i, (e i q - 1) :=
        single_le_sum (f := fun q => e i q - 1) (fun q _ => Nat.zero_le _) mem
      apply le_trans _ (sum_le_sum_of_subset (range_mono (by omega : i+1 ≤ j+1)))
      rw [sum_range_succ]
      omega

lemma total_cost (S : ℕ → Finset ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ)
    (bounds : ∀ i < t, ∀ p ∈ S i, p.Prime ∧ 2 ≤ e i p ∧ e i p < p) :
    625^(∑ i ∈ range t, ∑ p ∈ S i, (e i p - 1)) ≤
      (∏ i ∈ range t, ∏ p ∈ S i, p^e i p)^3 := by
  rw [← prod_pow_eq_pow_sum,←prod_pow]
  apply prod_le_prod'
  intro i hi
  rw [← prod_pow_eq_pow_sum,←prod_pow]
  apply prod_le_prod'
  intro p hp
  obtain ⟨pr,lo,up⟩ := bounds i (mem_range.mp hi) p hp
  have c := cost (d := e i p - 1) pr (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at c

lemma sharp_cost {k t : ℕ} (hit : Squarefree (ad^[t] k))
    (S : ℕ → Finset ℕ)
    (bounds : ∀ i < t, ∀ p ∈ S i, p.Prime ∧ 2 ≤ (ad^[i] k).factorization p ∧
      (ad^[i] k).factorization p < p)
    (birth : ∀ i, ∀ p ∈ S i, i = 0 ∨ ¬ p ∣ ad^[i-1] k)
    (cover : ∀ j < t, ∃ i ≤ j, ∃ p ∈ S i, j-i+2 ≤ (ad^[i] k).factorization p) :
    let P := ∏ i ∈ range t, ∏ p ∈ S i, p^(ad^[i] k).factorization p
    9^t ≤ P ∨ (625*9^t ≤ 729*P ∧
      ∃ i, (t = i+3 ∨ t = i+4) ∧ 5 ∈ S i ∧ (ad^[i] k).factorization 5 = 4) := by
  let F := fun i => ∏ p ∈ S i, p^(ad^[i] k).factorization p
  let A := fun p e i => i < t ∧ p ∈ S i ∧ (ad^[i] k).factorization p = e
  have pos (i : ℕ) : 0 < F i := by
    apply prod_pos
    intro p hp
    by_cases h : i < t
    · exact pow_pos (bounds i h p hp).1.pos _
    · by_cases hn : p.Prime
      · exact pow_pos hn.pos _
      · simp [Nat.factorization_eq_zero_of_not_prime _ hn]
  have gap (p e i j : ℕ) (ai : A p e i) (aj : A p e j) (ij : i < j) : e+1 ≤ j-i := by
    have bad := (birth j p aj.2.1).resolve_left (by omega)
    have pr := (bounds i ai.1 p ai.2.1).1
    have jlt : j < t := aj.1
    have b := persists hit (by omega : i ≤ j-1) (by omega) pr
    rw [ai.2.2,Nat.factorization_eq_zero_of_not_dvd bad] at b
    omega
  have pay (j : ℕ) (hj : j < t) : ∃ i ≤ j, 729*9^(j+1-i) ≤ 625*F i ∨
      (j = i ∧ A 3 2 i ∧ 9 ≤ F i) ∨ (j = i+2 ∧ A 5 4 i ∧ 625 ≤ F i) := by
    obtain ⟨i,ij,p,mem,high⟩ := cover j hj
    have it := ij.trans_lt hj
    obtain ⟨pr,_,ep⟩ := bounds i it p mem
    have val : p^(ad^[i] k).factorization p ≤ F i := Nat.le_of_dvd (pos i)
      (dvd_prod_of_mem (fun q => q^(ad^[i] k).factorization q) mem)
    refine ⟨i,ij,?_⟩
    rcases price (d := j+1-i) pr (by omega) (by omega) ep with h|⟨d,rfl,u⟩|⟨d,rfl,u⟩
    · exact Or.inl (h.trans (Nat.mul_le_mul_left _ val))
    · rw [u] at val
      exact Or.inr (Or.inl ⟨by omega,⟨it,mem,u⟩,val⟩)
    · rw [u] at val
      exact Or.inr (Or.inr ⟨by omega,⟨it,mem,u⟩,val⟩)
  have small (i j) (ai : A 3 2 i) (aj : A 3 2 j) (lt : i < j) : 2 ≤ j-i :=
    (by decide : 2 ≤ 2+1).trans (gap 3 2 i j ai aj lt)
  rcases fit_cost t F (A 5 4) (A 3 2) pos (gap 5 4) small pay with h|⟨c,i,hi,ai⟩
  · exact Or.inl h
  · exact Or.inr ⟨c,i,hi.imp_right And.left,ai.2⟩

lemma witness (h1 : H1) (h2 : H2) {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hit : Squarefree (ad^[t] k)) (prev : ∀ j < t, ¬ Squarefree (ad^[j] k)) :
    ∃ y u : ℕ, 0 < y ∧ y < k ∧ t-1 ≤ u ∧ Squarefree (ad^[u] y) ∧
      ∀ i < u, ¬ Squarefree (ad^[i] y) := by
  have low : 0 < ad k := Nat.pos_of_ne_zero (safe hit 1 (by omega)).1
  rcases lt_trichotomy (ad k) k with less|eq|up
  · refine ⟨ad k,t-1,low,less,le_rfl,?_,?_⟩
    · rwa [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    · intro i hi
      rw [←Function.iterate_succ_apply]
      exact prev _ (by omega)
  · have e := Function.iterate_fixed eq t
    rw [e] at hit
    exact (prev 0 (by omega) hit).elim
  let x := fun i => ad^[i] k
  let S := fun i => (x i).primeFactors.filter (fun p =>
    (i = 0 ∨ ¬p ∣ x (i-1)) ∧ 2 ≤ (x i).factorization p)
  let e := fun i p => (x i).factorization p
  let P := ∏ i ∈ range t, ∏ p ∈ S i, p^e i p
  have bounds (i : ℕ) (hi : i < t) (p : ℕ) (hp : p ∈ S i) :
      p.Prime ∧ 2 ≤ e i p ∧ e i p < p := by
    obtain ⟨mem,_,lo⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors mem
    exact ⟨pr,lo,(safe hit i hi.le).2 p pr⟩
  have cover (j : ℕ) (hj : j < t) : ∃ i ≤ j, ∃ p ∈ S i, j-i+2 ≤ e i p := by
    have bad := prev j hj
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨p,hp,dv⟩ := bad
    have two : 2 ≤ (ad^[j] k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (safe hit j hj.le).1).mp (by rwa [sq])
    obtain ⟨i,ij,⟨_,d,fresh⟩,val⟩ := trace_origin hit hj.le hp ((dvd_mul_right p p).trans dv)
    have nz := (safe hit i (ij.trans hj.le)).1
    have le : j-i+2 ≤ (ad^[i] k).factorization p := by omega
    exact ⟨i,ij,p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,d,nz⟩,fresh,by change 2 ≤ (ad^[i] k).factorization p;omega⟩,le⟩
  have price9 := sharp_cost hit S bounds (fun _ _ h => (mem_filter.mp h).2.1) cover
  rcases (length_lower S e t cover).eq_or_lt with eq|surplus
  · obtain ⟨y,yp,yk,hy,early⟩ := h1 k t hk ht up hit cover eq.symm price9
    exact ⟨y,t-1,yp,yk,le_rfl,hy,early⟩
  · refine h2 k t hk ht up hit cover surplus (total_cost S e t bounds) ?_
    change 625 * 9^t ≤ 729 * P
    rcases price9 with h|h
    · change 9^t ≤ P at h
      omega
    · exact h.1

lemma exact_time {y u : ℕ} (hit : Squarefree (ad^[u] y))
    (prev : ∀ i < u, ¬ Squarefree (ad^[i] y)) : b y = 1+u := by
  have ex : ∃ j, Squarefree (ad^[j] y) := ⟨u,hit⟩
  have le := Nat.find_min' ex hit
  have ge : ¬ Nat.find ex < u := fun h => prev _ h (Nat.find_spec ex)
  rw [b,dif_pos ex]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328302.main := by
  intro h1 h2 k hk
  have one : b 1 = 1 := exact_time (u := 0) (by simp) (by simp)
  have base : 1 ≤ (Icc 1 (k-1)).sup b := one.ge.trans
    (le_sup (f := b) (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Icc 1 (k-1)))
  by_cases ex : ∃ i, Squarefree (ad^[i] k)
  · rw [b,dif_pos ex]
    by_cases ht : 2 ≤ Nat.find ex
    · obtain ⟨y,u,yp,yk,ge,hit,prev⟩ :=
        witness h1 h2 hk ht (Nat.find_spec ex) (fun i hi => Nat.find_min ex hi)
      have earlier : b y ≤ (Icc 1 (k-1)).sup b := le_sup (mem_Icc.mpr ⟨yp,by omega⟩)
      rw [exact_time hit prev] at earlier
      omega
    · omega
  · rw [b,dif_neg ex]
    omega

end OMA.R_oeis_a328302_R1
