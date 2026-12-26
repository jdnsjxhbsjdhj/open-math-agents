import OMAStatements.S_oeis_a038667
import Mathlib

/-!
# A038667 via dyadic towers

Group the integers in [1,n] by their odd part m. A profile k selects k(m)
integers from the tower m, 2m, ..., 2^(L(m)-1)m. For m > 1 these choices
fix the odd product. Their binary exponents fill an entire integer interval
with lower end C(k) and width W(k). The tower at 1 adds a free interval [0,R].
H1 asks only for separate lower and upper witnesses for the central divisor;
they need not agree. H2 is a spacing question on profiles independent of
the central divisor. Together these imply exact equality infinitely often.
-/

-- Credit: @erubboli
namespace OMA.R_oeis_a038667_R2
open Finset OMA.S_oeis_a038667

/-- Two independent one-sided bounds for the dyadic exponent, cofinally often. -/
def H1 : Prop := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
  let S := (Icc 3 n).filter Odd
  let L := fun m => Nat.log 2 (n / m) + 1
  let R := ∑ i ∈ range (Nat.log 2 n + 1), i
  let C := fun k : ℕ → ℕ => ∑ m ∈ S, ∑ i ∈ range (k m), i
  let W := fun k : ℕ → ℕ => ∑ m ∈ S, k m * (L m - k m)
  ∃ y v : ℕ, central n = y * 2^v ∧
    (∃ k : ℕ → ℕ, (∀ m ∈ S, k m ≤ L m) ∧ (∏ m ∈ S, m^(k m)) = y ∧ C k ≤ v) ∧
    (∃ j : ℕ → ℕ, (∀ m ∈ S, j m ≤ L m) ∧ (∏ m ∈ S, m^(j m)) = y ∧ v ≤ C j + W j + R)

/-- For each odd product, any nonminimal base cost can be decreased
by a positive amount at most one more than the pure-power reserve. -/
def H2 : Prop := ∃ N : ℕ, ∀ n ≥ N,
  let S := (Icc 3 n).filter Odd
  let L := fun m => Nat.log 2 (n / m) + 1
  let R := ∑ i ∈ range (Nat.log 2 n + 1), i
  let C := fun k : ℕ → ℕ => ∑ m ∈ S, ∑ i ∈ range (k m), i
  ∀ y : ℕ, ∀ k j : ℕ → ℕ,
    (∀ m ∈ S, k m ≤ L m) → (∏ m ∈ S, m^(k m)) = y →
    (∀ m ∈ S, j m ≤ L m) → (∏ m ∈ S, m^(j m)) = y → C k < C j →
    ∃ t : ℕ → ℕ, (∀ m ∈ S, t m ≤ L m) ∧ (∏ m ∈ S, m^(t m)) = y ∧
      C t < C j ∧ C j ≤ C t + R + 1

lemma odd_base {a b i j : ℕ} (ha : Odd a) (hb : Odd b) (eq : a * 2^i = b * 2^j) : a = b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using eq
    | succ j =>
      rw [pow_zero,mul_one,pow_succ,← mul_assoc] at eq
      exact (ha.not_two_dvd_nat ⟨_,eq.trans (mul_comm _ _)⟩).elim
  | succ i ih =>
    cases j with
    | zero =>
      rw [pow_zero,mul_one,pow_succ,← mul_assoc] at eq
      exact (hb.not_two_dvd_nat ⟨_,eq.symm.trans (mul_comm _ _)⟩).elim
    | succ j =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc] at eq
      exact ih (Nat.mul_right_cancel (by decide : 0 < 2) eq)

/-- With k slots in a tower of length L, the possible exponent sums
are every integer from binom(k,2) through binom(k,2) + k(L-k). -/
lemma tower (m k L e : ℕ) (hm : 0 < m) (hk : k ≤ L) (he : e ≤ k * (L-k)) :
    ∃ A : Finset ℕ, (∀ x ∈ A, ∃ i < L, x = m * 2^i) ∧
      (∏ x ∈ A, x) = m^k * 2^((∑ i ∈ range k, i) + e) := by
  induction k generalizing L e with
  | zero =>
    have : e = 0 := by simpa using he
    exact ⟨∅,by simp,by simp [this]⟩
  | succ k ih =>
    let d := min e (L-(k+1))
    have de : d ≤ e := min_le_left _ _
    have hlt : k+d < L := by unfold d; omega
    have rem : e - d ≤ k * (k+d-k) := by
      rw [Nat.add_sub_cancel_left]
      by_cases h : e ≤ L-(k+1)
      · simp [d,h]
      · rw [show d = L-(k+1) from min_eq_right (by omega)]
        rw [Nat.succ_mul] at he
        omega
    obtain ⟨A,hA,prodA⟩ := ih (k+d) (e-d) (by omega) rem
    have fresh : m * 2^(k+d) ∉ A := by
      intro h
      obtain ⟨i,lt,eq⟩ := hA _ h
      exact lt.ne (Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.mul_left_cancel hm eq)).symm
    refine ⟨insert (m * 2^(k+d)) A,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨_,hlt,rfl⟩
      obtain ⟨i,hi,eq⟩ := hA x hx
      exact ⟨i,hi.trans hlt,eq⟩
    · rw [prod_insert fresh,prodA,sum_range_succ,pow_succ,
          show (∑ i ∈ range k, i) + k + e = (k+d)+((∑ i ∈ range k, i)+(e-d)) by omega,
          pow_add 2 (k+d)]
      ring

lemma towers (S : Finset ℕ) (k L : ℕ → ℕ) (e : ℕ) (odd : ∀ m ∈ S, Odd m)
    (hk : ∀ m ∈ S, k m ≤ L m) (he : e ≤ ∑ m ∈ S, k m * (L m - k m)) :
    ∃ A : Finset ℕ, (∀ x ∈ A, ∃ m ∈ S, ∃ i < L m, x = m * 2^i) ∧
      (∏ x ∈ A, x) = (∏ m ∈ S, m^(k m)) * 2^((∑ m ∈ S, ∑ i ∈ range (k m), i) + e) := by
  induction S using Finset.induction_on generalizing e with
  | empty =>
    have : e = 0 := by simpa using he
    exact ⟨∅,by simp,by simp [this]⟩
  | @insert m S fresh ih =>
    rw [sum_insert fresh] at he
    let d := min e (k m * (L m - k m))
    have om := odd m (mem_insert_self _ _)
    have os (a) (ha : a ∈ S) := odd a (mem_insert_of_mem ha)
    obtain ⟨A,hA,pa⟩ := tower m (k m) (L m) d (by exact Nat.pos_of_ne_zero (by
      intro h; rw [h] at om; simp at om)) (hk _ (mem_insert_self _ _)) (min_le_right _ _)
    obtain ⟨B,hB,pb⟩ := ih (e-d) os (fun a ha => hk a (mem_insert_of_mem ha)) (by unfold d; omega)
    have dis : Disjoint A B := by
      refine disjoint_left.mpr ?_
      intro x xa xb
      obtain ⟨i,-,hi⟩ := hA x xa
      obtain ⟨a,ha,j,-,hj⟩ := hB x xb
      exact fresh ((odd_base om (os a ha) (hi.symm.trans hj)).symm ▸ ha)
    refine ⟨A ∪ B,?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with ha|hb
      · exact ⟨m,mem_insert_self _ _,hA x ha⟩
      obtain ⟨a,ha,rest⟩ := hB x hb
      exact ⟨a,mem_insert_of_mem ha,rest⟩
    · rw [prod_union dis,pa,pb,prod_insert fresh,sum_insert fresh]
      have de : d ≤ e := min_le_left _ _
      rw [show (∑ i ∈ range (k m), i) + (∑ a ∈ S, ∑ i ∈ range (k a), i) + e =
          ((∑ i ∈ range (k m), i)+d) + ((∑ a ∈ S, ∑ i ∈ range (k a), i)+(e-d)) by omega,
          pow_add 2 ((∑ i ∈ range (k m), i)+d)]
      ring

lemma reserve (L e : ℕ) (he : e ≤ ∑ i ∈ range (L+1), i) :
    ∃ A : Finset ℕ, (∀ x ∈ A, ∃ i ≤ L, x = 2^i) ∧ (∏ x ∈ A, x) = 2^e := by
  induction L generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    exact ⟨∅,by simp,by simp [this]⟩
  | succ l ih =>
    rw [sum_range_succ] at he
    by_cases h : e ≤ ∑ i ∈ range (l+1), i
    · obtain ⟨A,ha,pa⟩ := ih e h
      refine ⟨A,?_,pa⟩
      intro x hx
      obtain ⟨i,hi,eq⟩ := ha x hx
      exact ⟨i,by omega,eq⟩
    have hl : l ≤ ∑ i ∈ range (l+1), i := by rw [sum_range_succ]; omega
    obtain ⟨A,ha,pa⟩ := ih (e-(l+1)) (by omega)
    have fresh : 2^(l+1) ∉ A := by
      intro hx
      obtain ⟨i,hi,eq⟩ := ha _ hx
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) eq
      omega
    refine ⟨insert (2^(l+1)) A,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨_,le_rfl,rfl⟩
      obtain ⟨i,hi,eq⟩ := ha x hx
      exact ⟨i,by omega,eq⟩
    · rw [prod_insert fresh,pa,← pow_add,Nat.add_sub_of_le (by omega : l+1 ≤ e)]

/-- The base costs below v and the upper endpoints above v need not
come from the same profile. Descent from the latter finds one straddling v. -/
lemma bridge {P : (ℕ → ℕ) → Prop} (C W : (ℕ → ℕ) → ℕ) (R v : ℕ)
    (lo : ∃ k, P k ∧ C k ≤ v) (hi : ∃ j, P j ∧ v ≤ C j + W j + R)
    (step : ∀ k j, P k → P j → C k < C j → ∃ t, P t ∧ C t < C j ∧ C j ≤ C t + R + 1) :
    ∃ j, P j ∧ C j ≤ v ∧ v ≤ C j + W j + R := by
  classical
  obtain ⟨k,hk,low⟩ := lo
  have ex : ∃ c, ∃ j, P j ∧ C j = c ∧ v ≤ c + W j + R := by
    obtain ⟨j,hj,high⟩ := hi
    exact ⟨C j,j,hj,rfl,high⟩
  obtain ⟨j,hj,eq,high⟩ := Nat.find_spec ex
  refine ⟨j,hj,?_,eq.symm ▸ high⟩
  by_contra! lt
  obtain ⟨t,ht,sm,gap⟩ := step _ _ hk hj (by omega)
  exact Nat.find_min ex (show C t < Nat.find ex by omega) ⟨t,ht,rfl,by omega⟩

lemma realize {n : ℕ} (hn : 2 ≤ n) (v y : ℕ) (k : ℕ → ℕ)
    (hk : ∀ m ∈ (Icc 3 n).filter Odd, k m ≤ Nat.log 2 (n / m) + 1)
    (prodK : (∏ m ∈ (Icc 3 n).filter Odd, m^(k m)) = y)
    (lo : (∑ m ∈ (Icc 3 n).filter Odd, ∑ i ∈ range (k m), i) ≤ v)
    (hi : v ≤ (∑ m ∈ (Icc 3 n).filter Odd, ∑ i ∈ range (k m), i) +
      (∑ m ∈ (Icc 3 n).filter Odd, k m * (Nat.log 2 (n / m) + 1 - k m)) +
      (∑ i ∈ range (Nat.log 2 n + 1), i)) :
    ∃ A ⊆ Icc 1 n, (∏ x ∈ A, x) = y * 2^v := by
  let S := (Icc 3 n).filter Odd
  let L := fun m => Nat.log 2 (n / m) + 1
  let C := ∑ m ∈ S, ∑ i ∈ range (k m), i
  let W := ∑ m ∈ S, k m * (L m - k m)
  let R := ∑ i ∈ range (Nat.log 2 n + 1), i
  change C ≤ v at lo
  change v ≤ C + W + R at hi
  let d := min (v-C) W
  have odd (m) (hm : m ∈ S) := (mem_filter.mp hm).2
  obtain ⟨A,hA,pa⟩ := towers S k L d odd hk (min_le_right _ _)
  obtain ⟨B,hB,pb⟩ := reserve (Nat.log 2 n) (v-C-d) (by change _ ≤ R; unfold d; omega)
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x xa xb
    obtain ⟨m,hm,i,-,eq⟩ := hA x xa
    obtain ⟨j,-,eq'⟩ := hB x xb
    have h := odd_base (i := i) (j := j) (odd m hm) (by decide : Odd 1)
      (by rw [one_mul,← eq,← eq'])
    have := (mem_Icc.mp (mem_filter.mp hm).1).1
    omega
  refine ⟨A ∪ B,?_,?_⟩
  · intro x hx
    rw [mem_Icc]
    rcases mem_union.mp hx with ha|hb
    · obtain ⟨m,hm,i,lt,rfl⟩ := hA x ha
      obtain ⟨hm3,hmn⟩ := mem_Icc.mp (mem_filter.mp hm).1
      have mp : 0 < m := by omega
      have div : 0 < n / m := Nat.div_pos hmn mp
      have il : i ≤ Nat.log 2 (n/m) := Nat.le_of_lt_succ lt
      have le : 2^i ≤ n/m := (Nat.pow_le_pow_right (by decide) il).trans (Nat.pow_log_le_self _ div.ne')
      exact ⟨Nat.succ_le_of_lt (by positivity), by rw [mul_comm]; exact (Nat.le_div_iff_mul_le mp).mp le⟩
    · obtain ⟨i,le,rfl⟩ := hB x hb
      exact ⟨Nat.succ_le_of_lt (by positivity),(Nat.pow_le_pow_right (by decide) le).trans (Nat.pow_log_le_self _ (by omega))⟩
  · rw [prod_union dis,pa,pb,prodK,mul_assoc,← pow_add]
    change y * 2^(C+d+(v-C-d)) = _
    rw [show C+d+(v-C-d) = v by unfold d; omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0512c2ae55cea7ec96fd2a71e2f39a5b35bd045b/proofs/oeis-a038667.R1.H2.R1.H1.lean#L6-L64 (via LTS Wiki)
private lemma prod_Icc_eq_factorial : ∀ n : ℕ, (∏ i ∈ Finset.Icc 1 n, i) = n.factorial
  | 0 => rfl
  | n + 1 => by
      have hEq : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hEq, Finset.prod_insert hnot, prod_Icc_eq_factorial n, Nat.factorial_succ]

private lemma central_gap_le {n x y : ℕ} (hxy : x * y = n.factorial) (hle : x ≤ y) :
    b n ≤ y - x := by
  have hF_pos : 0 < n.factorial := Nat.factorial_pos n
  have hx_pos : 0 < x := by
    by_contra hx0
    have h0 : x = 0 := by omega
    subst h0
    simp at hxy
    omega
  have hx_dvd : x ∣ n.factorial := ⟨y, hxy.symm⟩
  have hx_sq : x * x ≤ n.factorial := (Nat.mul_le_mul_left x hle).trans_eq hxy
  have hx_le_F : x ≤ n.factorial := Nat.le_of_dvd hF_pos hx_dvd
  have hx_le_c : x ≤ central n :=
    Nat.le_findGreatest hx_le_F ⟨hx_dvd, hx_sq⟩
  have hc_pos : 0 < central n := lt_of_lt_of_le hx_pos hx_le_c
  have hdiv : n.factorial / central n ≤ y := by
    have h1 : n.factorial / central n ≤ n.factorial / x :=
      Nat.div_le_div_left hx_le_c hx_pos
    have h2 : n.factorial / x = y := by
      rw [← hxy, Nat.mul_comm, Nat.mul_div_left y hx_pos]
    exact h1.trans_eq h2
  unfold b
  omega

lemma divisor_lower (n : ℕ) : b n ≤ a n := by
  unfold a
  let S : Set ℕ := {d : ℕ | ∃ A ⊆ Finset.Icc 1 n,
    d = Int.natAbs ((∏ i ∈ A, (i : ℤ)) - ∏ i ∈ Finset.Icc 1 n \ A, (i : ℤ))}
  have hne : S.Nonempty := ⟨_, ∅, Finset.empty_subset _, rfl⟩
  apply le_csInf hne
  rintro d ⟨A, hA, rfl⟩
  let pA : ℕ := ∏ i ∈ A, i
  let pB : ℕ := ∏ i ∈ Finset.Icc 1 n \ A, i
  have hprod : pA * pB = n.factorial := by
    rw [Nat.mul_comm]
    exact (Finset.prod_sdiff hA).trans (prod_Icc_eq_factorial n)
  have hcastA : (∏ i ∈ A, (i : ℤ)) = (pA : ℤ) := (Nat.cast_prod _ _).symm
  have hcastB : (∏ i ∈ Finset.Icc 1 n \ A, (i : ℤ)) = (pB : ℤ) := (Nat.cast_prod _ _).symm
  rw [hcastA, hcastB]
  rcases le_total pA pB with hab | hba
  · have hnat : Int.natAbs ((pA : ℤ) - (pB : ℤ)) = pB - pA := by omega
    rw [hnat]
    exact central_gap_le hprod hab
  · have hnat : Int.natAbs ((pA : ℤ) - (pB : ℤ)) = pA - pB := by omega
    rw [hnat]
    exact central_gap_le ((Nat.mul_comm pB pA).trans hprod) hba

lemma factorial_ne_square {n : ℕ} (hn : 2 ≤ n) (x : ℕ) : n.factorial ≠ x*x := by
  intro eq
  obtain ⟨p,hp,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have ple : p ≤ n := by omega
  have hi : n < 2*p := by omega
  have log : Nat.log p n = 1 := Nat.log_eq_one_iff.mpr
    ⟨hi.trans_le (Nat.mul_le_mul_right p hp.two_le),hp.one_lt,ple⟩
  have one : n.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < 2 by omega)]
    rw [show Ico 1 2 = ({1} : Finset ℕ) by decide,sum_singleton,pow_one]
    exact Nat.div_eq_of_lt_le (by omega) hi
  have hx : x ≠ 0 := by intro h; rw [h,zero_mul] at eq; exact n.factorial_ne_zero eq
  rw [eq,Nat.factorization_mul hx hx,Finsupp.add_apply] at one
  omega

lemma exact_hit {n : ℕ} (hn : 2 ≤ n) (A : Finset ℕ) (sub : A ⊆ Icc 1 n)
    (prodA : (∏ i ∈ A, i) = central n) : a n = b n ∧ 0 < b n := by
  let B := Icc 1 n \ A
  let y := ∏ i ∈ B, i
  have pair : y * central n = n.factorial := by
    rw [← prodA]; exact (prod_sdiff sub).trans (prod_Icc_eq_factorial n)
  have pos := Nat.factorial_pos n
  have cp : 0 < central n := Nat.pos_of_ne_zero (by
    intro e; rw [e,mul_zero] at pair; omega)
  have sq : central n * central n ≤ n.factorial := by
    have h : central n ∣ n.factorial ∧ central n * central n ≤ n.factorial :=
      Nat.findGreatest_spec (P := fun x => x ∣ n.factorial ∧ x*x ≤ n.factorial) (show 1 ≤ n.factorial by omega)
        ⟨one_dvd _,by simpa using Nat.succ_le_of_lt pos⟩
    exact h.2
  have lt : central n < y := by
    by_contra! e
    have := Nat.mul_le_mul_right (central n) e
    exact factorial_ne_square hn (central n) (by omega)
  have gap : b n = y - central n := by
    unfold b
    rw [← pair,Nat.mul_div_left _ cp]
  refine ⟨le_antisymm ?_ (divisor_lower n),by omega⟩
  apply Nat.sInf_le
  refine ⟨A,sub,?_⟩
  rw [← Nat.cast_prod,← Nat.cast_prod,prodA]
  change b n = Int.natAbs ((central n : ℤ) - (y : ℤ))
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a038667.main := by
  intro endpoints spacing ε hε N
  obtain ⟨M,hM⟩ := spacing
  obtain ⟨n,nb,hn,y,v,eq,lo,hi⟩ := endpoints (max M N)
  let S := (Icc 3 n).filter Odd
  let L := fun m => Nat.log 2 (n/m) + 1
  let C := fun k : ℕ → ℕ => ∑ m ∈ S, ∑ i ∈ range (k m), i
  let W := fun k : ℕ → ℕ => ∑ m ∈ S, k m * (L m - k m)
  let R := ∑ i ∈ range (Nat.log 2 n + 1), i
  let P := fun k : ℕ → ℕ => (∀ m ∈ S, k m ≤ L m) ∧ (∏ m ∈ S, m^(k m)) = y
  obtain ⟨j,⟨hj,pj⟩,low,high⟩ := bridge (P := P) C W R v
    (by obtain ⟨k,a,b,c⟩ := lo; exact ⟨k,⟨a,b⟩,c⟩)
    (by obtain ⟨k,a,b,c⟩ := hi; exact ⟨k,⟨a,b⟩,c⟩) (by
      intro k j hk hj lt
      obtain ⟨t,a,b,c,d⟩ := hM n (by omega) y k j hk.1 hk.2 hj.1 hj.2 lt
      exact ⟨t,⟨a,b⟩,c,d⟩)
  obtain ⟨A,sub,prod⟩ := realize hn v y j hj pj low high
  obtain ⟨hit,pos⟩ := exact_hit hn A sub (prod.trans eq.symm)
  refine ⟨n,by omega,hn,?_⟩
  rw [hit,div_self (by positivity),sub_self,abs_zero]
  exact hε

end OMA.R_oeis_a038667_R2
