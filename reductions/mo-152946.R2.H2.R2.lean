import OMAReductions.R_mo_152946_R2

/-!
# Prime values and large cofactors at the first crossing of a height bound

For each cutoff y, look only at times before any label r > y has reached
exponent y. H1 asks for bounded multiplicity of the exact prime value p > y
among exponents on the left, at arbitrarily sparse cutoffs y. H2 only counts
the p-adic input from exponents greater than C*p. For instance any orbit
with a bound e_q ≤ C*q meets this second condition.

The intermediate multiples 2*p,...,C*p need no hypothesis. Each contributes
a single unit and must consume a unit of input at a prime at most C. Together
these small coordinates have bounded input throughout the orbit. The first
crossing argument works with an arbitrary higher cutoff once a forbidden
interval of exponent values has been fixed.
-/

-- Credit: @GTXFerrari
namespace OMA.R_mo_152946_R2_H2_R2

open Finset OMA.S_mo_152946

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6420ebd0e70e1565efc0495b2092b53ebb75976a/reductions/mo-152946.R1.lean
-- PrimeTransfer by @jh005479-sudo. Reuse the exact formula and adapt the
-- CRT argument to exclude powers set by the individual coordinate bounds.
theorem factor_pos {x q : ℕ} (h : q∈x.primeFactors) :
    0 < x.factorization q * q^(x.factorization q-1) := by
  have pp := Nat.prime_of_mem_primeFactors h
  exact Nat.mul_pos (pp.factorization_pos_of_dvd ((Nat.mem_primeFactors.mp h).2.2)
    (Nat.dvd_of_mem_primeFactors h)) (pow_pos pp.pos _)

theorem valuation_formula (x p : ℕ) :
    (f x).factorization p = x.factorization p-1 +
      ∑ q ∈ x.primeFactors, (x.factorization q).factorization p := by
  classical
  unfold f
  rw [Nat.factorization_prod (fun q h => (factor_pos h).ne'),Finset.sum_apply']
  have term (q : ℕ) (h : q∈x.primeFactors) :
      (x.factorization q * q^(x.factorization q-1)).factorization p =
      (if q=p then x.factorization q-1 else 0) + (x.factorization q).factorization p := by
    have pp := Nat.prime_of_mem_primeFactors h
    have exp := pp.factorization_pos_of_dvd ((Nat.mem_primeFactors.mp h).2.2) (Nat.dvd_of_mem_primeFactors h)
    rw [Nat.factorization_mul exp.ne' (pow_ne_zero _ pp.ne_zero),Finsupp.add_apply,pp.factorization_pow]
    by_cases eq : q=p <;> simp [eq,Nat.add_comm]
  rw [Finset.sum_congr rfl term,Finset.sum_add_distrib]
  congr 1
  by_cases h : p∈x.primeFactors
  · simp [h]
  · have z : x.factorization p=0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [h,z]

lemma input_bound {n : ℕ} {E : ℕ → ℕ}
    (b : ∀ p t : ℕ, (f^[t] n).factorization p ≤ E p) (p t : ℕ) :
    (∑ q ∈ (f^[t] n).primeFactors, ((f^[t] n).factorization q).factorization p) ≤ E p := by
  have h := b p (t+1)
  rw [Function.iterate_succ_apply', valuation_formula] at h
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6420ebd0e70e1565efc0495b2092b53ebb75976a/reductions/mo-152946.R1.H1.R1.lean
-- The choice of primes and first-crossing approach follow @Aranduil.
lemma blocks {n : ℕ} {E : ℕ → ℕ}
    (b : ∀ p t : ℕ, (f^[t] n).factorization p ≤ E p) (k H : ℕ) :
    ∃ A > H, ∀ t q j : ℕ, j < k → (f^[t] n).factorization q ≠ A+j := by
  classical
  let ps (i : Fin k) := Nat.nth Nat.Prime i.val
  have distinct : Function.Injective ps := by
    intro i j h
    apply Fin.ext
    have h' := congrArg Nat.primeCounting' h
    simpa [ps, Nat.primeCounting'_nth_eq] using h'
  have prime : ∀ i, (ps i).Prime := fun i => Nat.prime_nth_prime _
  let moduli := fun i : Fin k => ps i ^ (E (ps i)+1)
  have mp (i : Fin k) : 0 < moduli i := pow_pos (prime i).pos _
  let remn := fun i : Fin k => (i.val+1)*moduli i-i.val
  have pairwise : Set.Pairwise (↑(Finset.univ : Finset (Fin k))) (fun i j => (moduli i).Coprime (moduli j)) := by
    intro i _ j _ ne
    exact (((Nat.coprime_primes (prime i) (prime j)).2 (fun eq => ne (distinct eq))).pow_left _).pow_right _
  let crt := Nat.chineseRemainderOfFinset remn moduli Finset.univ (fun i _ => (mp i).ne') pairwise
  let D := Finset.univ.prod moduli
  have dp : 0 < D := Finset.prod_pos (fun i _ => mp i)
  let C := H+1
  let A := crt.val+C*D
  have huge : C ≤ A := le_trans (Nat.le_mul_of_pos_right _ dp) (Nat.le_add_left ..)
  refine ⟨A,by dsimp [C] at huge; omega,?_⟩
  intro t q j hj eq
  let i : Fin k := ⟨j,hj⟩
  have hpos : 0 < (f^[t] n).factorization q := by dsimp [C] at huge; omega
  have mem : q ∈ (f^[t] n).primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  have bound := (Finset.single_le_sum (f := fun q => ((f^[t] n).factorization q).factorization (ps i))
    (fun _ _ => Nat.zero_le _) mem).trans (input_bound b (ps i) t)
  suffices dv : moduli i ∣ (f^[t] n).factorization q by
    have high := ((prime i).pow_dvd_iff_le_factorization (k := E (ps i)+1) hpos.ne').1 dv
    omega
  rw [eq]
  have dvi : moduli i ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have extra : moduli i ∣ C*D := dvi.trans (dvd_mul_left _ _)
  have he : A ≡ crt.val [MOD moduli i] := by
    change (crt.val+C*D) % moduli i = crt.val % moduli i
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd extra]
  have sum := ((he.trans (crt.property i (Finset.mem_univ i))).add_right j)
  have jle : j ≤ (j+1)*moduli i := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (mp i))
  have add : remn i+j=(j+1)*moduli i := Nat.sub_add_cancel jle
  rw [add] at sum
  exact (sum.dvd_iff dvd_rfl).2 (dvd_mul_left _ _)


/-- For p > C a proper multiple of p at most C*p contributes one
unit to column p, and at least one unit to some column at most C. -/
lemma middle {m p C : ℕ} (hp : p.Prime) (hc : C < p) :
    m.factorization p ≤
      (if m = p then 1 else 0) + (if C*p < m then m.factorization p else 0) +
      ∑ r ∈ range (C+1), m.factorization r := by
  by_cases h : C*p < m
  · rw [if_pos h]
    omega
  by_cases same : m = p
  · rw [if_pos same, if_neg h, same, hp.factorization_self]
    omega
  by_cases zero : m.factorization p = 0
  · omega
  have mem : p ∈ m.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  obtain ⟨_, dv, nz⟩ := Nat.mem_primeFactors.mp mem
  obtain ⟨a, e⟩ := dv
  have ale : a ≤ C := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← e, Nat.mul_comm p C]
    exact le_of_not_gt h
  have ane : a ≠ 1 := by
    intro ha
    rw [ha, Nat.mul_one] at e
    exact same e
  have ap : a < p := lt_of_le_of_lt ale hc
  have lt : m < p^2 := by
    rw [e, sq]
    exact Nat.mul_lt_mul_of_pos_left ap hp.pos
  have lo : m.factorization p < 2 := by
    by_contra! hi
    exact (not_le_of_gt lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
      ((hp.pow_dvd_iff_le_factorization nz).2 hi))
  have prime := Nat.minFac_prime ane
  have am : a.minFac ∈ range (C+1) := mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.minFac_le (show 0 < a by
      by_contra! small
      rw [Nat.eq_zero_of_le_zero small, Nat.mul_zero] at e
      contradiction)).trans ale))
  have dv' : a.minFac ∣ m := e.symm ▸ (Nat.minFac_dvd a).trans (dvd_mul_left a p)
  have high := (prime.factorization_pos_of_dvd nz dv').trans_le
    (Finset.single_le_sum (f := fun r => m.factorization r) (fun _ _ => Nat.zero_le _) am)
  omega

/-- The middle range can be removed with a cost independent of the
cutoff, time and recipient. S can be any set of current prime labels. -/
lemma input_split {n : ℕ} {E : ℕ → ℕ}
    (b : ∀ p t : ℕ, (f^[t] n).factorization p ≤ E p)
    {p C t : ℕ} (hp : p.Prime) (hc : C < p) (S : Finset ℕ) (hs : S ⊆ (f^[t] n).primeFactors) :
    (∑ q ∈ S, ((f^[t] n).factorization q).factorization p) ≤
      (S.filter fun q => (f^[t] n).factorization q = p).card +
      (∑ q ∈ S with C*p < (f^[t] n).factorization q, ((f^[t] n).factorization q).factorization p) +
      ∑ r ∈ range (C+1), E r := by
  have a := Finset.sum_le_sum (s := S)
    (fun q _ => middle (m := (f^[t] n).factorization q) hp hc)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
    smul_eq_mul, mul_one] at a
  apply a.trans
  apply Nat.add_le_add_left
  rw [sum_comm]
  exact sum_le_sum fun r _ =>
    (sum_le_sum_of_subset hs).trans (input_bound b r t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6420ebd0e70e1565efc0495b2092b53ebb75976a/reductions/mo-152946.R2.lean
-- The support argument adapts the parent reduction by @bigdegenenergy.
/-- Any uniform height bound gives a support bound, including at time zero. -/
lemma support_of_height {n M : ℕ} (h : ∀ t q : ℕ, (f^[t] n).factorization q ≤ M) :
    ∃ S : Finset ℕ, ∀ t : ℕ, (f^[t] n).primeFactors ⊆ S := by
  refine ⟨n.primeFactors ∪ range (M+1), ?_⟩
  intro t
  induction t with
  | zero => exact subset_union_left
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    intro p hp
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
    unfold f at dv
    obtain ⟨q, hq, mul⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp pr)
      (fun q => (f^[t] n).factorization q * q ^ ((f^[t] n).factorization q - 1))).mp dv
    rcases pr.dvd_mul.mp mul with h₁ | h₂
    · have pos : 0 < (f^[t] n).factorization q := by
        rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
      exact mem_union.mpr (.inr (mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_of_dvd pos h₁).trans (h t q)))))
    · have e := Nat.prime_eq_prime_of_dvd_pow pr (Nat.prime_of_mem_primeFactors hq) h₂
      exact e.symm ▸ ih hq

/-- Every sufficiently high cutoff must admit a first crossing that
takes more than k units of input solely from labels at most y. -/
theorem crossing {n : ℕ} {E : ℕ → ℕ}
    (b : ∀ p t : ℕ, (f^[t] n).factorization p ≤ E p)
    (esc : ¬ ∃ S : Finset ℕ, ∀ t : ℕ, (f^[t] n).primeFactors ⊆ S) (k : ℕ) :
    ∃ A : ℕ, ∀ y ≥ A, ∃ t p : ℕ, y < p ∧ p.Prime ∧
      (∀ s ≤ t, ∀ r > y, (f^[s] n).factorization r < A) ∧
      k < ∑ q ∈ (f^[t] n).primeFactors with q ≤ y,
        ((f^[t] n).factorization q).factorization p := by
  classical
  obtain ⟨A, ha, gap⟩ := blocks b k n
  refine ⟨A, ?_⟩
  intro y hy
  let Q (t : ℕ) := ∃ p > y, A ≤ (f^[t] n).factorization p
  have existsTime : ∃ t, Q t := by
    by_contra miss
    apply esc
    apply support_of_height (M := A + ∑ r ∈ range (y+1), E r)
    intro t q
    by_cases small : q ≤ y
    · exact (b q t).trans ((single_le_sum (f := E) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le small))).trans (Nat.le_add_left ..))
    · have := not_le.mp (show ¬ A ≤ (f^[t] n).factorization q from
        fun hg => miss ⟨t, q, by omega, hg⟩)
      omega
  obtain ⟨p, py, hit⟩ := Nat.find_spec existsTime
  have nz : Nat.find existsTime ≠ 0 := by
    intro eq
    rw [eq, Function.iterate_zero_apply] at hit
    by_cases hn : n = 0
    · simp [hn] at hit
      omega
    · have := Nat.factorization_lt p hn
      omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [ht, Nat.succ_eq_add_one] at hit
  have low (s : ℕ) (hs : s ≤ t) (r : ℕ) (hr : y < r) :
      (f^[s] n).factorization r < A := by
    exact not_le.mp fun big => Nat.find_min existsTime
      (show s < Nat.find existsTime by omega) ⟨r, hr, big⟩
  have big : A+k ≤ (f^[t+1] n).factorization p := by
    by_contra! small
    exact gap (t+1) p ((f^[t+1] n).factorization p - A) (by omega) (by omega)
  have prime : p.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime _ bad] at hit
    omega
  refine ⟨t, p, py, prime, low, ?_⟩
  have equal : (∑ q ∈ (f^[t] n).primeFactors with q ≤ y,
        ((f^[t] n).factorization q).factorization p) =
      ∑ q ∈ (f^[t] n).primeFactors, ((f^[t] n).factorization q).factorization p := by
    apply sum_subset (filter_subset _ _)
    intro q hq outside
    have qy : y < q := by
      by_contra! sm
      exact outside (mem_filter.mpr ⟨hq, sm⟩)
    have small := low t le_rfl q qy
    exact Nat.factorization_eq_zero_of_lt (by omega)
  rw [equal]
  rw [Function.iterate_succ_apply', valuation_formula] at big
  have prior := low t le_rfl p py
  omega

/-- It suffices to check *both* conditions along just one sequence of
cutoffs. No bound on the number of contributing composites is required. -/
theorem sparse_cut {n M C : ℕ}
    (b : ∀ p : ℕ, ∃ E : ℕ, ∀ t : ℕ, (f^[t] n).factorization p ≤ E)
    (cuts : ∀ B : ℕ, ∃ y ≥ B, ∀ t p : ℕ, y < p → p.Prime →
      (∀ s ≤ t, ∀ r > y, (f^[s] n).factorization r < y) →
      let x := f^[t] n
      let S := x.primeFactors.filter fun q => q ≤ y
      (S.filter fun q => x.factorization q = p).card ≤ M ∧
      (∑ q ∈ S with C*p < x.factorization q, (x.factorization q).factorization p) ≤ C) :
    ∃ S : Finset ℕ, ∀ t : ℕ, (f^[t] n).primeFactors ⊆ S := by
  classical
  choose E eb using b
  by_contra bad
  obtain ⟨A, ha⟩ := crossing eb bad (M + C + ∑ r ∈ range (C+1), E r)
  obtain ⟨y, hy, cut⟩ := cuts (max A C)
  have ay : A ≤ y := le_trans (le_max_left _ _) hy
  obtain ⟨t, p, py, hp, low, many⟩ := ha y ay
  obtain ⟨few, tail⟩ := cut t p py hp (fun s hs r hr => (low s hs r hr).trans_le ay)
  have cp : C < p := lt_of_le_of_lt (le_trans (le_max_right _ _) hy) py
  exact (not_le_of_gt many)
    ((input_split eb hp cp _ (filter_subset _ _)).trans
      (Nat.add_le_add (Nat.add_le_add few tail) le_rfl))

/-- Repeated exact prime values in the exponents on a sparse sequence of cuts. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ p : ℕ, ∃ E : ℕ, ∀ t : ℕ, (f^[t] n).factorization p ≤ E) →
    ∃ M : ℕ, ∀ B : ℕ, ∃ y ≥ B, ∀ t p : ℕ, y < p → p.Prime →
      (∀ s ≤ t, ∀ r > y, (f^[s] n).factorization r < y) →
      let x := f^[t] n
      ((x.primeFactors.filter fun q => q ≤ y).filter fun q => x.factorization q = p).card ≤ M

/-- Input only from the large-cofactor tail, before a large exponent
has been reached to the right of the cutoff. -/
def H2 : Prop :=
  ∀ n : ℕ, (∀ p : ℕ, ∃ E : ℕ, ∀ t : ℕ, (f^[t] n).factorization p ≤ E) →
    ∃ C : ℕ, ∀ y t p : ℕ, y < p → p.Prime →
      (∀ s ≤ t, ∀ r > y, (f^[s] n).factorization r < y) →
      let x := f^[t] n
      let S := x.primeFactors.filter fun q => q ≤ y
      (∑ q ∈ S with C*p < x.factorization q, (x.factorization q).factorization p) ≤ C

theorem main : H1 → H2 → OMA.R_mo_152946_R2.H2 := by
  intro h₁ h₂ n b
  obtain ⟨M, hM⟩ := h₁ n b
  obtain ⟨C, hC⟩ := h₂ n b
  apply sparse_cut (M := M) (C := C) b
  intro B
  obtain ⟨y, hy, sparse⟩ := hM B
  exact ⟨y, hy, fun t p lt hp low => ⟨sparse t p lt hp low, hC y t p lt hp low⟩⟩

end OMA.R_mo_152946_R2_H2_R2
