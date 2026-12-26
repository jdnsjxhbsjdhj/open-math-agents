import FormalConjectures.ErdosProblems.«1060»

-- Reduction Erdos1060.erdos_1060.parts.ii.R3 of Erdős Problem 1060 — ii
-- Credit: @Ethant35
/-! # Reducing multiplicities to conflicting positive valuations

Author Ethan. Let F(k) = k σ(k). Partition each fibre by two colourings.
The first separates exponent 1 from higher positive exponents. The second
separates distinct exponents that are both at least 2. Neither colouring
has to separate a prime's absence from its presence.

The main estimate here is unconditional. Among solutions for which each
prime has only one possible positive exponent, the number of solutions
is at most (1 + log n)^2. Thus all choices of which primes are present
cost only a quadratic logarithm, even if the exponents are arbitrarily
large. See the proof of compatibleBound and the intervening lemmas.

The squarefree case of injectivity is known from Noppakaew–Pongsriiam,
Product of Some Polynomials and Arithmetic Functions, Thm. 12, and is
discussed at www.erdosproblems.com/forum/thread/1060.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R3


open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∃ a : ℕ, ∀ᶠ n : ℕ in atTop,
    let F := (Iic n).filter fun k => k * σ 1 k = n
    ∃ c : ℕ → ℕ, ((F.image c).card : ℝ) ≤ Real.log n ^ a ∧
      ∀ x ∈ F, ∀ y ∈ F, c x = c y → ∀ p ∈ x.primeFactors,
        x.factorization p = 1 → y.factorization p ≤ 1

def H2 : Prop :=
  ∃ b : ℕ, ∀ᶠ n : ℕ in atTop,
    let F := (Iic n).filter fun k => k * σ 1 k = n
    ∃ c : ℕ → ℕ, ((F.image c).card : ℝ) ≤ Real.log n ^ b ∧
      ∀ x ∈ F, ∀ y ∈ F, c x = c y → ∀ p ∈ x.primeFactors,
        1 < x.factorization p → 1 < y.factorization p →
          x.factorization p = y.factorization p

lemma powerProductDvd (s : Finset ℕ) (e : ℕ → ℕ) {z : ℕ}
    (hp : ∀ q ∈ s, q.Prime) (h : ∀ q ∈ s, q ^ e q ∣ z) :
    (∏ q ∈ s, q ^ e q) ∣ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hs ih =>
    rw [prod_insert hs]
    have hc : (p ^ e p).Coprime (∏ q ∈ s, q ^ e q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes _ _ (hp _ (mem_insert_self _ _))
        (hp _ (mem_insert_of_mem hq)) (fun he => hs (he ▸ hq))
    exact hc.mul_dvd_of_dvd_of_dvd (h _ (mem_insert_self _ _))
      (ih (fun q hq => hp _ (mem_insert_of_mem hq))
        (fun q hq => h _ (mem_insert_of_mem hq)))

/-- Remove the equal prime powers. Every remaining input prime power on
one side must divide the product of the remaining divisor sums on the other. -/
lemma crossDvd (X Y : Finset ℕ) (e g : ℕ → ℕ)
    (hp : ∀ p ∈ X ∪ Y, p.Prime) (hg : ∀ p ∈ X ∪ Y, 0 < g p)
    (heq : (∏ p ∈ X, p ^ e p * g p) = ∏ p ∈ Y, p ^ e p * g p)
    {q : ℕ} (hx : q ∈ X) (hy : q ∉ Y) :
    q ^ e q ∣ ∏ p ∈ Y \ X, g p := by
  let b := fun p : ℕ => p ^ e p * g p
  have hcommon : 0 < ∏ p ∈ X ∩ Y, b p := by
    apply prod_pos
    intro p h
    have hu : p ∈ X ∪ Y := mem_union_left _ (mem_inter.mp h).1
    exact Nat.mul_pos (pow_pos (hp p hu).pos _) (hg p hu)
  have hd : (∏ p ∈ X \ Y, b p) = ∏ p ∈ Y \ X, b p := by
    apply Nat.eq_of_mul_eq_mul_left hcommon
    rw [prod_inter_mul_prod_sdiff, inter_comm, prod_inter_mul_prod_sdiff]
    exact heq
  have hv : q ^ e q ∣ ∏ p ∈ Y \ X, b p := by
    rw [← hd]
    exact (dvd_mul_right _ (g q)).trans (dvd_prod_of_mem b (mem_sdiff.mpr ⟨hx,hy⟩))
  unfold b at hv
  rw [prod_mul_distrib] at hv
  have hc : (q ^ e q).Coprime (∏ p ∈ Y \ X, p ^ e p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    exact Nat.coprime_pow_primes _ _ (hp _ (mem_union_left _ hx))
      (hp _ (mem_union_right _ (mem_sdiff.mp h).1))
      (fun he => (mem_sdiff.mp h).2 (he ▸ hx))
  exact hc.dvd_of_dvd_mul_left hv

/-- For each varying prime record the solutions where its presence differs
from the base solution. Distinct records permit a change of q with p fixed. -/
lemma separate (A : Finset ℕ) (z p q : ℕ) (hz : z ∈ A)
    (hvar : ∃ x ∈ A, ∃ y ∈ A, q ∈ x.primeFactors ∧ q ∉ y.primeFactors)
    (hne : (A.filter fun x => (p ∈ x.primeFactors ↔ p ∉ z.primeFactors)) ≠
      (A.filter fun x => (q ∈ x.primeFactors ↔ q ∉ z.primeFactors))) :
    ∃ x ∈ A, ∃ y ∈ A, q ∈ x.primeFactors ∧ q ∉ y.primeFactors ∧
      (p ∈ x.primeFactors ↔ p ∈ y.primeFactors) := by
  by_contra! bad
  obtain ⟨a,ha,b,hb,hqa,hqb⟩ := hvar
  have hab := bad a ha b hb hqa hqb
  have rel : ∀ x ∈ A, (p ∈ x.primeFactors ↔ p ∈ a.primeFactors) ↔ q ∈ x.primeFactors := by
    intro x hx
    by_cases h : q ∈ x.primeFactors
    · have := bad x hx b hb h hqb
      tauto
    · have := bad a ha x hx hqa h
      tauto
  apply hne
  apply filter_congr
  intro x hx
  have h := rel x hx
  have h' := rel z hz
  tauto


lemma countPatterns (A U : Finset ℕ) (z : ℕ)
    (labels : ℕ → Finset ℕ)
    (hl : ∀ q, labels q = A.filter fun x => (q ∈ x.primeFactors ↔ q ∉ z.primeFactors))
    (hu : ∀ x ∈ A, ∀ y ∈ A, x.primeFactors \ y.primeFactors ⊆ U)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, x.primeFactors = y.primeFactors → x = y) :
    A.card ≤ 2 ^ (U.image labels).card := by
  let code := fun x => (U.image labels).filter fun t => x ∈ t
  have sub : ∀ x ∈ A, ∀ y ∈ A, code x = code y → x.primeFactors ⊆ y.primeFactors := by
    intro x hx y hy he q hqx
    by_contra hqy
    have hq := hu x hx y hy (mem_sdiff.mpr ⟨hqx,hqy⟩)
    have heq : labels q ∈ code x ↔ labels q ∈ code y := by rw [he]
    have hm : labels q ∈ U.image labels := mem_image_of_mem _ hq
    simp only [code,mem_filter,hm,true_and] at heq
    rw [hl] at heq
    simp only [mem_filter, hx, hy, hqx, hqy] at heq
    tauto
  rw [← card_powerset]
  apply card_le_card_of_injOn code
  · intro x _
    exact mem_powerset.mpr (filter_subset _ _)
  · intro x hx y hy he
    exact hinj x hx y hy (Subset.antisymm (sub x hx y hy he) (sub y hy x hx he.symm))

/-- The product of all varying prime powers W divides the product G of
their divisor sums. Write G = W T. A prime q not dividing T must get
all its required factors from primes with precisely the same record. -/
lemma internalSupply (U : Finset ℕ) (e g : ℕ → ℕ) (labels : ℕ → Finset ℕ)
    (T : ℕ) (hp : ∀ p ∈ U, p.Prime)
    (hG : (∏ p ∈ U, g p) = (∏ p ∈ U, p ^ e p) * T)
    (hd : ∀ q ∈ U, ∀ p ∈ U, labels p ≠ labels q →
      q ^ e q ∣ ∏ r ∈ U.erase p, g r)
    (q : ℕ) (hq : q ∈ U) (ht : ¬ q ∣ T) :
    q ^ e q ∣ ∏ p ∈ U with labels p = labels q, g p := by
  have hqp := hp q hq
  have hnot : ∀ p ∈ U, labels p ≠ labels q → ¬ q ∣ g p := by
    intro p hp' hl hgp
    have h : q ^ e q * q ∣ ∏ r ∈ U, g r := by
      rw [← U.prod_erase_mul g hp']
      exact mul_dvd_mul (hd q hq p hp' hl) hgp
    rw [hG, ← mul_prod_erase _ _ hq, mul_assoc, Nat.mul_dvd_mul_iff_left (pow_pos hqp.pos _)] at h
    have hc : q.Coprime (∏ r ∈ U.erase q, r ^ e r) := by
      refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
      obtain ⟨hne,hr⟩ := mem_erase.mp hr
      exact ((Nat.coprime_primes hqp (hp r hr)).mpr hne.symm).pow_right _
    exact ht (hc.dvd_of_dvd_mul_left h)
  have h : q ^ e q ∣ ∏ p ∈ U, g p := by
    rw [hG]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ hq) _
  let C := U.filter fun p => labels p = labels q
  have hs : C ⊆ U := filter_subset _ _
  rw [← prod_sdiff (f:=g) hs] at h
  have hc : q.Coprime (∏ p ∈ U \ C, g p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp'
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hp'
    exact hqp.coprime_iff_not_dvd.mpr (hnot p hu (fun he => hn (mem_filter.mpr ⟨hu,he⟩)))
  exact (hc.pow_left _).dvd_of_dvd_mul_left h

lemma double_of_strict_dvd {a b : ℕ} (hle : a < b) (hd : a ∣ b) : 2*a ≤ b := by
  obtain ⟨k,rfl⟩ := hd
  have : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hle
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ this

/-- A record consisting entirely of primes outside T costs a factor of
at least two. There are at most log₂ T such records. The remaining
records are controlled by the distinct primes of T. -/
lemma labelBound (U : Finset ℕ) (e g : ℕ → ℕ) (labels : ℕ → Finset ℕ)
    (T : ℕ) (hp : ∀ p ∈ U, p.Prime) (hg : ∀ p ∈ U, p ^ e p < g p)
    (hG : (∏ p ∈ U, g p) = (∏ p ∈ U, p ^ e p) * T)
    (hd : ∀ q ∈ U, ∀ p ∈ U, labels p ≠ labels q →
      q ^ e q ∣ ∏ r ∈ U.erase p, g r) :
    2 ^ (U.image labels).card ≤ T ^ 2 := by
  classical
  let B := U.filter fun p => p ∣ T
  let L := U.image labels
  let E := B.image labels
  have hpos : ∀ p ∈ U, 0 < p ^ e p := fun p h => pow_pos (hp p h).pos _
  have hT : 0 < T := by
    have hh : 0 < ∏ p ∈ U, g p := prod_pos fun p h => (hpos p h).trans (hg p h)
    rw [hG] at hh
    exact Nat.pos_of_ne_zero fun he => by simp [he] at hh
  have hB : 2 ^ E.card ≤ T := by
    calc
      _ ≤ 2 ^ B.card := Nat.pow_le_pow_right (by decide) card_image_le
      _ = ∏ _p ∈ B, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ B, p := prod_le_prod' fun p h => (hp p (mem_filter.mp h).1).two_le
      _ ≤ T := Nat.le_of_dvd hT (prod_primes_dvd T
        (fun p h => (hp p (mem_filter.mp h).1).prime) (fun p h => (mem_filter.mp h).2))
  let cost := fun t => if t ∈ E then 1 else (2:ℕ)
  have hcost : ∀ t ∈ L, cost t * (∏ p ∈ U with labels p = t, p ^ e p) ≤
      ∏ p ∈ U with labels p = t, g p := by
    intro t ht
    let C := U.filter fun p => labels p = t
    have hs : C ⊆ U := filter_subset _ _
    by_cases h : t ∈ E
    · rw [show cost t = 1 by simp [cost,h], one_mul]
      exact prod_le_prod' fun p h' => (hg p (hs h')).le
    rw [show cost t = 2 by simp [cost,h]]
    apply double_of_strict_dvd
    · obtain ⟨p,hu,he⟩ := mem_image.mp ht
      exact prod_lt_prod (fun q hq => hpos q (hs hq))
        (fun q hq => (hg q (hs hq)).le) ⟨p,mem_filter.mpr ⟨hu,he⟩,hg p hu⟩
    · apply powerProductDvd C e (fun p h' => hp p (hs h'))
      intro q hq
      obtain ⟨hu,he⟩ := mem_filter.mp hq
      have htq : ¬ q ∣ T := fun h' => h (mem_image.mpr ⟨q,mem_filter.mpr ⟨hu,h'⟩,he⟩)
      rw [← he]
      exact internalSupply U e g labels T hp hG hd q hu htq
  have hmap : ∀ p ∈ U, labels p ∈ L := fun p h => mem_image_of_mem _ h
  have hprod := prod_le_prod' hcost
  rw [prod_mul_distrib, prod_fiberwise_of_maps_to hmap, prod_fiberwise_of_maps_to hmap,
    hG, mul_comm _ T] at hprod
  have hc : (∏ t ∈ L, cost t) ≤ T :=
    Nat.le_of_mul_le_mul_right hprod (prod_pos hpos)
  have hs : E ⊆ L := image_mono labels (filter_subset _ _)
  have hclean : 2 ^ (L \ E).card ≤ T := by
    calc
      _ = ∏ _t ∈ L \ E, 2 := by rw [prod_const]
      _ = ∏ t ∈ L, cost t := by
        rw [← prod_sdiff (f:=cost) hs]
        have hone : (∏ t ∈ E, cost t) = 1 := prod_eq_one fun t ht => if_pos ht
        rw [hone,mul_one]
        exact prod_congr rfl fun t ht => (if_neg (mem_sdiff.mp ht).2).symm
      _ ≤ T := hc
  change 2 ^ L.card ≤ T^2
  rw [← card_sdiff_add_card_eq_card hs, pow_add, sq]
  exact Nat.mul_le_mul hclean hB


lemma sigmaStrict {k : ℕ} (hk : 1 < k) : k < σ 1 k := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : 1 ≤ ∑ i ∈ k.properDivisors, i :=
    single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hk)
  omega

lemma abundance {K n T : ℕ} (hK : 0 < K) (hn : K ≤ n) (he : σ 1 K = K*T) :
    (T : ℝ) ≤ 1 + Real.log n := by
  have hsub : K.divisors ⊆ Icc 1 n := by
    intro i hi
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,
      (Nat.le_of_dvd hK (Nat.mem_divisors.mp hi).1).trans hn⟩
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  apply le_of_mul_le_mul_left _ hk
  calc
    _ = ((σ 1 K : ℕ) : ℝ) := by rw [he, Nat.cast_mul]
    _ = ∑ i ∈ K.divisors, (↑(K/i) : ℝ) := by
      rw [sigma_one_apply, ← Nat.sum_div_divisors K (fun i => i), Nat.cast_sum]
    _ = (K:ℝ) * ∑ i ∈ K.divisors, (i:ℝ)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.cast_div (Nat.mem_divisors.mp hi).1
        (by exact_mod_cast (Nat.pos_of_mem_divisors hi).ne' : (i:ℝ) ≠ 0), div_eq_mul_inv]
    _ ≤ (K:ℝ) * ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)) hk.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hk.le
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log n

/-- The prime-power products in a fixed family are determined by the
support. No squarefreeness or coprimality between solutions is assumed. -/
lemma compatibleBound (A : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (heq : ∀ x ∈ A, x * σ 1 x = n)
    (hmatch : ∀ x ∈ A, ∀ y ∈ A, ∀ p ∈ x.primeFactors, p ∈ y.primeFactors →
      x.factorization p = y.factorization p) :
    (A.card : ℝ) ≤ (1 + Real.log n)^2 := by
  classical
  obtain hem|hne := A.eq_empty_or_nonempty
  · rw [hem,card_empty,Nat.cast_zero]; positivity
  obtain ⟨z,hz⟩ := hne
  have hnz : ∀ x ∈ A, x ≠ 0 := by
    rintro x hx rfl
    have := heq 0 hx
    simp at this
    omega
  have hex : ∀ p : ℕ, ∃ k : ℕ, ∀ x ∈ A, p ∈ x.primeFactors → x.factorization p = k := by
    intro p
    by_cases h : ∃ y ∈ A, p ∈ y.primeFactors
    · obtain ⟨y,hy,hp⟩ := h
      exact ⟨y.factorization p,fun x hx hp' => hmatch x hx y hy p hp' hp⟩
    · exact ⟨0,fun x hx hp => (h ⟨x,hx,hp⟩).elim⟩
  choose e he using hex
  let w := fun p : ℕ => p ^ e p
  let g := fun p : ℕ => σ 1 (w p)
  have hxprod : ∀ x ∈ A, (∏ p ∈ x.primeFactors, w p) = x := by
    intro x hx
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization (hnz x hx)).symm
    apply prod_congr rfl
    intro p hp
    rw [he p x hx hp]
  have hcop : ∀ W : Finset ℕ, (∀ p ∈ W, p.Prime) →
      σ 1 (∏ p ∈ W, w p) = ∏ p ∈ W, g p := by
    intro W h
    apply isMultiplicative_sigma.map_prod
    intro p hp q hq hne
    exact Nat.coprime_pow_primes _ _ (h _ hp) (h _ hq) hne
  have hfull : ∀ x ∈ A, (∏ p ∈ x.primeFactors, p ^ e p * g p) = n := by
    intro x hx
    rw [prod_mul_distrib, ← hcop _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
    change (∏ p ∈ x.primeFactors, w p) * σ 1 (∏ p ∈ x.primeFactors, w p) = n
    rw [hxprod x hx, heq x hx]
  let U := A.biUnion fun x => A.biUnion fun y => x.primeFactors \ y.primeFactors
  have hsub : ∀ x ∈ A, ∀ y ∈ A, x.primeFactors \ y.primeFactors ⊆ U :=
    fun x hx y hy _ h => mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨y,hy,h⟩⟩
  have hvar : ∀ q ∈ U, ∃ x ∈ A, ∃ y ∈ A, q ∈ x.primeFactors ∧ q ∉ y.primeFactors := by
    intro q hq
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hq
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
    exact ⟨x,hx,y,hy,mem_sdiff.mp h⟩
  have hp : ∀ p ∈ U, p.Prime := by
    intro p h
    obtain ⟨x,_,_,_,hpx,_⟩ := hvar p h
    exact Nat.prime_of_mem_primeFactors hpx
  have hg : ∀ p ∈ U, p ^ e p < g p := by
    intro p h
    obtain ⟨x,hx,_,_,hpx,_⟩ := hvar p h
    have hpos : 0 < e p := by
      rw [← he p x hx hpx]
      exact (hp p h).factorization_pos_of_dvd (hnz x hx) (Nat.mem_primeFactors.mp hpx).2.1
    exact sigmaStrict (one_lt_pow₀ (hp p h).one_lt hpos.ne')
  have hcross : ∀ x ∈ A, ∀ y ∈ A, ∀ q ∈ x.primeFactors, q ∉ y.primeFactors →
      q ^ e q ∣ ∏ p ∈ y.primeFactors \ x.primeFactors, g p := by
    intro x hx y hy q hqx hqy
    have hprime : ∀ p ∈ x.primeFactors ∪ y.primeFactors, p.Prime := by
      intro p h
      rcases mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors h
    exact crossDvd _ _ e g hprime (fun p h => sigma_pos _ _ (pow_ne_zero _ (hprime p h).ne_zero))
      ((hfull x hx).trans (hfull y hy).symm) hqx hqy
  let K := ∏ p ∈ U, w p
  have hK : 0 < K := prod_pos fun p h => pow_pos (hp p h).pos _
  have hKn : K ∣ n := by
    apply powerProductDvd U e hp
    intro p h
    obtain ⟨x,hx,_,_,hpx,_⟩ := hvar p h
    rw [← heq x hx]
    apply dvd_mul_of_dvd_left
    rw [← hxprod x hx]
    exact dvd_prod_of_mem w hpx
  have hKG : K ∣ ∏ p ∈ U, g p := by
    apply powerProductDvd U e hp
    intro p h
    obtain ⟨x,hx,y,hy,hpx,hpy⟩ := hvar p h
    exact (hcross x hx y hy _ hpx hpy).trans
      (prod_dvd_prod_of_subset _ _ g (hsub y hy x hx))
  obtain ⟨T,hT⟩ := hKG
  let labels := fun q => A.filter fun x => (q ∈ x.primeFactors ↔ q ∉ z.primeFactors)
  have hd : ∀ q ∈ U, ∀ p ∈ U, labels p ≠ labels q →
      q ^ e q ∣ ∏ r ∈ U.erase p, g r := by
    intro q hq p _ hne
    obtain ⟨x,hx,y,hy,hqx,hqy,hp⟩ := separate A z p q hz (hvar q hq) hne
    apply (hcross x hx y hy q hqx hqy).trans
    apply prod_dvd_prod_of_subset
    intro r hr
    refine mem_erase.mpr ⟨?_,hsub y hy x hx hr⟩
    rintro rfl
    exact (mem_sdiff.mp hr).2 (hp.mpr (mem_sdiff.mp hr).1)
  have hi : ∀ x ∈ A, ∀ y ∈ A, x.primeFactors = y.primeFactors → x = y := by
    intro x hx y hy he
    exact (hxprod x hx).symm.trans ((congrArg (fun t : Finset ℕ => t.prod w) he).trans (hxprod y hy))
  have hcard := (countPatterns A U z labels (fun _ => rfl) hsub hi).trans
    (labelBound U e g labels T hp hg hT hd)
  have hsig : σ 1 K = K * T := (hcop U hp).trans hT
  calc
    _ ≤ (T : ℝ)^2 := by exact_mod_cast hcard
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (abundance hK (Nat.le_of_dvd hn hKn) hsig) _


lemma colourBound (F : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (heq : ∀ x ∈ F, x * σ 1 x = n) (c d : ℕ → ℕ)
    (hc : ∀ x ∈ F, ∀ y ∈ F, c x = c y → ∀ p ∈ x.primeFactors,
      x.factorization p = 1 → y.factorization p ≤ 1)
    (hd : ∀ x ∈ F, ∀ y ∈ F, d x = d y → ∀ p ∈ x.primeFactors,
      1 < x.factorization p → 1 < y.factorization p →
      x.factorization p = y.factorization p) :
    (F.card : ℝ) ≤ (F.image c).card * (F.image d).card * (1+Real.log n)^2 := by
  let P := (F.image c) ×ˢ (F.image d)
  let f := fun x => (c x, d x)
  have hmap : Set.MapsTo f (↑F) (↑P) := fun x h =>
    mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  have hpos : ∀ x p : ℕ, p ∈ x.primeFactors → 0 < x.factorization p := by
    intro x p h
    obtain ⟨hp,hdiv,hx⟩ := Nat.mem_primeFactors.mp h
    exact hp.factorization_pos_of_dvd hx hdiv
  have hbd : ∀ t ∈ P, (((F.filter fun x => f x = t).card : ℕ) : ℝ) ≤
      (1+Real.log n)^2 := by
    intro t _
    apply compatibleBound _ hn (fun x h => heq x (mem_filter.mp h).1)
    intro x hx y hy p hp hq
    obtain ⟨hxf,hxt⟩ := mem_filter.mp hx
    obtain ⟨hyf,hyt⟩ := mem_filter.mp hy
    have he : f x = f y := hxt.trans hyt.symm
    have hec : c x = c y := congrArg Prod.fst he
    have hed : d x = d y := congrArg Prod.snd he
    have h₁ := hc x hxf y hyf hec p hp
    have h₂ := hc y hyf x hxf hec.symm p hq
    have h₃ := hd x hxf y hyf hed p hp
    have h₄ := hpos x p hp
    have h₅ := hpos y p hq
    omega
  calc
    _ = ∑ t ∈ P, (((F.filter fun x => f x = t).card : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hmap]
    _ ≤ ∑ _t ∈ P, (1+Real.log n)^2 := sum_le_sum hbd
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]

theorem main : H1 → H2 → type_of% @Erdos1060.erdos_1060.parts.ii := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨((a+b+2 : ℕ) : ℝ), Asymptotics.IsBigO.of_bound 4 ?_⟩
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [ha,hb,eventually_gt_atTop 0,hlog] with n h₁ h₂ hn hl
  change 1 ≤ Real.log (n : ℝ) at hl
  let F := (Iic n).filter fun k => k * σ 1 k = n
  obtain ⟨c,hc,h₁⟩ := h₁
  obtain ⟨d,hd,h₂⟩ := h₂
  have hg : ∀ x ∈ F, x * σ 1 x = n := fun _ h => (mem_filter.mp h).2
  have hbound := colourBound F hn hg c d h₁ h₂
  have hl' : 0 ≤ Real.log (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hl' _)]
  calc
    _ ≤ _ := hbound
    _ ≤ Real.log (n : ℝ)^a * Real.log (n : ℝ)^b * (2*Real.log (n : ℝ))^2 := by
      apply mul_le_mul (mul_le_mul hc hd (Nat.cast_nonneg _) (pow_nonneg hl' _)) _
        (sq_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [pow_add, pow_add]; ring

end OMA.R_Erdos1060_erdos_1060_parts_ii_R3

