import FormalConjectures.ErdosProblems.«1100»

/-!
# Coprime neighbours of squarefree divisors

For every k we reduce the unrestricted arithmetic maximum g(k) to 3^(k²)
ternary determinant calculations and finite subset comparisons. In
particular an explicit asymptotic equivalent is the k³-th root of

    ∑_{M ∈ {-1,0,1}^(k × k)} c(M)^(k³).

Here c(M) is computed as follows.

* Replace column j by ones and take the absolute determinant, for each j.
* Form all subset sums of those k numbers. A tie gives score zero.
* Otherwise count the disjoint pairs adjacent in increasing order.

The proof gives both an exact version (formula) and a relative error
bound 3^(1/k) − 1 for the displayed root at every positive k. The
power sum can be evaluated without factoring any numbers or generating
any primes. The estimate on the number of terms is within a constant
factor in the logarithm for methods listing all labelled orders
(order_count and order_iff). No lower bound for other algorithms is implied.

Two complementary explicit bounds are proved independently of the
power-sum approximation.

* For k ≥ 3, g(k) ≥ F_{k+1} + k − 2, with F₀ = 0 and F₁ = 1.
* For any integer r ≥ 0, put d = max(3r−k,0). Then
  d g(k) + min(d,r) ≤ 3 ∑_{j=0}^k binom(k,j) min(d,max(r−j,0)).
  The proof gives the more general fractional_cover inequality.

The formula determines the growth in terms of finite arithmetic sums.
An elementary expression for the exponential base remains open.

Background and attribution

* Erdős and Hall (1978), Erdős (1981), Erdős and Tenenbaum (1989),
  as in the problem statement.
* The subset-sum viewpoint occurs in M. Ross, 10.5281/zenodo.20769000,
  who also gives a three-part binomial bound, 10.5281/zenodo.20767146,
  and an unconditional golden-ratio lower estimate, 10.5281/zenodo.21790847.
* For the Fibonacci construction see I. Chevyrev, D. Searles and A. Slinko,
  On the Number of Facets of Polytopes Representing Comparative Probability
  Orders, arXiv:1103.3938. We give a signed-digit recurrence and in addition
  count initial carries for the adjacency statistic, which does not require
  flippability.
* The two related Lean arguments are credited at point of use.
-/

/-
## Tightening a system of strict homogeneous inequalities

Scale every comparison to have slack at least one. Start with the identity
matrix and lock one row at a time. A direction killing all the other rows
can be followed until a constraint becomes tight. The new row replaces the
one being locked without losing invertibility.
-/

namespace DivisorAtlas

open Finset Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

lemma replace {M : Matrix I I ℝ} (hm : M.det ≠ 0) {t : I} {u v : I → ℝ}
    (hv : u ⬝ᵥ v ≠ 0) (hz : ∀ i, i ≠ t → M i ⬝ᵥ v = 0) :
    (M.updateRow t u).det ≠ 0 := by
  intro hd
  obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have ht : M t ⬝ᵥ v ≠ 0 := by
    intro e
    have hn : v ≠ 0 := by intro h; simp [h] at hv
    apply hm
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hn,?_⟩
    funext i
    by_cases h : i = t
    · subst i; exact e
    exact hz i h
  have hu : u ⬝ᵥ w = 0 := by
    simpa [mulVec] using congrFun he t
  have hx : ∀ i, i ≠ t → M i ⬝ᵥ w = 0 := by
    intro i hi
    simpa only [mulVec, Matrix.updateRow_ne hi, Pi.zero_apply] using congrFun he i
  let y := (M t ⬝ᵥ v) • w - (M t ⬝ᵥ w) • v
  have hy : M *ᵥ y = 0 := by
    funext i
    simp only [mulVec, y, dotProduct_sub, dotProduct_smul, smul_eq_mul, Pi.zero_apply]
    by_cases h : i = t
    · subst i; ring
    rw [hx i h, hz i h]
    ring
  have h0 : y = 0 := by
    by_contra hn
    exact hm (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y,hn,hy⟩)
  have hd' : u ⬝ᵥ y = 0 := by rw [h0]; simp
  simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu, mul_zero, zero_sub,
    neg_eq_zero, mul_eq_zero] at hd'
  unfold y at h0
  rw [hd'.resolve_right hv, zero_smul, sub_zero, smul_eq_zero] at h0
  exact hw (h0.resolve_left ht)

lemma direction (M : Matrix I I ℝ) (hm : M.det ≠ 0) (t : I) :
    ∃ v : I → ℝ, v ≠ 0 ∧ ∀ i, i ≠ t → M i ⬝ᵥ v = 0 := by
  let a (i : I) : ℝ := if i = t then 1 else 0
  have he := M.mulVec_cramer a
  refine ⟨M.cramer a, ?_, ?_⟩
  · intro h
    have hh := congrFun he t
    simp [a, h] at hh
    exact hm hh.symm
  intro i hi
  simpa [a,hi,mulVec] using congrFun he i

variable {R : Finset (I → ℝ)}

def Feasible (R : Finset (I → ℝ)) (x : I → ℝ) := ∀ r ∈ R, 1 ≤ r ⬝ᵥ x

omit [DecidableEq I] in
lemma move {x v : I → ℝ} (hx : Feasible R x)
    (hn : ∃ r ∈ R, r ⬝ᵥ v < 0) :
    ∃ (c : ℝ) (r : I → ℝ), r ∈ R ∧ r ⬝ᵥ v < 0 ∧
      Feasible R (x + c • v) ∧ r ⬝ᵥ (x + c • v) = 1 := by
  classical
  let T := R.filter fun r => r ⬝ᵥ v < 0
  let f (r : I → ℝ) := (r ⬝ᵥ x - 1) / (-(r ⬝ᵥ v))
  obtain ⟨r,hr,hf⟩ := exists_min_image T f (filter_nonempty_iff.mpr hn)
  obtain ⟨hrR,hrv⟩ := mem_filter.mp hr
  have hp : 0 < -(r ⬝ᵥ v) := neg_pos.mpr hrv
  have hc : 0 ≤ f r := div_nonneg (sub_nonneg.mpr (hx r hrR)) hp.le
  refine ⟨f r, r, hrR, hrv, ?_, ?_⟩
  · intro u hu
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases h : u ⬝ᵥ v < 0
    · have := (le_div_iff₀ (neg_pos.mpr h)).mp (hf u (mem_filter.mpr ⟨hu,h⟩))
      linarith
    exact (hx u hu).trans (le_add_of_nonneg_right (mul_nonneg hc (le_of_not_gt h)))
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have he : f r * (-(r ⬝ᵥ v)) = r ⬝ᵥ x - 1 := div_mul_cancel₀ _ hp.ne'
  linarith

lemma lock (hR : ∀ v : I → ℝ, v ≠ 0 → ∃ r ∈ R, r ⬝ᵥ v ≠ 0)
    (hf : ∃ x, Feasible R x) (s : Finset I) :
    ∃ (M : Matrix I I ℝ) (x : I → ℝ), M.det ≠ 0 ∧ Feasible R x ∧
      ∀ i ∈ s, M i ∈ R ∧ M i ⬝ᵥ x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hf
    exact ⟨1,x,by simp,hx,by simp⟩
  | @insert t s ht ih =>
    obtain ⟨M,x,hm,hx,he⟩ := ih
    obtain ⟨w,hw,hz⟩ := direction M hm t
    obtain ⟨r,hr,hrw⟩ := hR w hw
    have hv : ∃ v : I → ℝ, (∀ i, i ≠ t → M i ⬝ᵥ v = 0) ∧ ∃ r ∈ R, r ⬝ᵥ v < 0 := by
      rcases hrw.lt_or_gt with h|h
      · exact ⟨w,hz,r,hr,h⟩
      exact ⟨-w, fun i hi => by rw [dotProduct_neg, hz i hi, neg_zero],
        r,hr,by rw [dotProduct_neg]; exact neg_neg_of_pos h⟩
    obtain ⟨v,hv,hn⟩ := hv
    obtain ⟨c,u,hu,huv,hf,he'⟩ := move hx hn
    refine ⟨M.updateRow t u,x + c • v, replace hm huv.ne hv, hf, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [Matrix.updateRow_self]
      exact ⟨hu,he'⟩
    have hit : i ≠ t := fun h => ht (h ▸ hi)
    rw [Matrix.updateRow_ne hit, dotProduct_add, dotProduct_smul, hv i hit, smul_zero, add_zero]
    exact he i hi

lemma vertex (hR : ∀ v : I → ℝ, v ≠ 0 → ∃ r ∈ R, r ⬝ᵥ v ≠ 0)
    {x : I → ℝ} (hx : ∀ r ∈ R, 0 < r ⬝ᵥ x) :
    ∃ (M : Matrix I I ℝ) (y : I → ℝ), M.det ≠ 0 ∧ Feasible R y ∧
      ∀ i, M i ∈ R ∧ M i ⬝ᵥ y = 1 := by
  have hf : ∃ y, Feasible R y := by
    rcases R.eq_empty_or_nonempty with h|h
    · subst R; exact ⟨0,by simp [Feasible]⟩
    obtain ⟨m,hm,hle⟩ := exists_min_image R (fun r => r ⬝ᵥ x) h
    refine ⟨(m ⬝ᵥ x)⁻¹ • x, fun r hr => ?_⟩
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
    exact (one_le_div (hx m hm)).mpr (hle r hr)
  obtain ⟨M,y,hm,hy,he⟩ := lock hR hf univ
  exact ⟨M,y,hm,hy,fun i => he i (mem_univ _)⟩

end DivisorAtlas

/-
## Ternary certificates and integral representatives

A certificate is a k by k table with entries −1, 0 and 1.
Its vector of unsigned column-replacement determinants has the prescribed
strict subset-sum ordering.
-/

namespace DivisorAtlas

open Matrix Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def tables (I : Type) [Fintype I] [DecidableEq I] : Finset (I → I → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => ({-1,0,1} : Finset ℤ)

lemma tables_card :
    (tables I).card = 3^(Fintype.card I ^ 2) := by
  simp [tables, Fintype.card_piFinset, show ({-1,0,1} : Finset ℤ).card = 3 by decide,
    sq, pow_mul]

def weights (M : I → I → ℤ) (j : I) : ℕ :=
  ((Matrix.of M).updateCol j (fun _ => 1)).det.natAbs

def mass {K : Type} [AddCommMonoid K] (x : I → K) (s : Finset I) := ∑ j ∈ s, x j

def compareRow (s t : Finset I) (j : I) : ℤ :=
  (if j ∈ t then 1 else 0) - (if j ∈ s then 1 else 0)

def liftRow (r : I → ℤ) : I → ℝ := fun j => r j

lemma eval_compare (s t : Finset I) (x : I → ℝ) :
    liftRow (compareRow s t) ⬝ᵥ x = mass x t - mass x s := by
  simp [liftRow, compareRow, dotProduct, mass, sub_mul, ite_mul, sum_sub_distrib]

omit [Fintype I] in
lemma range_compare (s t : Finset I) (j : I) :
    compareRow s t j ∈ ({-1,0,1} : Finset ℤ) := by
  unfold compareRow
  split_ifs <;> simp

lemma determinant_weights (M : I → I → ℤ) (A : Matrix I I ℝ)
    (hM : ∀ i, liftRow (M i) = A i) (x : I → ℝ)
    (h : ∀ i, A i ⬝ᵥ x = 1) (hx : ∀ i, 0 < x i) (j : I) :
    (weights M j : ℝ) = |A.det| * x j := by
  let σ := Int.castRingHom ℝ
  have e : σ.mapMatrix (Matrix.of M) = A := by
    ext i l
    exact congrFun (hM i) l
  have e' : σ.mapMatrix ((Matrix.of M).updateCol j (fun _ => 1)) =
      A.updateCol j (fun i => ∑ k, x k • A i k) := by
    rw [RingHom.mapMatrix_apply, Matrix.map_updateCol, ← RingHom.mapMatrix_apply, e]
    congr 1
    funext i
    simp only [Function.comp_apply, map_one, smul_eq_mul]
    simpa [dotProduct, mul_comm] using (h i).symm
  unfold weights
  rw [Nat.cast_natAbs, Int.cast_abs]
  have he := σ.map_det ((Matrix.of M).updateCol j (fun _ => 1))
  rw [e', Matrix.det_updateCol_sum, smul_eq_mul] at he
  change |σ _| = _
  rw [he, abs_mul, abs_of_pos (hx j), mul_comm]

lemma certificate {x : I → ℝ} (hx : ∀ j, 0 < x j) :
    ∃ M ∈ tables I, ∀ s t : Finset I, mass x s < mass x t →
      mass (weights M) s < mass (weights M) t := by
  classical
  let E := (univ : Finset (Finset I × Finset I)).filter fun st => mass x st.1 < mass x st.2
  let row (st : Finset I × Finset I) := compareRow st.1 st.2
  let R := E.image (liftRow ∘ row)
  have mem (s t : Finset I) (h : mass x s < mass x t) : liftRow (compareRow s t) ∈ R :=
    mem_image.mpr ⟨(s,t),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have ht (j : I) : liftRow (compareRow ∅ {j}) ∈ R := mem _ _ (by simpa [mass] using hx j)
  have hR : ∀ v : I → ℝ, v ≠ 0 → ∃ r ∈ R, r ⬝ᵥ v ≠ 0 := by
    intro v h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact ⟨_,ht j,by simpa [eval_compare, mass] using hj⟩
  have he : ∀ r ∈ R, 0 < r ⬝ᵥ x := by
    intro r hr
    obtain ⟨st,hst,rfl⟩ := mem_image.mp hr
    exact (eval_compare _ _ x).symm ▸ sub_pos.mpr (mem_filter.mp hst).2
  obtain ⟨A,y,hA,hy,ha⟩ := vertex hR he
  have hy' (j : I) : 0 < y j := by
    have h := hy _ (ht j)
    simpa [eval_compare,mass] using (zero_lt_one.trans_le h)
  choose p hp ep using fun i => mem_image.mp (ha i).1
  let M (i : I) := row (p i)
  have hM : M ∈ tables I :=
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => range_compare _ _ j
  have hm (s : Finset I) : ((mass (weights M) s : ℕ) : ℝ) = |A.det| * mass y s := by
    simp only [mass, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun j _ => determinant_weights M A ep y (fun i => (ha i).2) hy' j
  refine ⟨M,hM,fun s t h => ?_⟩
  have h' := zero_lt_one.trans_le (hy _ (mem s t h))
  rw [eval_compare, sub_pos] at h'
  have := mul_lt_mul_of_pos_left h' (abs_pos.mpr hA)
  rw [← hm, ← hm] at this
  exact_mod_cast this

end DivisorAtlas

/-
## Transfer between the subset-sum line and prime products

A fixed multiplicative window of ratio two suffices for each prime, uniformly
over the number of subsets. Only an integer gap between successive sums
is needed.
-/

namespace DivisorAtlas

open Finset
open scoped ArithmeticFunction.omega

variable {I : Type} [Fintype I] [DecidableEq I]

def product (p : I → ℕ) (s : Finset I) := ∏ j ∈ s, p j

def PrimeList (p : I → ℕ) := Function.Injective p ∧ ∀ j, (p j).Prime

lemma omega_eq (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  rfl

variable {p : I → ℕ}

omit [Fintype I] [DecidableEq I] in
lemma PrimeList.pos (hp : PrimeList p) (s : Finset I) : 0 < product p s :=
  prod_pos fun _ _ => (hp.2 _).pos

omit [Fintype I] [DecidableEq I] in
lemma PrimeList.factors (hp : PrimeList p) (s : Finset I) :
    (product p s).primeFactors = s.image p := by
  have hs : ∀ q ∈ s.image p, Nat.Prime q := by
    intro q hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact hp.2 j
  have he := Nat.primeFactors_prod hs
  rw [prod_image hp.1.injOn] at he
  exact he

omit [Fintype I] [DecidableEq I] in
lemma PrimeList.injective (hp : PrimeList p) : Function.Injective (product p) := by
  intro s t h
  apply image_injective hp.1
  rw [← hp.factors, ← hp.factors, h]

omit [Fintype I] [DecidableEq I] in
lemma PrimeList.coprime (hp : PrimeList p) (s t : Finset I) :
    Nat.Coprime (product p s) (product p t) ↔ Disjoint s t := by
  simp only [product, Nat.coprime_prod_left_iff, Nat.coprime_prod_right_iff,
    Nat.coprime_primes (hp.2 _) (hp.2 _), hp.1.ne_iff, disjoint_iff_ne]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

omit [Fintype I] in
lemma PrimeList.squarefree (hp : PrimeList p) (s : Finset I) : Squarefree (product p s) := by
  induction s using Finset.induction_on with
  | empty => simp [product]
  | insert i s hi ih =>
    have h : (p i).Coprime (product p s) := by
      have he := (hp.coprime {i} s).mpr (disjoint_singleton_left.mpr hi)
      simpa [product] using he
    have e : product p (insert i s) = p i * product p s := prod_insert hi
    rw [e, Nat.squarefree_mul h]
    exact ⟨(hp.2 i).squarefree, ih⟩

omit [DecidableEq I] in
lemma PrimeList.size (hp : PrimeList p) : ω (product p univ) = Fintype.card I := by
  rw [omega_eq,hp.factors,card_image_of_injective _ hp.1,card_univ]

lemma PrimeList.cover (hp : PrimeList p) {d : ℕ} (hd : d ∣ product p univ) :
    ∃ s, product p s = d := by
  have hs := Nat.primeFactors_mono hd (hp.pos univ).ne'
  rw [hp.factors] at hs
  let s := univ.filter fun i => p i ∈ d.primeFactors
  have e : s.image p = d.primeFactors := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hi).2
    · intro hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hq)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hq⟩,rfl⟩
  refine ⟨s, ?_⟩
  have h := (hp.squarefree univ).squarefree_of_dvd hd
  rw [← Nat.prod_primeFactors_of_squarefree h, ← e, prod_image hp.1.injOn]
  rfl

omit [DecidableEq I] in
lemma label_primes {n : ℕ} (hn : Squarefree n) (h : ω n = Fintype.card I) :
    ∃ p : I → ℕ, PrimeList p ∧ product p univ = n := by
  rw [omega_eq] at h
  let e : I ≃ n.primeFactors := Fintype.equivOfCardEq ((Fintype.card_coe _).trans h).symm
  let p (i : I) := (e i).val
  have hp : PrimeList p :=
    ⟨fun _ _ he => e.injective (Subtype.ext he), fun i => Nat.prime_of_mem_primeFactors (e i).2⟩
  have hs : univ.image p = n.primeFactors := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact (e i).2
    · intro hq
      refine mem_image.mpr ⟨e.symm ⟨q,hq⟩,mem_univ _,?_⟩
      simp [p]
  refine ⟨p,hp,?_⟩
  have he := Nat.prod_primeFactors_of_squarefree hn
  rw [← hs, prod_image hp.1.injOn] at he
  exact he

omit [Fintype I] [DecidableEq I] in
lemma PrimeList.log_mass (hp : PrimeList p) (s : Finset I) :
    mass (fun i => Real.log (p i)) s = Real.log (product p s) := by
  have h (i : I) (hi : i ∈ s) : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp.2 i).ne_zero
  rw [product, Nat.cast_prod, Real.log_prod h]
  rfl

omit [DecidableEq I] in
lemma ordered_primes {w : I → ℕ} (hw : Function.Injective (mass w)) :
    ∃ p : I → ℕ, PrimeList p ∧
      ∀ s t, mass w s < mass w t → product p s < product p t := by
  let b := 2 ^ (Fintype.card I + 1)
  have hb : 1 < b := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have hb' : 0 < b := zero_lt_one.trans hb
  choose p hp h₁ h₂ using fun i =>
    Nat.exists_prime_lt_and_le_two_mul (b ^ w i) (pow_ne_zero _ hb'.ne')
  have lo (s : Finset I) : b ^ mass w s ≤ product p s := by
    rw [mass, ← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ => (h₁ i).le
  have hi (s : Finset I) : product p s < b ^ (mass w s + 1) := by
    calc
      _ ≤ ∏ i ∈ s, 2*b^w i := prod_le_prod' fun i _ => h₂ i
      _ = 2^s.card * b ^ mass w s := by rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]; rfl
      _ < b * b ^ mass w s :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2)
          (Nat.lt_succ_of_le (card_le_univ _))) (pow_pos hb' _)
      _ = _ := by rw [pow_succ, mul_comm]
  have hlt (s t : Finset I) (h : mass w s < mass w t) : product p s < product p t :=
    (hi s).trans_le ((Nat.pow_le_pow_right hb' h).trans (lo t))
  refine ⟨p,⟨?_,hp⟩,hlt⟩
  intro i j e
  have eq : product p {i} = product p {j} := by simp [product, e]
  rcases lt_trichotomy (mass w {i}) (mass w {j}) with h|h|h
  · exact ((hlt _ _ h).ne eq).elim
  · exact singleton_inj.mp (hw h)
  exact ((hlt _ _ h).ne eq.symm).elim

end DivisorAtlas

/-
## Reading consecutive coprime divisors from an ordering
-/

namespace DivisorAtlas

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def gaps (f : Finset I → ℕ) : Finset (Finset I × Finset I) :=
  univ.filter fun st => f st.1 < f st.2 ∧ Disjoint st.1 st.2 ∧
    ∀ u, f st.1 < f u → f u < f st.2 → False

lemma mem_gaps {s t : Finset I} {f : Finset I → ℕ} :
    (s,t) ∈ gaps f ↔ f s < f t ∧ Disjoint s t ∧ ∀ u, f s < f u → f u < f t → False := by
  simp only [gaps, mem_filter, mem_univ, true_and]

omit [Fintype I] [DecidableEq I] in
lemma preserves_injective {f g : Finset I → ℕ} (hf : Function.Injective f)
    (h : ∀ s t, f s < f t → g s < g t) : Function.Injective g := by
  intro s t he
  rcases lt_trichotomy (f s) (f t) with h'|h'|h'
  · exact ((h _ _ h').ne he).elim
  · exact hf h'
  exact ((h _ _ h').ne he.symm).elim

lemma gaps_equal {f g : Finset I → ℕ} (hf : Function.Injective f)
    (h : ∀ s t, f s < f t → g s < g t) : gaps f = gaps g := by
  have ho (s t : Finset I) : f s < f t ↔ g s < g t := by
    refine ⟨h _ _,fun e => ?_⟩
    rcases lt_trichotomy (f s) (f t) with h'|h'|h'
    · exact h'
    · exact (e.ne (congrArg g (hf h'))).elim
    exact (e.not_ge (h _ _ h').le).elim
  ext ⟨s,t⟩
  simp only [mem_gaps, ho]

-- Counting divisors by rank follows the FC lemma omega_le and the approach of
-- @Salofe in card_le_tauPerp. Here we need a bijection in both directions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos1100.erdos_1100.variants.erdos_simonovits.lean#L195-L231 (via LTS Wiki)
lemma PrimeList.count {p : I → ℕ} (hp : PrimeList p) :
    Erdos1100.tauPerp (product p univ) = (gaps (product p)).card := by
  let n := product p univ
  have hn : 0 < n := hp.pos _
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn hd
  have hcard : hf.toFinset.card = n.divisors.card := by
    congr 1
    ext d
    simp [hn.ne']
  let f := Nat.nth (· ∣ n)
  let r (s : Finset I) := Nat.count (· ∣ n) (product p s)
  have hd (s : Finset I) : product p s ∣ n := prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  have hr (s : Finset I) : r s < hf.toFinset.card := Nat.count_lt_card hf (hd s)
  have he (s : Finset I) : f (r s) = product p s := Nat.nth_count (p := (· ∣ n)) (hd s)
  have hv (i : ℕ) (hi : i < hf.toFinset.card) : f i ∣ n := Nat.nth_mem_of_lt_card hf hi
  choose! a ha using fun i hi => hp.cover (hv i hi)
  let J := Fin (n.divisors.card - 1)
  have h₁ (i : J) : product p (a i) = f i := ha i (by have := i.isLt; omega)
  have h₂ (i : J) : product p (a (i.val+1)) = f (i.val+1) :=
    ha _ (by have := i.isLt; omega)
  have hcop (i : J) :
      Nat.Coprime (f i) (f (i.val+1)) ↔ Disjoint (a i) (a (i.val+1)) := by
    rw [← h₁ i, ← h₂ i, hp.coprime]
  change Erdos1100.tauPerp n = _
  unfold Erdos1100.tauPerp
  refine card_bij (fun (i : J) _ => (a i, a (i.val+1))) ?_ ?_ ?_
  · intro i hi
    rw [mem_gaps,h₁ i,h₂ i]
    have := i.isLt
    refine ⟨Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self _) (by omega),
      (hcop i).mp (mem_filter.mp hi).2,fun t l u => ?_⟩
    rw [← he t] at l u
    by_cases e : r t ≤ i.val
    · exact l.not_ge (Nat.nth_le_nth_of_lt_card hf e (by omega))
    exact u.not_ge (Nat.nth_le_nth_of_lt_card hf (by omega) (hr t))
  · intro i _ j _ e
    have ei : f i = f j := by
      rw [← h₁ i, ← h₁ j, (Prod.mk.inj e).1]
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    exact Nat.nth_injOn hf (show i.val < hf.toFinset.card by omega)
      (show j.val < hf.toFinset.card by omega) ei
  · rintro ⟨s,t⟩ h
    obtain ⟨hlt,hst,hno⟩ := mem_gaps.mp h
    have hlt' : r s < r t := Nat.count_strict_mono (p := (· ∣ n)) (hd s) hlt
    have ht := hr t
    have hnext : r s + 1 = r t := by
      by_contra! hne
      have hmid : r s + 1 < r t := by omega
      apply hno (a (r s + 1))
      · rw [ha _ (hmid.trans ht), ← he s]
        exact Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self _) (hmid.trans ht)
      rw [ha _ (hmid.trans ht), ← he t]
      exact Nat.nth_lt_nth_of_lt_card hf hmid ht
    let i : J := ⟨r s,by omega⟩
    have es : a i = s := hp.injective ((h₁ i).trans (he s))
    have et : a (i.val+1) = t := by
      apply hp.injective
      rw [h₂ i,show i.val+1 = r t from hnext,he]
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,(hcop i).mpr ?_⟩,Prod.ext es et⟩
    rwa [es,et]

end DivisorAtlas

/-
## Exact reduction to ternary matrices
-/

namespace DivisorAtlas

open Finset
open scoped ArithmeticFunction.omega

variable {I : Type} [Fintype I] [DecidableEq I]

def score (w : I → ℕ) : ℕ :=
  if Function.Injective (mass w) then (gaps (mass w)).card else 0

def exactValue (k : ℕ) :=
  (tables (Fin k)).sup fun M => score (weights M)

lemma tau_le {n k : ℕ} (hn : Squarefree n) (hk : ω n = k) :
    Erdos1100.tauPerp n ≤ exactValue k := by
  obtain ⟨p,hp,rfl⟩ := label_primes (I := Fin k) hn (by simpa using hk)
  obtain ⟨M,hM,h⟩ := certificate (x := fun i => Real.log (p i))
    (fun i => Real.log_pos (by exact_mod_cast (hp.2 i).one_lt))
  have ho (s t : Finset (Fin k)) (hlt : product p s < product p t) :
      mass (weights M) s < mass (weights M) t := by
    apply h
    rw [hp.log_mass,hp.log_mass]
    exact Real.log_lt_log (by exact_mod_cast hp.pos s) (by exact_mod_cast hlt)
  rw [hp.count,gaps_equal hp.injective ho]
  have e : score (weights M) = (gaps (mass (weights M))).card :=
    if_pos (preserves_injective hp.injective ho)
  rw [← e]
  exact le_sup (f := fun M => score (weights M)) hM

lemma tau_le_g {n k : ℕ} (hn : Squarefree n) (hk : ω n = k) :
    Erdos1100.tauPerp n ≤ Erdos1100.g k := by
  apply le_csSup _ (show Erdos1100.tauPerp n ∈
    {t : ℕ | ∃ m, Squarefree m ∧ ω m = k ∧ Erdos1100.tauPerp m = t} from ⟨n,hn,hk,rfl⟩)
  refine ⟨exactValue k, ?_⟩
  rintro _ ⟨m,hm,he,rfl⟩
  exact tau_le hm he

lemma gaps_le_g {w : I → ℕ} (hw : Function.Injective (mass w)) :
    (gaps (mass w)).card ≤ Erdos1100.g (Fintype.card I) := by
  obtain ⟨p,hp,ho⟩ := ordered_primes hw
  rw [gaps_equal hw ho, ← hp.count]
  exact tau_le_g (hp.squarefree _) hp.size

theorem formula (k : ℕ) : Erdos1100.g k = exactValue k := by
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨n,hn,hk,rfl⟩
    exact tau_le hn hk
  apply Finset.sup_le
  intro M _
  unfold score
  split_ifs with h
  · simpa using gaps_le_g h
  exact Nat.zero_le _

end DivisorAtlas

/-
## Binary sums and one translated copy
-/

namespace DivisorAtlas

open Finset

abbrev Bits (m : ℕ) := Finset (Fin m)
abbrev Pairs (m : ℕ) := Bits m × Bits m

variable {m : ℕ}

def up (s : Bits m) : Bits (m+1) := s.map (Fin.succEmb _)
def mark (s : Bits m) : Bits (m+1) := insert 0 (up s)

@[simp]
lemma zero_up (s : Bits m) : 0 ∉ up s := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact Fin.succ_ne_zero i hi

@[simp]
lemma zero_mark (s : Bits m) : 0 ∈ mark s := mem_insert_self _ _

lemma up_inj : Function.Injective (@up m) := map_injective _

lemma mark_inj : Function.Injective (@mark m) := by
  intro s t h
  have e := congrArg (fun x => erase x 0) h
  simp only [mark, erase_insert (zero_up _)] at e
  exact up_inj e

lemma up_ne_mark (s t : Bits m) : up s ≠ mark t :=
  fun e => zero_up s (e.symm ▸ zero_mark t)

lemma split_bits (s : Bits (m+1)) : ∃ a : Bits m, s = up a ∨ s = mark a := by
  let a : Bits m := univ.filter fun i => i.succ ∈ s
  have h (i : Fin m) : i.succ ∈ up a ↔ i.succ ∈ s := by
    change Fin.succEmb m i ∈ a.map (Fin.succEmb m) ↔ _
    simp [a]
  refine ⟨a,?_⟩
  by_cases e : 0 ∈ s
  · right
    ext i
    cases i using Fin.cases with
    | zero => simp [e]
    | succ i => simp [mark, h]
  left
  ext i
  cases i using Fin.cases with
  | zero => simp [e]
  | succ i => exact (h i).symm

def bit (i : Fin m) : ℕ := 2^i.val
def layers (t : ℕ) : Fin (m+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) (2*t+1) (fun i => 2*bit i)

lemma up_mass (s : Bits m) (t : ℕ) : mass (layers t) (up s) = 2*mass bit s := by
  rw [mass,up,sum_map,mass,mul_sum]
  exact sum_congr rfl fun i _ => Fin.cons_succ _ _ i

lemma mark_mass (s : Bits m) (t : ℕ) :
    mass (layers t) (mark s) = 2*t+1 + 2*mass bit s := by
  rw [← up_mass s t,mass,mark,sum_insert (zero_up _)]
  rfl

lemma bit_layers : (@bit (m+1)) = layers 0 := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change 2^(i.val+1) = 2*(2^i.val)
    rw [pow_succ, mul_comm]

lemma layers_inj (t : ℕ) (hi : Function.Injective (mass (@bit m))) :
    Function.Injective (mass (@layers m t)) := by
  intro s u h
  obtain ⟨a, rfl|rfl⟩ := split_bits s <;> obtain ⟨b, rfl|rfl⟩ := split_bits u <;>
    simp only [up_mass,mark_mass] at h
  · exact congrArg up (hi (by omega))
  · omega
  · omega
  exact congrArg mark (hi (by omega))

lemma binary_inj : Function.Injective (mass (@bit m)) := by
  induction m with
  | zero => intro s t _; ext i; exact i.elim0
  | succ m ih => rw [bit_layers]; exact layers_inj 0 ih

lemma up_disj {s u : Bits m} (h : Disjoint s u) : Disjoint (up s) (up u) :=
  (disjoint_map _).mpr h

lemma mark_disj {s u : Bits m} (h : Disjoint s u) : Disjoint (mark s) (up u) :=
  disjoint_insert_left.mpr ⟨zero_up _,up_disj h⟩

end DivisorAtlas

/-
## Signed digits

Each disjoint ordered pair is a signed binary expansion. Adjoining a
low bit gives the two branches of the Stern recurrence. We need only
the lower inequalities.
-/

namespace DivisorAtlas

open Finset

variable {m : ℕ}

def reps (m t : ℕ) : Finset (Pairs m) :=
  univ.filter fun st => Disjoint st.1 st.2 ∧ mass bit st.1 = t + mass bit st.2

lemma mem_reps {s u : Bits m} {t : ℕ} :
    (s,u) ∈ reps m t ↔ Disjoint s u ∧ mass bit s = t + mass bit u := by
  simp only [reps,mem_filter,mem_univ,true_and]

lemma pack {X Y : Type} [DecidableEq Y] {A B : Finset X} {C : Finset Y}
    (f g : X → Y) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ x y, f x ≠ g y)
    (ha : ∀ x ∈ A, f x ∈ C) (hb : ∀ x ∈ B, g x ∈ C) :
    A.card + B.card ≤ C.card := by
  have hd : Disjoint (A.image f) (B.image g) := by
    rw [disjoint_left]
    intro z h k
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨y,_,e⟩ := mem_image.mp k
    exact hfg x y e.symm
  rw [← card_image_of_injective A hf, ← card_image_of_injective B hg,
    ← card_union_of_disjoint hd]
  exact card_le_card (union_subset (image_subset_iff.mpr ha) (image_subset_iff.mpr hb))

lemma reps_even (m t : ℕ) : (reps m t).card ≤ (reps (m+1) (2*t)).card := by
  apply card_le_card_of_injOn (fun st => (up st.1, up st.2))
  · rintro ⟨s,u⟩ h
    obtain ⟨hd,he⟩ := mem_reps.mp h
    apply mem_reps.mpr
    refine ⟨up_disj hd,?_⟩
    dsimp only
    rw [bit_layers, up_mass, up_mass]
    omega
  intro x _ y _ e
  exact Prod.ext (up_inj (Prod.mk.inj e).1) (up_inj (Prod.mk.inj e).2)

lemma reps_odd (m t : ℕ) : (reps m t).card + (reps m (t+1)).card ≤
    (reps (m+1) (2*t+1)).card := by
  apply pack (fun st => (mark st.1, up st.2)) (fun st => (up st.1, mark st.2))
  · intro x y h
    exact Prod.ext (mark_inj (Prod.mk.inj h).1) (up_inj (Prod.mk.inj h).2)
  · intro x y h
    exact Prod.ext (up_inj (Prod.mk.inj h).1) (mark_inj (Prod.mk.inj h).2)
  · intro x y h
    exact up_ne_mark _ _ (Prod.mk.inj h).1.symm
  · rintro ⟨s,u⟩ h
    obtain ⟨hd,he⟩ := mem_reps.mp h
    apply mem_reps.mpr
    refine ⟨mark_disj hd,?_⟩
    dsimp only
    rw [bit_layers,up_mass,mark_mass]
    omega
  rintro ⟨s,u⟩ h
  obtain ⟨hd,he⟩ := mem_reps.mp h
  apply mem_reps.mpr
  refine ⟨(mark_disj hd.symm).symm,?_⟩
  dsimp only
  rw [bit_layers,up_mass,mark_mass]
  omega

lemma consecutive_reps (m : ℕ) : ∃ t ≥ 2^m,
    Nat.fib (m+3) ≤ max (reps (m+2) t).card (reps (m+2) (t+1)).card ∧
    Nat.fib (m+4) ≤ (reps (m+2) t).card + (reps (m+2) (t+1)).card := by
  induction m with
  | zero =>
    have h : 1 ≤ (reps 0 0).card :=
      card_pos.mpr ⟨(∅,∅),mem_reps.mpr (by simp [mass])⟩
    have h₀ := reps_even 0 0
    have h₁ := reps_odd 0 0
    have h₂ := reps_odd 1 0
    have h₃ := reps_even 1 1
    refine ⟨1,le_rfl,?_⟩
    change 2 ≤ max (reps 2 1).card (reps 2 2).card ∧
      3 ≤ (reps 2 1).card + (reps 2 2).card
    have left : 1 ≤ (reps 1 0).card := h.trans h₀
    have right : 1 ≤ (reps 1 1).card := h.trans ((Nat.le_add_right _ _).trans h₁)
    have a : 2 ≤ (reps 2 1).card := (Nat.add_le_add left right).trans h₂
    exact ⟨a.trans (le_max_left _ _), Nat.add_le_add a (right.trans h₃)⟩
  | succ m ih =>
    obtain ⟨t,ht,h,h'⟩ := ih
    have hl := reps_even (m+2) t
    have hr := reps_even (m+2) (t+1)
    rw [Nat.mul_add,mul_one] at hr
    have ho := reps_odd (m+2) t
    have hg : 2^(m+1) ≤ 2*t := by rw [pow_succ]; omega
    by_cases he : (reps (m+2) t).card ≤ (reps (m+2) (t+1)).card
    · refine ⟨2*t+1,by omega,?_,?_⟩
      · exact (h'.trans ho).trans (le_max_left _ _)
      rw [show m+1+4 = m+3+2 by omega,Nat.fib_add_two,add_comm (Nat.fib _)]
      rw [max_eq_right he] at h
      exact Nat.add_le_add (h'.trans ho) (h.trans hr)
    refine ⟨2*t,hg,?_,?_⟩
    · exact (h'.trans ho).trans (le_max_right _ _)
    rw [show m+1+4 = m+3+2 by omega,Nat.fib_add_two]
    rw [max_eq_left (Nat.le_of_not_le he)] at h
    exact Nat.add_le_add (h.trans hl) (h'.trans ho)

end DivisorAtlas

/-
## Two families of coprime neighbours

The interlaced layers contribute a Fibonacci number of gaps of size one.
Before the second layer begins, binary carries give further disjoint pairs.
-/

namespace DivisorAtlas

open Finset

variable {m : ℕ}

def mixed (xy : Pairs (m+1)) := 0 ∈ xy.1 ∨ 0 ∈ xy.2

instance (xy : Pairs (m+1)) : Decidable (mixed xy) := by unfold mixed; infer_instance

lemma unit_gap {x y : Bits (m+1)} {t : ℕ} (hd : Disjoint x y)
    (h : mass (layers t) y = mass (layers t) x + 1) :
    (x,y) ∈ gaps (mass (layers t)) := by
  exact mem_gaps.mpr ⟨by omega,hd,fun z _ _ => by omega⟩

lemma cross (m t : ℕ) :
    (reps m t).card + (reps m (t+1)).card ≤
      ((gaps (mass (@layers m t))).filter mixed).card := by
  apply pack (fun st => (up st.1, mark st.2)) (fun st => (mark st.2, up st.1))
  · intro x y h
    exact Prod.ext (up_inj (Prod.mk.inj h).1) (mark_inj (Prod.mk.inj h).2)
  · intro x y h
    exact Prod.ext (up_inj (Prod.mk.inj h).2) (mark_inj (Prod.mk.inj h).1)
  · intro x y h
    exact up_ne_mark _ _ (Prod.mk.inj h).1
  · rintro ⟨s,u⟩ h
    obtain ⟨hd,he⟩ := mem_reps.mp h
    refine mem_filter.mpr ⟨unit_gap (mark_disj hd.symm).symm ?_, Or.inr (zero_mark _)⟩
    dsimp only
    rw [up_mass,mark_mass]
    omega
  rintro ⟨s,u⟩ h
  obtain ⟨hd,he⟩ := mem_reps.mp h
  refine mem_filter.mpr ⟨unit_gap (mark_disj hd.symm) ?_, Or.inl (zero_mark _)⟩
  dsimp only
  rw [up_mass,mark_mass]
  omega

lemma carry (i : Fin m) : mass bit (Iio i) + 1 = mass bit {i} := by
  have e : mass bit (Iio i) = ∑ j ∈ range i.val, 2^j := by
    refine sum_bij (fun j _ => j.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun j hj => mem_range.mpr (show j < i from mem_Iio.mp hj)
    · exact fun _ _ _ _ h => Fin.ext h
    intro j hj
    have h := mem_range.mp hj
    exact ⟨⟨j,h.trans i.isLt⟩,mem_Iio.mpr h,rfl⟩
  rw [e,Nat.geomSum_eq (by decide : 2 ≤ 2),mass,sum_singleton]
  simp only [bit,Nat.reduceSub,Nat.div_one]
  exact Nat.sub_add_cancel (Nat.two_pow_pos _)

lemma outer {t : ℕ} (ht : 2^m ≤ t) :
    m+1 ≤ ((gaps (mass (@layers (m+2) t))).filter (fun x => ¬ mixed x)).card := by
  let e : Fin (m+1) ↪ Fin (m+2) := Fin.castSuccEmb
  rw [← card_fin (m+1)]
  apply card_le_card_of_injOn (fun j => (up (Iio (e j)),up {e j}))
  · intro j _
    have he : mass bit {e j} ≤ t := by
      rw [mass,sum_singleton,bit]
      exact (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt)).trans ht
    have hc := carry (e j)
    refine mem_filter.mpr ⟨mem_gaps.mpr ⟨?_,up_disj ?_,?_⟩,?_⟩
    · rw [up_mass,up_mass]
      omega
    · simp
    · intro z hz hz'
      rw [up_mass] at hz hz'
      obtain ⟨u,rfl|rfl⟩ := split_bits z
      · rw [up_mass] at hz hz'
        omega
      rw [mark_mass] at hz'
      omega
    simp [mixed]
  intro i _ j _ h
  exact e.injective (singleton_inj.mp (up_inj (Prod.mk.inj h).2))

theorem fibonacci_lower (m : ℕ) :
    Nat.fib (m+4) + (m+1) ≤ Erdos1100.g (m+3) := by
  obtain ⟨t,ht,_,h⟩ := consecutive_reps m
  have h₁ := (Nat.add_le_add (h.trans (cross (m+2) t)) (outer ht))
  rw [card_filter_add_card_filter_not] at h₁
  have h₂ := gaps_le_g (layers_inj t (@binary_inj (m+2)))
  rw [Fintype.card_fin] at h₂
  exact h₁.trans h₂

end DivisorAtlas

/-
## A weighted upper bound

Use the two endpoints and the complement of their union. This is the
three-projection argument of Erdős and Simonovits, used by Erdős and
Tenenbaum, and also by Ross. See the corresponding Lean proof of the
unweighted exponential bound by @PanPapag.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos1100.erdos_1100.variants.erdos_tenenbaum_g.lean#L59-L120 (via LTS Wiki)

We allow arbitrary nonnegative costs on the three layers and recover
a binomial bound by a truncated linear covering function.
-/

namespace DivisorAtlas

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
variable {w : I → ℕ}

def unused (x : Finset I × Finset I) := (x.1 ∪ x.2)ᶜ

lemma ordered_gaps (h : Function.Injective (mass w))
    {x y : Finset I × Finset I} (hx : x ∈ gaps (mass w)) (hy : y ∈ gaps (mass w)) :
    x = y ∨ (mass w x.1 < mass w y.1 ∧ mass w x.2 < mass w y.2) ∨
    (mass w y.1 < mass w x.1 ∧ mass w y.2 < mass w x.2) := by
  obtain ⟨hl,_,hn⟩ := (mem_filter.mp hx).2
  obtain ⟨hl',_,hn'⟩ := (mem_filter.mp hy).2
  rcases lt_trichotomy (mass w x.1) (mass w y.1) with a|a|a
  · exact Or.inr (Or.inl ⟨a,(le_of_not_gt (hn _ a)).trans_lt hl'⟩)
  · left
    apply Prod.ext (h a)
    exact h (le_antisymm (le_of_not_gt (hn _ (a.trans_lt hl')))
      (le_of_not_gt (hn' _ (a.symm.trans_lt hl))))
  exact Or.inr (Or.inr ⟨a,(le_of_not_gt (hn' _ a)).trans_lt hl⟩)

lemma three_injections (h : Function.Injective (mass w)) :
    Set.InjOn Prod.fst (gaps (mass w) : Set (Finset I × Finset I)) ∧
    Set.InjOn Prod.snd (gaps (mass w) : Set (Finset I × Finset I)) ∧
    Set.InjOn (unused (I := I)) ↑(gaps (mass w)) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy e
    rcases ordered_gaps h hx hy with r|r|r
    · exact r
    · exact (r.1.ne (congrArg (mass w) e)).elim
    exact (r.1.ne (congrArg (mass w) e.symm)).elim
  · intro x hx y hy e
    rcases ordered_gaps h hx hy with r|r|r
    · exact r
    · exact (r.2.ne (congrArg (mass w) e)).elim
    exact (r.2.ne (congrArg (mass w) e.symm)).elim
  intro x hx y hy e
  have he : mass w x.1 + mass w x.2 = mass w y.1 + mass w y.2 := by
    have ux : Disjoint x.1 x.2 := (mem_filter.mp hx).2.2.1
    have uy : Disjoint y.1 y.2 := (mem_filter.mp hy).2.2.1
    have eu : x.1 ∪ x.2 = y.1 ∪ y.2 := compl_injective e
    simp only [mass, ← sum_union ux, ← sum_union uy, eu]
  rcases ordered_gaps h hx hy with r|r|r
  · exact r
  · exact ((Nat.add_lt_add r.1 r.2).ne he).elim
  exact ((Nat.add_lt_add r.1 r.2).ne he.symm).elim

def budget (k : ℕ) (f : ℕ → ℕ) := ∑ j ∈ range (k+1), k.choose j * f j

omit [DecidableEq I] in
lemma total_cost (f : ℕ → ℕ) :
    ∑ s : Finset I, f s.card = budget (Fintype.card I) f := by
  rw [← powerset_univ, sum_powerset, budget,card_univ]
  apply sum_congr rfl
  intro j hj
  rw [sum_powersetCard,card_univ,smul_eq_mul]

lemma partial_cost (G : Finset (Finset I × Finset I)) (f : ℕ → ℕ)
    (p : Finset I × Finset I → Finset I) (hp : Set.InjOn p ↑G) :
    (∑ x ∈ G, f (p x).card) ≤ budget (Fintype.card I) f := by
  rw [← total_cost (I := I), ← sum_image (f := fun s => f s.card) hp]
  exact sum_le_sum_of_subset (subset_univ _)

lemma right_cost (h : Function.Injective (mass w)) (f : ℕ → ℕ) :
    (∑ x ∈ gaps (mass w), f x.2.card) + f 0 ≤ budget (Fintype.card I) f := by
  have he : ∅ ∉ (gaps (mass w)).image Prod.snd := by
    intro h'
    obtain ⟨⟨a,b⟩,hx,e⟩ := mem_image.mp h'
    have hl := (mem_gaps.mp hx).1
    change b = ∅ at e
    simp [e,mass] at hl
  rw [← total_cost (I := I),
    ← sum_image (f := fun s => f s.card) (three_injections h).2.1,add_comm]
  have hh := sum_le_sum_of_subset (f := fun s : Finset I => f s.card)
    (subset_univ (insert ∅ ((gaps (mass w)).image Prod.snd)))
  rw [sum_insert he,card_empty] at hh
  exact hh

lemma gap_cover (h : Function.Injective (mass w)) (a b c : ℕ → ℕ) (D : ℕ)
    (hc : ∀ x y z : ℕ, x+y+z = Fintype.card I → D ≤ a x + b y + c z) :
    D * (gaps (mass w)).card + b 0 ≤
      budget (Fintype.card I) a + budget (Fintype.card I) b + budget (Fintype.card I) c := by
  obtain ⟨h₁,_,h₃⟩ := three_injections h
  have ha := partial_cost _ a _ h₁
  have hb := right_cost h b
  have hd := partial_cost _ c _ h₃
  have he : D * (gaps (mass w)).card ≤
      ∑ x ∈ gaps (mass w), (a x.1.card + b x.2.card + c (unused x).card) := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    apply hc
    have hdis : Disjoint x.1 x.2 := (mem_filter.mp hx).2.2.1
    rw [unused,card_compl,← card_union_of_disjoint hdis,Nat.add_sub_of_le (card_le_univ _)]
  rw [sum_add_distrib,sum_add_distrib] at he
  omega

end DivisorAtlas

/-
## Finite inequalities for the maximum
-/

namespace DivisorAtlas

open Finset

lemma peak (k : ℕ) :
    ∃ M ∈ tables (Fin k), Erdos1100.g k = score (weights M) := by
  rw [formula]
  exact exists_mem_eq_sup _ (card_pos.mp (by rw [tables_card]; positivity)) _

theorem fractional_cover (k D : ℕ) (a b c : ℕ → ℕ)
    (hc : ∀ x y z : ℕ, x+y+z = k → D ≤ a x + b y + c z) :
    D * Erdos1100.g k + b 0 ≤ budget k a + budget k b + budget k c := by
  obtain ⟨M,_,e⟩ := peak k
  rw [e,score]
  split_ifs with h
  · have h' : ∀ x y z : ℕ, x+y+z = Fintype.card (Fin k) → D ≤ a x + b y + c z := by
      simpa using hc
    simpa using gap_cover h a b c D h'
  have hb : b 0 ≤ budget k b := by
    have hb := right_cost (@binary_inj k) b
    rw [Fintype.card_fin] at hb
    exact (Nat.le_add_left _ _).trans hb
  omega

def clipping (r d j : ℕ) := min d (r-j)

theorem clipped_upper (k r : ℕ) :
    let d := 3*r-k
    d * Erdos1100.g k + min d r ≤
      3 * (∑ j ∈ range (k+1), k.choose j * min d (r-j)) := by
  intro d
  let f := clipping r d
  have h (x y z : ℕ) (e : x+y+z = k) : d ≤ f x + f y + f z := by
    simp only [f,clipping,d]
    omega
  have h' := fractional_cover k d f f f h
  rw [show budget k f + budget k f + budget k f = 3 * budget k f by omega] at h'
  exact h'

end DivisorAtlas

/-
## A power-sum equivalent

There are exactly 3^(k²) tables. The k³-th root of the k³-th power
sum therefore has relative error at most 3^(1/k)-1 for k positive.
-/

namespace DivisorAtlas

open Finset Filter Asymptotics Topology

noncomputable def moment (k : ℕ) : ℝ :=
  (∑ M ∈ tables (Fin k), (score (weights M) : ℝ) ^ (k^3)) ^ (((k^3 : ℕ) : ℝ)⁻¹)

lemma moment_bounds {k : ℕ} (hk : 0 < k) :
    (Erdos1100.g k : ℝ) ≤ moment k ∧
      moment k ≤ 3 ^ (1/(k : ℝ)) * (Erdos1100.g k : ℝ) := by
  let W (M : Fin k → Fin k → ℤ) := (score (weights M) : ℝ) ^ (k^3)
  let T := tables (Fin k)
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have h₀ : 0 ≤ (((k^3 : ℕ) : ℝ)⁻¹) := by positivity
  have hpos : ∀ M ∈ T, 0 ≤ W M := by intro M _; unfold W; positivity
  have hn : k^3 ≠ 0 := by positivity
  have hL : (Erdos1100.g k : ℝ) ^ (k^3) ≤ ∑ M ∈ T, W M := by
    obtain ⟨M,hM,e⟩ := peak k
    rw [e]
    exact single_le_sum hpos hM
  have hR : (∑ M ∈ T, W M) ≤ ((3 : ℝ) ^ (1/(k : ℝ)) * Erdos1100.g k) ^ (k^3) := by
    have ht : ((3 : ℝ) ^ (1/(k : ℝ))) ^ (k^3) = T.card := by
      unfold T
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),tables_card,Fintype.card_fin]
      rw [show 1/(k : ℝ) * ((k^3 : ℕ) : ℝ) = ((k^2 : ℕ) : ℝ) by
        push_cast
        field_simp]
      rw [Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_pow,ht,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro M hM
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show score (weights M) ≤ Erdos1100.g k by
      rw [formula]
      exact le_sup (f := fun m => score (weights m)) hM)
  have l := Real.rpow_le_rpow (by positivity) hL h₀
  have u := Real.rpow_le_rpow (sum_nonneg hpos) hR h₀
  rw [Real.pow_rpow_inv_natCast (by positivity) hn] at l u
  exact ⟨l,u⟩

theorem equivalent : (fun k => (Erdos1100.g k : ℝ)) ~[atTop] moment := by
  have h : Tendsto (fun k : ℕ => (3 : ℝ) ^ (1/(k : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((Real.continuous_const_rpow (by norm_num : (3 : ℝ) ≠ 0)).tendsto 0).comp
      tendsto_one_div_atTop_nhds_zero_nat
  have hr : ∀ᶠ k : ℕ in atTop,
      1 ≤ moment k / Erdos1100.g k ∧ moment k / Erdos1100.g k ≤ (3 : ℝ) ^ (1/(k : ℝ)) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    obtain ⟨a,b⟩ := moment_bounds (show 0 < k by omega)
    have hg : 0 < Erdos1100.g k := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact lt_of_lt_of_le (by omega) (fibonacci_lower m)
    have hp : (0 : ℝ) < Erdos1100.g k := by exact_mod_cast hg
    exact ⟨(one_le_div hp).mpr a,(div_le_iff₀ hp).mpr b⟩
  apply IsEquivalent.symm
  exact isEquivalent_of_tendsto_one
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (hr.mono fun _ hx => hx.1) (hr.mono fun _ hx => hx.2))

end DivisorAtlas

/-
## Number of labelled divisor orders

A lower estimate for methods which encode every order. At dimension m,
one can insert a new singleton after any of 2^m old sums. Parity separates
the translated copy. We also record that the matrix method covers exactly
the desired orders once ties are removed.
-/

namespace DivisorAtlas

open Finset

variable {m : ℕ}

def diagram (f : Bits m → ℕ) := (univ : Finset (Pairs m)).filter fun st => f st.1 < f st.2

lemma mem_diagram (f : Bits m → ℕ) (s t : Bits m) :
    (s,t) ∈ diagram f ↔ f s < f t := by simp [diagram]

lemma diagram_eq {f g : Bits m → ℕ} (hf : Function.Injective f)
    (h : ∀ s t, f s < f t → g s < g t) : diagram f = diagram g := by
  ext ⟨s,t⟩
  rw [mem_diagram,mem_diagram]
  refine ⟨h _ _,fun he => ?_⟩
  rcases lt_trichotomy (f s) (f t) with u|u|u
  · exact u
  · exact (he.ne (congrArg g (hf u))).elim
  exact (he.not_ge (h _ _ u).le).elim

def goodTables (m : ℕ) :=
  (tables (Fin m)).filter fun M => Function.Injective (mass (weights M))

def orders (m : ℕ) := (goodTables m).image fun M => diagram (mass (weights M))

lemma order_iff {D : Finset (Pairs m)} :
    D ∈ orders m ↔ ∃ p : Fin m → ℕ, PrimeList p ∧ diagram (product p) = D := by
  constructor
  · intro h
    obtain ⟨M,hM,rfl⟩ := mem_image.mp h
    have hi := (mem_filter.mp hM).2
    obtain ⟨p,hp,ho⟩ := ordered_primes hi
    exact ⟨p,hp,(diagram_eq hi ho).symm⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨M,hM,h⟩ := certificate (x := fun i => Real.log (p i))
    (fun i => Real.log_pos (by exact_mod_cast (hp.2 i).one_lt))
  have ho (s t : Bits m) (hlt : product p s < product p t) :
      mass (weights M) s < mass (weights M) t := by
    apply h
    rw [hp.log_mass,hp.log_mass]
    exact Real.log_lt_log (by exact_mod_cast hp.pos s) (by exact_mod_cast hlt)
  exact mem_image.mpr ⟨M,mem_filter.mpr ⟨hM,preserves_injective hp.injective ho⟩,
    (diagram_eq hp.injective ho).symm⟩

lemma order_of_mass {w : Fin m → ℕ} (h : Function.Injective (mass w)) :
    diagram (mass w) ∈ orders m := by
  obtain ⟨p,hp,ho⟩ := ordered_primes h
  exact order_iff.mpr ⟨p,hp,(diagram_eq h ho).symm⟩

def extend (w : Fin m → ℕ) (a : Bits m) : Fin (m+1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) (2*mass w a+1) (fun i => 2*w i)

lemma left_copy (w : Fin m → ℕ) (a s : Bits m) :
    mass (extend w a) (up s) = 2*mass w s := by
  rw [mass,up,sum_map,mass,mul_sum]
  exact sum_congr rfl fun i _ => Fin.cons_succ _ _ i

lemma right_copy (w : Fin m → ℕ) (a s : Bits m) :
    mass (extend w a) (mark s) = (2*mass w a+1) + 2*mass w s := by
  rw [← left_copy w a s,mass,mark,sum_insert (zero_up _)]
  rfl

lemma extend_inj {w : Fin m → ℕ} (h : Function.Injective (mass w)) (a : Bits m) :
    Function.Injective (mass (extend w a)) := by
  intro x y e
  obtain ⟨s,rfl|rfl⟩ := split_bits x <;> obtain ⟨t,rfl|rfl⟩ := split_bits y <;>
    simp only [left_copy,right_copy] at e
  · exact congrArg up (h (by omega))
  · omega
  · omega
  exact congrArg mark (h (by omega))

lemma order_growth (m : ℕ) : (orders m).card * 2^m ≤ (orders (m+1)).card := by
  have reps' (D : Finset (Pairs m)) (hD : D ∈ orders m) :
      ∃ w : Fin m → ℕ, Function.Injective (mass w) ∧ diagram (mass w) = D := by
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hD
    exact ⟨weights M,(mem_filter.mp hM).2,rfl⟩
  choose! w hw ew using reps'
  have e : ((orders m) ×ˢ (univ : Finset (Bits m))).card = (orders m).card * 2^m := by
    rw [card_product,card_univ,Fintype.card_finset,Fintype.card_fin]
  rw [← e]
  apply card_le_card_of_injOn (fun Da => diagram (mass (extend (w Da.1) Da.2)))
  · intro x hx
    exact order_of_mass (extend_inj (hw x.1 (mem_product.mp hx).1) _)
  rintro ⟨D,a⟩ hx ⟨E,b⟩ hy he
  have hD : D ∈ orders m := (mem_product.mp hx).1
  have hE : E ∈ orders m := (mem_product.mp hy).1
  change diagram (mass (extend (w D) a)) = diagram (mass (extend (w E) b)) at he
  have eq (s t : Bits (m+1)) : mass (extend (w D) a) s < mass (extend (w D) a) t ↔
      mass (extend (w E) b) s < mass (extend (w E) b) t := by
    rw [← mem_diagram, ← mem_diagram, he]
  have hDE : D = E := by
    rw [← ew D hD, ← ew E hE]
    ext ⟨s,t⟩
    rw [mem_diagram,mem_diagram]
    have ht := eq (up s) (up t)
    simp only [left_copy] at ht
    omega
  subst E
  have ha := eq (up a) (mark ∅)
  have hb := eq (up b) (mark ∅)
  have hz : mass (w D) ∅ = 0 := by simp [mass]
  simp only [left_copy,right_copy,hz] at ha hb
  have hab : mass (w D) a = mass (w D) b := by omega
  exact Prod.ext rfl (hw D hD hab)

theorem order_count (m : ℕ) :
    2^(m.choose 2) ≤ (orders m).card ∧ (orders m).card ≤ 3^(m^2) := by
  constructor
  · induction m with
    | zero =>
      exact card_pos.mpr ⟨_,order_of_mass binary_inj⟩
    | succ m ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm m,pow_add]
      exact (Nat.mul_le_mul_right _ ih).trans (order_growth m)
  exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans
    (by rw [tables_card,Fintype.card_fin]))

end DivisorAtlas


noncomputable def OMA.answer : ℕ → ℝ := DivisorAtlas.moment

theorem OMA.solution : Erdos1100.erdos_1100.parts.iii.answer = OMA.answer →
    type_of% @Erdos1100.erdos_1100.parts.iii := by
  intro h
  rw [h]
  exact DivisorAtlas.equivalent.isTheta
