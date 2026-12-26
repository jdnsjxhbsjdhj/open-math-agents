import OMAStatements.S_mo_285137

-- Reduction mo-285137.R1 of Minimal root of $f(x)$ mod $p$
-- Credit: @Ethant35
/-!
# Small roots via resultants and prime divisors on a dyadic interval

For every irreducible polynomial of degree d at least two, we prove that the
prime factors above 8N of the values on [N,2N) contribute at least
N ((d - 1) log N - O_f(1)) in logarithmic weight, counting multiplicity.
The proof of the small-prime estimate uses a d-dimensional box of polynomials,
the Sylvester determinant, and uniform bounds for roots modulo prime powers.

The linear and quadratic cases follow unconditionally with c = 1/4.
For higher degrees H1 bounds the frequency of large repeated prime factors.
H2 bounds the sum for distinct prime factors up to the specified cutoff.
A positive logarithmic gap is enough, however small and even along a subsequence.
-/

namespace OMA.R_mo_285137_R1

open Polynomial Finset Filter
open scoped BigOperators

/-- The tail of the square-divisor sieve. Only a set of density zero among
the inputs in a dyadic interval may have a prime above 8N occurring twice. -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 3 ≤ f.natDegree →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((range N).filter (fun x : ℕ =>
        ∃ p ∈ (f.eval ((N+x:ℕ):ℤ)).natAbs.primeFactors,
          8*N < p ∧ p^2 ∣ (f.eval ((N+x:ℕ):ℤ)).natAbs)).card : ℝ) ≤ ε * N

/-- A first-moment bound for distinct prime divisors in the intermediate range.
Each prime is counted at most once per input. The saving δ may depend on f
and need only hold on an unbounded sequence of intervals. -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 3 ≤ f.natDegree →
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℕ, ∃ N : ℕ, A < N ∧
      (∑ x ∈ range N, ∑ p ∈ (f.eval ((N+x:ℕ):ℤ)).natAbs.primeFactors
          with 8*N < p ∧ p^2 ≤ (8*N)^f.natDegree, Real.log (p:ℝ)) ≤
        (N:ℝ) * (((f.natDegree:ℝ)-1-δ) * Real.log (N:ℝ))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/mo-298698.lean#L37-L102 (via LTS Wiki)
lemma schur (g : Polynomial Int) (hg : 1 ≤ g.natDegree) (N : Nat) :
    ∃ q : Nat, q.Prime ∧ N < q ∧ ∃ a : Int, (q : Int) ∣ g.eval a := by
  have hb : ∃ b : Int, g.eval b ≠ 0 := by
    by_contra! hh
    have hz := Polynomial.zero_of_eval_zero g hh
    simp [hz] at hg
  obtain ⟨b, hb⟩ := hb
  let c := g.eval b
  let F : Int := (N.factorial : Int)
  have hc : c ≠ 0 := hb
  have hF : F ≠ 0 := by
    dsimp [F]
    exact_mod_cast Nat.factorial_ne_zero N
  let P : Polynomial Int := g.comp (C (c * F) * X + C b)
  have hP : 1 ≤ P.natDegree := by
    dsimp [P]
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul_X _ (mul_ne_zero hc hF), mul_one]
    exact hg
  have hx : ∃ x : Int, P.eval x ≠ c ∧ P.eval x ≠ -c := by
    by_contra! hh
    have hz : (P - C c) * (P + C c) = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro x
      by_cases he : P.eval x = c
      · simp [he]
      · simp [hh x he]
    rcases mul_eq_zero.mp hz with hz | hz
    · have hp := sub_eq_zero.mp hz
      simp [hp] at hP
    · have hp : P = -C c := eq_neg_of_add_eq_zero_left hz
      simp [hp] at hP
  obtain ⟨x, hx₁, hx₂⟩ := hx
  let a := c * F * x + b
  have he : P.eval x = g.eval a := by simp [P, a]
  obtain ⟨k, hk⟩ := g.sub_dvd_eval_sub a b
  have hk' : g.eval a = c * (1 + F * x * k) := by
    change g.eval a - c = (a - b) * k at hk
    dsimp [a] at hk
    linear_combination hk
  let v : Int := 1 + F * x * k
  have hv : v.natAbs ≠ 1 := by
    intro hv
    have hv' := Int.natAbs_eq v
    rw [hv] at hv'
    rcases hv' with hv' | hv'
    · apply hx₁
      rw [he, hk']
      change c * v = c
      rw [hv']; simp
    · apply hx₂
      rw [he, hk']
      change c * v = -c
      rw [hv']; ring
  obtain ⟨q, hq, hqv⟩ := Nat.exists_prime_and_dvd hv
  have hqv' : (q : Int) ∣ v := Int.natCast_dvd.mpr hqv
  refine ⟨q, hq, ?_, a, ?_⟩
  · by_contra! hle
    have hd : (q : Int) ∣ F := by
      dsimp [F]
      exact_mod_cast Nat.dvd_factorial hq.pos hle
    have h1 := dvd_sub hqv' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd x) k)
    have h2 : (q : Int) ∣ (1 : Int) := by simpa [v] using h1
    have h3 : q ∣ 1 := by exact_mod_cast h2
    exact hq.ne_one (Nat.dvd_one.mp h3)
  · rw [hk']
    exact dvd_mul_of_dvd_right hqv' _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/Erdos677.erdos_677.R1.H4.R1.H2.R1.H3.R1.lean#L2498-L2509 (via LTS Wiki)
lemma real_log_eq_sum_factorization {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
  have hcast : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hprod
  rw [← hcast, Nat.cast_prod]
  rw [Real.log_prod (fun p hp => by
    have hpp : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    positivity)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R3.lean#L116-L193 (via LTS Wiki)
theorem sq_card_le_fintype_mul_offdiag_add {α γ : Type*} [Fintype γ]
    (A : Finset α) (k : α → γ) (P : Finset (α × α))
    (hP : ∀ q, q ∈ P ↔ q ∈ A ×ˢ A ∧ k q.1 = k q.2 ∧ q.1 ≠ q.2) :
    (A.card : ℝ) ^ 2 ≤ (Fintype.card γ : ℝ) * ((P.card : ℝ) + (A.card : ℝ)) := by
  classical
  have hpart : A = Finset.univ.biUnion (fun y : γ ↦ A.filter (fun a ↦ k a = y)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ha ↦ ⟨k a, ha, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha⟩
  have hcard : A.card = ∑ y : γ, (A.filter (fun a ↦ k a = y)).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro a h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hcs :
      (A.card : ℝ) ^ 2 ≤
        (Fintype.card γ : ℝ) * ∑ y : γ, ((A.filter (fun a ↦ k a = y)).card : ℝ) ^ 2 := by
    have hsum :
        (A.card : ℝ) = ∑ y ∈ (Finset.univ : Finset γ), ((A.filter (fun a ↦ k a = y)).card : ℝ) := by
      rw [hcard]
      push_cast
      rfl
    rw [hsum]
    simpa using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset γ) (fun _ ↦ (1 : ℝ))
        (fun y ↦ ((A.filter (fun a ↦ k a = y)).card : ℝ))
  have hpair :
      ((A ×ˢ A).filter (fun q ↦ k q.1 = k q.2)).card =
        ∑ y : γ, (A.filter (fun a ↦ k a = y)).card ^ 2 := by
    have hbi :
        (A ×ˢ A).filter (fun q ↦ k q.1 = k q.2) =
          Finset.univ.biUnion (fun y : γ ↦
            A.filter (fun a ↦ k a = y) ×ˢ A.filter (fun a ↦ k a = y)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨k a, ⟨ha, rfl⟩, ⟨hb, hab.symm⟩⟩
      · rintro ⟨y, ⟨ha, rfl⟩, ⟨hb, hb'⟩⟩
        exact ⟨⟨ha, hb⟩, hb'.symm⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_product, sq]
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro ⟨a, b⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
      exact hne (h₁.1.2.symm.trans h₂.1.2)
  have hsplit :
      ((A ×ˢ A).filter (fun q ↦ k q.1 = k q.2)).card ≤ P.card + A.card := by
    have hsub :
        (A ×ˢ A).filter (fun q ↦ k q.1 = k q.2) ⊆ P ∪ A.image (fun a ↦ (a, a)) := by
      intro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image] at hq ⊢
      by_cases hab : a = b
      · right
        exact ⟨a, hq.1.1, Prod.ext rfl hab⟩
      · left
        exact (hP (a, b)).mpr ⟨Finset.mem_product.mpr hq.1, hq.2, hab⟩
    calc
      ((A ×ˢ A).filter (fun q ↦ k q.1 = k q.2)).card
          ≤ (P ∪ A.image (fun a ↦ (a, a))).card := Finset.card_le_card hsub
      _ ≤ P.card + (A.image (fun a ↦ (a, a))).card := Finset.card_union_le _ _
      _ ≤ P.card + A.card := Nat.add_le_add_left Finset.card_image_le _
  have hpair_real :
      ∑ y : γ, ((A.filter (fun a ↦ k a = y)).card : ℝ) ^ 2 ≤ (P.card : ℝ) + (A.card : ℝ) := by
    have hcast :
        ∑ y : γ, ((A.filter (fun a ↦ k a = y)).card : ℝ) ^ 2 =
          (((A ×ˢ A).filter (fun q ↦ k q.1 = k q.2)).card : ℝ) := by
      rw [hpair]
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast hsplit
  exact hcs.trans (mul_le_mul_of_nonneg_left hpair_real (Nat.cast_nonneg _))

lemma root_scale {x p d : ℕ} (hd : 0 < d) (h : (4*x)^d < p^2) :
    (x : ℝ) < (1/4:ℝ) * (p:ℝ)^((2:ℝ)/(d:ℝ)) := by
  have hdp : (d : ℝ) ≠ 0 := by positivity
  have hi : (4 * (x : ℝ)) ^ d < ((p:ℝ)^((2:ℝ)/(d:ℝ)))^d := by
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hdp, Real.rpow_two]
    exact_mod_cast h
  have he := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp hi
  linarith

lemma linear_case (f : Polynomial ℤ) (h : f.natDegree = 1) :
    {p : ℕ | p.Prime ∧ ∃ x : ℕ, 0 < x ∧ (p : ℤ) ∣ f.eval (x : ℤ) ∧
      (x : ℝ) < (1/4:ℝ) * (p : ℝ) ^ ((2 : ℝ) / f.natDegree)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p,hp,hpa,z,hz⟩ := schur f h.ge (a+4)
  have : Fact p.Prime := ⟨hp⟩
  let r := (z : ZMod p).val
  have hr : r < p := ZMod.val_lt _
  let x := if r = 0 then p else r
  have hpos : 0 < x := by unfold x; split <;> omega
  have hle : x ≤ p := by unfold x; split <;> omega
  have he : (x : ZMod p) = (z : ZMod p) := by
    have hv : (r : ZMod p) = (z : ZMod p) := ZMod.natCast_zmod_val _
    unfold x
    split
    · rename_i hrz
      rw [hrz, Nat.cast_zero] at hv
      rw [ZMod.natCast_self, hv]
    · exact hv
  refine ⟨p, ⟨hp, x, hpos, ?_, root_scale (by omega) ?_⟩, by omega⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz ⊢
    change Int.castRingHom (ZMod p) _ = 0 at hz ⊢
    rw [← eval₂_at_apply] at hz ⊢
    simpa only [Int.coe_castRingHom, Int.cast_natCast, he] using hz
  · rw [h, pow_one]
    nlinarith

lemma binary_bound (f : Polynomial ℤ) (u v : ℤ) (B : ℕ)
    (hu : |u| ≤ (B:ℤ)) (hv : |v| ≤ (B:ℤ)) :
    |∑ i ∈ range (f.natDegree+1), f.coeff i * u^i * v^(f.natDegree-i)| ≤
      (∑ i ∈ range (f.natDegree+1), |f.coeff i|) * (B:ℤ)^f.natDegree := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  have hle : i ≤ f.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ (B:ℤ)^i * (B:ℤ)^(f.natDegree-i) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _)
        (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hle]

lemma root_system (f : Polynomial ℤ) (hf : f.IsPrimitive) :
    ∃ R : (p : ℕ) → Finset (ZMod p), ∀ p : ℕ, p.Prime →
      (R p).card ≤ f.natDegree ∧
      ∀ r : ZMod p, r ∈ R p ↔ f.eval₂ (Int.castRingHom (ZMod p)) r = 0 := by
  classical
  let R : (p : ℕ) → Finset (ZMod p) := fun p =>
    if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      (f.map (Int.castRingHom (ZMod p))).roots.toFinset
    else ∅
  refine ⟨R, fun p hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  let g := f.map (Int.castRingHom (ZMod p))
  have hg : g ≠ 0 := by
    intro h
    have hu : IsUnit (p:ℤ) := hf p (by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      have he := congrArg (fun P : Polynomial (ZMod p) => P.coeff i) h
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [g, coeff_map] using he)
    have hb := hp.two_le
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  simp only [R, dif_pos hp]
  refine ⟨le_trans (Multiset.toFinset_card_le _)
    (le_trans (card_roots' g) natDegree_map_le), ?_⟩
  intro r
  rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def, eval_map]

lemma count_pairs {α : Type*} [DecidableEq α] (A : Finset α) (p : ℕ)
    (hp : p.Prime) (R : Finset (ZMod p)) (k : ZMod p → α → ZMod p)
    (v : α × α → ℕ)
    (h : ∀ q ∈ A ×ˢ A, q.1 ≠ q.2 →
      (R.filter (fun r => k r q.1 = k r q.2)).card ≤ v q) :
    (R.card : ℝ) * ((A.card : ℝ)^2 / (p:ℝ)) ≤
      (∑ q ∈ A ×ˢ A, (v q : ℝ)) + (R.card : ℝ) * (A.card : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Q := A ×ˢ A
  let P := fun r => Q.filter (fun q => k r q.1 = k r q.2 ∧ q.1 ≠ q.2)
  have h1 (r : ZMod p) :
      (A.card : ℝ)^2 / (p:ℝ) ≤ ((P r).card : ℝ) + (A.card : ℝ) := by
    have hi := sq_card_le_fintype_mul_offdiag_add A (k r) (P r)
      (fun q => mem_filter)
    rw [ZMod.card] at hi
    rw [div_le_iff₀ (by exact_mod_cast hp.pos), mul_comm]
    exact hi
  have h2 := sum_le_sum (s := R) (fun r _ => h1 r)
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h2
  apply le_trans h2
  apply add_le_add_left
  change (∑ r ∈ R, ((Q.filter (fun q => k r q.1 = k r q.2 ∧ q.1 ≠ q.2)).card : ℝ)) ≤ _
  simp_rw [← sum_boole]
  rw [sum_comm]
  apply sum_le_sum
  intro q hq
  by_cases he : q.1 = q.2
  · simp [he]
  · rw [sum_boole, Nat.cast_le]
    apply le_trans _ (h q hq he)
    exact card_le_card (fun r hr => mem_filter.mpr
      ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩)

lemma count_residue (p N : ℕ) (r : ZMod p) :
    ((range N).filter (fun x => ((N + x : ℕ) : ZMod p) = r)).card ≤ N / p + 1 := by
  rw [← card_range (N/p+1)]
  refine card_le_card_of_injOn (fun a => a/p) ?_ ?_
  · intro a ha
    have he := mem_range.mp (mem_filter.mp ha).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right he.le))
  · intro a ha b hb hab
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    rw [Nat.cast_add, Nat.cast_add, add_right_inj] at he
    have hm : a%p = b%p := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    change a/p = b/p at hab
    calc
      a = a%p + p*(a/p) := (Nat.mod_add_div a p).symm
      _ = b := by rw [hm, hab, Nat.mod_add_div]

lemma count_first (f : Polynomial ℤ) (N p : ℕ) (hp : p.Prime) (R : Finset (ZMod p))
    (hroot : ∀ r : ZMod p, r ∈ R ↔ f.eval₂ (Int.castRingHom (ZMod p)) r = 0) :
    (∑ x ∈ range N, if (p : ℤ) ∣ f.eval ((N+x : ℕ) : ℤ) then (1:ℝ) else 0) ≤
      (R.card : ℝ) * ((N:ℝ) / (p:ℝ) + 1) := by
  classical
  have ht (x : ℕ) : (p : ℤ) ∣ f.eval ((N+x : ℕ) : ℤ) ↔ ((N+x : ℕ) : ZMod p) ∈ R := by
    rw [hroot, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (f.eval _) = 0 ↔ _
    rw [← eval₂_at_apply]
    simp
  calc
    _ ≤ ∑ x ∈ range N, ∑ r ∈ R, if ((N+x : ℕ) : ZMod p) = r then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro x _
      by_cases h : (p : ℤ) ∣ f.eval ((N+x : ℕ) : ℤ)
      · rw [if_pos h, Finset.sum_ite_eq, if_pos ((ht x).mp h)]
      · rw [if_neg h]
        exact sum_nonneg fun _ _ => by split <;> norm_num
    _ ≤ _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro r _
      rw [sum_boole]
      have h := count_residue p N r
      have hd : ((N/p : ℕ) : ℝ) ≤ (N:ℝ) / p := by
        rw [le_div_iff₀ (by exact_mod_cast hp.pos)]
        exact_mod_cast Nat.div_mul_le_self N p
      exact le_trans (Nat.cast_le.mpr h) (by push_cast; linarith)

lemma partial_mass_le (S : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  rw [real_log_eq_sum_factorization hn]
  have hz (p : ℕ) (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    rwa [Nat.support_factorization]
  calc
    _ = ∑ p ∈ S ∩ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      symm
      apply sum_subset inter_subset_left
      intro p hp h
      have he : p ∉ n.primeFactors := fun ht => h (mem_inter.mpr ⟨hp,ht⟩)
      rw [hz p he, Nat.cast_zero, zero_mul]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg inter_subset_right ?_
      intro p hp _
      have hpos := (Nat.prime_of_mem_primeFactors hp).one_lt
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpos.le))

lemma theta_bound (M : ℕ) :
    (∑ p ∈ Nat.primesLE M, Real.log (p:ℝ)) ≤ Real.log 4 * (M:ℝ) := by
  have ht := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ M by positivity)
  rw [Chebyshev.theta, Nat.floor_natCast] at ht
  convert ht using 2
  ext p
  simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩

/-- Rows of a matrix divisible entrywise by a prime contribute separate powers to its
determinant. -/
lemma rows_dvd_det {n : ℕ} (p : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset (Fin n)) (h : ∀ i ∈ S, ∀ j, p ∣ A i j) :
    p^S.card ∣ A.det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [← Finset.prod_const]
  apply dvd_trans _ (prod_dvd_prod_of_subset S univ
    (fun i => A.transpose (σ i) i) (subset_univ _))
  exact prod_dvd_prod_of_dvd _ _ (fun i hi => h i hi (σ i))

lemma eval_shift_column (f : Polynomial ℤ) (r : ℤ) (n m : ℕ)
    (hf : f.natDegree ≤ n) (j : ℕ) (hj : j+n < m) :
    (∑ i : Fin m, r^i.val *
       (if i.val ∈ Set.Icc j (j+n) then f.coeff (i.val-j) else 0)) =
      f.eval r * r^j := by
  have hlt : (f * X^j).natDegree < m := by
    apply lt_of_le_of_lt (natDegree_mul_le)
    rw [natDegree_X_pow]
    omega
  have he : f.eval r * r^j = (f * X^j).eval r := by rw [eval_mul, eval_pow, eval_X]
  rw [he, eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul_X_pow', mul_comm]
  simp only [Set.mem_Icc]
  split_ifs with h₁ h₂ <;> try rfl
  · omega
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

lemma sylvester_dvd (f g : Polynomial ℤ) (r p : ℤ)
    (hf : p ∣ f.eval r) (hg : p ∣ g.eval r)
    (j : Fin (f.natDegree + g.natDegree)) :
    p ∣ ∑ i : Fin (f.natDegree + g.natDegree),
       r^i.val * (f.sylvester g f.natDegree g.natDegree) i j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    rw [eval_shift_column g r _ _ le_rfl _ (by omega)]
    exact dvd_mul_of_dvd_left hg _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    rw [eval_shift_column f r _ _ le_rfl _ (by omega)]
    exact dvd_mul_of_dvd_left hf _

/-- Extend the prescribed roots to distinct residues. Their integer lifts give a Vandermonde
determinant prime to p. -/
lemma distinct_lifts {n p : ℕ} (hp : p.Prime) (hpn : n ≤ p) (S : Finset (ZMod p))
    (hs : S.card ≤ n) :
    ∃ (v : Fin n → ℤ) (I : Finset (Fin n)), S.card ≤ I.card ∧
      (∀ i ∈ I, (v i : ZMod p) ∈ S) ∧ ¬ (p:ℤ) ∣ (Matrix.vandermonde v).det := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,hst,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (by rw [card_univ, ZMod.card]; exact hpn)
  let e := (equivFinOfCardEq ht).symm
  let w := fun i : Fin n => (e i).val
  let v := fun i : Fin n => ((w i).val : ℤ)
  have hv (i : Fin n) : (v i : ZMod p) = w i := by
    simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val]
  let I := univ.filter (fun i => w i ∈ S)
  refine ⟨v,I,?_,?_,?_⟩
  · have hi : S ⊆ I.image w := by
      intro r hr
      obtain ⟨i,hi⟩ := e.surjective ⟨r,hst hr⟩
      have hw : w i = r := congrArg Subtype.val hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hw ▸ hr⟩,hw⟩
    exact (card_le_card hi).trans card_image_le
  · intro i hi
    rw [hv]
    exact (mem_filter.mp hi).2
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change Int.castRingHom (ZMod p) (Matrix.vandermonde v).det ≠ 0
    rw [RingHom.map_det]
    have he : (Int.castRingHom (ZMod p)).mapMatrix (Matrix.vandermonde v) =
        Matrix.vandermonde w := by
      ext i j
      simp [Matrix.vandermonde_apply, hv]
    rw [he, Matrix.det_vandermonde_ne_zero_iff]
    exact fun i j h => e.injective (Subtype.ext h)

/-- Each common residue annihilates one row of the transformed Sylvester matrix modulo p. This
counts distinct common roots, including at primes of bad reduction. -/
lemma common_divides (f g : Polynomial ℤ) (p : ℕ) (hp : p.Prime)
    (hp' : f.natDegree + g.natDegree ≤ p) (S : Finset (ZMod p))
    (hs : S.card ≤ f.natDegree)
    (hroot : ∀ r ∈ S, f.eval₂ (Int.castRingHom (ZMod p)) r = 0 ∧
      g.eval₂ (Int.castRingHom (ZMod p)) r = 0) :
    p^S.card ∣ (f.resultant g).natAbs := by
  obtain ⟨v,I,hI,hv,hdet⟩ := distinct_lifts hp hp' S (by omega)
  let A := Matrix.vandermonde v
  let M := f.sylvester g f.natDegree g.natDegree
  have hd : (p:ℤ)^I.card ∣ (A*M).det := by
    apply rows_dvd_det _ _ I
    intro i hi j
    obtain ⟨hr,hs⟩ := hroot _ (hv i hi)
    have hh (a : ℤ[X]) (ha : a.eval₂ (Int.castRingHom (ZMod p)) (v i) = 0) :
        (p:ℤ) ∣ a.eval (v i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change Int.castRingHom (ZMod p) (a.eval _) = 0
      rw [← eval₂_at_apply]
      exact ha
    rw [Matrix.mul_apply]
    simp only [A, Matrix.vandermonde_apply]
    exact sylvester_dvd f g (v i) p (hh _ hr) (hh _ hs) j
  have hn : p^I.card ∣ A.det.natAbs * M.det.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natCast_dvd, Nat.cast_pow, ← Matrix.det_mul]
    exact hd
  have hc := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ A.det.natAbs from
    fun h => hdet (Int.natCast_dvd.mpr h))
  exact dvd_trans (pow_dvd_pow p hI) ((hc.pow_left _).dvd_of_dvd_mul_left hn)

lemma resultant_nonvanish (f g : Polynomial ℤ) (hf : Irreducible f)
    (hg : g ≠ 0) (hd : g.natDegree < f.natDegree) :
    f.resultant g ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have hirr : Irreducible (f.map φ) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hf.isPrimitive (by omega))).mp hf
  have hcop : IsCoprime (f.map φ) (g.map φ) := by
    rw [hirr.coprime_iff_not_dvd]
    intro h
    have hx : g.map φ ≠ 0 := by
      intro h0
      apply hg
      apply Polynomial.map_injective φ hφ
      rw [h0, Polynomial.map_zero]
    have he := natDegree_le_of_dvd h hx
    rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ] at he
    exact (not_le_of_gt hd) he
  have hn := Polynomial.resultant_ne_zero _ _ hcop
  intro he
  apply hn
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map, he, map_zero]

/-- In every determinant monomial exactly deg f columns come from g, even when g has unexpectedly
small degree. -/
lemma height_resultant (f g : Polynomial ℤ) (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ i, |f.coeff i| ≤ a) (hg : ∀ i, |g.coeff i| ≤ b) :
    |f.resultant g| ≤ ((f.natDegree + g.natDegree).factorial : ℤ) *
      (b ^ f.natDegree * a ^ g.natDegree) := by
  let m := f.natDegree
  let n := g.natDegree
  let A := f.sylvester g m n
  have hh (σ : Equiv.Perm (Fin (m+n))) :
      |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, A (σ i) i| ≤ b^m * a^n := by
    rw [abs_mul, ← Int.natCast_natAbs, Int.units_natAbs, Nat.cast_one, one_mul,
      abs_prod, Fin.prod_univ_add]
    have h1 : (∏ i : Fin m, |A (σ (Fin.castAdd n i)) (Fin.castAdd n i)|) ≤ b^m := by
      calc
        _ ≤ ∏ _i : Fin m, b := by
          apply prod_le_prod (fun i _ => abs_nonneg _)
          intro i _
          simp only [A,sylvester,Matrix.of_apply,Fin.addCases_left]
          split
          · exact hg _
          · rwa [abs_zero]
        _ = b^m := by simp
    have h2 : (∏ i : Fin n, |A (σ (Fin.natAdd m i)) (Fin.natAdd m i)|) ≤ a^n := by
      calc
        _ ≤ ∏ _i : Fin n, a := by
          apply prod_le_prod (fun i _ => abs_nonneg _)
          intro i _
          simp only [A,sylvester,Matrix.of_apply,Fin.addCases_right]
          split
          · exact hf _
          · rwa [abs_zero]
        _ = a^n := by simp
    exact mul_le_mul h1 h2 (prod_nonneg (fun _ _ => abs_nonneg _)) (pow_nonneg hb _)
  change |A.det| ≤ ((m+n).factorial : ℤ) * (b^m * a^n)
  rw [Matrix.det_apply']
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa only [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    Int.cast_id] using sum_le_card_nsmul (univ : Finset (Equiv.Perm (Fin (m+n))))
     _ (b^m * a^n) (fun i _ => hh i)

lemma poly_from_box (d B : ℕ) (hd : 0 < d) (x y : Fin d → Fin B) (hne : x ≠ y)
    (g : Polynomial ℤ) (hg : g =
      ∑ i : Fin d, monomial i.val ((x i).val - ((y i).val:ℤ))) :
    g ≠ 0 ∧ g.natDegree < d ∧ (∀ i : ℕ, |g.coeff i| ≤ (B:ℤ)) ∧
      ∀ i : Fin d, g.coeff i.val = (x i).val - ((y i).val:ℤ) := by
  have hc (i : Fin d) : g.coeff i.val = (x i).val - ((y i).val:ℤ) := by
    rw [hg, finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hj
      rw [coeff_monomial, if_neg (fun h => hj (Fin.ext h))]
  have hld : g.natDegree < d := by
    rw [hg]
    apply lt_of_le_of_lt _ (show d-1 < d by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by omega)
  refine ⟨?_,hld,?_,hc⟩
  · intro h
    apply hne
    funext i
    have he := hc i
    rw [h, coeff_zero] at he
    exact Fin.ext (by omega)
  · intro i
    by_cases hi : i < d
    · rw [hc ⟨i,hi⟩]
      exact abs_le.mpr ⟨by omega,by omega⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
      positivity

lemma encoded_eval (p d B : ℕ) (x y : Fin d → Fin B)
    (g : Polynomial ℤ) (hg : g =
      ∑ i : Fin d, monomial i.val ((x i).val - ((y i).val:ℤ))) (r : ZMod p)
    (he : (∑ i : Fin d, ((x i).val : ZMod p) * r^i.val) =
      ∑ i : Fin d, ((y i).val : ZMod p) * r^i.val) :
    g.eval₂ (Int.castRingHom (ZMod p)) r = 0 := by
  rw [hg, eval₂_finsetSum]
  simp only [eval₂_monomial, Int.coe_castRingHom, Int.cast_sub, Int.cast_natCast,
    sub_mul, sum_sub_distrib, he, sub_self]

/-- For primes too small to complete the Vandermonde matrix, charge all collisions to a fixed
factorial independent of the sample size. -/
lemma resultant_charge (f g : Polynomial ℤ) (hn : f.resultant g ≠ 0)
    (hd : g.natDegree < f.natDegree) (p : ℕ) (hp : p.Prime)
    (S : Finset (ZMod p)) (hs : S.card ≤ f.natDegree)
    (hroot : ∀ r ∈ S, f.eval₂ (Int.castRingHom (ZMod p)) r = 0 ∧
      g.eval₂ (Int.castRingHom (ZMod p)) r = 0) :
    S.card ≤ ((f.resultant g).natAbs *
      (2*f.natDegree).factorial^f.natDegree).factorization p := by
  have hne := Int.natAbs_ne_zero.mpr hn
  have hfac := Nat.factorial_pos (2*f.natDegree)
  rw [← hp.pow_dvd_iff_le_factorization (by positivity)]
  by_cases h : f.natDegree + g.natDegree ≤ p
  · exact dvd_mul_of_dvd_left (common_divides f g p hp h S hs hroot) _
  · have hf := Nat.dvd_factorial hp.pos (show p ≤ 2*f.natDegree by omega)
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow p hs).trans (pow_dvd_pow_of_dvd hf f.natDegree)) _

lemma resultant_weight_bound (f g : Polynomial ℤ) (hf : Irreducible f)
    (hg : g ≠ 0) (hd : g.natDegree < f.natDegree)
    (a B : ℕ) (ha : 0 < a) (hf' : ∀ i, |f.coeff i| ≤ (a:ℤ))
    (hg' : ∀ i, |g.coeff i| ≤ (B:ℤ)) :
    0 < (f.resultant g).natAbs * (2*f.natDegree).factorial^f.natDegree ∧
    (f.resultant g).natAbs * (2*f.natDegree).factorial^f.natDegree ≤
      ((2*f.natDegree).factorial * a^f.natDegree *
        (2*f.natDegree).factorial^f.natDegree) * B^f.natDegree := by
  have hres := Int.natAbs_pos.mpr (resultant_nonvanish f g hf hg hd)
  have hfac := Nat.factorial_pos (2*f.natDegree)
  refine ⟨by positivity, ?_⟩
  have h := height_resultant f g a B (by positivity) (by positivity) hf' hg'
  rw [← Int.natCast_natAbs] at h
  have he : (f.resultant g).natAbs ≤ (f.natDegree + g.natDegree).factorial *
      (B^f.natDegree * a^g.natDegree) := by exact_mod_cast h
  calc
    _ ≤ ((2*f.natDegree).factorial * (B^f.natDegree * a^f.natDegree)) *
          (2*f.natDegree).factorial^f.natDegree := by
      apply Nat.mul_le_mul_right
      apply he.trans
      exact Nat.mul_le_mul (Nat.factorial_le (by omega))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha hd.le))
    _ = _ := by ring

lemma fit_box (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    ∃ B : ℕ, N ≤ B^d ∧ B^d ≤ 2^d * N := by
  have h : ∃ B : ℕ, N ≤ B^d := ⟨N, Nat.le_self_pow hd.ne' _⟩
  let B := Nat.find h
  have hl : N ≤ B^d := Nat.find_spec h
  refine ⟨B,hl,?_⟩
  by_cases hb : B ≤ 1
  · have h0 : B^d ≤ 1 := by simpa using Nat.pow_le_pow_left hb d
    exact h0.trans (Nat.mul_pos (by positivity) hN)
  have h1 : (B-1)^d < N := lt_of_not_ge (Nat.find_min h (show B-1 < B by omega))
  calc
    _ ≤ (2*(B-1))^d := Nat.pow_le_pow_left (by omega) d
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h1.le

lemma fixed_height (f : Polynomial ℤ) : ∃ a : ℕ, 0 < a ∧ ∀ i, |f.coeff i| ≤ (a:ℤ) := by
  let a := ∑ i ∈ range (f.natDegree+1), (f.coeff i).natAbs
  refine ⟨a+1, by omega, fun i => ?_⟩
  by_cases hi : i ≤ f.natDegree
  · have ht : (f.coeff i).natAbs ≤ a :=
      single_le_sum (f := fun i => (f.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))
    rw [← Int.natCast_natAbs]
    exact_mod_cast ht.trans (Nat.le_succ _)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    positivity

/-- The box consists of coefficient vectors of polynomials of degree less than deg f. At a root
r, sort the vectors by their value at r. Off-diagonal collisions imply divisibility of a
nonzero resultant. -/
lemma box_one_prime (f : Polynomial ℤ) (hf : Irreducible f) (hd : 0 < f.natDegree)
    (B N M : ℕ) (hM : M = B^f.natDegree) (hN : N ≤ M) (p : ℕ) (hp : p.Prime)
    (G : (Fin f.natDegree → Fin B) × (Fin f.natDegree → Fin B) → Polynomial ℤ)
    (hG : ∀ q, G q = ∑ i : Fin f.natDegree,
       monomial i.val ((q.1 i).val - ((q.2 i).val:ℤ)))
    (W : (Fin f.natDegree → Fin B) × (Fin f.natDegree → Fin B) → ℕ)
    (hW : ∀ q, q.1 ≠ q.2 → W q =
      (f.resultant (G q)).natAbs * (2*f.natDegree).factorial^f.natDegree) :
    (M:ℝ)^2 * (∑ x ∈ range N, if (p:ℤ) ∣ f.eval ((N+x : ℕ) : ℤ) then (1:ℝ) else 0) ≤
      (N:ℝ) * (∑ q, ((W q).factorization p : ℝ)) + 2 * (M:ℝ)^2 * (f.natDegree:ℝ) := by
  let A := (univ : Finset (Fin f.natDegree → Fin B))
  have hA : A.card = M := by simp [A, hM]
  obtain ⟨R,hR⟩ := root_system f (hf.isPrimitive hd.ne')
  obtain ⟨hcard,hroot⟩ := hR p hp
  let k := fun (r : ZMod p) (x : Fin f.natDegree → Fin B) =>
    ∑ i : Fin f.natDegree, ((x i).val : ZMod p) * r^i.val
  have h : ∀ q ∈ A ×ˢ A, q.1 ≠ q.2 →
      ((R p).filter (fun r => k r q.1 = k r q.2)).card ≤ (W q).factorization p := by
    intro q _ hq
    obtain ⟨hg,hlt,_,_⟩ := poly_from_box _ B hd q.1 q.2 hq (G q) (hG q)
    rw [hW q hq]
    apply resultant_charge f (G q) (resultant_nonvanish f (G q) hf hg hlt) hlt p hp _
      ((card_le_card (filter_subset _ _)).trans hcard)
    intro r hr
    obtain ⟨ht,he⟩ := mem_filter.mp hr
    exact ⟨(hroot r).mp ht, encoded_eval _ _ _ q.1 q.2 _ (hG q) r he⟩
  have hc := count_pairs A p hp (R p) k (fun q => (W q).factorization p) h
  rw [hA, show A ×ˢ A = univ by simp [A]] at hc
  have he := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) N)
  have hi := mul_le_mul_of_nonneg_left (count_first f N p hp (R p) hroot)
    (sq_nonneg (M:ℝ))
  have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN : (N:ℝ) ≤ M)
    (show (0:ℝ) ≤ ((R p).card:ℝ)*M by positivity)
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : ((R p).card : ℝ) ≤ f.natDegree)
    (sq_nonneg (M:ℝ))
  simp only [div_eq_mul_inv] at hi he
  linarith only [hi,he,h1,h2]

/-- The box has M points with N ≤ M ≤ 2^d N. Its pairwise budgets are O_f(M), so after taking
logarithms and averaging, the coefficient of N log N is one, independent of the degree. -/
lemma first_mass_general (f : Polynomial ℤ) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      (∑ p ∈ Nat.primesLE (8*N),
         (∑ x ∈ range N, if (p:ℤ) ∣ f.eval ((N+x : ℕ) : ℤ) then (1:ℝ) else 0) *
           Real.log (p:ℝ)) ≤
        (N:ℝ) * (Real.log (N:ℝ) + C) := by
  obtain ⟨a,ha,hf'⟩ := fixed_height f
  let c := (2*f.natDegree).factorial * a^f.natDegree *
    (2*f.natDegree).factorial^f.natDegree
  let t := c * 2^f.natDegree
  have hfac := Nat.factorial_pos (2*f.natDegree)
  have ht : 0 < t := by unfold t c; positivity
  refine ⟨Real.log (t:ℝ) + 16 * (f.natDegree:ℝ) * Real.log 4, ?_⟩
  intro N hN
  obtain ⟨B,hB,hB'⟩ := fit_box N f.natDegree hN hd
  let M := B^f.natDegree
  have hM : (0:ℝ) < M := by exact_mod_cast hN.trans_le hB
  let G := fun q : (Fin f.natDegree → Fin B) × (Fin f.natDegree → Fin B) =>
    ∑ i : Fin f.natDegree, monomial i.val ((q.1 i).val - ((q.2 i).val:ℤ))
  let W := fun q : (Fin f.natDegree → Fin B) × (Fin f.natDegree → Fin B) =>
    if q.1 = q.2 then 1 else
      (f.resultant (G q)).natAbs * (2*f.natDegree).factorial^f.natDegree
  let S := Nat.primesLE (8*N)
  let w := fun (p : ℕ) => (∑ x ∈ range N,
    if (p:ℤ) ∣ f.eval ((N+x : ℕ) : ℤ) then (1:ℝ) else 0)
  have h1 : (M:ℝ)^2 * (∑ p ∈ S, w p * Real.log (p:ℝ)) ≤
      (N:ℝ) * (∑ p ∈ S, ∑ q, ((W q).factorization p : ℝ) * Real.log (p:ℝ)) +
        2 * (M:ℝ)^2 * (f.natDegree:ℝ) * ∑ p ∈ S, Real.log (p:ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (box_one_prime f hf hd B N M rfl hB p hpr G
      (fun _ => rfl) W (fun _ hh => if_neg hh))
      (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
  have h2 : (∑ p ∈ S, ∑ q, ((W q).factorization p : ℝ) * Real.log (p:ℝ)) ≤
      (M:ℝ)^2 * (Real.log (t:ℝ) + Real.log (N:ℝ)) := by
    have hA : (univ : Finset ((Fin f.natDegree → Fin B) ×
        (Fin f.natDegree → Fin B))).card = M^2 := by
      simp [M, Fintype.card_prod, sq]
    rw [sum_comm, ← Nat.cast_pow, ← hA, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro q _
    have hh : 0 < W q ∧ W q ≤ t * N := by
      unfold W
      split
      · exact ⟨by decide, Nat.mul_pos ht hN⟩
      · rename_i hq
        obtain ⟨hg,hg',hcoeff,_⟩ := poly_from_box _ B hd q.1 q.2 hq (G q) rfl
        have he := resultant_weight_bound f (G q) hf hg hg' a B ha hf' hcoeff
        refine ⟨he.1,he.2.trans ?_⟩
        change c * B^f.natDegree ≤ c * 2^f.natDegree * N
        rw [mul_assoc c (2^f.natDegree) N]
        exact Nat.mul_le_mul_left _ hB'
    apply le_trans (partial_mass_le S (W q) hh.1)
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by exact_mod_cast hh.1)
    exact_mod_cast hh.2
  have h3 : 2 * (M:ℝ)^2 * (f.natDegree:ℝ) * (∑ p ∈ S, Real.log (p:ℝ)) ≤
      2 * (M:ℝ)^2 * (f.natDegree:ℝ) * (Real.log 4 * (8 * (N:ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [S] using theta_bound (8*N)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hM)
  apply le_trans h1
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) h3)
  exact le_of_eq (by ring)

lemma lower_growth (f : Polynomial ℤ) (hf : Irreducible f) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, 0 < (f.eval (n:ℤ)).natAbs ∧
      (f.natDegree:ℝ) * Real.log n - C ≤ Real.log ((f.eval (n:ℤ)).natAbs : ℝ) := by
  let φ := Int.castRingHom ℝ
  have hφ : Function.Injective φ := Int.cast_injective
  let g := f.map φ
  have hdeg : g.natDegree = f.natDegree := natDegree_map_eq_of_injective hφ f
  have hl : g.leadingCoeff ≠ 0 := by
    unfold g
    rw [leadingCoeff_map_of_injective hφ]
    exact (map_ne_zero_iff φ hφ).mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)
  obtain ⟨c,hc,h⟩ := g.isEquivalent_atTop_lead.symm.isBigO.exists_pos
  refine ⟨Real.log c - Real.log |g.leadingCoeff|, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually h.bound, eventually_gt_atTop (0:ℕ)] with n he hpos
  have hpn : (0:ℝ) < n := by exact_mod_cast hpos
  have heval : g.eval (n:ℝ) = ((f.eval (n:ℤ) : ℤ) : ℝ) := by
    change (f.map φ).eval _ = φ _
    rw [eval_map, ← eval₂_at_apply]
    simp [φ]
  change ‖g.leadingCoeff * (n:ℝ)^g.natDegree‖ ≤ c * ‖g.eval (n:ℝ)‖ at he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hpn _), hdeg,
    heval, ← Int.cast_abs, ← Nat.cast_natAbs] at he
  have hlead := abs_pos.mpr hl
  have hleft := mul_pos hlead (pow_pos hpn f.natDegree)
  have hright : (0:ℝ) < (f.eval (n:ℤ)).natAbs :=
    pos_of_mul_pos_right (hleft.trans_le he) hc.le
  have hi := Real.log_le_log hleft he
  rw [Real.log_mul hlead.ne' (by positivity), Real.log_mul hc.ne' hright.ne',
    Real.log_pow] at hi
  exact ⟨by exact_mod_cast hright, by linarith⟩

lemma value_upper (f : Polynomial ℤ) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ range N,
      (f.eval ((N+x:ℕ):ℤ)).natAbs ≤ (8*N)^(f.natDegree+1) := by
  let c := ∑ i ∈ range (f.natDegree+1), |f.coeff i|
  filter_upwards [eventually_ge_atTop c.natAbs, eventually_gt_atTop (0:ℕ)]
    with N hC hN
  intro x hx
  have hh := mem_range.mp hx
  have h : |f.eval ((N+x:ℕ):ℤ)| ≤ c * ((8*N:ℕ):ℤ)^f.natDegree := by
    have h1 := binary_bound f ((N+x:ℕ):ℤ) 1 (8*N)
      (abs_le.mpr ⟨by omega,by omega⟩) (by rw [abs_one]; omega)
    simpa [eval_eq_sum_range, c] using h1
  have hi : c ≤ ((8*N:ℕ):ℤ) := by omega
  have hu := h.trans (mul_le_mul_of_nonneg_right hi (by positivity))
  rw [← pow_succ', ← Int.natCast_natAbs] at hu
  exact_mod_cast hu

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos976.erdos_976.variants.tenenbaum.R1.H1.lean#L660-L673 (via LTS Wiki)
theorem resultant_nonzero (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    f.resultant f.derivative ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have hirr : Irreducible (f.map φ) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive hd)).mp hf
  have hcop : IsCoprime (f.map φ) ((f.derivative).map φ) := by
    rw [← Polynomial.derivative_map]
    exact hirr.separable
  have hn := Polynomial.resultant_ne_zero _ _ hcop
  intro he
  apply hn
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map, he, map_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos976.erdos_976.variants.tenenbaum.R1.H1.lean#L675-L689 (via LTS Wiki)
theorem derivative_not_dvd (f : ℤ[X]) (hd : f.natDegree ≠ 0) {p : ℕ} [Fact p.Prime]
    (hn : f.resultant f.derivative ≠ 0) {k : ℕ} {r : ℤ}
    (hk : padicValInt p (f.resultant f.derivative) < k) (hr : (p:ℤ)^k ∣ f.eval r) :
    ¬ (p:ℤ)^(padicValInt p (f.resultant f.derivative)+1) ∣ f.derivative.eval r := by
  let D := f.resultant f.derivative
  let w := padicValInt p D
  obtain ⟨a,b,_,_,hab⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl (Or.inl hd)
  have hev : f.eval r * a.eval r + f.derivative.eval r * b.eval r = D := by
    simpa [D] using congrArg (fun P : ℤ[X] => P.eval r) hab
  intro hder
  have hroot : (p:ℤ)^(w+1) ∣ f.eval r := dvd_trans (pow_dvd_pow _ hk) hr
  have hD : (p:ℤ)^(w+1) ∣ D := hev ▸ dvd_add (dvd_mul_of_dvd_left hroot _) (dvd_mul_of_dvd_left hder _)
  have hbad := ((padicValInt_dvd_iff (p:=p) _ _).mp hD).resolve_left hn
  change w+1 ≤ w at hbad
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos976.erdos_976.variants.tenenbaum.R1.H1.lean#L693-L716 (via LTS Wiki)
theorem root_separation (f : ℤ[X]) {p : ℕ} [Fact p.Prime] {k w : ℕ} {r s : ℤ}
    (hr : (p:ℤ)^k ∣ f.eval r) (hs : (p:ℤ)^k ∣ f.eval s)
    (hder : ¬ (p:ℤ)^(w+1) ∣ f.derivative.eval r)
    (hclose : (p:ℤ)^(w+1) ∣ s-r) : (p:ℤ)^(k-w) ∣ s-r := by
  by_cases heq : s-r=0
  · simp [heq]
  obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add r (s-r)
  rw [add_sub_cancel] at hc
  let b := f.derivative.eval r + c*(s-r)
  have hprod : (p:ℤ)^k ∣ (s-r)*b := by
    rw [show (s-r)*b = f.eval s-f.eval r by dsimp [b]; linarith only [hc]]
    exact dvd_sub hs hr
  have hnd : ¬ (p:ℤ)^(w+1) ∣ b := by
    intro hb
    apply hder
    have h := dvd_sub hb (dvd_mul_of_dvd_right hclose c)
    simpa [b] using h
  have hb : b≠0 := fun e => hnd (by rw [e]; exact dvd_zero _)
  have hval : padicValInt p b ≤ w := by
    by_contra! h
    exact hnd ((padicValInt_dvd_iff _ _).mpr (Or.inr h))
  have hle := ((padicValInt_dvd_iff _ _).mp hprod).resolve_left (mul_ne_zero heq hb)
  rw [padicValInt.mul heq hb] at hle
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos976.erdos_976.variants.tenenbaum.R1.H1.lean#L718-L761 (via LTS Wiki)
theorem count_fixed_prime (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hD : f.resultant f.derivative ≠ 0)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Nat.count (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ)) (p^k) ≤
      p^(2*padicValInt p (f.resultant f.derivative)+1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let w := padicValInt p (f.resultant f.derivative)
  change _ ≤ p^(2*w+1)
  by_cases hk : k≤2*w+1
  · exact (Nat.count_le _).trans (Nat.pow_le_pow_right hp.pos hk)
  let a := p^(w+1)
  let b := p^(k-w)
  let S := (range (p^k)).filter (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ))
  let key (r : ℕ) := (r%a, r/b)
  have hpa : 0<a := pow_pos hp.pos _
  have hpb : 0<b := pow_pos hp.pos _
  have hb : p^k = p^w*b := by dsimp [b]; rw [← pow_add]; congr 1; omega
  rw [Nat.count_eq_card_filter_range]
  change S.card ≤ _
  suffices S.card ≤ ((range a) ×ˢ (range (p^w))).card by
    simpa [a,Finset.card_product,← pow_add,show w+1+w=2*w+1 by omega] using this
  apply Finset.card_le_card_of_injOn key
  · intro r hr
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt r hpa), Finset.mem_range.mpr ?_⟩
    apply (Nat.div_lt_iff_lt_mul hpb).mpr
    rw [← hb]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  · intro r hr s hs he
    have hr' : (p:ℤ)^k ∣ f.eval (r:ℤ) := by simpa using (Finset.mem_filter.mp hr).2
    have hs' : (p:ℤ)^k ∣ f.eval (s:ℤ) := by simpa using (Finset.mem_filter.mp hs).2
    have hrem : r ≡ s [MOD a] := congrArg Prod.fst he
    have hquot : r/b = s/b := congrArg Prod.snd he
    have hcl : (p:ℤ)^(w+1) ∣ (s:ℤ)-r := by
      simpa [a] using (Int.natCast_modEq_iff.mpr hrem).dvd
    have hsep := root_separation f hr' hs'
      (derivative_not_dvd f hd hD (show w<k by omega) hr') hcl
    change (p:ℤ)^(k-w) ∣ (s:ℤ)-r at hsep
    have hfin : r ≡ s [MOD b] := by
      apply Int.natCast_modEq_iff.mp
      exact Int.modEq_of_dvd (by simpa only [b,Nat.cast_pow] using hsep)
    have e : r%b=s%b := hfin
    calc r = r%b+b*(r/b) := (Nat.mod_add_div _ _).symm
         _ = s := by rw [e,hquot,Nat.mod_add_div]

lemma reduce_value (f : Polynomial ℤ) (q x : ℕ) :
    (q : ℤ) ∣ f.eval (x:ℤ) ↔ (q : ℤ) ∣ f.eval ((x%q:ℕ):ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod q) (f.eval _) = 0 ↔ Int.castRingHom (ZMod q) (f.eval _) = 0
  have he := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.mod_modEq x q)
  rw [← eval₂_at_apply, ← eval₂_at_apply]
  simp only [Int.coe_castRingHom, Int.cast_natCast, he]

/-- At primes dividing the resultant with the derivative, use the fixed-prime bound and absorb
the cost into an integer depending only on f. At remaining primes, reduction modulo p is
injective on roots modulo p^k. -/
lemma roots_uniform (f : Polynomial ℤ) (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      ((range (p^k)).filter (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ))).card ≤ C := by
  let D := f.resultant f.derivative
  have hD : D ≠ 0 := resultant_nonzero f hf hd
  have hpos := Int.natAbs_pos.mpr hD
  obtain ⟨R,hR⟩ := root_system f (hf.isPrimitive hd)
  refine ⟨D.natAbs^3 + f.natDegree, fun p hp k hk => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases hbad : (p:ℤ) ∣ D
  · rw [← Nat.count_eq_card_filter_range]
    refine le_trans (count_fixed_prime f hd hD p hp k) (le_trans ?_ (Nat.le_add_right _ _))
    let w := padicValInt p D
    have h1 : p^w ≤ D.natAbs := by
      apply Nat.le_of_dvd hpos
      rw [← Int.natCast_dvd, Nat.cast_pow]
      exact (padicValInt_dvd_iff _ _).mpr (Or.inr le_rfl)
    have h2 : p ≤ D.natAbs := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hbad)
    change p^(2*w+1) ≤ D.natAbs^3
    rw [mul_comm 2, pow_succ, pow_mul, show D.natAbs^3 = (D.natAbs)^2 * D.natAbs by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2
  · obtain ⟨hcard,hmem⟩ := hR p hp
    refine le_trans ?_ (hcard.trans (Nat.le_add_left _ _))
    apply Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod p))
    · intro a ha
      have h1 : (p:ℤ)^k ∣ f.eval (a:ℤ) := by simpa using (mem_filter.mp ha).2
      have h2 : (p:ℤ) ∣ f.eval (a:ℤ) := dvd_trans (dvd_pow_self _ hk.ne') h1
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      change Int.castRingHom (ZMod p) (f.eval _) = 0 at h2
      rw [← eval₂_at_apply] at h2
      exact (hmem a).mpr (by simpa using h2)
    · intro a ha b hb he
      have ha' : (p:ℤ)^k ∣ f.eval (a:ℤ) := by simpa using (mem_filter.mp ha).2
      have hb' : (p:ℤ)^k ∣ f.eval (b:ℤ) := by simpa using (mem_filter.mp hb).2
      have hw : padicValInt p (f.resultant f.derivative) = 0 :=
        padicValInt.eq_zero_of_not_dvd hbad
      have hder := derivative_not_dvd f hd hD (p := p) (k := k) (by omega) ha'
      rw [hw] at hder
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
      have h0 : (p:ℤ)^(0+1) ∣ (b:ℤ)-a := by
        simpa using (Nat.modEq_iff_dvd.mp hmod)
      have ht := root_separation f ha' hb' hder h0
      have hm : a ≡ b [MOD p^k] := by
        rw [Nat.modEq_iff_dvd, Nat.cast_pow]
        exact ht
      exact Nat.ModEq.eq_of_lt_of_lt hm (mem_range.mp (mem_filter.mp ha).1)
        (mem_range.mp (mem_filter.mp hb).1)

lemma count_shift (f : Polynomial ℤ) (N q : ℕ) (hq : 0 < q) :
    ((range N).filter (fun x => (q:ℤ) ∣ f.eval ((N+x:ℕ):ℤ))).card ≤
      ((range q).filter (fun r : ℕ => (q:ℤ) ∣ f.eval (r:ℤ))).card * (N/q+1) := by
  rw [← card_range (N/q+1), ← card_product]
  refine Finset.card_le_card_of_injOn (fun x : ℕ => ((N+x)%q,x/q)) ?_ ?_
  · intro x hx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      (reduce_value _ _ _).mp hx2⟩, ?_⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hx1).le))
  · intro x hx y hy he
    have hm : x%q = y%q := Nat.ModEq.add_left_cancel' N
      (show N+x ≡ N+y [MOD q] from congrArg Prod.fst he)
    have hd : x/q = y/q := congrArg Prod.snd he
    calc
      x = x%q + q*(x/q) := (Nat.mod_add_div x q).symm
      _ = y := by rw [hm,hd,Nat.mod_add_div]

lemma val_levels (m p J : ℕ) (hm : m ≠ 0) (hp : p.Prime)
    (hJ : m.factorization p ≤ J) :
    (m.factorization p : ℝ) ≤
      (if p ∣ m then (1:ℝ) else 0) +
      ∑ j ∈ range J, if p^(j+2) ∣ m then (1:ℝ) else 0 := by
  let a := m.factorization p
  have hdiv : p ∣ m ↔ 1 ≤ a := by
    simpa using hp.pow_dvd_iff_le_factorization (k := 1) hm
  have hs : range (a-1) ⊆ (range J).filter (fun j => p^(j+2) ∣ m) := by
    intro j hj
    have h := mem_range.mp hj
    have ha : a ≤ J := hJ
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (hp.pow_dvd_iff_le_factorization hm).mpr (show j+2 ≤ a by omega)⟩
  rw [sum_boole]
  have hle := card_le_card hs
  rw [card_range] at hle
  by_cases hd : p ∣ m
  · rw [if_pos hd]
    norm_cast
    change a ≤ _
    omega
  · rw [if_neg hd, zero_add, Nat.cast_le]
    have ha : a < 1 := lt_of_not_ge (mt hdiv.mpr hd)
    change a ≤ _
    omega

/-- Count all levels from p squared onward, after separating the first occurrence of p. -/
lemma exponent_sum (f : Polynomial ℤ) (p N C J : ℕ) (hp : p.Prime)
    (hC : ∀ k : ℕ, 0 < k →
      ((range (p^k)).filter (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ))).card ≤ C)
    (hval : ∀ x ∈ range N, 0 < (f.eval ((N+x:ℕ):ℤ)).natAbs ∧
        (f.eval ((N+x:ℕ):ℤ)).natAbs.factorization p ≤ J) :
    (∑ x ∈ range N, ((f.eval ((N+x:ℕ):ℤ)).natAbs.factorization p : ℝ)) ≤
      (∑ x ∈ range N, if (p:ℤ) ∣ f.eval ((N+x:ℕ):ℤ) then (1:ℝ) else 0) +
      (C:ℝ) * ((N:ℝ) * (∑ j ∈ range J, 1 / (p:ℝ)^(j+2)) + J) := by
  have h0 := sum_le_sum (s := range N) (fun x hx =>
    val_levels _ p J (hval x hx).1.ne' hp (hval x hx).2)
  simp_rw [← Int.natCast_dvd] at h0
  rw [sum_add_distrib] at h0
  refine h0.trans (add_le_add_right ?_ _)
  rw [sum_comm, Finset.mul_sum, mul_add, Finset.mul_sum]
  conv_rhs =>
    rhs
    rw [mul_comm, ← nsmul_eq_mul, ← card_range J, ← sum_const]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [sum_boole]
  have hpj := pow_pos hp.pos (j+2)
  have h1 := count_shift f N (p^(j+2)) hpj
  have h2 := h1.trans (Nat.mul_le_mul_right _ (hC (j+2) (by omega)))
  apply le_trans (Nat.cast_le.mpr h2)
  have hm : ((N/p^(j+2):ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ)^(j+2) := by
    rw [le_div_iff₀ (by exact_mod_cast hpj)]
    exact_mod_cast Nat.div_mul_le_self N (p^(j+2))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← mul_div_assoc, mul_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hm (by positivity)) _

lemma geometric_sum_le (p J : ℕ) (hp : p.Prime) :
    (∑ k ∈ range J, 1 / (p:ℝ)^(k+2)) ≤ 2 / (p:ℝ)^2 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  suffices (∑ k ∈ range J, 1 / (p:ℝ)^(k+2)) + 2/(p:ℝ)^(J+2) ≤ 2 / (p:ℝ)^2 by
    exact (le_add_of_nonneg_right (by positivity)).trans this
  induction J with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc, show n+1+2 = n+2+1 by omega, pow_succ _ (n+2)]
    apply le_trans _ ih
    apply add_le_add_right
    field_simp
    linarith

lemma log_square_sum :
    ∃ A : ℝ, ∀ M : ℕ, (∑ p ∈ Nat.primesLE M, Real.log (p:ℝ) / (p:ℝ)^2) ≤ A := by
  let g := fun n : ℕ => (n:ℝ)^((1:ℝ)/2 - 2)
  have hg : Summable g := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨2 * ∑' n : ℕ, g n, fun M => ?_⟩
  have hle := hg.sum_le_tsum (Nat.primesLE M) (fun n _ => by unfold g; positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have hi := Real.log_le_rpow_div hp'.le (by norm_num : (0:ℝ) < 1/2)
  unfold g
  rw [Real.rpow_sub hp', Real.rpow_two, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma level_cost (p N d : ℕ) (hp : p.Prime) (hN : 0 < N) :
    (Nat.log p ((8*N)^(d+1)) : ℝ) * Real.log (p:ℝ) ≤
      ((d:ℝ)+1) * Real.log ((8*N:ℕ):ℝ) := by
  let J := Nat.log p ((8*N)^(d+1))
  have hp0 := hp.pos
  have h := Nat.pow_log_le_self p (show (8*N)^(d+1) ≠ 0 by positivity)
  have hi : (p:ℝ)^J ≤ ((8*N:ℕ):ℝ)^(d+1) := by exact_mod_cast h
  have he := Real.log_le_log (by positivity) hi
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at he
  exact he

lemma prime_card_log :
    ∀ᶠ M : ℕ in atTop, ((Nat.primesLE M).card : ℝ) * Real.log (M:ℝ) ≤
      (Real.log 4 + 1) * (M:ℝ) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one),
    eventually_gt_atTop (1:ℕ)] with M h hM
  rw [Nat.primesLE_card_eq_primeCounting]
  change ((⌊(M:ℝ)⌋₊.primeCounting : ℝ)) ≤ _ at h
  rw [Nat.floor_natCast] at h
  exact (le_div_iff₀ (Real.log_pos (by exact_mod_cast hM))).mp h

lemma high_one_prime (f : Polynomial ℤ) (C p N : ℕ) (hp : p.Prime) (hN : 0 < N)
    (hC : ∀ k : ℕ, 0 < k →
      ((range (p^k)).filter (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ))).card ≤ C)
    (hm : ∀ x ∈ range N, 0 < (f.eval ((N+x:ℕ):ℤ)).natAbs ∧
      (f.eval ((N+x:ℕ):ℤ)).natAbs ≤ (8*N)^(f.natDegree+1)) :
    (∑ x ∈ range N, ((f.eval ((N+x:ℕ):ℤ)).natAbs.factorization p : ℝ)) *
       Real.log (p:ℝ) ≤
      (∑ x ∈ range N, if (p:ℤ) ∣ f.eval ((N+x:ℕ):ℤ) then (1:ℝ) else 0) *
        Real.log (p:ℝ) +
      (C:ℝ) * (2 * (N:ℝ) * (Real.log (p:ℝ) / (p:ℝ)^2) +
        ((f.natDegree:ℝ)+1) * Real.log ((8*N:ℕ):ℝ)) := by
  let J := Nat.log p ((8*N)^(f.natDegree+1))
  have h0 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hval : ∀ x ∈ range N, 0 < (f.eval ((N+x:ℕ):ℤ)).natAbs ∧
      (f.eval ((N+x:ℕ):ℤ)).natAbs.factorization p ≤ J := by
    intro x hx
    obtain ⟨hpos,hupper⟩ := hm x hx
    refine ⟨hpos, Nat.le_log_of_pow_le hp.one_lt ?_⟩
    apply le_trans _ hupper
    exact Nat.le_of_dvd hpos ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl)
  have hi := mul_le_mul_of_nonneg_right (exponent_sum f p N C J hp hC hval) h0
  rw [add_mul, mul_assoc (C:ℝ), add_mul] at hi
  apply hi.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ?_ (level_cost p N f.natDegree hp hN)
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geometric_sum_le p J hp) (Nat.cast_nonneg (α:=ℝ) N)) h0
  apply hg.trans
  exact le_of_eq (by ring)

/-- The geometric tail costs O_f(N) after summation. The additive error per prime and level also
costs O_f(N) by the prime counting estimate. -/
lemma small_mass_general (f : Polynomial ℤ) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ E : ℝ, ∀ᶠ N : ℕ in atTop,
      (∑ x ∈ range N, ∑ p ∈ Nat.primesLE (8*N),
        ((f.eval ((N+x:ℕ):ℤ)).natAbs.factorization p : ℝ) * Real.log (p:ℝ)) ≤
        (N:ℝ) * (Real.log (N:ℝ) + E) := by
  obtain ⟨A,hA⟩ := log_square_sum
  obtain ⟨C,hC⟩ := roots_uniform f hf (by omega)
  obtain ⟨D,hD⟩ := first_mass_general f hf (by omega)
  obtain ⟨_,hl⟩ := lower_growth f hf
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp hl
  obtain ⟨n1,hn1⟩ := eventually_atTop.mp prime_card_log
  refine ⟨D + (C:ℝ) * (2*A + ((f.natDegree:ℝ)+1) * (Real.log 4 + 1) * 8), ?_⟩
  filter_upwards [value_upper f, eventually_ge_atTop n0, eventually_ge_atTop n1,
    eventually_gt_atTop (0:ℕ)] with N hu h0 h1 hN
  have hm : ∀ x ∈ range N, 0 < (f.eval ((N+x:ℕ):ℤ)).natAbs ∧
      (f.eval ((N+x:ℕ):ℤ)).natAbs ≤ (8*N)^(f.natDegree+1) :=
    fun x hx => ⟨(hn0 (N+x) (by omega)).1, hu x hx⟩
  let S := Nat.primesLE (8*N)
  have hi := sum_le_sum (s := S) (fun p hp =>
    high_one_prime f C p N (Nat.mem_primesLE.mp hp).2 hN
      (hC p (Nat.mem_primesLE.mp hp).2) hm)
  rw [sum_comm]
  simp_rw [← Finset.sum_mul]
  apply le_trans hi
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum,
    sum_const, nsmul_eq_mul]
  have hθ := hn1 (8*N) (by omega)
  have hh : (S.card:ℝ) *
      (((f.natDegree:ℝ)+1) * Real.log ((8*N:ℕ):ℝ)) ≤
      ((f.natDegree:ℝ)+1) * ((Real.log 4+1) * (8*(N:ℝ))) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [S] using hθ
  apply le_trans (add_le_add (hD N hN)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hA (8*N)) (by positivity : (0:ℝ) ≤ 2*N)) hh)
      (by positivity : (0:ℝ) ≤ C)))
  exact le_of_eq (by ring)

/-- Unconditional estimate for the sum of logarithms of prime factors above 8N counted with
multiplicity on the interval from N through 2N minus one. -/
lemma large_mass_general (f : Polynomial ℤ) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ E : ℝ, ∀ᶠ N : ℕ in atTop,
      (N:ℝ) * (((f.natDegree:ℝ)-1) * Real.log (N:ℝ) - E) ≤
        ∑ x ∈ range N, ∑ p ∈ (f.eval ((N+x:ℕ):ℤ)).natAbs.primeFactors
          with 8*N < p, ((f.eval ((N+x:ℕ):ℤ)).natAbs.factorization p : ℝ) *
            Real.log (p:ℝ) := by
  obtain ⟨C,hC⟩ := lower_growth f hf
  obtain ⟨n,hn⟩ := eventually_atTop.mp hC
  obtain ⟨D,hD⟩ := small_mass_general f hf hd
  refine ⟨C+D, ?_⟩
  filter_upwards [hD, eventually_ge_atTop n, eventually_gt_atTop (0:ℕ)]
    with N hE hn0 hN
  let m := fun x : ℕ => (f.eval ((N+x:ℕ):ℤ)).natAbs
  have ht (x : ℕ) : (f.natDegree:ℝ) * Real.log (N:ℝ) - C ≤
      (∑ p ∈ Nat.primesLE (8*N), ((m x).factorization p:ℝ) * Real.log (p:ℝ)) +
      (∑ p ∈ (m x).primeFactors with 8*N < p,
          ((m x).factorization p:ℝ) * Real.log (p:ℝ)) := by
    obtain ⟨hm,hlo⟩ := hn (N+x) (by omega)
    have hu : (f.natDegree:ℝ) * Real.log (N:ℝ) - C ≤ Real.log (m x:ℝ) :=
      le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_add_right N x))
        (by positivity : (0:ℝ) ≤ f.natDegree)) le_rfl) hlo
    apply hu.trans
    rw [real_log_eq_sum_factorization (show 0 < m x from hm)]
    rw [← sum_filter_add_sum_filter_not _ (fun p : ℕ => 8*N < p)]
    rw [add_comm]
    apply add_le_add_left
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hm',hle⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨le_of_not_gt hle, Nat.prime_of_mem_primeFactors hm'⟩
    · intro p hp _
      have hpp := (Nat.mem_primesLE.mp hp).2
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
  have h := sum_le_sum (s := range N) (fun x _ => ht x)
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at h
  unfold m at h
  linarith only [h,hE]

lemma convert_large (f : Polynomial ℤ) (hd : 0 < f.natDegree)
    (h : ∀ A : ℕ, ∃ N : ℕ, A < N ∧ ∃ x ∈ range N,
      ∃ p ∈ (f.eval ((N+x:ℕ):ℤ)).natAbs.primeFactors,
        8*N < p ∧ (8*N)^f.natDegree < p^2) :
    {p : ℕ | p.Prime ∧ ∃ x : ℕ, 0 < x ∧ (p : ℤ) ∣ f.eval (x : ℤ) ∧
      (x : ℝ) < (1/4:ℝ) * (p : ℝ) ^ ((2 : ℝ) / f.natDegree)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨N,hN,x,hx,p,hp,hpN,hbig⟩ := h a
  obtain ⟨hpr,hdv,_⟩ := Nat.mem_primeFactors.mp hp
  have hx' := mem_range.mp hx
  refine ⟨p,⟨hpr, N+x, by omega, Int.natCast_dvd.mpr hdv, root_scale hd ?_⟩,by omega⟩
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) hbig

/-- In degree two the entire lower bound lies above the desired cutoff. -/
lemma quadratics (f : Polynomial ℤ) (hf : Irreducible f) (hd : f.natDegree = 2) :
    {p : ℕ | p.Prime ∧ ∃ x : ℕ, 0 < x ∧ (p : ℤ) ∣ f.eval (x : ℤ) ∧
      (x : ℝ) < (1/4:ℝ) * (p : ℝ) ^ ((2 : ℝ) / f.natDegree)}.Infinite := by
  obtain ⟨E,hE⟩ := large_mass_general f hf hd.ge
  apply convert_large f (by omega)
  intro A
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,h1,h2,h3⟩ := (hE.and
    ((eventually_gt_atTop A).and (hlog.eventually (eventually_gt_atTop E)))).exists
  change E < Real.log (N:ℝ) at h3
  refine ⟨N,h2,?_⟩
  have hN : 0 < N := by omega
  have hl : 0 < (N:ℝ) * (((f.natDegree:ℝ)-1) * Real.log (N:ℝ) - E) := by
    rw [hd]
    norm_num
    exact mul_pos (by positivity) (sub_pos.mpr h3)
  by_contra! hh
  apply (not_lt_of_ge _ (hl.trans_le h1))
  apply sum_nonpos
  intro x hx
  apply sum_nonpos
  intro p hp
  obtain ⟨hp',hlt⟩ := mem_filter.mp hp
  have hle := hh x hx p hp' hlt
  rw [hd] at hle
  exact False.elim ((not_lt_of_ge hle) (Nat.pow_lt_pow_left hlt (by decide)))

/-- In the absence of a qualifying large prime, bound all repetitions at an exceptional input by
the logarithm of the entire value. -/
lemma split_large_primes (N m d : ℕ) (hm : 0 < m)
    (hub : m ≤ (8*N)^(d+1))
    (hno : ∀ p ∈ m.primeFactors, 8*N < p → p^2 ≤ (8*N)^d) :
    (∑ p ∈ m.primeFactors with 8*N < p,
        (m.factorization p : ℝ) * Real.log (p:ℝ)) ≤
      (∑ p ∈ m.primeFactors with 8*N < p ∧ p^2 ≤ (8*N)^d, Real.log (p:ℝ)) +
      (if ∃ p ∈ m.primeFactors, 8*N < p ∧ p^2 ∣ m then
        ((d:ℝ)+1) * Real.log ((8*N:ℕ):ℝ) else 0) := by
  split
  next h =>
    apply le_add_of_nonneg_of_le
    · apply sum_nonneg
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      exact Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    · apply le_trans (partial_mass_le _ m hm)
      have h := Real.log_le_log (by exact_mod_cast hm : (0:ℝ) < m)
        (show (m:ℝ) ≤ ((8*N:ℕ):ℝ)^(d+1) by exact_mod_cast hub)
      rwa [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  next h =>
    rw [add_zero]
    have hs : (m.primeFactors.filter (fun p => 8*N < p ∧ p^2 ≤ (8*N)^d)) =
        m.primeFactors.filter (fun p => 8*N < p) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,hno p a.1 a.2⟩⟩
    rw [hs]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',hlt⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have hpos := (hpr.pow_dvd_iff_le_factorization (k:=1) hm.ne').mp (by
      rw [pow_one]; exact (Nat.mem_primeFactors.mp hp').2.1)
    have hnot : ¬ 2 ≤ m.factorization p := by
      intro h2
      exact h ⟨p,hp',hlt,(hpr.pow_dvd_iff_le_factorization hm.ne').mpr h2⟩
    rw [show m.factorization p = 1 by omega, Nat.cast_one, one_mul]

lemma rare_cost (h1 : H1) (f : Polynomial ℤ) (hf : Irreducible f)
    (hd : 3 ≤ f.natDegree) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ x ∈ range N, if ∃ p ∈ (f.eval ((N+x:ℕ):ℤ)).natAbs.primeFactors,
          8*N < p ∧ p^2 ∣ (f.eval ((N+x:ℕ):ℤ)).natAbs then
        ((f.natDegree:ℝ)+1) * Real.log ((8*N:ℕ):ℝ) else 0) ≤
      (N:ℝ) * ((δ/2) * Real.log (N:ℝ)) := by
  let d := (f.natDegree:ℝ)+1
  have hd0 : 0 < d := by unfold d; positivity
  let ε := δ / (4*d)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [h1 f hf hd ε hε, eventually_ge_atTop (8:ℕ)] with N hN hn
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hN0 : 1 ≤ ((8*N:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 8*N by omega)
  have hL : Real.log ((8*N:ℕ):ℝ) ≤ 2 * Real.log (N:ℝ) := by
    have h8 : 8*N ≤ N^2 := by rw [sq];exact Nat.mul_le_mul_right _ hn
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hN0)
      (show ((8*N:ℕ):ℝ) ≤ (N:ℝ)^2 by exact_mod_cast h8)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  refine le_trans (mul_le_mul hN (mul_le_mul_of_nonneg_left hL hd0.le)
    (mul_nonneg hd0.le (Real.log_nonneg hN0)) (by positivity)) ?_
  unfold ε
  exact le_of_eq (by field_simp; ring)

lemma higher_degree (h1 : H1) (h2 : H2) (f : Polynomial ℤ) (hf : Irreducible f)
    (hd : 3 ≤ f.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ x : ℕ, 0 < x ∧ (p : ℤ) ∣ f.eval (x : ℤ) ∧
      (x : ℝ) < (1/4:ℝ) * (p : ℝ) ^ ((2 : ℝ) / f.natDegree)}.Infinite := by
  obtain ⟨δ,hδ,hmid⟩ := h2 f hf hd
  obtain ⟨E,hE⟩ := large_mass_general f hf (by omega)
  obtain ⟨_,hlo⟩ := lower_growth f hf
  obtain ⟨k,hk⟩ := eventually_atTop.mp hlo
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (hE.and ((rare_cost h1 f hf hd δ hδ).and
      ((value_upper f).and (hl.eventually (eventually_gt_atTop (E / (δ/2)))))))
  apply convert_large f (by omega)
  intro A
  obtain ⟨N,hN,hmed⟩ := hmid (A+K+k)
  obtain ⟨hlarge,hrare,hu,hlog⟩ := hK N (by omega)
  change E / (δ/2) < Real.log (N:ℝ) at hlog
  have hgap := (div_lt_iff₀ (by positivity : (0:ℝ) < δ/2)).mp hlog
  refine ⟨N,by omega,?_⟩
  by_contra! hno
  have hsum := sum_le_sum (s := range N) (fun x hx =>
    split_large_primes N (f.eval ((N+x:ℕ):ℤ)).natAbs f.natDegree
      (hk (N+x) (by omega)).1 (hu x hx) (hno x hx))
  rw [sum_add_distrib] at hsum
  have hle := (hlarge.trans hsum).trans (add_le_add hmed hrare)
  have hn0 : 0 < N := by omega
  have hstrict := mul_lt_mul_of_pos_left hgap (by positivity : (0:ℝ) < N)
  linarith only [hle,hstrict]

theorem main : H1 → H2 → type_of% @OMA.S_mo_285137.main := by
  intro h1 h2 f hf hd
  refine ⟨1/4, by norm_num, by norm_num, ?_⟩
  by_cases h : f.natDegree = 1
  · exact linear_case f h
  by_cases h' : f.natDegree = 2
  · exact quadratics f hf h'
  exact higher_degree h1 h2 f hf (by omega)

end OMA.R_mo_285137_R1
