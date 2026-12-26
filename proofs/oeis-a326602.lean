import OMAStatements.S_oeis_a326602

-- Credit: @Volkopat
-- Credit: @Pascallisch
-- Credit: @matteson
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A326602
-- Source: https://github.com/vexpaer/oeis-a326602

/- Replace 2n in both exponents by qn, with q positive. The odd coefficients
   occur exactly in degrees q times a square. For even q the coefficients in
   odd degrees vanish over the integers, before reducing modulo two. -/

open PowerSeries Finset

namespace OMA.Hanna
private def degree (q a b c : ℕ) := q * (a+b) * (a+c) + b + c

private def term (q m a b c : ℕ) : ℤ :=
  if degree q a b c = m then
    (-1 : ℤ)^c * ((a+b+c).choose a * (b+c).choose b : ℕ)
  else 0

private lemma negative_binomial (d n : ℕ) (hd : 0 < d) (U : PowerSeries ℤ)
    (hu : U * (1 + X ^ d) = 1) :
    U ^ (n + 1) = subst (-(X ^ d)) (mk fun c => ((n+c).choose n : ℤ)) := by
  have hg : HasSubst (-(X ^ d) : PowerSeries ℤ) := .of_constantCoeff_zero'
    (by simp [Nat.ne_of_gt hd])
  have he := congrArg (substAlgHom (R := ℤ) hg) (mk_add_choose_mul_one_sub_pow_eq_one ℤ n)
  rw [map_mul, map_pow, map_sub, map_one, substAlgHom_X, sub_neg_eq_add, coe_substAlgHom] at he
  exact left_inv_eq_right_inv (by rw [← mul_pow, hu, one_pow]) ((mul_comm _ _).trans he)

private lemma shift (d e m : ℕ) (hd : 0 < d) (G : PowerSeries ℤ) :
    coeff m (X ^ e * subst (-(X ^ d) : PowerSeries ℤ) G) =
      ∑ c ∈ range (m+1), if e + d*c = m then (-1 : ℤ)^c * coeff c G else 0 := by
  have hg : HasSubst (-(X ^ d) : PowerSeries ℤ) := .of_constantCoeff_zero'
    (by simp [Nat.ne_of_gt hd])
  have hc (c i : ℕ) : coeff i ((-(X ^ d) : PowerSeries ℤ)^c) =
      if i = d*c then (-1 : ℤ)^c else 0 := by
    rw [neg_pow, ← pow_mul, ← map_one C, ← map_neg, ← map_pow, coeff_C_mul, coeff_X_pow]
    split <;> simp
  rw [coeff_X_pow_mul']
  split
  · rw [coeff_subst' hg, finsum_eq_sum_of_support_subset (s := range (m+1))]
    · refine sum_congr rfl fun c _ => ?_
      simp only [smul_eq_mul, hc, show m - e = d*c ↔ e + d*c = m by omega]
      split <;> simp [mul_comm]
    · intro c h
      change coeff c G • coeff (m-e) ((-(X ^ d) : PowerSeries ℤ)^c) ≠ 0 at h
      rw [hc] at h
      by_contra ht
      have hm := Nat.le_mul_of_pos_left c hd
      rw [mem_coe, mem_range] at ht
      exact h (by rw [if_neg (by omega), smul_zero])
  · exact (sum_eq_zero fun c _ => if_neg (by omega)).symm

private lemma row (q m n : ℕ) (U : PowerSeries ℤ)
    (hu : U * (1 + X ^ (q*n+1)) = 1) :
    coeff m ((X ^ (q*n) + X) ^ n * U ^ (n+1)) =
      ∑ a ∈ range (n+1), ∑ c ∈ range (m+1), term q m a (n-a) c := by
  rw [negative_binomial _ _ (by omega) U hu, add_pow, sum_mul, map_sum]
  refine sum_congr rfl fun a ha => ?_
  have hn := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [← pow_mul, ← pow_add, mul_comm _ (↑(n.choose a) : PowerSeries ℤ),
    ← map_natCast C, mul_assoc, coeff_C_mul, shift _ _ _ (by omega), mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have he : degree q a (n-a) c = q*n*a + (n-a) + (q*n+1)*c := by
    rw [degree, Nat.add_sub_of_le hn]
    ring
  have hc := Nat.choose_mul (n := n+c) (k := n) (s := a) hn
  rw [show n+c-a=n-a+c by omega] at hc
  unfold term
  rw [he, Nat.add_sub_of_le hn, coeff_mk]
  split <;> simp only [mul_zero, Nat.cast_mul]
  rw [mul_left_comm, ← Nat.cast_mul, Nat.mul_comm (n.choose a), hc, Nat.cast_mul]

private lemma regroup (m : ℕ) (f : ℕ → ℕ → ℤ) (h : ∀ a b, m < a + b → f a b = 0) :
    (∑ n ∈ range (m+1), ∑ a ∈ range (n+1), f a (n-a)) =
      ∑ a ∈ range (m+1), ∑ b ∈ range (m+1), f a b := by
  rw [sum_sigma', ← sum_product']
  refine sum_bij_ne_zero (fun p _ _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨n,a⟩ hn _
    simp only [mem_sigma, mem_product, mem_range] at *
    omega
  · rintro ⟨n,a⟩ hn _ ⟨k,b⟩ hk _ he
    simp only [mem_sigma, mem_range, Prod.mk.injEq] at *
    exact Sigma.ext (show n = k by omega) (heq_of_eq he.1)
  · rintro ⟨a,b⟩ hab hg
    have hu : a+b ≤ m := le_of_not_gt fun hm => hg (h a b hm)
    refine ⟨⟨a+b,a⟩, ?_, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      omega
    · simpa using hg
    · simp

private noncomputable def total (q m : ℕ) (U : ℕ → PowerSeries ℤ) : ℤ :=
  ∑ n ∈ range (m+1), coeff m ((X ^ (q*n) + X) ^ n * U n ^ (n+1))

private lemma expand_total (q m : ℕ) (hq : 0 < q) (U : ℕ → PowerSeries ℤ)
    (hu : ∀ n, U n * (1 + X ^ (q*n+1)) = 1) :
    total q m U = ∑ a ∈ range (m+1), ∑ b ∈ range (m+1), ∑ c ∈ range (m+1), term q m a b c := by
  unfold total
  simp_rw [fun n => row q m n (U n) (hu n)]
  refine regroup m (fun a b => ∑ c ∈ range (m+1), term q m a b c) ?_
  intro a b h
  refine sum_eq_zero fun c _ => if_neg ?_
  unfold degree
  by_cases he : a = 0
  · omega
  have h1 := Nat.le_mul_of_pos_left (a+b) hq
  have h2 := Nat.le_mul_of_pos_right (q * (a+b)) (show 0 < a+c by omega)
  omega

private lemma swap_sum {R : Type*} [AddCommGroup R] (m : ℕ) (u : ℕ → ℕ → R)
    (h : ∀ b c, u b c + u c b = 0) (hd : ∀ b, 0 < b → u b b = 0) :
    (∑ b ∈ range (m+1), ∑ c ∈ range (m+1), u b c) = u 0 0 := by
  rw [← sum_product', ← add_sum_erase _ _ (show (0,0) ∈ range (m+1) ×ˢ range (m+1) by simp)]
  suffices he : ∑ p ∈ (range (m+1) ×ˢ range (m+1)).erase (0,0), u p.1 p.2 = 0 by
    rw [he, add_zero]
  refine sum_involution (fun p _ => p.swap) (fun p _ => h p.1 p.2) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b,c⟩ hm hu he
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    have hh : 0 < b := by
      have := (mem_erase.mp hm).1
      simp only [ne_eq, Prod.mk.injEq] at this
      omega
    exact hu (by simpa [he.1] using hd b hh)
  · rintro ⟨b,c⟩ h
    simpa [mem_erase, and_comm] using h

private lemma swap_term (q m a b c : ℕ) :
    term q m a c b =
      if degree q a b c = m then
        (-1 : ℤ)^b * ((a+b+c).choose a * (b+c).choose b : ℕ)
      else 0 := by
  have e : degree q a c b = degree q a b c := by unfold degree; ring
  rw [term, e, show a+c+b = a+b+c by omega, add_comm c b, Nat.choose_symm_add]

private theorem odd_degree {q m : ℕ} (hq : 0 < q) (he : Even q) (hm : Odd m)
    (U : ℕ → PowerSeries ℤ) (hu : ∀ n, U n * (1 + X ^ (q*n+1)) = 1) :
    total q m U = 0 := by
  rw [expand_total q m hq U hu]
  refine sum_eq_zero fun a _ => ?_
  have hp (b c : ℕ) (h : degree q a b c = m) : (b+c) % 2 = 1 := by
    have hv := (he.mul_right (a+b)).mul_right (a+c)
    rw [Nat.even_iff] at hv
    rw [Nat.odd_iff] at hm
    unfold degree at h
    omega
  have hd (b : ℕ) : term q m a b b = 0 :=
    if_neg (fun h => by have := hp b b h; omega)
  rw [swap_sum m (term q m a) _ (fun b _ => hd b), hd]
  intro b c
  rw [swap_term q m a b c, term]
  split
  · rename_i h
    have := hp b c h
    simp only [← add_mul, neg_one_pow_eq_ite, Nat.even_iff]
    split_ifs <;> omega
  · simp

private lemma parity_row (q m a : ℕ) :
    (∑ b ∈ range (m+1), ∑ c ∈ range (m+1), (term q m a b c : ZMod 2)) =
      if q*a*a = m then 1 else 0 := by
  have he (b c : ℕ) : (term q m a b c : ZMod 2) + term q m a c b = 0 := by
    rw [swap_term q m a b c, term]
    split <;> simp [show (-1 : ZMod 2) = 1 by decide, ← two_mul, show (2 : ZMod 2) = 0 by decide]
  have hd (b : ℕ) (hb : 0 < b) : (term q m a b b : ZMod 2) = 0 := by
    have hz : (((b+b).choose b : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← two_mul]
      exact Nat.two_dvd_centralBinom_of_one_le hb
    unfold term
    split <;> simp [hz]
  rw [swap_sum m (fun b c => (term q m a b c : ZMod 2)) he hd]
  simp [term, degree]

private theorem classification {q : ℕ} (hq : 0 < q) (U : ℕ → PowerSeries ℤ)
    (hu : ∀ n, U n * (1 + X ^ (q*n+1)) = 1) (m : ℕ) :
    (Odd (total q m U) ↔ ∃ x : ℕ, m = q * (x*x)) ∧
    (Even q → Odd m → total q m U = 0) := by
  refine ⟨?_, fun he hm => odd_degree hq he hm U hu⟩
  have hc : Odd (total q m U) ↔ (total q m U : ZMod 2) = 1 := by
    rw [← Int.cast_one (R := ZMod 2), ZMod.intCast_eq_intCast_iff', Int.odd_iff]
    norm_num
  rw [hc, expand_total q m hq U hu]
  simp only [Int.cast_sum, parity_row, mul_assoc]
  constructor
  · intro h
    by_contra hh
    have hz (a : ℕ) : q * (a*a) ≠ m := fun e => hh ⟨a, e.symm⟩
    simp [hz] at h
  · rintro ⟨x,rfl⟩
    have hx : x ∈ range (q * (x*x) + 1) :=
      mem_range.mpr (by nlinarith [Nat.le_mul_of_pos_left (x*x) hq])
    rw [sum_eq_single_of_mem x hx]
    · simp
    intro b _ hn
    exact if_neg (fun h => hn (by have := Nat.eq_of_mul_eq_mul_left hq h; nlinarith))

end OMA.Hanna

open OMA.Hanna in
theorem OMA.solution : type_of% @OMA.S_oeis_a326602.main := by
  intro a U hu ha k
  rw [ha k]
  change Odd (total 2 (2*k) U) ↔ IsSquare k
  rw [(classification (by decide : 0 < 2) U hu _).1]
  simp [IsSquare]
