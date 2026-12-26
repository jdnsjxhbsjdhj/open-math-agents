import OMAStatements.S_mo_457926

open OMA.S_mo_457926 Polynomial Finset

namespace P457926

variable {K : Type} [Field K] {m n : ℕ}

lemma erase_prod {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → K) :
    ∏ b ∈ univ.erase a, f b = ∏ b, if b = a then 1 else f b := by
  rw [prod_ite, prod_const_one, one_mul, filter_ne']

lemma lin_prod {α : Type*} [DecidableEq α] (a b : α → K) (s : Finset α) :
    (∏ i ∈ s, (C (a i) * X + C (b i))).natDegree ≤ s.card ∧
    (∏ i ∈ s, (C (a i) * X + C (b i))).coeff s.card = ∏ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have d1 : (C (a x) * X + C (b x)).natDegree ≤ 1 := natDegree_linear_le
    rw [prod_insert hx, prod_insert hx, card_insert_of_notMem hx, add_comm s.card 1]
    refine ⟨natDegree_mul_le.trans (add_le_add d1 ih.1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le d1 ih.1, ih.2, coeff_add, coeff_C_mul_X, coeff_C]
    simp

noncomputable def node (p : Fin m → K) (r : Fin n → K) : Option (Fin m ⊕ Fin n) → K
  | none => 0
  | some (.inl i) => (p i)⁻¹
  | some (.inr k) => r k

noncomputable def D (p : Fin m → K) (r : Fin n → K) (z : Option (Fin m ⊕ Fin n)) : K :=
  ∏ w ∈ univ.erase z, (node p r z - node p r w)

noncomputable def P (y : K) (p : Fin m → K) (r : Fin n → K) : K[X] :=
  (∏ i, (C (p i) * X + C y)) * ∏ k, (C y * X + C (r k))

lemma eval_P (y x : K) (p : Fin m → K) (r : Fin n → K) :
    (P y p r).eval x = (∏ i, (p i * x + y)) * ∏ k, (y * x + r k) := by
  simp [P, eval_prod]

lemma interp (y : K) (p : Fin m → K) (r : Fin n → K) (hinj : Function.Injective (node p r)) :
    (∏ i, p i) * y ^ n = ∑ z, (P y p r).eval (node p r z) / D p r z := by
  have A := lin_prod p (fun _ => y) univ
  have B := lin_prod (fun _ => y) r univ
  rw [card_univ, Fintype.card_fin] at A B
  have dA' := A.1
  have dB' := B.1
  have cA := A.2
  have cB : (∏ k, (C y * X + C (r k))).coeff n = y ^ n := by
    rw [B.2, prod_const, card_univ, Fintype.card_fin]
  have card : (univ : Finset (Option (Fin m ⊕ Fin n))).card = m + n + 1 := by simp
  have deg : (P y p r).degree < (univ : Finset (Option (Fin m ⊕ Fin n))).card := by
    rw [card]
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have : (P y p r).natDegree ≤ m + n := natDegree_mul_le.trans (add_le_add dA' dB')
    exact_mod_cast Nat.lt_succ_of_le this
  have := Lagrange.coeff_eq_sum (s := univ) (v := node p r) hinj.injOn deg
  rw [card, Nat.add_sub_cancel] at this
  unfold D
  rw [← this, P, coeff_mul_add_eq_of_natDegree_le dA' dB', cA, cB]

lemma main_flop (y : K) (p : Fin m → K) (r : Fin n → K) (hp : ∀ i, p i ≠ 0)
    (ip : Function.Injective p) (hr : ∀ k, r k ≠ 0) (ir : Function.Injective r)
    (hpr : ∀ i k, p i * r k ≠ 1) :
    (1 + y) * flopGenus y p r = (-y) ^ n - (-y) ^ m := by
  have pr' : ∀ i k, (p i)⁻¹ ≠ r k := by
    intro i k e
    apply hpr i k
    rw [← e, mul_inv_cancel₀ (hp i)]
  have hinj : Function.Injective (node p r) := by
    rintro (_ | (a | a)) (_ | (b | b)) e <;> simp only [node] at e
    · rfl
    · exact absurd e.symm (inv_ne_zero (hp b))
    · exact absurd e.symm (hr b)
    · exact absurd e (inv_ne_zero (hp a))
    · rw [ip (inv_injective e)]
    · exact absurd e (pr' a b)
    · exact absurd e (hr a)
    · exact absurd e.symm (pr' b a)
    · rw [ir e]
  set c : K := (-1) ^ n * ∏ i, p i with hc
  have c0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (prod_ne_zero_iff.2 fun i _ => hp i)
  have total : ∑ z, (P y p r).eval (node p r z) / (c * D p r z) = (-y) ^ n := by
    have : ∀ z, (P y p r).eval (node p r z) / (c * D p r z) =
        ((P y p r).eval (node p r z) / D p r z) / c := fun z => by
      rw [div_div, mul_comm]
    simp only [this]
    rw [← sum_div, ← interp y p r hinj, div_eq_iff c0, hc, neg_pow y n]
    have : ((-1 : K) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_pow]; simp
    linear_combination (-(y ^ n * ∏ i, p i)) * this
  have Dsplit : ∀ z, D p r z =
      (if none = z then 1 else node p r z - node p r none) *
      ((∏ i, if some (.inl i) = z then 1 else node p r z - node p r (some (.inl i))) *
       (∏ k, if some (.inr k) = z then 1 else node p r z - node p r (some (.inr k)))) := by
    intro z
    unfold D
    rw [erase_prod, Fintype.prod_option, Fintype.prod_sum_type]
  have r0 : (P y p r).eval (node p r none) / (c * D p r none) = (-y) ^ m := by
    have e1 : c * D p r none = (-1) ^ m * ∏ k, r k := by
      rw [Dsplit]
      simp only [node, reduceCtorEq, if_true, if_false, one_mul, zero_sub]
      rw [prod_neg, prod_neg, prod_inv_distrib, hc]
      have pn : ∏ i, p i ≠ 0 := prod_ne_zero_iff.2 fun i _ => hp i
      have : ((-1 : K) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      simp only [card_univ, Fintype.card_fin]
      field_simp
      linear_combination (∏ k, r k) * this
    rw [e1, eval_P]
    simp only [node, mul_zero, zero_add, prod_const, card_univ, Fintype.card_fin]
    have R0 : ∏ k, r k ≠ 0 := prod_ne_zero_iff.2 fun k _ => hr k
    have s : ((-1 : K) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) R0), neg_pow y m]
    linear_combination (-(y ^ m * ∏ k, r k)) * s
  have rA : ∀ i, (P y p r).eval (node p r (some (.inl i))) / (c * D p r (some (.inl i))) =
      (1 + y) * ((∏ j ∈ univ.erase i, h y (p j / p i)) * ∏ k, h y (r k * p i)) := by
    intro i
    have e1 : c * D p r (some (.inl i)) =
        (∏ j ∈ univ.erase i, (p j / p i - 1)) * ∏ k, (r k - (p i)⁻¹) := by
      rw [Dsplit]
      simp only [node, reduceCtorEq, if_false, Option.some.injEq, Sum.inl.injEq, sub_zero]
      rw [← erase_prod i (fun j => (p i)⁻¹ - (p j)⁻¹), hc,
        ← mul_prod_erase univ p (mem_univ i)]
      have a : ∏ j ∈ univ.erase i, (p j / p i - 1) =
          (∏ j ∈ univ.erase i, p j) * ∏ j ∈ univ.erase i, ((p i)⁻¹ - (p j)⁻¹) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun j _ => ?_
        have := hp i; have := hp j
        field_simp
      have b : ∏ k, (r k - (p i)⁻¹) = (-1) ^ n * ∏ k, ((p i)⁻¹ - r k) := by
        have : ∏ k, (r k - (p i)⁻¹) = ∏ k, -((p i)⁻¹ - r k) :=
          prod_congr rfl fun k _ => (neg_sub _ _).symm
        rw [this, prod_neg, card_univ, Fintype.card_fin]
      rw [a, b]
      have := hp i
      field_simp
    have e2 : (P y p r).eval (node p r (some (.inl i))) =
        (1 + y) * (∏ j ∈ univ.erase i, (p j / p i + y)) * ∏ k, (r k + y / p i) := by
      rw [eval_P]
      simp only [node]
      rw [← mul_prod_erase univ (fun j => p j * (p i)⁻¹ + y) (mem_univ i),
        mul_inv_cancel₀ (hp i)]
      simp only [div_eq_mul_inv]
      congr 1
      exact prod_congr rfl fun k _ => add_comm _ _
    have e3 : ∏ k, h y (r k * p i) = (∏ k, (r k + y / p i)) / ∏ k, (r k - (p i)⁻¹) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun k _ => ?_
      have hi := hp i
      have d1 : r k * p i - 1 ≠ 0 := sub_ne_zero.2 (by rw [mul_comm]; exact hpr i k)
      have d2 : r k - (p i)⁻¹ ≠ 0 := sub_ne_zero.2 (pr' i k).symm
      unfold h
      rw [div_eq_div_iff d1 d2]
      field_simp
    have e4 : ∏ j ∈ univ.erase i, h y (p j / p i) =
        (∏ j ∈ univ.erase i, (p j / p i + y)) / ∏ j ∈ univ.erase i, (p j / p i - 1) := by
      rw [← prod_div_distrib]; rfl
    rw [e1, e2, e3, e4, div_mul_div_comm, ← mul_div_assoc, mul_assoc]
  have rB : ∀ k, (P y p r).eval (node p r (some (.inr k))) / (c * D p r (some (.inr k))) =
      -((1 + y) * ((∏ l ∈ univ.erase k, h y (r l / r k)) * ∏ i, h y (p i * r k))) := by
    intro k
    have e1 : c * D p r (some (.inr k)) =
        -(r k * (∏ i, (p i * r k - 1)) * ∏ l ∈ univ.erase k, (r l - r k)) := by
      rw [Dsplit]
      simp only [node, reduceCtorEq, if_false, Option.some.injEq, Sum.inr.injEq, sub_zero]
      rw [← erase_prod k (fun l => r k - r l), hc]
      have a : ∏ i, (p i * r k - 1) = (∏ i, p i) * ∏ i, (r k - (p i)⁻¹) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        have := hp i
        field_simp
      have b : ∏ l ∈ univ.erase k, (r l - r k) =
          (-1) ^ (n - 1) * ∏ l ∈ univ.erase k, (r k - r l) := by
        have : ∏ l ∈ univ.erase k, (r l - r k) = ∏ l ∈ univ.erase k, -(r k - r l) :=
          prod_congr rfl fun l _ => (neg_sub _ _).symm
        rw [this, prod_neg, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
      have s : (-1 : K) ^ n = -(-1) ^ (n - 1) := by
        obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by have := k.pos; omega⟩
        rw [hd, Nat.add_sub_cancel, pow_succ]; ring
      rw [a, b, s]; ring
    have e2 : (P y p r).eval (node p r (some (.inr k))) =
        (1 + y) * r k * (∏ i, (p i * r k + y)) * ∏ l ∈ univ.erase k, (r l + y * r k) := by
      rw [eval_P]
      simp only [node]
      rw [← mul_prod_erase univ (fun l => y * r k + r l) (mem_univ k)]
      have : ∏ l ∈ univ.erase k, (y * r k + r l) = ∏ l ∈ univ.erase k, (r l + y * r k) :=
        prod_congr rfl fun l _ => add_comm _ _
      rw [this]; ring
    have e3 : ∏ i, h y (p i * r k) = (∏ i, (p i * r k + y)) / ∏ i, (p i * r k - 1) := by
      rw [← prod_div_distrib]; rfl
    have e4 : ∏ l ∈ univ.erase k, h y (r l / r k) =
        (∏ l ∈ univ.erase k, (r l + y * r k)) / ∏ l ∈ univ.erase k, (r l - r k) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun l hl => ?_
      have d1 : r l - r k ≠ 0 := sub_ne_zero.2 (fun e => (mem_erase.1 hl).1 (ir e))
      have d2 : r l / r k - 1 ≠ 0 := by
        rw [sub_ne_zero, Ne, div_eq_one_iff_eq (hr k)]
        exact fun e => (mem_erase.1 hl).1 (ir e)
      have := hr k
      unfold h
      rw [div_eq_div_iff d2 d1]
      field_simp
    have n1 : ∏ i, (p i * r k - 1) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hpr i k)
    have n2 : ∏ l ∈ univ.erase k, (r l - r k) ≠ 0 :=
      prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 (fun e => (mem_erase.1 hl).1 (ir e))
    have := hr k
    rw [e1, e2, e3, e4]
    field_simp
  rw [Fintype.sum_option, Fintype.sum_sum_type, r0] at total
  simp only [rA, rB, sum_neg_distrib, ← mul_sum] at total
  unfold flopGenus
  linear_combination total

lemma hp (t : Fin 3 → K) (ht : ∀ i j, i ≠ j → t i ^ 2 ≠ t j ^ 2) : hpSignature t = 1 := by
  have sub : ∀ i j, i ≠ j → t j - t i ≠ 0 := fun i j h e =>
    ht i j h (by rw [sub_eq_zero.1 e])
  have add : ∀ i j, i ≠ j → t j + t i ≠ 0 := fun i j h e =>
    ht i j h (by rw [eq_neg_of_add_eq_zero_left e, neg_sq])
  have e0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  unfold hpSignature
  rw [Fin.sum_univ_three, e0, e1, e2, prod_pair (by decide), prod_pair (by decide),
    prod_pair (by decide)]
  have a := sub 0 1 (by decide)
  have b := sub 0 2 (by decide)
  have c := sub 1 2 (by decide)
  have d := sub 1 0 (by decide)
  have e := sub 2 0 (by decide)
  have f := sub 2 1 (by decide)
  have a' := add 0 1 (by decide)
  have b' := add 0 2 (by decide)
  have c' := add 1 2 (by decide)
  have d' := add 1 0 (by decide)
  have e' := add 2 0 (by decide)
  have f' := add 2 1 (by decide)
  field_simp
  ring

end P457926

theorem OMA.solution : type_of% @OMA.S_mo_457926.main := by
  intro K _
  refine ⟨fun m n y p r hp ip hr ir hpr => ?_, P457926.hp⟩
  have main := P457926.main_flop y p r hp ip hr ir hpr
  refine ⟨main, fun e hy => ?_⟩
  subst e
  rw [sub_self] at main
  refine (mul_eq_zero.1 main).resolve_left fun c => hy ?_
  linear_combination c
