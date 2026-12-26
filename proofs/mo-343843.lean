import OMAStatements.S_mo_343843
import Mathlib

namespace OMA.P_mo_343843

open OMA.S_mo_343843

lemma conv_assoc {G : Type} [Group G] [Fintype G] (f₁ f₂ f₃ : G → ℂ) :
    conv (conv f₁ f₂) f₃ = conv f₁ (conv f₂ f₃) := by
  funext g
  simp only [conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun b => ?_
  simp only [Equiv.coe_mulLeft]
  rw [mul_assoc (f₁ a), show (a⁻¹ * b)⁻¹ * (a⁻¹ * g) = b⁻¹ * g by group]

lemma conv_comm_of_class {G : Type} [Group G] [Fintype G] {f₁ f₂ : G → ℂ}
    (hf₁ : IsClassFn f₁) : conv f₁ f₂ = conv f₂ f₁ := by
  funext g
  simp only [conv]
  symm
  refine Fintype.sum_equiv (Equiv.inv G |>.trans (Equiv.mulLeft g)) _ _ fun k => ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
  have h1 : f₁ (g * k⁻¹) = f₁ (k⁻¹ * g) := by
    have := hf₁ (k⁻¹ * g) k
    have heq : k * (k⁻¹ * g) * k⁻¹ = g * k⁻¹ := by group
    rwa [heq] at this
  have h2 : (g * k⁻¹)⁻¹ * g = k := by group
  rw [h1, h2, mul_comm]

lemma commCount_class {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    IsClassFn (commCount G) := by
  intro g x
  unfold commCount
  congr 1
  refine Finset.card_bij (fun p _ => (x⁻¹ * p.1 * x, x⁻¹ * p.2 * x)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    calc (x⁻¹ * p.1 * x) * (x⁻¹ * p.2 * x) * (x⁻¹ * p.1 * x)⁻¹ * (x⁻¹ * p.2 * x)⁻¹
        = x⁻¹ * (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) * x := by group
      _ = x⁻¹ * (x * g * x⁻¹) * x := by rw [hp]
      _ = g := by group
  · intro p1 _ p2 _ h
    have h1 : x⁻¹ * p1.1 * x = x⁻¹ * p2.1 * x := congrArg Prod.fst h
    have h2 : x⁻¹ * p1.2 * x = x⁻¹ * p2.2 * x := congrArg Prod.snd h
    exact Prod.ext (by
      have := congrArg (fun z => x * z * x⁻¹) h1; simpa [mul_assoc] using this)
      (by have := congrArg (fun z => x * z * x⁻¹) h2; simpa [mul_assoc] using this)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(x * p.1 * x⁻¹, x * p.2 * x⁻¹), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      calc (x * p.1 * x⁻¹) * (x * p.2 * x⁻¹) * (x * p.1 * x⁻¹)⁻¹ * (x * p.2 * x⁻¹)⁻¹
          = x * (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) * x⁻¹ := by group
        _ = x * g * x⁻¹ := by rw [hp]
    · ext <;> group

lemma s3_commCount_eq (x : Equiv.Perm (Fin 3)) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
      p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = x).card =
      if x = 1 then 18 else if x * x * x = 1 then 9 else 0 := by
  revert x; decide

lemma s3_dwZ :
    dwZ (Equiv.Perm (Fin 3)) 0 = (1 : ℂ) / 6 ∧
    dwZ (Equiv.Perm (Fin 3)) 1 = 3 ∧
    dwZ (Equiv.Perm (Fin 3)) 2 = 81 := by
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [dwZ, convPow, counit, deltaOne, hcard]
  · simp only [dwZ, convPow, counit, conv, deltaOne, mul_ite, mul_one, mul_zero,
      inv_mul_eq_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcard, commCount, s3_commCount_eq]
    norm_num
  · simp only [dwZ, convPow, counit, conv, deltaOne, mul_ite, mul_one, mul_zero,
      inv_mul_eq_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcard, commCount, s3_commCount_eq]
    have hsum : ∑ h : Equiv.Perm (Fin 3),
        ((if h = 1 then (18 : ℕ) else if h * h * h = 1 then 9 else 0 : ℕ) : ℂ) *
        ((if h⁻¹ = 1 then (18 : ℕ) else if h⁻¹ * h⁻¹ * h⁻¹ = 1 then 9 else 0 : ℕ) : ℂ) = 486 := by
      have hnat : ∑ h : Equiv.Perm (Fin 3),
          (if h = 1 then 18 else if h * h * h = 1 then 9 else 0) *
          (if h⁻¹ = 1 then 18 else if h⁻¹ * h⁻¹ * h⁻¹ = 1 then 9 else 0) = 486 := by
        decide
      exact_mod_cast hnat
    rw [hsum]; norm_num

end OMA.P_mo_343843

open OMA.P_mo_343843 OMA.S_mo_343843 in
theorem OMA.solution : type_of% @OMA.S_mo_343843.main := by
  intro G _ _ _ f₁ f₂ f₃
  refine ⟨?_, ?_, conv_assoc f₁ f₂ f₃, ?_, fun hf₁ => conv_comm_of_class hf₁,
    ?_, ?_, ?_, ?_, commCount_class, ?_, ?_, ?_, ?_, ?_⟩
  · intro g x; simp only [deltaOne]
    have : x * g * x⁻¹ = 1 ↔ g = 1 := by
      constructor
      · intro h; calc g = x⁻¹ * (x * g * x⁻¹) * x := by group
          _ = x⁻¹ * 1 * x := by rw [h]
          _ = 1 := by group
      · rintro rfl; group
    simp [this]
  · intro hf₁ hf₂ g x
    simp only [conv]
    refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹ |>.trans (Equiv.mulRight x)) _ _ fun h => ?_
    simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft]
    have h1 : f₁ (x⁻¹ * h * x) = f₁ h := by simpa [mul_assoc] using hf₁ h x⁻¹
    have h2 : f₂ ((x⁻¹ * h * x)⁻¹ * g) = f₂ (h⁻¹ * (x * g * x⁻¹)) := by
      have heq : (x⁻¹ * h * x)⁻¹ * g = x⁻¹ * (h⁻¹ * (x * g * x⁻¹)) * x := by group
      rw [heq]; simpa [mul_assoc] using hf₂ (h⁻¹ * (x * g * x⁻¹)) x⁻¹
    rw [h1, h2]
  · constructor
    · funext g; simp [conv, deltaOne]
    · funext g; simp [conv, deltaOne]
      have : ∀ h : G, h⁻¹ * g = 1 ↔ h = g := fun h => by
        constructor
        · intro hh; calc h = h * (h⁻¹ * g) := by rw [hh, mul_one]
            _ = g := by group
        · rintro rfl; group
      simp [this]
  · simp [frobPair, counit, conv]
  · simp only [frobPair, counit, conv, mul_one]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun h => ?_
    simp [mul_comm]
  · have := conv_assoc f₁ f₂ f₃
    simp only [frobPair, counit, this]
  · intro hf₁ hzero
    let g : G → ℂ := fun h => star (f₁ h⁻¹)
    have hg : IsClassFn g := fun x y => by
      simp only [g]
      have heq : (y * x * y⁻¹)⁻¹ = y * x⁻¹ * y⁻¹ := by group
      rw [heq, hf₁ x⁻¹ y]
    have hz : ∑ h : G, f₁ h * star (f₁ h) = 0 := by
      have h0 := hzero g hg
      simp only [frobPair, counit, conv, mul_one, g, inv_inv] at h0
      exact h0
    have hsumR : ∑ h : G, Complex.normSq (f₁ h) = 0 := by
      have : (∑ h : G, f₁ h * star (f₁ h)) = ∑ h : G, ((Complex.normSq (f₁ h) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Complex.star_def, Complex.mul_conj]
      rw [this] at hz
      exact_mod_cast hz
    have hall : ∀ h : G, Complex.normSq (f₁ h) = 0 := fun h =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp hsumR h
        (Finset.mem_univ h)
    funext h; exact Complex.normSq_eq_zero.mp (hall h)
  · simp [dwZ, convPow, counit, deltaOne]
  · simp only [dwZ, convPow, counit, conv, deltaOne, mul_ite, mul_one, mul_zero,
      inv_mul_eq_one, inv_eq_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, commCount]
    congr 1; congr 1
    exact_mod_cast (by
      congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          _ = 1 * (b * a) := by rw [h]
          _ = b * a := one_mul _
      · intro h; calc a * b * a⁻¹ * b⁻¹ = (b * a) * a⁻¹ * b⁻¹ := by rw [h]
          _ = 1 := by group :
      (Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = 1).card =
      (Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card)
  · simp only [dwZ, convPow, counit, conv, deltaOne, mul_ite, mul_one, mul_zero,
      inv_mul_eq_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, commCount]
    congr 1
    have hnat :
        ∑ h : G,
          (Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = h).card *
          (Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = h⁻¹ * 1).card =
        (Finset.univ.filter fun q : (G × G) × (G × G) =>
          (q.1.1 * q.1.2 * q.1.1⁻¹ * q.1.2⁻¹) * (q.2.1 * q.2.2 * q.2.1⁻¹ * q.2.2⁻¹) = 1).card := by
      have hrhs :
          (Finset.univ.filter fun q : (G × G) × (G × G) =>
            (q.1.1 * q.1.2 * q.1.1⁻¹ * q.1.2⁻¹) * (q.2.1 * q.2.2 * q.2.1⁻¹ * q.2.2⁻¹) = 1) =
          Finset.univ.biUnion fun h : G =>
            (Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = h).product
            (Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = h⁻¹ * 1) := by
        ext ⟨p1, p2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product, mul_one]
        constructor
        · intro he; refine ⟨p1.1 * p1.2 * p1.1⁻¹ * p1.2⁻¹, ?_⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_inv_of_mul_eq_one_right he⟩⟩
        · rintro ⟨h, hh⟩
          have hm := Finset.mem_product.mp hh
          have h1 := (Finset.mem_filter.mp hm.1).2
          have h2 := (Finset.mem_filter.mp hm.2).2
          rw [h1, h2]; group
      rw [hrhs, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.product_eq_sprod, Finset.card_product]
      · intro h1 _ h2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨p1, p2⟩ hm1 hm2
        have h1' := Finset.mem_product.mp hm1
        have h2' := Finset.mem_product.mp hm2
        have ha := (Finset.mem_filter.mp h1'.1).2
        have hb := (Finset.mem_filter.mp h2'.1).2
        exact hne (ha.symm.trans hb)
    have hcast :
        (∑ h : G,
          ((Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = h).card : ℂ) *
          ((Finset.univ.filter fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = h⁻¹ * 1).card : ℂ)) =
        ((Finset.univ.filter fun q : (G × G) × (G × G) =>
          (q.1.1 * q.1.2 * q.1.1⁻¹ * q.1.2⁻¹) * (q.2.1 * q.2.2 * q.2.1⁻¹ * q.2.2⁻¹) = 1).card : ℂ) := by
      exact_mod_cast hnat
    simpa only [mul_one] using hcast
  · intro hab g hg
    have hcomm : commCount G = fun x => if x = 1 then ((Fintype.card G : ℂ) ^ 2) else 0 := by
      funext x
      have h1 : ∀ a b : G, a * b * a⁻¹ * b⁻¹ = 1 := fun a b => by
        rw [hab a b]; group
      simp only [commCount, h1]
      split_ifs with hx
      · subst hx
        simp [Fintype.card_prod, sq]
      · have hempty : (Finset.univ.filter fun _ : G × G => (1 : G) = x) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun _ _ he => hx he.symm
        simp [hempty]
    have hpow : ∀ k : ℕ, 1 ≤ k →
        convPow (commCount G) k =
          fun x => if x = 1 then ((Fintype.card G : ℂ) ^ (2 * k)) else 0 := by
      intro k hk
      induction k with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero =>
          simp only [convPow, pow_one, mul_one, hcomm]
          funext x; simp [conv, deltaOne, inv_mul_eq_one]
        | succ m =>
          rw [convPow, ih (by omega), hcomm]
          funext x
          simp only [conv, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            inv_one, one_mul]
          split_ifs with hx
          · rw [← pow_add]; congr 1; omega
          · rw [mul_zero]
    rw [dwZ, hpow g hg]
    simp only [counit, ↓reduceIte]
    have hne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have heq : (Fintype.card G : ℂ) ^ (2 * g) =
        (Fintype.card G : ℂ) ^ (2 * g - 1) * (Fintype.card G : ℂ) := by
      rw [← pow_succ]; congr 1; exact (Nat.sub_add_cancel (by omega)).symm
    rw [heq, mul_div_cancel_right₀ _ hne]
  · refine ⟨s3_dwZ.1, s3_dwZ.2.1, s3_dwZ.2.2, by norm_num, by norm_num, by norm_num⟩
