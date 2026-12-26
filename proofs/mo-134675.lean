import OMAStatements.S_mo_134675

open OMA.S_mo_134675

namespace OMA.P_mo_134675

lemma part1_subgroup
    (k G B : Type) [CommRing k] [Group G] [Ring B] [Algebra k B]
    (α : AlgGroupAction k G B) (H₁ H₂ : Subgroup G) :
    (H₁ ≤ H₂ → fixedSubalgebra α H₂ ≤ fixedSubalgebra α H₁) ∧
    (H₁.Normal → ∀ g : G, ∀ b ∈ fixedSubalgebra α H₁,
      α.act g b ∈ fixedSubalgebra α H₁ ∧
      (∀ h ∈ H₁, α.act (g * h) b = α.act g b)) := by
  refine ⟨fun hle b hb h hh => hb h (hle hh), fun hnorm g b hb => ?_⟩
  refine ⟨fun h hh => ?_, fun h hh => ?_⟩
  · have hconj : g⁻¹ * h * g ∈ H₁ := by
      simpa [mul_assoc] using hnorm.conj_mem h hh g⁻¹
    have hmul : h * g = g * (g⁻¹ * h * g) := by group
    rw [← α.mul_act, hmul, α.mul_act, hb _ hconj]
  · rw [α.mul_act, hb h hh]

lemma part1_quotient
    (k G : Type) [CommRing k] [Group G] (H : Subgroup G) :
    ∃ e : ((G ⧸ H) → k) ≃ₐ[k] fixedSubalgebra (rightTransAction k G H) ⊤,
      ∀ (g : G) (f : (G ⧸ H) → k) (x : G),
        (e (fun q => f (g⁻¹ • q))).val x = (e f).val (g⁻¹ * x) := by
  refine ⟨
    { toFun := fun f =>
        ⟨fun x => f (QuotientGroup.mk x), fun h _ => funext fun x => by
          change f (QuotientGroup.mk (x * (h : G))) = f (QuotientGroup.mk x)
          rw [QuotientGroup.mk_mul_of_mem x h.2]⟩
      invFun := fun b q => Quotient.liftOn' q b.1 fun x₁ x₂ hrel => by
        have hx : x₁⁻¹ * x₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        have hact := congrFun (b.2 ⟨x₁⁻¹ * x₂, hx⟩ (Subgroup.mem_top _)) x₁
        change b.1 (x₁ * (x₁⁻¹ * x₂)) = b.1 x₁ at hact
        simpa [mul_assoc] using hact.symm
      left_inv := fun f => funext fun q => Quotient.inductionOn' q fun x => rfl
      right_inv := fun b => Subtype.ext <| funext fun x => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl },
    fun g f x => rfl⟩

lemma part1_matrix_gl (k : Type) [CommRing k] (A : Matrix (Fin 2) (Fin 2) k) :
    (∀ P : Matrix.GeneralLinearGroup (Fin 2) k,
      (P : Matrix (Fin 2) (Fin 2) k) * A *
        ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = A) ↔
    ∃ c : k, A = c • (1 : Matrix (Fin 2) (Fin 2) k) := by
  constructor
  · intro h
    let E12 : Matrix.GeneralLinearGroup (Fin 2) k :=
      ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let E21 : Matrix.GeneralLinearGroup (Fin 2) k :=
      ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp,
        by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have h12 : (E12 : Matrix (Fin 2) (Fin 2) k) * A =
        A * (E12 : Matrix (Fin 2) (Fin 2) k) := by
      have := congrArg (· * (E12 : Matrix (Fin 2) (Fin 2) k)) (h E12)
      simpa [Matrix.mul_assoc] using this
    have h21 : (E21 : Matrix (Fin 2) (Fin 2) k) * A =
        A * (E21 : Matrix (Fin 2) (Fin 2) k) := by
      have := congrArg (· * (E21 : Matrix (Fin 2) (Fin 2) k)) (h E21)
      simpa [Matrix.mul_assoc] using this
    have h00_12 := congrFun (congrFun h12 0) 0
    have h01_12 := congrFun (congrFun h12 0) 1
    have h00_21 := congrFun (congrFun h21 0) 0
    simp [E12, Matrix.mul_apply, Fin.sum_univ_two] at h00_12 h01_12
    simp [E21, Matrix.mul_apply, Fin.sum_univ_two] at h00_21
    have hA10 : A 1 0 = 0 := h00_12
    have hA01 : A 0 1 = 0 := h00_21
    have hA11 : A 1 1 = A 0 0 := by
      rw [hA01, zero_add, add_zero] at h01_12
      exact h01_12
    refine ⟨A 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA01, hA10, hA11]
  · rintro ⟨c, rfl⟩ P
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have hPP : (P : Matrix (Fin 2) (Fin 2) k) *
        ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = 1 := by
      exact Units.mul_inv P
    rw [hPP]

lemma part1_matrix_diag (k : Type) [CommRing k] (hk : IsUnit (2 : k))
    (A : Matrix (Fin 2) (Fin 2) k) :
    (∀ (d₀ d₁ : kˣ),
      Matrix.diagonal ![(d₀ : k), (d₁ : k)] * A *
        Matrix.diagonal ![((d₀⁻¹ : kˣ) : k), ((d₁⁻¹ : kˣ) : k)] = A) ↔
    A 0 1 = 0 ∧ A 1 0 = 0 := by
  constructor
  · intro h
    have hd := h (-1) 1
    have h01 := congrFun (congrFun hd 0) 1
    have h10 := congrFun (congrFun hd 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    have h2_01 : (2 : k) * A 0 1 = 0 := by
      calc (2 : k) * A 0 1 = A 0 1 + A 0 1 := two_mul (A 0 1)
        _ = (-A 0 1) + A 0 1 := congrArg (· + A 0 1) h01.symm
        _ = 0 := neg_add_cancel (A 0 1)
    have h2_10 : (2 : k) * A 1 0 = 0 := by
      calc (2 : k) * A 1 0 = A 1 0 + A 1 0 := two_mul (A 1 0)
        _ = (-A 1 0) + A 1 0 := congrArg (· + A 1 0) h10.symm
        _ = 0 := neg_add_cancel (A 1 0)
    exact ⟨hk.mul_right_eq_zero.mp h2_01, hk.mul_right_eq_zero.mp h2_10⟩
  · rintro ⟨h01, h10⟩ d₀ d₁
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] <;>
      rw [mul_right_comm, Units.mul_inv, one_mul]

lemma ck_ext {σ : ℝ} {x y : CK σ} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  simp_all

lemma ck_mul_def {σ : ℝ} (x y : CK σ) :
    x * y = ⟨x.re * y.re + σ * x.im * y.im, x.re * y.im + x.im * y.re⟩ := rfl

lemma ck_one_def {σ : ℝ} : (1 : CK σ) = ⟨1, 0⟩ := rfl
lemma ck_zero_def {σ : ℝ} : (0 : CK σ) = ⟨0, 0⟩ := rfl
lemma ck_smul_def {σ : ℝ} (r : ℝ) (x : CK σ) : r • x = ⟨r * x.re, r * x.im⟩ := rfl
lemma ck_algebraMap_def {σ : ℝ} (r : ℝ) : algebraMap ℝ (CK σ) r = ⟨r, 0⟩ := rfl

lemma ck_scale_iso {σ₁ σ₂ : ℝ} (r : ℝ) (hr : r ≠ 0) (hr2 : r ^ 2 * σ₂ = σ₁) :
    Nonempty (CK σ₁ ≃ₐ[ℝ] CK σ₂) := by
  refine ⟨
    { toFun := fun x => ⟨x.re, r * x.im⟩
      invFun := fun y => ⟨y.re, y.im / r⟩
      left_inv := fun ⟨a, b⟩ => ck_ext rfl (by field_simp [hr])
      right_inv := fun ⟨a, b⟩ => ck_ext rfl (by field_simp [hr])
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        apply ck_ext
        · change a₁ * a₂ + σ₁ * b₁ * b₂ = a₁ * a₂ + σ₂ * (r * b₁) * (r * b₂)
          rw [← hr2]; ring
        · change r * (a₁ * b₂ + b₁ * a₂) = a₁ * (r * b₂) + r * b₁ * a₂
          ring
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ck_ext rfl (by change r * (b₁ + b₂) = r * b₁ + r * b₂; ring)
      commutes' := fun c => ck_ext rfl (by change r * 0 = 0; ring) }⟩

lemma ck_neg_one_inv (z : CK (-1)) (hz : z ≠ 0) : ∃ w : CK (-1), z * w = 1 := by
  rcases z with ⟨a, b⟩
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    apply hz
    exact ck_ext ha hb
  refine ⟨⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2)⟩, ?_⟩
  apply ck_ext
  · change a * (a / (a ^ 2 + b ^ 2)) + (-1 : ℝ) * b * (-b / (a ^ 2 + b ^ 2)) = 1
    field_simp [hab]
  · change a * (-b / (a ^ 2 + b ^ 2)) + b * (a / (a ^ 2 + b ^ 2)) = 0
    field_simp [hab]; ring

lemma part2_ck :
    (∀ σ : ℝ,
      CK.iota σ ^ 2 = algebraMap ℝ (CK σ) σ ∧
      (∀ z w : CK σ, CK.norm (z * w) = CK.norm z * CK.norm w)) ∧
    (∀ σ : ℝ, σ < 0 → Nonempty (CK σ ≃ₐ[ℝ] CK (-1))) ∧
    (∀ z : CK (-1), z ≠ 0 → ∃ w : CK (-1), z * w = 1) ∧
    (CK.iota 0 ≠ 0 ∧ CK.iota 0 ^ 2 = 0) ∧
    (∀ σ : ℝ, 0 < σ → Nonempty (CK σ ≃ₐ[ℝ] CK 1)) ∧
    Nonempty (CK 1 ≃ₐ[ℝ] ℝ × ℝ) ∧
    (∀ z : CK 1, z ^ 2 = 0 → z = 0) ∧
    (∃ e : CK 1, e ^ 2 = e ∧ e ≠ 0 ∧ e ≠ 1) ∧
    ¬ Nonempty (CK (-1) ≃ₐ[ℝ] CK 0) ∧
    ¬ Nonempty (CK (-1) ≃ₐ[ℝ] CK 1) ∧
    ¬ Nonempty (CK 0 ≃ₐ[ℝ] CK 1) := by
  have hiota : ∀ σ : ℝ,
      CK.iota σ ^ 2 = algebraMap ℝ (CK σ) σ ∧
      (∀ z w : CK σ, CK.norm (z * w) = CK.norm z * CK.norm w) := fun σ => by
    refine ⟨?_, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_⟩
    · rw [sq]
      apply ck_ext <;> simp [CK.iota, ck_mul_def, ck_algebraMap_def]
    · simp only [CK.norm, ck_mul_def]
      ring
  have hneg : ∀ σ : ℝ, σ < 0 → Nonempty (CK σ ≃ₐ[ℝ] CK (-1)) := fun σ hσ => by
    have hr0 : Real.sqrt (-σ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hσ))
    have hr2 : Real.sqrt (-σ) ^ 2 * (-1 : ℝ) = σ := by
      rw [Real.sq_sqrt (le_of_lt (neg_pos.mpr hσ))]
      ring
    exact ck_scale_iso (Real.sqrt (-σ)) hr0 hr2
  have hzero : CK.iota 0 ≠ 0 ∧ CK.iota 0 ^ 2 = 0 := by
    refine ⟨fun h => ?_, ?_⟩
    · have := congrArg CK.im h
      simp [CK.iota, ck_zero_def] at this
    · rw [(hiota 0).1]
      exact map_zero _
  have hpos : ∀ σ : ℝ, 0 < σ → Nonempty (CK σ ≃ₐ[ℝ] CK 1) := fun σ hσ => by
    have hr0 : Real.sqrt σ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hσ)
    have hr2 : Real.sqrt σ ^ 2 * (1 : ℝ) = σ := by
      rw [Real.sq_sqrt (le_of_lt hσ), mul_one]
    exact ck_scale_iso (Real.sqrt σ) hr0 hr2
  have hprod : Nonempty (CK 1 ≃ₐ[ℝ] ℝ × ℝ) := ⟨
    { toFun := fun x => (x.re + x.im, x.re - x.im)
      invFun := fun p => ⟨(p.1 + p.2) / 2, (p.1 - p.2) / 2⟩
      left_inv := fun ⟨a, b⟩ => ck_ext (by ring) (by ring)
      right_inv := fun ⟨x, y⟩ => Prod.ext (by ring) (by ring)
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => Prod.ext
        (by change (a₁ * a₂ + 1 * b₁ * b₂) + (a₁ * b₂ + b₁ * a₂) = (a₁ + b₁) * (a₂ + b₂); ring)
        (by change (a₁ * a₂ + 1 * b₁ * b₂) - (a₁ * b₂ + b₁ * a₂) = (a₁ - b₁) * (a₂ - b₂); ring)
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => Prod.ext
        (by change (a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂); ring)
        (by change (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂); ring)
      commutes' := fun c => Prod.ext
        (by change c + 0 = c; ring)
        (by change c - 0 = c; ring) }⟩
  have hck1_nilp : ∀ z : CK 1, z ^ 2 = 0 → z = 0 := fun ⟨a, b⟩ hz => by
    rw [sq] at hz
    have hre := congrArg CK.re hz
    change a * a + 1 * b * b = 0 at hre
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ck_ext ha hb
  have hck1_idem : ∃ e : CK 1, e ^ 2 = e ∧ e ≠ 0 ∧ e ≠ 1 := by
    refine ⟨⟨1 / 2, 1 / 2⟩, ?_, fun h => ?_, fun h => ?_⟩
    · rw [sq]
      apply ck_ext
      · change (1 / 2 : ℝ) * (1 / 2) + 1 * (1 / 2) * (1 / 2) = 1 / 2; ring
      · change (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2; ring
    · have hre := congrArg CK.re h
      change (1 / 2 : ℝ) = 0 at hre
      norm_num at hre
    · have hre := congrArg CK.re h
      change (1 / 2 : ℝ) = 1 at hre
      norm_num at hre
  have h_no_neg1_0 : ¬ Nonempty (CK (-1) ≃ₐ[ℝ] CK 0) := by
    rintro ⟨e⟩
    let x := e.symm (CK.iota 0)
    have hx0 : x ≠ 0 := fun h => hzero.1 (by simpa [x] using congrArg e h)
    have hx2 : x ^ 2 = 0 := by
      have : e (x ^ 2) = 0 := by simp [x, hzero.2]
      exact e.injective (by simpa using this)
    obtain ⟨w, hw⟩ := ck_neg_one_inv x hx0
    have : x = 0 := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * (x * w) := by rw [hw]
        _ = x ^ 2 * w := by rw [sq, mul_assoc]
        _ = 0 := by rw [hx2, zero_mul]
    exact hx0 this
  have h_no_neg1_1 : ¬ Nonempty (CK (-1) ≃ₐ[ℝ] CK 1) := by
    rintro ⟨e⟩
    obtain ⟨idem, hidem, hne0, hne1⟩ := hck1_idem
    let x := e.symm idem
    have hx : x ^ 2 = x := e.injective (by simp [x, hidem])
    have hx0 : x ≠ 0 := fun h => hne0 (by simpa [x] using congrArg e h)
    have hx1 : x ≠ 1 := fun h => hne1 (by simpa [x] using congrArg e h)
    obtain ⟨w, hw⟩ := ck_neg_one_inv x hx0
    have : x = 1 := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * (x * w) := by rw [hw]
        _ = x ^ 2 * w := by rw [sq, mul_assoc]
        _ = x * w := by rw [hx]
        _ = 1 := hw
    exact hx1 this
  have h_no_0_1 : ¬ Nonempty (CK 0 ≃ₐ[ℝ] CK 1) := by
    rintro ⟨e⟩
    have hx0 : e (CK.iota 0) ≠ 0 := fun h => hzero.1 (e.injective (by simpa using h))
    have hx2 : e (CK.iota 0) ^ 2 = 0 := by
      rw [← map_pow, hzero.2, map_zero]
    exact hx0 (hck1_nilp _ hx2)
  exact ⟨hiota, hneg, ck_neg_one_inv, hzero, hpos, hprod, hck1_nilp, hck1_idem,
    h_no_neg1_0, h_no_neg1_1, h_no_0_1⟩

lemma ncMul_assoc {k : Type} [CommRing k] (q : kˣ) (f g h : (ℤ × ℤ) →₀ k) :
    ncMul q (ncMul q f g) h = ncMul q f (ncMul q g h) := by
  have lhs_eq : ncMul q (ncMul q f g) h =
      f.sum fun a fa => g.sum fun b gb => h.sum fun c hc =>
        Finsupp.single (a + b + c)
          (((q ^ ((a + b).2 * c.1) : kˣ) : k) * (((q ^ (a.2 * b.1) : kˣ) : k) * fa * gb) * hc) := by
    unfold ncMul
    rw [Finsupp.sum_sum_index]
    · apply Finsupp.sum_congr
      intro a ha
      rw [Finsupp.sum_sum_index]
      · apply Finsupp.sum_congr
        intro b hb
        rw [Finsupp.sum_single_index]
        simp [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_zero_index]
      · intro ab
        simp [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_zero_index]
      · intro ab x y
        simp only [mul_add, add_mul, Finsupp.single_add]
        exact Finset.sum_add_distrib
    · intro ab
      simp [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_zero_index]
    · intro ab x y
      simp only [mul_add, add_mul, Finsupp.single_add]
      exact Finset.sum_add_distrib
  have rhs_eq : ncMul q f (ncMul q g h) =
      f.sum fun a fa => g.sum fun b gb => h.sum fun c hc =>
        Finsupp.single (a + (b + c))
          (((q ^ (a.2 * (b + c).1) : kˣ) : k) * fa * (((q ^ (b.2 * c.1) : kˣ) : k) * gb * hc)) := by
    unfold ncMul
    apply Finsupp.sum_congr
    intro a ha
    rw [Finsupp.sum_sum_index]
    · apply Finsupp.sum_congr
      intro b hb
      rw [Finsupp.sum_sum_index]
      · apply Finsupp.sum_congr
        intro c hc
        rw [Finsupp.sum_single_index]
        simp [mul_zero, Finsupp.single_zero]
      · intro bc
        simp [mul_zero, Finsupp.single_zero]
      · intro bc x y
        simp [mul_add, Finsupp.single_add]
    · intro bc
      simp [mul_zero, Finsupp.single_zero]
    · intro bc x y
      simp [mul_add, Finsupp.single_add]
  rw [lhs_eq, rhs_eq]
  apply Finsupp.sum_congr
  intro a _
  apply Finsupp.sum_congr
  intro b _
  apply Finsupp.sum_congr
  intro c _
  have hpow : q ^ ((a + b).2 * c.1) * q ^ (a.2 * b.1) =
      q ^ (a.2 * (b + c).1) * q ^ (b.2 * c.1) := by
    rw [← zpow_add, ← zpow_add]
    congr 1
    simp only [Prod.snd_add, Prod.fst_add]
    ring
  have hpow_k : (((q ^ ((a + b).2 * c.1) : kˣ) : k) * ((q ^ (a.2 * b.1) : kˣ) : k)) =
      (((q ^ (a.2 * (b + c).1) : kˣ) : k) * ((q ^ (b.2 * c.1) : kˣ) : k)) := by
    exact_mod_cast hpow
  rw [add_assoc a b c]
  congr 1
  calc (((q ^ ((a + b).2 * c.1) : kˣ) : k) * (((q ^ (a.2 * b.1) : kˣ) : k) * f a * g b) * h c)
      = (((q ^ ((a + b).2 * c.1) : kˣ) : k) * ((q ^ (a.2 * b.1) : kˣ) : k)) * (f a * g b * h c) := by ring
    _ = (((q ^ (a.2 * (b + c).1) : kˣ) : k) * ((q ^ (b.2 * c.1) : kˣ) : k)) * (f a * g b * h c) := by rw [hpow_k]
    _ = ((q ^ (a.2 * (b + c).1) : kˣ) : k) * f a * (((q ^ (b.2 * c.1) : kˣ) : k) * g b * h c) := by ring

lemma ncMul_one_left {k : Type} [CommRing k] (q : kˣ) (f : (ℤ × ℤ) →₀ k) :
    ncMul q ncOne f = f := by
  unfold ncMul ncOne
  rw [Finsupp.sum_single_index]
  · conv_rhs => rw [← Finsupp.sum_single f]
    apply Finsupp.sum_congr
    intro b _
    have h0 : ((0 : ℤ), (0 : ℤ)) + b = b := zero_add b
    simp [h0]
  · simp [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_zero_index]

lemma ncMul_one_right {k : Type} [CommRing k] (q : kˣ) (f : (ℤ × ℤ) →₀ k) :
    ncMul q f ncOne = f := by
  unfold ncMul ncOne
  conv_rhs => rw [← Finsupp.sum_single f]
  apply Finsupp.sum_congr
  intro a _
  rw [Finsupp.sum_single_index]
  · have h0 : a + ((0 : ℤ), (0 : ℤ)) = a := add_zero a
    simp [h0]
  · simp [mul_zero, Finsupp.single_zero]

lemma ncMul_ncU_ncV {k : Type} [CommRing k] (q : kˣ) :
    ncMul q ncV ncU = (q : k) • ncMul q ncU ncV := by
  unfold ncMul ncU ncV
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index,
    Finsupp.sum_single_index, Finsupp.sum_single_index]
  · ext p
    simp [Finsupp.single_apply]
  · simp [mul_zero, Finsupp.single_zero]
  · simp [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_zero_index]
  · simp [mul_zero, Finsupp.single_zero]
  · simp [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_zero_index]

lemma ncTrace_comm {k : Type} [CommRing k] (q : kˣ) (f g : (ℤ × ℤ) →₀ k) :
    ncTrace (ncMul q f g) = ncTrace (ncMul q g f) := by
  unfold ncTrace ncMul
  simp only [Finsupp.sum_apply, Finsupp.single_apply]
  unfold Finsupp.sum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [add_comm a b]
  split_ifs with h
  · have ha : a = -b := eq_neg_of_add_eq_zero_right h
    have hexp : b.2 * a.1 = a.2 * b.1 := by
      rw [ha]
      simp [mul_neg, neg_mul]
    rw [hexp]; ring
  · rfl

lemma ncMul_comm_iff {k : Type} [CommRing k] (q : kˣ) :
    Nontrivial k → ((∀ f g, ncMul q f g = ncMul q g f) ↔ q = 1) := by
  intro _
  constructor
  · intro h
    have hvu := h ncV ncU
    rw [ncMul_ncU_ncV] at hvu
    have h11 := congrArg (fun (x : (ℤ × ℤ) →₀ k) => x (1, 1)) hvu
    have huc : ncMul q ncU ncV = Finsupp.single (1, 1) (1 : k) := by
      unfold ncMul ncU ncV
      rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
      · simp
      · simp [mul_zero, Finsupp.single_zero]
      · simp [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_zero_index]
    rw [huc] at h11
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one] at h11
    exact Units.ext h11
  · rintro rfl f g
    unfold ncMul
    simp only [one_zpow, Units.val_one, one_mul]
    unfold Finsupp.sum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    dsimp only
    rw [add_comm a b, mul_comm (f a) (g b)]

lemma ncTorusAct_one {k : Type} [CommRing k] (u v : kˣ) :
    ncTorusAct u v (ncOne (k := k)) = ncOne := by
  unfold ncTorusAct ncOne
  rw [Finsupp.sum_single_index]
  · simp
  · simp [mul_zero, Finsupp.single_zero]

lemma ncTorusAct_mul {k : Type} [CommRing k] (q u v : kˣ) (f g : (ℤ × ℤ) →₀ k) :
    ncTorusAct u v (ncMul q f g) = ncMul q (ncTorusAct u v f) (ncTorusAct u v g) := by
  have lhs_eq : ncTorusAct u v (ncMul q f g) =
      f.sum fun a fa => g.sum fun b gb =>
        Finsupp.single (a + b)
          (((u ^ (a + b).1 * v ^ (a + b).2 : kˣ) : k) *
            (((q ^ (a.2 * b.1) : kˣ) : k) * fa * gb)) := by
    unfold ncTorusAct ncMul
    rw [Finsupp.sum_sum_index]
    · apply Finsupp.sum_congr
      intro a _
      rw [Finsupp.sum_sum_index]
      · apply Finsupp.sum_congr
        intro b _
        rw [Finsupp.sum_single_index]
        simp [mul_zero, Finsupp.single_zero]
      · intro c; simp [mul_zero, Finsupp.single_zero]
      · intro c x y; simp [mul_add, Finsupp.single_add]
    · intro c; simp [mul_zero, Finsupp.single_zero]
    · intro c x y; simp [mul_add, Finsupp.single_add]
  have rhs_eq : ncMul q (ncTorusAct u v f) (ncTorusAct u v g) =
      f.sum fun a fa => g.sum fun b gb =>
        Finsupp.single (a + b)
          (((q ^ (a.2 * b.1) : kˣ) : k) *
            (((u ^ a.1 * v ^ a.2 : kˣ) : k) * fa) *
            (((u ^ b.1 * v ^ b.2 : kˣ) : k) * gb)) := by
    unfold ncMul ncTorusAct
    rw [Finsupp.sum_sum_index]
    · apply Finsupp.sum_congr
      intro a _
      rw [Finsupp.sum_single_index]
      · rw [Finsupp.sum_sum_index]
        · apply Finsupp.sum_congr
          intro b _
          rw [Finsupp.sum_single_index]
          simp [mul_zero, Finsupp.single_zero]
        · intro b; simp [mul_zero, Finsupp.single_zero]
        · intro b x y; simp [mul_add, Finsupp.single_add]
      · simp [mul_zero, zero_mul, Finsupp.single_zero]
    · intro a; simp [mul_zero, zero_mul, Finsupp.single_zero]
    · intro a x y
      simp only [mul_add, add_mul, Finsupp.single_add]
      exact Finset.sum_add_distrib
  rw [lhs_eq, rhs_eq]
  apply Finsupp.sum_congr
  intro a _
  apply Finsupp.sum_congr
  intro b _
  congr 1
  have huv : (((u ^ (a + b).1 * v ^ (a + b).2 : kˣ) : k)) =
      (((u ^ a.1 * v ^ a.2 : kˣ) : k) * ((u ^ b.1 * v ^ b.2 : kˣ) : k)) := by
    have h1 : u ^ (a + b).1 * v ^ (a + b).2 =
        (u ^ a.1 * v ^ a.2) * (u ^ b.1 * v ^ b.2) := by
      simp only [Prod.fst_add, Prod.snd_add, zpow_add]
      exact mul_mul_mul_comm _ _ _ _
    exact_mod_cast h1
  rw [huv]
  ring

lemma ncTorusAct_trace {k : Type} [CommRing k] (u v : kˣ) (f : (ℤ × ℤ) →₀ k) :
    ncTrace (ncTorusAct u v f) = ncTrace f := by
  unfold ncTrace ncTorusAct
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single (0, 0)]
  · simp
  · intro b _ hb
    simp [Finsupp.single_eq_of_ne hb.symm]
  · intro hf0
    simp

lemma ncMul_ncU_right_apply {k : Type} [CommRing k] (q : kˣ) (f : (ℤ × ℤ) →₀ k) (m n : ℤ) :
    ncMul q f ncU (m + 1, n) = ((q ^ n : kˣ) : k) * f (m, n) := by
  unfold ncMul ncU
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single (m, n)]
  · rw [Finsupp.sum_single_index]
    · simp
    · simp [mul_zero, Finsupp.single_zero]
  · intro a _ ha
    rw [Finsupp.sum_single_index]
    · have hne : a + (1, 0) ≠ (m + 1, n) := by
        intro heq
        apply ha
        ext
        · have := congrArg Prod.fst heq; simp at this; omega
        · have := congrArg Prod.snd heq; simp at this; exact this
      exact Finsupp.single_eq_of_ne hne.symm
    · simp [mul_zero, Finsupp.single_zero]
  · intro hf0
    rw [Finsupp.sum_single_index]
    · simp
    · simp [mul_zero, Finsupp.single_zero]

lemma ncMul_ncU_left_apply {k : Type} [CommRing k] (q : kˣ) (f : (ℤ × ℤ) →₀ k) (m n : ℤ) :
    ncMul q ncU f (m + 1, n) = f (m, n) := by
  unfold ncMul ncU
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_apply, Finsupp.sum_eq_single (m, n)]
    · simp [add_comm 1 m]
    · intro b _ hb
      have hne : (1, 0) + b ≠ (m + 1, n) := by
        intro heq
        apply hb
        ext
        · have := congrArg Prod.fst heq; simp at this; omega
        · have := congrArg Prod.snd heq; simp at this; exact this
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hf0
      simp
  · simp [mul_zero, zero_mul, Finsupp.single_zero]

lemma ncMul_ncV_right_apply {k : Type} [CommRing k] (q : kˣ) (f : (ℤ × ℤ) →₀ k) (m n : ℤ) :
    ncMul q f ncV (m, n + 1) = f (m, n) := by
  unfold ncMul ncV
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single (m, n)]
  · rw [Finsupp.sum_single_index]
    · simp
    · simp [mul_zero, Finsupp.single_zero]
  · intro a _ ha
    rw [Finsupp.sum_single_index]
    · have hne : a + (0, 1) ≠ (m, n + 1) := by
        intro heq
        apply ha
        ext
        · have := congrArg Prod.fst heq; simp at this; exact this
        · have := congrArg Prod.snd heq; simp at this; omega
      exact Finsupp.single_eq_of_ne hne.symm
    · simp [mul_zero, Finsupp.single_zero]
  · intro hf0
    rw [Finsupp.sum_single_index]
    · simp
    · simp [mul_zero, Finsupp.single_zero]

lemma ncMul_ncV_left_apply {k : Type} [CommRing k] (q : kˣ) (f : (ℤ × ℤ) →₀ k) (m n : ℤ) :
    ncMul q ncV f (m, n + 1) = ((q ^ m : kˣ) : k) * f (m, n) := by
  unfold ncMul ncV
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_apply, Finsupp.sum_eq_single (m, n)]
    · simp [add_comm 1 n]
    · intro b _ hb
      have hne : (0, 1) + b ≠ (m, n + 1) := by
        intro heq
        apply hb
        ext
        · have := congrArg Prod.fst heq; simp at this; exact this
        · have := congrArg Prod.snd heq; simp at this; omega
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hf0
      simp
  · simp [mul_zero, zero_mul, Finsupp.single_zero]

lemma ncMul_smul_ncOne_left {k : Type} [CommRing k] (q : kˣ) (c : k) (g : (ℤ × ℤ) →₀ k) :
    ncMul q (c • ncOne) g = c • g := by
  unfold ncMul ncOne
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index]
  · ext p
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sum_apply]
    rw [Finsupp.sum_eq_single p]
    · have h0 : ((0 : ℤ), (0 : ℤ)) + p = p := zero_add p
      simp [h0]
    · intro b _ hb
      have h0 : ((0 : ℤ), (0 : ℤ)) + b = b := zero_add b
      rw [h0]
      exact Finsupp.single_eq_of_ne hb.symm
    · intro hg0
      simp
  · simp [mul_zero, zero_mul, Finsupp.single_zero]

lemma ncMul_smul_ncOne_right {k : Type} [CommRing k] (q : kˣ) (c : k) (g : (ℤ × ℤ) →₀ k) :
    ncMul q g (c • ncOne) = c • g := by
  unfold ncMul ncOne
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  ext p
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sum_apply]
  rw [Finsupp.sum_eq_single p]
  · rw [Finsupp.sum_single_index]
    · have h0 : p + ((0 : ℤ), (0 : ℤ)) = p := add_zero p
      simp [h0, mul_comm c]
    · simp [mul_zero, Finsupp.single_zero]
  · intro a _ ha
    rw [Finsupp.sum_single_index]
    · have h0 : a + ((0 : ℤ), (0 : ℤ)) = a := add_zero a
      rw [h0]
      exact Finsupp.single_eq_of_ne ha.symm
    · simp [mul_zero, Finsupp.single_zero]
  · intro hg0
    rw [Finsupp.sum_single_index]
    · simp
    · simp [mul_zero, Finsupp.single_zero]

lemma part3_ncCenter {k : Type} [CommRing k] [IsDomain k] (q : kˣ)
    (hq : ∀ n : ℤ, n ≠ 0 → (q ^ n : kˣ) ≠ 1) (f : (ℤ × ℤ) →₀ k) :
    (∀ g, ncMul q f g = ncMul q g f) ↔ ∃ c : k, f = c • ncOne := by
  constructor
  · intro h
    refine ⟨f (0, 0), ?_⟩
    ext ⟨m, n⟩
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm; subst hn; simp [ncOne]
      · have hU := congrArg (fun (x : (ℤ × ℤ) →₀ k) => x (m + 1, n)) (h ncU)
        rw [ncMul_ncU_right_apply, ncMul_ncU_left_apply] at hU
        have hmul : (((q ^ n : kˣ) : k) - 1) * f (m, n) = 0 := by
          calc (((q ^ n : kˣ) : k) - 1) * f (m, n)
              = ((q ^ n : kˣ) : k) * f (m, n) - f (m, n) := by ring
            _ = 0 := sub_eq_zero.mpr hU
        have hne : (((q ^ n : kˣ) : k) - 1) ≠ 0 := by
          intro h0
          apply hq n hn
          exact Units.ext (sub_eq_zero.mp h0)
        have hf0 : f (m, n) = 0 := (mul_eq_zero.mp hmul).resolve_left hne
        have hmn : (m, n) ≠ (0, 0) := by simp [hn]
        simp [ncOne, hmn, hf0]
    · have hV := congrArg (fun (x : (ℤ × ℤ) →₀ k) => x (m, n + 1)) (h ncV)
      rw [ncMul_ncV_right_apply, ncMul_ncV_left_apply] at hV
      have hmul : (((q ^ m : kˣ) : k) - 1) * f (m, n) = 0 := by
        calc (((q ^ m : kˣ) : k) - 1) * f (m, n)
            = ((q ^ m : kˣ) : k) * f (m, n) - f (m, n) := by ring
          _ = 0 := sub_eq_zero.mpr hV.symm
      have hne : (((q ^ m : kˣ) : k) - 1) ≠ 0 := by
        intro h0
        apply hq m hm
        exact Units.ext (sub_eq_zero.mp h0)
      have hf0 : f (m, n) = 0 := (mul_eq_zero.mp hmul).resolve_left hne
      have hmn : (m, n) ≠ (0, 0) := by simp [hm]
      simp [ncOne, hmn, hf0]
  · rintro ⟨c, rfl⟩ g
    rw [ncMul_smul_ncOne_left, ncMul_smul_ncOne_right]

lemma ncTorusAct_apply {k : Type} [CommRing k] (u v : kˣ) (f : (ℤ × ℤ) →₀ k) (m n : ℤ) :
    ncTorusAct u v f (m, n) = ((u ^ m * v ^ n : kˣ) : k) * f (m, n) := by
  unfold ncTorusAct
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single (m, n)]
  · simp
  · intro a _ ha
    simp [Finsupp.single_eq_of_ne ha.symm]
  · intro hf0
    simp

lemma two_zpow_ne_one {m : ℤ} (hm : m ≠ 0) : ((2 : ℝ) ^ m) ≠ 1 := by
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have h1 : (2 : ℝ) ^ m < (2 : ℝ) ^ (0 : ℤ) :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hlt
    rw [zpow_zero] at h1
    exact ne_of_lt h1
  · exact absurd rfl hm
  · have h1 : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ m :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hgt
    rw [zpow_zero] at h1
    exact ne_of_gt h1

lemma part3_ncTorus_inv (f : (ℤ × ℤ) →₀ ℝ) :
    (∀ u v : ℝˣ, ncTorusAct u v f = f) ↔ ∃ c : ℝ, f = c • ncOne := by
  constructor
  · intro h
    refine ⟨f (0, 0), ?_⟩
    ext ⟨m, n⟩
    let u2 : ℝˣ := Units.mk0 2 (by norm_num)
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm; subst hn; simp [ncOne]
      · have h1 := congrArg (fun (x : (ℤ × ℤ) →₀ ℝ) => x (m, n)) (h 1 u2)
        rw [ncTorusAct_apply] at h1
        have h2n : (((u2 ^ n : ℝˣ) : ℝ)) ≠ 1 := by
          simpa [u2] using two_zpow_ne_one hn
        have hf0 : f (m, n) = 0 := by
          have hmul : (((u2 ^ n : ℝˣ) : ℝ) - 1) * f (m, n) = 0 := by
            have h1' : ((u2 ^ n : ℝˣ) : ℝ) * f (m, n) = f (m, n) := by simpa using h1
            linarith
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h2n)
        have hmn : (m, n) ≠ (0, 0) := by simp [hn]
        simp [ncOne, hmn, hf0]
    · have h1 := congrArg (fun (x : (ℤ × ℤ) →₀ ℝ) => x (m, n)) (h u2 1)
      rw [ncTorusAct_apply] at h1
      have h2m : (((u2 ^ m : ℝˣ) : ℝ)) ≠ 1 := by
        simpa [u2] using two_zpow_ne_one hm
      have hf0 : f (m, n) = 0 := by
        have hmul : (((u2 ^ m : ℝˣ) : ℝ) - 1) * f (m, n) = 0 := by
          have h1' : ((u2 ^ m : ℝˣ) : ℝ) * f (m, n) = f (m, n) := by simpa using h1
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h2m)
      have hmn : (m, n) ≠ (0, 0) := by simp [hm]
      simp [ncOne, hmn, hf0]
  · rintro ⟨c, rfl⟩ u v
    unfold ncTorusAct ncOne
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index]
    · simp
    · simp [mul_zero, Finsupp.single_zero]

end OMA.P_mo_134675

theorem OMA.solution : type_of% @OMA.S_mo_134675.main := by
  refine ⟨⟨OMA.P_mo_134675.part1_subgroup, OMA.P_mo_134675.part1_quotient, fun k _ =>
    ⟨OMA.P_mo_134675.part1_matrix_gl k, fun hk => OMA.P_mo_134675.part1_matrix_diag k hk⟩⟩,
    OMA.P_mo_134675.part2_ck,
    ⟨fun k _ q => ⟨OMA.P_mo_134675.ncMul_assoc q,
      fun f => ⟨OMA.P_mo_134675.ncMul_one_left q f, OMA.P_mo_134675.ncMul_one_right q f⟩,
      OMA.P_mo_134675.ncMul_ncU_ncV q,
      ⟨by unfold ncTrace ncOne; simp, OMA.P_mo_134675.ncTrace_comm q⟩,
      OMA.P_mo_134675.ncMul_comm_iff q,
      fun u v => ⟨OMA.P_mo_134675.ncTorusAct_one u v,
        OMA.P_mo_134675.ncTorusAct_mul q u v,
        OMA.P_mo_134675.ncTorusAct_trace u v⟩⟩,
      fun k _ _ q hq f => OMA.P_mo_134675.part3_ncCenter q hq f,
      OMA.P_mo_134675.part3_ncTorus_inv⟩⟩
