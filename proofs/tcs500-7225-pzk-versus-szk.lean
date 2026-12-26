import OMAStatements.S_tcs500_7225_pzk_versus_szk

open OMA.S_tcs500_7225_pzk_versus_szk

namespace OMA_tcs500_7225_pzk_versus_szk_Proof

private lemma tvDist_nonneg {α : Type*} [Fintype α] (p q : α → ℚ) : 0 ≤ tvDist p q := by
  unfold tvDist
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private lemma tvDist_le_one {α : Type*} [Fintype α] {p q : α → ℚ}
    (hp : IsProbDist p) (hq : IsProbDist q) : tvDist p q ≤ 1 := by
  unfold tvDist
  have hsum : ∑ x : α, |p x - q x| ≤ 2 := by
    calc
      ∑ x : α, |p x - q x|
        ≤ ∑ x : α, (|p x| + |q x|) := by
          apply Finset.sum_le_sum
          intro x _
          exact abs_sub (p x) (q x)
      _ = ∑ x : α, (p x + q x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [abs_of_nonneg (hp.1 x), abs_of_nonneg (hq.1 x)]
      _ = (∑ x : α, p x) + (∑ x : α, q x) := Finset.sum_add_distrib
      _ = 1 + 1 := by rw [hp.2, hq.2]
      _ = 2 := by norm_num
  linarith

private lemma tvDist_eq_zero_iff {α : Type*} [Fintype α] (p q : α → ℚ) :
    tvDist p q = 0 ↔ p = q := by
  unfold tvDist
  constructor
  · intro h
    have hsum : ∑ x : α, |p x - q x| = 0 := by linarith
    have hall : ∀ x ∈ (Finset.univ : Finset α), |p x - q x| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg _)).mp hsum
    funext x
    have hx := hall x (Finset.mem_univ x)
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  · intro h
    subst h
    simp

private lemma pushKernel_isProbDist {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℚ} {K : α → β → ℚ} (hp : IsProbDist p) (hK : IsMarkovKernel K) :
    IsProbDist (pushKernel K p) := by
  constructor
  · intro y
    unfold pushKernel
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) ((hK x).1 y))
  · unfold pushKernel
    rw [Finset.sum_comm]
    calc
      ∑ x : α, ∑ y : β, p x * K x y
        = ∑ x : α, p x * ∑ y : β, K x y := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.mul_sum]
      _ = ∑ x : α, p x * 1 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [(hK x).2]
      _ = 1 := by simpa using hp.2

private lemma tvDist_pushKernel_le {α β : Type*} [Fintype α] [Fintype β]
    {p q : α → ℚ} {K : α → β → ℚ} (hK : IsMarkovKernel K) :
    tvDist (pushKernel K p) (pushKernel K q) ≤ tvDist p q := by
  unfold tvDist pushKernel
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    ∑ y : β, |(∑ x : α, p x * K x y) - (∑ x : α, q x * K x y)|
      = ∑ y : β, |∑ x : α, (p x - q x) * K x y| := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ ≤ ∑ y : β, ∑ x : α, |(p x - q x) * K x y| := by
        apply Finset.sum_le_sum
        intro y _
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : β, ∑ x : α, |p x - q x| * K x y := by
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        rw [abs_mul, abs_of_nonneg ((hK x).1 y)]
    _ = ∑ x : α, ∑ y : β, |p x - q x| * K x y := Finset.sum_comm
    _ = ∑ x : α, |p x - q x| * ∑ y : β, K x y := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
    _ = ∑ x : α, |p x - q x| := by
        apply Finset.sum_congr rfl
        intro x _
        rw [(hK x).2, mul_one]

private lemma pzk_subset_szk {X : Type} (L : X → Prop) (size : X → ℕ)
    {T : X → Type} [∀ x, Fintype (T x)] (realView : ∀ x, T x → ℚ) :
    HasPZK L realView → HasSZK L size realView := by
  rintro ⟨sim, hsim⟩
  refine ⟨sim, fun x hx => (hsim x hx).1, fun k => ⟨0, fun x hx _ => ?_⟩⟩
  rw [(hsim x hx).2]
  positivity

private lemma prodDist_isProbDist {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℚ} {q : β → ℚ} (hp : IsProbDist p) (hq : IsProbDist q) :
    IsProbDist (prodDist p q) := by
  constructor
  · intro xy
    exact mul_nonneg (hp.1 xy.1) (hq.1 xy.2)
  · unfold prodDist
    rw [Fintype.sum_prod_type]
    calc
      ∑ x : α, ∑ y : β, p x * q y
        = ∑ x : α, p x * ∑ y : β, q y := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.mul_sum]
      _ = ∑ x : α, p x * 1 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hq.2]
      _ = 1 := by simpa using hp.2

private lemma xorEven_isProbDist {α : Type*} [Fintype α] {p q : α → ℚ}
    (hp : IsProbDist p) (hq : IsProbDist q) : IsProbDist (xorEven p q) := by
  constructor
  · intro xy
    unfold xorEven
    have h1 := mul_nonneg (hp.1 xy.1) (hp.1 xy.2)
    have h2 := mul_nonneg (hq.1 xy.1) (hq.1 xy.2)
    linarith
  · unfold xorEven
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hpp : ∑ xy : α × α, p xy.1 * p xy.2 = 1 := (prodDist_isProbDist hp hp).2
    have hqq : ∑ xy : α × α, q xy.1 * q xy.2 = 1 := (prodDist_isProbDist hq hq).2
    rw [hpp, hqq]
    norm_num

private lemma xorOdd_isProbDist {α : Type*} [Fintype α] {p q : α → ℚ}
    (hp : IsProbDist p) (hq : IsProbDist q) : IsProbDist (xorOdd p q) := by
  constructor
  · intro xy
    unfold xorOdd
    have h1 := mul_nonneg (hp.1 xy.1) (hq.1 xy.2)
    have h2 := mul_nonneg (hq.1 xy.1) (hp.1 xy.2)
    linarith
  · unfold xorOdd
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hpq : ∑ xy : α × α, p xy.1 * q xy.2 = 1 := (prodDist_isProbDist hp hq).2
    have hqp : ∑ xy : α × α, q xy.1 * p xy.2 = 1 := (prodDist_isProbDist hq hp).2
    rw [hpq, hqp]
    norm_num

private lemma tvDist_xor_eq_sq {α : Type*} [Fintype α] (p q : α → ℚ) :
    tvDist (xorEven p q) (xorOdd p q) = (tvDist p q) ^ 2 := by
  unfold tvDist xorEven xorOdd
  rw [Fintype.sum_prod_type]
  have hterm : ∀ x y : α,
      |(1 / 2 : ℚ) * (p x * p y + q x * q y) - (1 / 2 : ℚ) * (p x * q y + q x * p y)| =
      (1 / 2 : ℚ) * (|p x - q x| * |p y - q y|) := by
    intro x y
    have hsub :
        (1 / 2 : ℚ) * (p x * p y + q x * q y) - (1 / 2 : ℚ) * (p x * q y + q x * p y) =
        (1 / 2 : ℚ) * ((p x - q x) * (p y - q y)) := by ring
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)]
  simp_rw [hterm]
  have hsum :
      ∑ x : α, ∑ y : α, (1 / 2 : ℚ) * (|p x - q x| * |p y - q y|) =
      (1 / 2 : ℚ) * ((∑ x : α, |p x - q x|) * (∑ y : α, |p y - q y|)) := by
    calc
      ∑ x : α, ∑ y : α, (1 / 2 : ℚ) * (|p x - q x| * |p y - q y|)
        = ∑ x : α, (1 / 2 : ℚ) * (|p x - q x| * ∑ y : α, |p y - q y|) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 / 2 : ℚ) * ∑ x : α, |p x - q x| * ∑ y : α, |p y - q y| := by
          rw [← Finset.mul_sum]
      _ = (1 / 2 : ℚ) * ((∑ x : α, |p x - q x|) * ∑ y : α, |p y - q y|) := by
          rw [← Finset.sum_mul]
  rw [hsum]
  ring

private lemma tvDist_prodDist_le {α β : Type*} [Fintype α] [Fintype β]
    {p₁ q₁ : α → ℚ} {p₂ q₂ : β → ℚ}
    (hq₁ : IsProbDist q₁) (hp₂ : IsProbDist p₂) :
    tvDist (prodDist p₁ p₂) (prodDist q₁ q₂) ≤ tvDist p₁ q₁ + tvDist p₂ q₂ := by
  unfold tvDist prodDist
  rw [Fintype.sum_prod_type]
  have hstep :
      ∑ x : α, ∑ y : β, |p₁ x * p₂ y - q₁ x * q₂ y| ≤
      (∑ x : α, |p₁ x - q₁ x|) + (∑ y : β, |p₂ y - q₂ y|) := by
    calc
      ∑ x : α, ∑ y : β, |p₁ x * p₂ y - q₁ x * q₂ y|
        ≤ ∑ x : α, ∑ y : β, (|p₁ x - q₁ x| * p₂ y + q₁ x * |p₂ y - q₂ y|) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          have hsplit : p₁ x * p₂ y - q₁ x * q₂ y =
              (p₁ x - q₁ x) * p₂ y + q₁ x * (p₂ y - q₂ y) := by ring
          rw [hsplit]
          calc
            |(p₁ x - q₁ x) * p₂ y + q₁ x * (p₂ y - q₂ y)|
              ≤ |(p₁ x - q₁ x) * p₂ y| + |q₁ x * (p₂ y - q₂ y)| := abs_add_le _ _
            _ = |p₁ x - q₁ x| * p₂ y + q₁ x * |p₂ y - q₂ y| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hp₂.1 y), abs_of_nonneg (hq₁.1 x)]
      _ = (∑ x : α, ∑ y : β, |p₁ x - q₁ x| * p₂ y) +
          (∑ x : α, ∑ y : β, q₁ x * |p₂ y - q₂ y|) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ x : α, |p₁ x - q₁ x| * ∑ y : β, p₂ y) +
          (∑ x : α, q₁ x * ∑ y : β, |p₂ y - q₂ y|) := by
          congr 1 <;> (apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum])
      _ = (∑ x : α, |p₁ x - q₁ x|) + (∑ y : β, |p₂ y - q₂ y|) := by
          simp_rw [hp₂.2, mul_one]
          rw [← Finset.sum_mul, hq₁.2, one_mul]
  linarith

private lemma permuteGraph_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (G : GraphMat n) :
    permuteGraph (τ * σ) G = permuteGraph τ (permuteGraph σ G) := by
  funext u v
  rfl

private lemma permuteGraph_one {n : ℕ} (G : GraphMat n) :
    permuteGraph (1 : Equiv.Perm (Fin n)) G = G := by
  funext u v
  rfl

private lemma perm_symm_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.symm * σ = 1 := by
  ext x
  simp

private lemma gmw_complete {n : ℕ} {G₀ G₁ : GraphMat n} {σ : Equiv.Perm (Fin n)}
    (hσ : permuteGraph σ G₀ = G₁) (ρ : Equiv.Perm (Fin n)) :
    gmwAcceptProb G₀ G₁ (permuteGraph ρ G₀) (fun b => if b then ρ * σ.symm else ρ) = 1 := by
  unfold gmwAcceptProb
  rw [Fintype.sum_bool]
  have ht : permuteGraph (ρ * σ.symm) G₁ = permuteGraph ρ G₀ := by
    rw [← hσ, ← permuteGraph_mul, mul_assoc, perm_symm_mul, mul_one]
  simp [ht]
  norm_num

private lemma gmwRealDist_isProbDist {n : ℕ} (G₀ : GraphMat n) (σ : Equiv.Perm (Fin n)) :
    IsProbDist (gmwRealDist G₀ σ) := by
  have hpos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  constructor
  · intro t
    unfold gmwRealDist
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro ρ _
    apply Finset.sum_nonneg
    intro b _
    split_ifs <;> norm_num
  · unfold gmwRealDist
    rw [← Finset.mul_sum]
    have hswap :
        ∑ t : GraphMat n × Bool × Equiv.Perm (Fin n),
          ∑ ρ : Equiv.Perm (Fin n), ∑ b : Bool,
            (if t = (permuteGraph ρ G₀, b, if b then ρ * σ.symm else ρ) then (1 : ℚ) else 0) =
        ∑ ρ : Equiv.Perm (Fin n), ∑ b : Bool, (1 : ℚ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ρ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp
    rw [hswap]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_bool]
    have hne : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := ne_of_gt hpos
    push_cast
    field_simp [hne]

private lemma gmwSimDist_isProbDist {n : ℕ} (G₀ G₁ : GraphMat n) :
    IsProbDist (gmwSimDist G₀ G₁) := by
  have hpos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  constructor
  · intro t
    unfold gmwSimDist
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro τ _
    apply Finset.sum_nonneg
    intro b _
    split_ifs <;> norm_num
  · unfold gmwSimDist
    rw [← Finset.mul_sum]
    have hswap :
        ∑ t : GraphMat n × Bool × Equiv.Perm (Fin n),
          ∑ τ : Equiv.Perm (Fin n), ∑ b : Bool,
            (if t = (permuteGraph τ (if b then G₁ else G₀), b, τ) then (1 : ℚ) else 0) =
        ∑ τ : Equiv.Perm (Fin n), ∑ b : Bool, (1 : ℚ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp
    rw [hswap]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_bool]
    have hne : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := ne_of_gt hpos
    push_cast
    field_simp [hne]

private lemma gmwRealDist_eq_sim {n : ℕ} {G₀ G₁ : GraphMat n} {σ : Equiv.Perm (Fin n)}
    (hσ : permuteGraph σ G₀ = G₁) :
    gmwRealDist G₀ σ = gmwSimDist G₀ G₁ := by
  funext t
  unfold gmwRealDist gmwSimDist
  congr 1
  simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight σ.symm) _ _ ?_
  intro ρ
  have h1 : permuteGraph (ρ * σ.symm) G₁ = permuteGraph ρ G₀ := by
    rw [← hσ, ← permuteGraph_mul, mul_assoc, perm_symm_mul, mul_one]
  change (if t = (permuteGraph ρ G₀, true, ρ * σ.symm) then (1 : ℚ) else 0) =
    if t = (permuteGraph (ρ * σ.symm) G₁, true, ρ * σ.symm) then 1 else 0
  rw [h1]

private lemma gmw_sound {n : ℕ} {G₀ G₁ : GraphMat n} (hno : ¬ AreIsomorphic G₀ G₁)
    (H : GraphMat n) (resp : Bool → Equiv.Perm (Fin n)) :
    gmwAcceptProb G₀ G₁ H resp ≤ 1 / 2 := by
  unfold gmwAcceptProb
  rw [Fintype.sum_bool]
  simp only [ite_true]
  by_cases h1 : permuteGraph (resp true) G₁ = H
  · have h0 : permuteGraph (resp false) G₀ ≠ H := by
      intro h0
      apply hno
      refine ⟨(resp true).symm * resp false, ?_⟩
      rw [permuteGraph_mul, h0, ← h1, ← permuteGraph_mul, perm_symm_mul, permuteGraph_one]
    simp [h1, h0]
  · simp only [h1, ↓reduceIte]
    by_cases h0 : permuteGraph (resp false) G₀ = H
    · simp [h0]
    · simp [h0]

end OMA_tcs500_7225_pzk_versus_szk_Proof

theorem OMA.solution : type_of% @OMA.S_tcs500_7225_pzk_versus_szk.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β _ _ p q K hp hq hK
    exact ⟨OMA_tcs500_7225_pzk_versus_szk_Proof.tvDist_nonneg p q,
      OMA_tcs500_7225_pzk_versus_szk_Proof.tvDist_le_one hp hq,
      OMA_tcs500_7225_pzk_versus_szk_Proof.tvDist_eq_zero_iff p q,
      OMA_tcs500_7225_pzk_versus_szk_Proof.pushKernel_isProbDist hp hK,
      OMA_tcs500_7225_pzk_versus_szk_Proof.tvDist_pushKernel_le hK⟩
  · intro X L size T _ realView h
    exact OMA_tcs500_7225_pzk_versus_szk_Proof.pzk_subset_szk L size realView h
  · intro α β _ _ p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂
    exact ⟨OMA_tcs500_7225_pzk_versus_szk_Proof.xorEven_isProbDist hp₁ hq₁,
      OMA_tcs500_7225_pzk_versus_szk_Proof.xorOdd_isProbDist hp₁ hq₁,
      OMA_tcs500_7225_pzk_versus_szk_Proof.tvDist_xor_eq_sq p₁ q₁,
      OMA_tcs500_7225_pzk_versus_szk_Proof.prodDist_isProbDist hp₁ hp₂,
      OMA_tcs500_7225_pzk_versus_szk_Proof.tvDist_prodDist_le hq₁ hp₂⟩
  · intro n G₀ G₁
    refine ⟨?_, ?_⟩
    · intro σ hσ
      refine ⟨OMA_tcs500_7225_pzk_versus_szk_Proof.gmw_complete hσ,
        OMA_tcs500_7225_pzk_versus_szk_Proof.gmwRealDist_isProbDist G₀ σ,
        OMA_tcs500_7225_pzk_versus_szk_Proof.gmwSimDist_isProbDist G₀ G₁, ?_⟩
      rw [OMA_tcs500_7225_pzk_versus_szk_Proof.gmwRealDist_eq_sim hσ]
      exact (OMA_tcs500_7225_pzk_versus_szk_Proof.tvDist_eq_zero_iff _ _).mpr rfl
    · intro hno H resp
      exact OMA_tcs500_7225_pzk_versus_szk_Proof.gmw_sound hno H resp
