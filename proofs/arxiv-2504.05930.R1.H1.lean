import OMAReductions.R_arxiv_2504_05930_R1
-- Credit: @faddat

/-!
# Classification of bordered `4x4` and `5x5` binary cores with `|det B| = 2` (step H1 of R1)

For `m = 4` and `m = 5`, every `{0, 1}`-matrix `B` with `|B.det| = 2` whose bordered `±1` matrix
`borderedCore B` is a te-interlace is normalized by row and column permutations so that:
- row `0` has minimum weight `w` (`1 ≤ w < m`) and is `[0, ..., 0, 1, ..., 1]`,
- column weights are nondecreasing on the `0`-block and on the `1`-block of row `0`,
- rows `1 .. m - 1` have strictly increasing `rowCode` and weight at least `w`.

Using `4`-row and `5`-row equimodularity of `borderedCore B`, exhaustive kernel verification
shows:
- for `m = 4`, no candidate exists (`False`);
- for `m = 5`, exactly `14` canonical matrices survive (all with `w = 2`), and each is explicitly
  equivalent to `OMA.S_arxiv_2504_05930.M₆`.
-/

namespace OMA.Proof_arxiv_2504_05930_R1_H1

open Matrix OMA.S_arxiv_2504_05930

section EquivInvariance

private lemma abs_eq_one_pm1 {x : ℤ} (hx : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases hx with rfl | rfl <;> rfl

private lemma mul_sq_eq_one_pm1 {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> rfl

private lemma mul_pm1' {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma mul_zos {s x : ℤ} (hs : s = 1 ∨ s = -1) (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    s * x = 0 ∨ s * x = 1 ∨ s * x = -1 := by
  rcases hs with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> simp

private lemma mem_range_signType_iff (z : ℤ) :
    z ∈ Set.range SignType.cast ↔ |z| ≤ 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> decide
  · intro hz
    have h1 : -1 ≤ z ∧ z ≤ 1 := abs_le.mp hz
    have hcases : z = 0 ∨ z = 1 ∨ z = -1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩

private lemma isEquivalent_symm' {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ} (h : IsEquivalent A B) : IsEquivalent B A := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  refine ⟨σ.symm, τ.symm, fun i => ε (σ.symm i), fun j => δ (τ.symm j),
    fun i => hε _, fun j => hδ _, fun i j => ?_⟩
  have h1 := hB (σ.symm i) (τ.symm j)
  rw [σ.apply_symm_apply, τ.apply_symm_apply] at h1
  have hε2 := mul_sq_eq_one_pm1 (hε (σ.symm i))
  have hδ2 := mul_sq_eq_one_pm1 (hδ (τ.symm j))
  calc A i j = (ε (σ.symm i) * ε (σ.symm i)) * (δ (τ.symm j) * δ (τ.symm j)) * A i j := by
        rw [hε2, hδ2]; ring
    _ = ε (σ.symm i) * δ (τ.symm j) * (ε (σ.symm i) * δ (τ.symm j) * A i j) := by ring
    _ = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by rw [← h1]

private lemma isEquivalent_trans' {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ} {C : Matrix (Fin p) (Fin p) ℤ}
    (h1 : IsEquivalent A B) (h2 : IsEquivalent B C) : IsEquivalent A C := by
  rcases h1 with ⟨σ₁, τ₁, ε₁, δ₁, hε₁, hδ₁, hB⟩
  rcases h2 with ⟨σ₂, τ₂, ε₂, δ₂, hε₂, hδ₂, hC⟩
  refine ⟨σ₂.trans σ₁, τ₂.trans τ₁,
    fun i => ε₂ i * ε₁ (σ₂ i), fun j => δ₂ j * δ₁ (τ₂ j),
    fun i => mul_pm1' (hε₂ i) (hε₁ (σ₂ i)),
    fun j => mul_pm1' (hδ₂ j) (hδ₁ (τ₂ j)),
    fun i j => ?_⟩
  rw [hC i j, hB (σ₂ i) (τ₂ j)]
  simp only [Equiv.trans_apply]
  ring

private lemma abs_det_submatrix_perm {r : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (α β : Equiv.Perm (Fin r)) :
    |(K.submatrix α β).det| = |K.det| := by
  have h1 : K.submatrix α β = (K.submatrix id β).submatrix α id := rfl
  rw [h1, Matrix.det_permute, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign α) with hα | hα <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign β) with hβ | hβ <;>
    simp [hα, hβ]

private lemma abs_det_resigned_sub' {r : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (α β : Equiv.Perm (Fin r)) (u v : Fin r → ℤ)
    (hu : ∀ x, u x = 1 ∨ u x = -1) (hv : ∀ y, v y = 1 ∨ v y = -1) :
    |(Matrix.of fun x y => u x * v y * K (α x) (β y)).det| = |K.det| := by
  have hmat : (Matrix.of fun x y => u x * v y * K (α x) (β y)) =
      Matrix.diagonal u * K.submatrix α β * Matrix.diagonal v := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hpu : |∏ x : Fin r, u x| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun x _ => abs_eq_one_pm1 (hu x)
  have hpv : |∏ y : Fin r, v y| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun y _ => abs_eq_one_pm1 (hv y)
  rw [abs_mul, abs_mul, hpu, hpv, one_mul, mul_one, abs_det_submatrix_perm]

private lemma abs_det_resigned_plain' {r : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (u v : Fin r → ℤ) (hu : ∀ x, u x = 1 ∨ u x = -1) (hv : ∀ y, v y = 1 ∨ v y = -1) :
    |(Matrix.of fun x y => u x * v y * K x y).det| = |K.det| :=
  abs_det_resigned_sub' K (Equiv.refl _) (Equiv.refl _) u v hu hv

private lemma rowsLinIndep_resigned' {k m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (ε : Fin m → ℤ) (δ : Fin n → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m) (hlin : RowsLinIndep (A.submatrix (σ ∘ f) id)) :
    RowsLinIndep (B.submatrix f id) := by
  rw [RowsLinIndep, Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc
  have hzero : (∑ x : Fin k, (c x * (ε (f x) : ℚ)) •
      (fun j : Fin n => (A ((σ ∘ f) x) j : ℚ))) = 0 := by
    ext j
    have hj := congrFun hc (τ.symm j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.submatrix_apply, id_eq] at hj ⊢
    have hδ_ne : (δ (τ.symm j) : ℚ) ≠ 0 := by
      rcases hδ (τ.symm j) with h | h <;> simp [h]
    have hsum : (∑ x : Fin k, c x * (B (f x) (τ.symm j) : ℚ)) =
        (δ (τ.symm j) : ℚ) * ∑ x : Fin k, c x * (ε (f x) : ℚ) * (A (σ (f x)) j : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hBx := hB (f x) (τ.symm j)
      rw [τ.apply_symm_apply] at hBx
      rw [hBx]
      push_cast
      ring
    rw [hj, eq_comm, mul_eq_zero] at hsum
    have hsum0 := hsum.resolve_left hδ_ne
    simpa [mul_assoc] using hsum0
  have hc' := hlin (fun x => c x * (ε (f x) : ℚ)) hzero
  intro x
  have hx := hc' x
  have hε_ne : (ε (f x) : ℚ) ≠ 0 := by
    rcases hε (f x) with h | h <;> simp [h]
  exact (mul_eq_zero.mp hx).resolve_right hε_ne

private lemma isEquimodular_resigned' {k m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (ε : Fin m → ℤ) (δ : Fin n → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m) (heq : IsEquimodular (A.submatrix (σ ∘ f) id)) :
    IsEquimodular (B.submatrix f id) := by
  refine ⟨rowsLinIndep_resigned' σ τ ε δ hε hδ hB f heq.1, ?_⟩
  intro g g' hg hg' hne hne'
  have hdet_g : |((B.submatrix f id).submatrix id g).det| =
      |((A.submatrix (σ ∘ f) id).submatrix id (τ ∘ g)).det| := by
    have hm : (B.submatrix f id).submatrix id g =
        Matrix.of fun x y => ε (f x) * δ (g y) * (A.submatrix (σ ∘ f) id).submatrix id (τ ∘ g) x y := by
      ext x y
      simp [hB]
    rw [hm]
    exact abs_det_resigned_sub' _ (Equiv.refl _) (Equiv.refl _) (ε ∘ f) (δ ∘ g)
      (fun x => hε (f x)) (fun y => hδ (g y))
  have hdet_g' : |((B.submatrix f id).submatrix id g').det| =
      |((A.submatrix (σ ∘ f) id).submatrix id (τ ∘ g')).det| := by
    have hm : (B.submatrix f id).submatrix id g' =
        Matrix.of fun x y => ε (f x) * δ (g' y) * (A.submatrix (σ ∘ f) id).submatrix id (τ ∘ g') x y := by
      ext x y
      simp [hB]
    rw [hm]
    exact abs_det_resigned_sub' _ (Equiv.refl _) (Equiv.refl _) (ε ∘ f) (δ ∘ g')
      (fun x => hε (f x)) (fun y => hδ (g' y))
  rw [hdet_g, hdet_g']
  have hneA : ((A.submatrix (σ ∘ f) id).submatrix id (τ ∘ g)).det ≠ 0 := by
    intro h0; apply hne; rw [← abs_eq_zero, hdet_g, h0, abs_zero]
  have hneA' : ((A.submatrix (σ ∘ f) id).submatrix id (τ ∘ g')).det ≠ 0 := by
    intro h0; apply hne'; rw [← abs_eq_zero, hdet_g', h0, abs_zero]
  exact heq.2 (τ ∘ g) (τ ∘ g') (τ.injective.comp hg) (τ.injective.comp hg') hneA hneA'

private lemma isTEInterlace_of_isEquivalent {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsEquivalent A B) (hA : IsTEInterlace A) : IsTEInterlace B := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  have hzosB : IsZeroOneSign B := fun i j => by
    rw [hB i j]
    exact mul_zos (mul_pm1' (hε i) (hδ j)) (hA.1.1 (σ i) (τ j))
  have htu_iff : ∀ {k : ℕ} (f : Fin k → Fin n),
      IsTUSet (B.submatrix f id) ↔ IsTUSet (A.submatrix (σ ∘ f) id) := by
    intro k f
    constructor
    · intro htu
      have hAeq : ∀ i j, A i j = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by
        intro i j
        have h1 := hB (σ.symm i) (τ.symm j)
        rw [σ.apply_symm_apply, τ.apply_symm_apply] at h1
        have hε2 := mul_sq_eq_one_pm1 (hε (σ.symm i))
        have hδ2 := mul_sq_eq_one_pm1 (hδ (τ.symm j))
        calc A i j = (ε (σ.symm i) * ε (σ.symm i)) * (δ (τ.symm j) * δ (τ.symm j)) * A i j := by
              rw [hε2, hδ2]; ring
          _ = ε (σ.symm i) * δ (τ.symm j) * (ε (σ.symm i) * δ (τ.symm j) * A i j) := by ring
          _ = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by rw [← h1]
      refine ⟨fun x y => hA.1.1 _ _, ?_, ?_⟩
      · have hσ : σ.symm ∘ (σ ∘ f) = f := by ext x; simp
        have hlinB := htu.2.1
        rw [← hσ] at hlinB
        exact rowsLinIndep_resigned' σ.symm τ.symm (fun i => ε (σ.symm i)) (fun j => δ (τ.symm j))
          (fun i => hε _) (fun j => hδ _) hAeq (σ ∘ f) hlinB
      · intro r p q hp hq
        rw [mem_range_signType_iff]
        have hm : (A.submatrix (σ ∘ f) id).submatrix p q =
            Matrix.of fun x y => ε (f (p x)) * δ (τ.symm (q y)) *
              (B.submatrix f id).submatrix p (τ.symm ∘ q) x y := by
          ext x y
          simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, Matrix.of_apply]
          have h := hAeq (σ (f (p x))) (q y)
          simp only [Equiv.symm_apply_apply] at h
          exact h
        rw [hm, abs_det_resigned_plain' _ _ _ (fun x => hε _) (fun y => hδ _)]
        exact (mem_range_signType_iff _).mp (htu.2.2 r p (τ.symm ∘ q) hp (τ.symm.injective.comp hq))
    · intro htuA
      refine ⟨fun x y => hzosB (f x) y,
        rowsLinIndep_resigned' σ τ ε δ hε hδ hB f htuA.2.1, ?_⟩
      intro r p q hp hq
      rw [mem_range_signType_iff]
      have hm : (B.submatrix f id).submatrix p q =
          Matrix.of fun x y => ε (f (p x)) * δ (q y) *
            (A.submatrix (σ ∘ f) id).submatrix p (τ ∘ q) x y := by
        ext x y
        simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, Matrix.of_apply]
        exact hB (f (p x)) (q y)
      rw [hm, abs_det_resigned_plain' _ _ _ (fun x => hε _) (fun y => hδ _)]
      exact (mem_range_signType_iff _).mp (htuA.2.2 r p (τ ∘ q) hp (τ.injective.comp hq))
  have hσ_id : σ ∘ id = σ := rfl
  refine ⟨⟨hzosB, ?_, ?_⟩, ?_, ?_⟩
  · have hlinA := hA.1.2.1
    rw [← Matrix.submatrix_id_id A] at hlinA
    have hσ' : (A.submatrix (σ ∘ id) id) = A.submatrix σ id := rfl
    have hlinσ : RowsLinIndep (A.submatrix (σ ∘ id) id) := by
      rw [hσ', RowsLinIndep, Fintype.linearIndependent_iff]
      rw [RowsLinIndep, Fintype.linearIndependent_iff] at hlinA
      intro c hc i
      have hsum : (∑ x : Fin n, c (σ.symm x) • fun j : Fin n => (A x j : ℚ)) = 0 := by
        rw [← Fintype.sum_equiv σ (fun x => c x • fun j : Fin n => (A (σ x) j : ℚ))
          (fun x => c (σ.symm x) • fun j : Fin n => (A x j : ℚ)) (fun x => by simp)]
        simpa only [Matrix.submatrix_apply, id_eq] using hc
      simpa using hlinA (fun x => c (σ.symm x)) hsum (σ i)
    simpa [Matrix.submatrix_id_id] using rowsLinIndep_resigned' σ τ ε δ hε hδ hB id hlinσ
  · intro k f hf hlinB
    have hσf : RowsLinIndep (A.submatrix (σ ∘ f) id) := by
      have hAeq : ∀ i j, A i j = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by
        intro i j
        have h1 := hB (σ.symm i) (τ.symm j)
        rw [σ.apply_symm_apply, τ.apply_symm_apply] at h1
        have hε2 := mul_sq_eq_one_pm1 (hε (σ.symm i))
        have hδ2 := mul_sq_eq_one_pm1 (hδ (τ.symm j))
        calc A i j = (ε (σ.symm i) * ε (σ.symm i)) * (δ (τ.symm j) * δ (τ.symm j)) * A i j := by
              rw [hε2, hδ2]; ring
          _ = ε (σ.symm i) * δ (τ.symm j) * (ε (σ.symm i) * δ (τ.symm j) * A i j) := by ring
          _ = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by rw [← h1]
      have hσ : σ.symm ∘ (σ ∘ f) = f := by ext x; simp
      rw [← hσ] at hlinB
      exact rowsLinIndep_resigned' σ.symm τ.symm (fun i => ε (σ.symm i)) (fun j => δ (τ.symm j))
        (fun i => hε _) (fun j => hδ _) hAeq (σ ∘ f) hlinB
    exact isEquimodular_resigned' σ τ ε δ hε hδ hB f (hA.1.2.2 k (σ ∘ f) (σ.injective.comp hf) hσf)
  · intro htuB
    apply hA.2.1
    rw [← Matrix.submatrix_id_id A]
    have hσB : IsTUSet (B.submatrix id id) := by simpa [Matrix.submatrix_id_id] using htuB
    have htuAσ := (htu_iff id).mp hσB
    refine ⟨hA.1.1, hA.1.2.1, ?_⟩
    intro k f g hf hg
    have := htuAσ.2.2 k (σ.symm ∘ f) g (σ.symm.injective.comp hf) hg
    have hsub_eq : (A.submatrix (σ ∘ id) id).submatrix (σ.symm ∘ f) g = A.submatrix f g := by
      ext x y; simp
    rwa [hsub_eq] at this
  · intro i j hij
    have hσij : σ i ≠ σ j := fun heq => hij (σ.injective heq)
    have hlaceA := hA.2.2 (σ i) (σ j) hσij
    have hcomp_ij : σ ∘ ![i, j] = ![σ i, σ j] := by
      ext x; fin_cases x <;> rfl
    rw [← hcomp_ij] at hlaceA
    refine ⟨⟨fun x y => hzosB _ _,
      rowsLinIndep_resigned' σ τ ε δ hε hδ hB ![i, j] hlaceA.1.2.1,
      fun k f hf hlin_f => ?_⟩, ?_, ?_⟩
    · have hAeq : ∀ a b, A a b = ε (σ.symm a) * δ (τ.symm b) * B (σ.symm a) (τ.symm b) := by
        intro a b
        have h1 := hB (σ.symm a) (τ.symm b)
        rw [σ.apply_symm_apply, τ.apply_symm_apply] at h1
        have hε2 := mul_sq_eq_one_pm1 (hε (σ.symm a))
        have hδ2 := mul_sq_eq_one_pm1 (hδ (τ.symm b))
        calc A a b = (ε (σ.symm a) * ε (σ.symm a)) * (δ (τ.symm b) * δ (τ.symm b)) * A a b := by
              rw [hε2, hδ2]; ring
          _ = ε (σ.symm a) * δ (τ.symm b) * (ε (σ.symm a) * δ (τ.symm b) * A a b) := by ring
          _ = ε (σ.symm a) * δ (τ.symm b) * B (σ.symm a) (τ.symm b) := by rw [← h1]
      have hlin_f' : RowsLinIndep (B.submatrix (![i, j] ∘ f) id) := by
        change RowsLinIndep (B.submatrix (![i, j] ∘ f) (id ∘ id))
        rw [← Matrix.submatrix_submatrix]
        exact hlin_f
      have hσ_comp : σ.symm ∘ (σ ∘ (![i, j] ∘ f)) = ![i, j] ∘ f := by ext x; simp
      rw [← hσ_comp] at hlin_f'
      have hlinA := rowsLinIndep_resigned' σ.symm τ.symm
        (fun a => ε (σ.symm a)) (fun b => δ (τ.symm b))
        (fun a => hε _) (fun b => hδ _) hAeq (σ ∘ (![i, j] ∘ f)) hlin_f'
      have hsub_eq : (A.submatrix (σ ∘ ![i, j]) id).submatrix f id =
          A.submatrix (σ ∘ (![i, j] ∘ f)) id := rfl
      rw [← hsub_eq] at hlinA
      have heqA := hlaceA.1.2.2 k f hf hlinA
      have heqB := isEquimodular_resigned' σ τ ε δ hε hδ hB (![i, j] ∘ f)
        (by
          change IsEquimodular (A.submatrix ((σ ∘ ![i, j]) ∘ f) id)
          exact heqA)
      change IsEquimodular ((B.submatrix ![i, j] id).submatrix f id)
      rw [Matrix.submatrix_submatrix]
      exact heqB
    · intro htu; exact hlaceA.2.1 ((htu_iff ![i, j]).mp htu)
    · intro k p hp hk0 hk2
      have hsub_p : (B.submatrix ![i, j] id).submatrix p id = B.submatrix (![i, j] ∘ p) id := rfl
      rw [hsub_p, htu_iff]
      have hA_p := hlaceA.2.2 k p hp hk0 hk2
      simpa [Function.comp_def] using hA_p

end EquivInvariance

section Canonicalization

private def borderedCore' {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j : Fin (m + 1) =>
    Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i

private lemma isEquivalent_borderedCore_perm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (σ τ : Equiv.Perm (Fin m)) :
    IsEquivalent (borderedCore' B) (borderedCore' (B.submatrix σ τ)) := by
  let σ' : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.cases 0 (fun i => (σ i).succ)
      invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
      left_inv := fun i => by cases i using Fin.cases <;> simp
      right_inv := fun i => by cases i using Fin.cases <;> simp }
  let τ' : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.cases 0 (fun j => (τ j).succ)
      invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
      left_inv := fun j => by cases j using Fin.cases <;> simp
      right_inv := fun j => by cases j using Fin.cases <;> simp }
  refine ⟨σ', τ', fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun i j => ?_⟩
  cases i using Fin.cases with
  | zero => simp [borderedCore', σ']
  | succ i' =>
    cases j using Fin.cases with
    | zero => simp [borderedCore', σ', τ']
    | succ j' => simp [borderedCore', σ', τ', Matrix.submatrix_apply]

private def rowWeight {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j => B i j = 1).card

private def colWeight {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i => B i j = 1).card

private def rowCode {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) : ℕ :=
  ∑ j : Fin m, if B i j = 1 then 2 ^ j.val else 0

private lemma sum_two_pow_eq : ∀ m : ℕ, (∑ j : Fin m, 2 ^ j.val) = 2 ^ m - 1
  | 0 => rfl
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_two_pow_eq m]
    have hpos : 0 < 2 ^ m := by positivity
    omega

private lemma rowCode_lt_two_pow {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    rowCode B i < 2 ^ m := by
  unfold rowCode
  have hle : (∑ j : Fin m, if B i j = 1 then 2 ^ j.val else 0) ≤ ∑ j : Fin m, 2 ^ j.val :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  rw [sum_two_pow_eq] at hle
  have hpos : 0 < 2 ^ m := by positivity
  omega

private lemma sum_two_pow_inj : ∀ (m : ℕ) (f g : Fin m → Bool),
    (∑ j : Fin m, if f j = true then 2 ^ j.val else 0) =
      (∑ j : Fin m, if g j = true then 2 ^ j.val else 0) → f = g
  | 0, f, g, _ => by funext j; exact j.elim0
  | m + 1, f, g, h => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have hlt (h' : Fin (m + 1) → Bool) :
        (∑ j : Fin m, if h' j.castSucc = true then 2 ^ j.val else 0) < 2 ^ m := by
      have hle : (∑ j : Fin m, if h' j.castSucc = true then 2 ^ j.val else 0) ≤
          ∑ j : Fin m, 2 ^ j.val :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      rw [sum_two_pow_eq] at hle
      have hpos : 0 < 2 ^ m := by positivity
      simpa using Nat.lt_of_le_of_lt hle (Nat.sub_lt hpos zero_lt_one)
    have hf_lt := hlt f
    have hg_lt := hlt g
    have hlast : f (Fin.last m) = g (Fin.last m) := by
      cases hf : f (Fin.last m) <;> cases hg : g (Fin.last m) <;>
        simp only [hf, hg, Bool.false_eq_true, ↓reduceIte, add_zero] at h
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    have hrest : (∑ j : Fin m, if f j.castSucc = true then 2 ^ j.val else 0) =
        (∑ j : Fin m, if g j.castSucc = true then 2 ^ j.val else 0) := by
      rw [hlast] at h
      omega
    have ih := sum_two_pow_inj m (fun j => f j.castSucc) (fun j => g j.castSucc) hrest
    funext j
    cases j using Fin.lastCases with
    | last => exact hlast
    | cast j' => exact congrFun ih j'

private lemma rowCode_inj_of_det_ne_zero {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (hdet : B.det ≠ 0) :
    Function.Injective (rowCode B) := by
  intro i₁ i₂ heq
  by_contra hne
  have hbool := sum_two_pow_inj m (fun j => decide (B i₁ j = 1)) (fun j => decide (B i₂ j = 1))
    (by simpa [rowCode] using heq)
  have hrow : B i₁ = B i₂ := by
    ext j
    have hj := congrFun hbool j
    rcases hB i₁ j with h1 | h1 <;> rcases hB i₂ j with h2 | h2 <;> simp [h1, h2] at hj ⊢
  exact hdet (Matrix.det_zero_of_row_eq hne hrow)

private lemma rowCode_pos_of_det_ne_zero {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (hdet : B.det ≠ 0) (i : Fin m) :
    0 < rowCode B i := by
  by_contra! h0
  have hz : rowCode B i = 0 := by omega
  have hrow : ∀ j : Fin m, B i j = 0 := by
    intro j
    have hle : (if B i j = 1 then 2 ^ j.val else 0) ≤ rowCode B i :=
      Finset.single_le_sum (f := fun k : Fin m => if B i k = 1 then 2 ^ k.val else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hz] at hle
    have h2 : 0 < 2 ^ j.val := by positivity
    rcases hB i j with h | h
    · exact h
    · exfalso; simp [h] at hle
  exact hdet (Matrix.det_eq_zero_of_row_eq_zero i hrow)

private lemma rowWeight_pos_of_det_ne_zero {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (hdet : B.det ≠ 0) (i : Fin m) :
    1 ≤ rowWeight B i := by
  by_contra! h0
  have hc : rowWeight B i = 0 := by omega
  have hempty : (Finset.univ.filter fun j => B i j = 1) = ∅ := Finset.card_eq_zero.mp hc
  have hrow : ∀ j : Fin m, B i j = 0 := by
    intro j
    rcases hB i j with h | h
    · exact h
    · exfalso
      have hj : j ∈ (Finset.univ.filter fun k => B i k = 1) := by simp [h]
      rw [hempty] at hj
      exact Finset.notMem_empty j hj
  exact hdet (Matrix.det_eq_zero_of_row_eq_zero i hrow)

private lemma rowWeight_lt_of_min {m : ℕ} (hm : 2 ≤ m) {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (hdet : B.det ≠ 0) {i₀ : Fin m}
    (hmin : ∀ i : Fin m, rowWeight B i₀ ≤ rowWeight B i) :
    rowWeight B i₀ < m := by
  by_contra! hge
  have hle : rowWeight B i₀ ≤ m :=
    (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => B i₀ j = 1)).trans_eq (by simp)
  have hall : ∀ i : Fin m, rowWeight B i = m := by
    intro i
    have hi := hmin i
    have hile : rowWeight B i ≤ m :=
      (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => B i j = 1)).trans_eq (by simp)
    omega
  have hentry : ∀ i j : Fin m, B i j = 1 := by
    intro i j
    have hcard : (Finset.univ.filter fun k => B i k = 1).card = (Finset.univ : Finset (Fin m)).card :=
      (hall i).trans (Fintype.card_fin m).symm
    have heq : (Finset.univ.filter fun k => B i k = 1) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    have hj : j ∈ Finset.univ.filter fun k => B i k = 1 := by rw [heq]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hrow : B ⟨0, by omega⟩ = B ⟨1, by omega⟩ := by ext j; rw [hentry, hentry]
  exact hdet (Matrix.det_zero_of_row_eq h01 hrow)

private lemma exists_canonical_perm {m : ℕ} (hm2 : 2 ≤ m) (hm5 : m ≤ 5)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (hdet : B.det ≠ 0) :
    ∃ (σ τ : Equiv.Perm (Fin m)) (w : ℕ),
      1 ≤ w ∧ w < m ∧
      let B' := B.submatrix σ τ
      (∀ j : Fin m, B' ⟨0, by omega⟩ j = if j.val < m - w then 0 else 1) ∧
      (∀ i : Fin m, w ≤ rowWeight B' i) ∧
      (∀ i₁ i₂ : Fin m, 0 < i₁.val → i₁ < i₂ → rowCode B' i₁ < rowCode B' i₂) ∧
      (∀ j₁ j₂ : Fin m, j₁ < j₂ → j₂.val < m - w → colWeight B' j₁ ≤ colWeight B' j₂) ∧
      (∀ j₁ j₂ : Fin m, m - w ≤ j₁.val → j₁ < j₂ → colWeight B' j₁ ≤ colWeight B' j₂) := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.univ.exists_min_image (rowWeight B) hne
  let w := rowWeight B i₀
  have hw1 : 1 ≤ w := rowWeight_pos_of_det_ne_zero hB hdet i₀
  have hwm : w < m := rowWeight_lt_of_min hm2 hB hdet (fun i => hi₀_min i (Finset.mem_univ i))
  let colKey : Fin m → ℕ := fun j =>
    (if B i₀ j = 1 then 1024 else 0) + colWeight B j * 16 + j.val
  have hcolKey_inj : Function.Injective colKey := by
    intro j₁ j₂ heq
    have hj1 : j₁.val < 16 := by omega
    have hj2 : j₂.val < 16 := by omega
    have hmod := congrArg (· % 16) heq
    dsimp [colKey] at hmod
    have hmod1 : ((if B i₀ j₁ = 1 then 1024 else 0) + colWeight B j₁ * 16 + j₁.val) % 16 = j₁.val := by
      split_ifs <;> omega
    have hmod2 : ((if B i₀ j₂ = 1 then 1024 else 0) + colWeight B j₂ * 16 + j₂.val) % 16 = j₂.val := by
      split_ifs <;> omega
    rw [hmod1, hmod2] at hmod
    exact Fin.ext hmod
  let eCol := (Finset.univ.image colKey).orderIsoOfFin
    (by rw [Finset.card_image_of_injective _ hcolKey_inj, Finset.card_univ, Fintype.card_fin])
  let τFun : Fin m → Fin m := fun k => Classical.choose (Finset.mem_image.mp (eCol k).2)
  have hτFun_spec (k : Fin m) : colKey (τFun k) = (eCol k).1 :=
    (Classical.choose_spec (Finset.mem_image.mp (eCol k).2)).2
  have hτFun_inj : Function.Injective τFun := by
    intro k₁ k₂ heq
    apply eCol.injective
    apply Subtype.ext
    rw [← hτFun_spec k₁, ← hτFun_spec k₂, heq]
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτFun_inj)
  have hτ_mono : ∀ {k₁ k₂ : Fin m}, k₁ < k₂ → colKey (τ k₁) < colKey (τ k₂) := by
    intro k₁ k₂ hlt
    change colKey (τFun k₁) < colKey (τFun k₂)
    rw [hτFun_spec, hτFun_spec]
    exact eCol.strictMono hlt
  let B₁ := B.submatrix id τ
  have hdet₁ : B₁.det ≠ 0 := by
    intro hz
    apply hdet
    rw [← abs_eq_zero] at hz ⊢
    change |B.det| = 0
    rw [← abs_det_submatrix_perm B (Equiv.refl _) τ]
    exact hz
  have hrow1_inj := rowCode_inj_of_det_ne_zero (fun i j => hB i (τ j)) hdet₁
  have hrow1_pos := rowCode_pos_of_det_ne_zero (fun i j => hB i (τ j)) hdet₁
  let rowKey : Fin m → ℕ := fun i => if i = i₀ then 0 else rowCode B₁ i + 1
  have hrowKey_inj : Function.Injective rowKey := by
    intro a b heq
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · exact ha.trans hb.symm
    · exfalso; simp [rowKey, ha, hb] at heq
    · exfalso; simp [rowKey, ha, hb] at heq
    · simp only [rowKey, ha, hb, ↓reduceIte, Nat.add_right_cancel_iff] at heq
      exact hrow1_inj heq
  let eRow := (Finset.univ.image rowKey).orderIsoOfFin
    (by rw [Finset.card_image_of_injective _ hrowKey_inj, Finset.card_univ, Fintype.card_fin])
  let σFun : Fin m → Fin m := fun k => Classical.choose (Finset.mem_image.mp (eRow k).2)
  have hσFun_spec (k : Fin m) : rowKey (σFun k) = (eRow k).1 :=
    (Classical.choose_spec (Finset.mem_image.mp (eRow k).2)).2
  have hσFun_inj : Function.Injective σFun := by
    intro k₁ k₂ heq
    apply eRow.injective
    apply Subtype.ext
    rw [← hσFun_spec k₁, ← hσFun_spec k₂, heq]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσFun_inj)
  have hσ_mono : ∀ {k₁ k₂ : Fin m}, k₁ < k₂ → rowKey (σ k₁) < rowKey (σ k₂) := by
    intro k₁ k₂ hlt
    change rowKey (σFun k₁) < rowKey (σFun k₂)
    rw [hσFun_spec, hσFun_spec]
    exact eRow.strictMono hlt
  have hσ0 : σ ⟨0, by omega⟩ = i₀ := by
    by_contra hne0
    have hex : ∃ k : Fin m, σ k = i₀ := σ.surjective i₀
    obtain ⟨k, hk⟩ := hex
    have hk0 : ⟨0, by omega⟩ < k := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le k.val)) (fun h => hne0 (h ▸ hk))
    have hlt := hσ_mono hk0
    simp only [rowKey, hk, ↓reduceIte, if_neg hne0] at hlt
    omega
  have hrow_i0_card : (Finset.univ.filter fun j : Fin m => B i₀ (τ j) = 1).card = w := by
    have hsub : (Finset.univ.filter fun j : Fin m => B i₀ (τ j) = 1) =
        (Finset.univ.filter fun j : Fin m => B i₀ j = 1).map ⟨τ.symm, τ.symm.injective⟩ := by
      ext j
      simp [Finset.mem_map, Equiv.apply_symm_apply]
    rw [hsub, Finset.card_map]
    rfl
  have hcol_small (j : Fin m) : colWeight B j * 16 + j.val < 1024 := by
    have hc : colWeight B j ≤ m :=
      (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => B i j = 1)).trans_eq (by simp)
    omega
  refine ⟨σ, τ, w, hw1, hwm, ?_, ?_, ?_, ?_, ?_⟩
  · have hmono01 : ∀ k₁ k₂ : Fin m, k₁ < k₂ → B i₀ (τ k₁) = 1 → B i₀ (τ k₂) = 1 := by
      intro k₁ k₂ hlt h1
      have hltKey := hτ_mono hlt
      have hs := hcol_small (τ k₂)
      dsimp [colKey] at hltKey
      rw [if_pos h1] at hltKey
      rcases hB i₀ (τ k₂) with h0 | h2
      · exfalso; simp [h0] at hltKey; omega
      · exact h2
    intro j
    change B (σ ⟨0, by omega⟩) (τ j) = _
    rw [hσ0]
    by_cases hj : j.val < m - w
    · rw [if_pos hj]
      rcases hB i₀ (τ j) with h0 | h1
      · exact h0
      · exfalso
        have hsub : {k : Fin m | j.val ≤ k.val}.toFinset ⊆ Finset.univ.filter (fun k => B i₀ (τ k) = 1) := by
          intro k hk
          simp only [Set.toFinset_setOf, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rcases eq_or_lt_of_le hk with heq | hlt
          · exact (Fin.ext heq) ▸ h1
          · exact hmono01 j k hlt h1
        have hc := Finset.card_le_card hsub
        rw [hrow_i0_card] at hc
        have hcount : ({k : Fin m | j.val ≤ k.val}.toFinset).card = m - j.val := by
          have heq : {k : Fin m | j.val ≤ k.val}.toFinset = Finset.univ.filter (fun k : Fin m => j.val ≤ k.val) := by
            ext k; simp
          rw [heq]
          have him : (Finset.univ.filter (fun k : Fin m => j.val ≤ k.val)).image Fin.val = Finset.Ico j.val m := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.isLt⟩
            · rintro ⟨h1x, h2x⟩; exact ⟨⟨x, h2x⟩, h1x, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
        rw [hcount] at hc
        omega
    · rw [if_neg hj]
      rcases hB i₀ (τ j) with h0 | h1
      · exfalso
        have hsub : Finset.univ.filter (fun k : Fin m => B i₀ (τ k) = 1) ⊆
            Finset.univ.filter (fun k : Fin m => j.val < k.val) := by
          intro k hk
          have hk1 : B i₀ (τ k) = 1 := (Finset.mem_filter.mp hk).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra! hkj
          rcases eq_or_lt_of_le hkj with heq | hlt
          · rw [Fin.ext heq] at hk1; rw [h0] at hk1; norm_num at hk1
          · have hk' := hmono01 k j hlt hk1
            rw [h0] at hk'; norm_num at hk'
        have hc := Finset.card_le_card hsub
        rw [hrow_i0_card] at hc
        have him : (Finset.univ.filter (fun k : Fin m => j.val < k.val)).image Fin.val =
            Finset.Ico (j.val + 1) m := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.isLt⟩
          · rintro ⟨h1x, h2x⟩; exact ⟨⟨x, h2x⟩, h1x, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico] at hc
        omega
      · exact h1
  · intro i
    have hrw : rowWeight (B.submatrix σ τ) i = rowWeight B (σ i) := by
      unfold rowWeight
      have hsub : (Finset.univ.filter fun j : Fin m => B.submatrix σ τ i j = 1) =
          (Finset.univ.filter fun j : Fin m => B (σ i) j = 1).map ⟨τ.symm, τ.symm.injective⟩ := by
        ext j
        rw [Finset.mem_filter, Finset.mem_map]
        simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Matrix.submatrix_apply,
          Finset.mem_filter, Equiv.symm_apply_eq]
        exact ⟨fun h => ⟨τ j, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
      rw [hsub, Finset.card_map]
    rw [hrw]
    exact hi₀_min (σ i) (Finset.mem_univ _)
  · intro i₁ i₂ hi₁ hlt
    have hi₁0 : σ i₁ ≠ i₀ := fun heq => by
      have h0 : i₁ = ⟨0, by omega⟩ := σ.injective (heq.trans hσ0.symm)
      rw [h0] at hi₁; simp at hi₁
    have hi₂0 : σ i₂ ≠ i₀ := fun heq => by
      have h0 : i₂ = ⟨0, by omega⟩ := σ.injective (heq.trans hσ0.symm)
      have := lt_trans hi₁ hlt
      rw [h0] at this; simp at this
    have hmono := hσ_mono hlt
    simp only [rowKey, if_neg hi₁0, if_neg hi₂0] at hmono
    change rowCode B₁ (σ i₁) < rowCode B₁ (σ i₂)
    omega
  · intro j₁ j₂ hlt hj₂
    have hcw (j : Fin m) : colWeight (B.submatrix σ τ) j = colWeight B (τ j) := by
      unfold colWeight
      have hsub : (Finset.univ.filter fun i : Fin m => B.submatrix σ τ i j = 1) =
          (Finset.univ.filter fun i : Fin m => B i (τ j) = 1).map ⟨σ.symm, σ.symm.injective⟩ := by
        ext i
        rw [Finset.mem_filter, Finset.mem_map]
        simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Matrix.submatrix_apply,
          Finset.mem_filter, Equiv.symm_apply_eq]
        exact ⟨fun h => ⟨σ i, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
      rw [hsub, Finset.card_map]
    rw [hcw, hcw]
    have hmono := hτ_mono hlt
    have h01 (j : Fin m) (hj : j.val < m - w) : B i₀ (τ j) = 0 := by
      have hlt0 : B i₀ (τ j) = 0 ∨ B i₀ (τ j) = 1 := hB i₀ (τ j)
      rcases hlt0 with h0 | h1
      · exact h0
      · exfalso
        have hsub : {k : Fin m | j.val ≤ k.val}.toFinset ⊆ Finset.univ.filter (fun k => B i₀ (τ k) = 1) := by
          intro k hk
          simp only [Set.toFinset_setOf, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rcases eq_or_lt_of_le hk with heq | hlt'
          · exact (Fin.ext heq) ▸ h1
          · have hltKey := hτ_mono hlt'
            have hs := hcol_small (τ k)
            dsimp [colKey] at hltKey
            rw [if_pos h1] at hltKey
            rcases hB i₀ (τ k) with h0' | h1'
            · exfalso; simp [h0'] at hltKey; omega
            · exact h1'
        have hc := Finset.card_le_card hsub
        rw [hrow_i0_card] at hc
        have him : ({k : Fin m | j.val ≤ k.val}.toFinset).image Fin.val = Finset.Ico j.val m := by
          ext x
          simp only [Set.toFinset_setOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.isLt⟩
          · rintro ⟨h1x, h2x⟩; exact ⟨⟨x, h2x⟩, h1x, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico] at hc
        omega
    have hj₁ : j₁.val < m - w := lt_trans hlt hj₂
    have h1 := h01 j₁ hj₁
    have h2 := h01 j₂ hj₂
    dsimp [colKey] at hmono
    rw [if_neg (by omega : B i₀ (τ j₁) ≠ 1), if_neg (by omega : B i₀ (τ j₂) ≠ 1)] at hmono
    have hlt1 : (τ j₁).val < 16 := by omega
    have hlt2 : (τ j₂).val < 16 := by omega
    omega
  · intro j₁ j₂ hj₁ hlt
    have hcw (j : Fin m) : colWeight (B.submatrix σ τ) j = colWeight B (τ j) := by
      unfold colWeight
      have hsub : (Finset.univ.filter fun i : Fin m => B.submatrix σ τ i j = 1) =
          (Finset.univ.filter fun i : Fin m => B i (τ j) = 1).map ⟨σ.symm, σ.symm.injective⟩ := by
        ext i
        rw [Finset.mem_filter, Finset.mem_map]
        simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Matrix.submatrix_apply,
          Finset.mem_filter, Equiv.symm_apply_eq]
        exact ⟨fun h => ⟨σ i, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
      rw [hsub, Finset.card_map]
    rw [hcw, hcw]
    have hmono := hτ_mono hlt
    have h01 (j : Fin m) (hj : m - w ≤ j.val) : B i₀ (τ j) = 1 := by
      rcases hB i₀ (τ j) with h0 | h1
      · exfalso
        have hsub : Finset.univ.filter (fun k : Fin m => B i₀ (τ k) = 1) ⊆
            Finset.univ.filter (fun k : Fin m => j.val < k.val) := by
          intro k hk
          have hk1 : B i₀ (τ k) = 1 := (Finset.mem_filter.mp hk).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra! hkj
          rcases eq_or_lt_of_le hkj with heq | hlt'
          · rw [Fin.ext heq] at hk1; rw [h0] at hk1; norm_num at hk1
          · have hltKey := hτ_mono hlt'
            have hs := hcol_small (τ j)
            dsimp [colKey] at hltKey
            rw [if_pos hk1] at hltKey
            simp [h0] at hltKey
            omega
        have hc := Finset.card_le_card hsub
        rw [hrow_i0_card] at hc
        have him : (Finset.univ.filter (fun k : Fin m => j.val < k.val)).image Fin.val =
            Finset.Ico (j.val + 1) m := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k.isLt⟩
          · rintro ⟨h1x, h2x⟩; exact ⟨⟨x, h2x⟩, h1x, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico] at hc
        omega
      · exact h1
    have hj₂ : m - w ≤ j₂.val := le_trans hj₁ (le_of_lt hlt)
    have h1 := h01 j₁ hj₁
    have h2 := h01 j₂ hj₂
    dsimp [colKey] at hmono
    rw [if_pos h1, if_pos h2] at hmono
    have hlt1 : (τ j₁).val < 16 := by omega
    have hlt2 : (τ j₂).val < 16 := by omega
    omega

end Canonicalization

section KernelAndBridge

private def bitAt (r j : Nat) : Int :=
  if Nat.testBit r j then 1 else 0

private def pmBitAt (r j : Nat) : Int :=
  if Nat.testBit r j then -1 else 1

private def popcount4 (r : Nat) : Nat :=
  (if Nat.testBit r 0 then 1 else 0) +
  (if Nat.testBit r 1 then 1 else 0) +
  (if Nat.testBit r 2 then 1 else 0) +
  (if Nat.testBit r 3 then 1 else 0)

private def popcount5 (r : Nat) : Nat :=
  popcount4 r + (if Nat.testBit r 4 then 1 else 0)

private def det3i (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

private def det4i
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Int) : Int :=
  (if a00 == 0 then 0 else a00 * det3i a11 a12 a13 a21 a22 a23 a31 a32 a33) -
  (if a01 == 0 then 0 else a01 * det3i a10 a12 a13 a20 a22 a23 a30 a32 a33) +
  (if a02 == 0 then 0 else a02 * det3i a10 a11 a13 a20 a21 a23 a30 a31 a33) -
  (if a03 == 0 then 0 else a03 * det3i a10 a11 a12 a20 a21 a22 a30 a31 a32)

private def det5i
    (a00 a01 a02 a03 a04
     a10 a11 a12 a13 a14
     a20 a21 a22 a23 a24
     a30 a31 a32 a33 a34
     a40 a41 a42 a43 a44 : Int) : Int :=
  (if a00 == 0 then 0 else a00 * det4i a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44) -
  (if a01 == 0 then 0 else a01 * det4i a10 a12 a13 a14 a20 a22 a23 a24 a30 a32 a33 a34 a40 a42 a43 a44) +
  (if a02 == 0 then 0 else a02 * det4i a10 a11 a13 a14 a20 a21 a23 a24 a30 a31 a33 a34 a40 a41 a43 a44) -
  (if a03 == 0 then 0 else a03 * det4i a10 a11 a12 a14 a20 a21 a22 a24 a30 a31 a32 a34 a40 a41 a42 a44) +
  (if a04 == 0 then 0 else a04 * det4i a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 a40 a41 a42 a43)

private lemma det3i_eq (M : Matrix (Fin 3) (Fin 3) ℤ) :
    det3i (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) = M.det := by
  rw [Matrix.det_fin_three]
  dsimp [det3i]
  ring

private lemma det4i_eq (M : Matrix (Fin 4) (Fin 4) ℤ) :
    det4i
      (M 0 0) (M 0 1) (M 0 2) (M 0 3)
      (M 1 0) (M 1 1) (M 1 2) (M 1 3)
      (M 2 0) (M 2 1) (M 2 2) (M 2 3)
      (M 3 0) (M 3 1) (M 3 2) (M 3 3) = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  dsimp [det4i]
  have hite (x y : ℤ) : (if x == 0 then 0 else x * y) = x * y := by
    by_cases hx : x = 0 <;> simp [hx]
  simp only [hite]
  simp only [det3i, Nat.zero_mod, pow_zero, one_mul,
    Nat.one_mod, pow_one, neg_mul]
  have s0 : (M.submatrix Fin.succ Fin.succ).det =
      det3i (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3) := by
    have h := det3i_eq (M.submatrix Fin.succ Fin.succ)
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h
    exact h.symm
  have s1 : (M.submatrix Fin.succ (1 : Fin 4).succAbove).det =
      det3i (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) := by
    have h := det3i_eq (M.submatrix Fin.succ (1 : Fin 4).succAbove)
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h
    exact h.symm
  have s2 : (M.submatrix Fin.succ (2 : Fin 4).succAbove).det =
      det3i (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3) := by
    have h := det3i_eq (M.submatrix Fin.succ (2 : Fin 4).succAbove)
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h
    exact h.symm
  have s3 : (M.submatrix Fin.succ (3 : Fin 4).succAbove).det =
      det3i (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2) := by
    have h := det3i_eq (M.submatrix Fin.succ (3 : Fin 4).succAbove)
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h
    exact h.symm
  rw [s0, s1, s2, s3]
  dsimp [det3i]
  ring

private lemma det5i_eq (M : Matrix (Fin 5) (Fin 5) ℤ) :
    det5i
      (M 0 0) (M 0 1) (M 0 2) (M 0 3) (M 0 4)
      (M 1 0) (M 1 1) (M 1 2) (M 1 3) (M 1 4)
      (M 2 0) (M 2 1) (M 2 2) (M 2 3) (M 2 4)
      (M 3 0) (M 3 1) (M 3 2) (M 3 3) (M 3 4)
      (M 4 0) (M 4 1) (M 4 2) (M 4 3) (M 4 4) = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  dsimp [det5i]
  have hite (x y : ℤ) : (if x == 0 then 0 else x * y) = x * y := by
    by_cases hx : x = 0 <;> simp [hx]
  simp only [hite]
  have s0 : (M.submatrix Fin.succ (0 : Fin 5).succAbove).det =
      det4i (M 1 1) (M 1 2) (M 1 3) (M 1 4) (M 2 1) (M 2 2) (M 2 3) (M 2 4)
        (M 3 1) (M 3 2) (M 3 3) (M 3 4) (M 4 1) (M 4 2) (M 4 3) (M 4 4) := by
    have h := det4i_eq (M.submatrix Fin.succ (0 : Fin 5).succAbove)
    simp only [Matrix.submatrix_apply] at h
    exact h.symm
  have s1 : (M.submatrix Fin.succ (1 : Fin 5).succAbove).det =
      det4i (M 1 0) (M 1 2) (M 1 3) (M 1 4) (M 2 0) (M 2 2) (M 2 3) (M 2 4)
        (M 3 0) (M 3 2) (M 3 3) (M 3 4) (M 4 0) (M 4 2) (M 4 3) (M 4 4) := by
    have h := det4i_eq (M.submatrix Fin.succ (1 : Fin 5).succAbove)
    simp only [Matrix.submatrix_apply] at h
    exact h.symm
  have s2 : (M.submatrix Fin.succ (2 : Fin 5).succAbove).det =
      det4i (M 1 0) (M 1 1) (M 1 3) (M 1 4) (M 2 0) (M 2 1) (M 2 3) (M 2 4)
        (M 3 0) (M 3 1) (M 3 3) (M 3 4) (M 4 0) (M 4 1) (M 4 3) (M 4 4) := by
    have h := det4i_eq (M.submatrix Fin.succ (2 : Fin 5).succAbove)
    simp only [Matrix.submatrix_apply] at h
    exact h.symm
  have s3 : (M.submatrix Fin.succ (3 : Fin 5).succAbove).det =
      det4i (M 1 0) (M 1 1) (M 1 2) (M 1 4) (M 2 0) (M 2 1) (M 2 2) (M 2 4)
        (M 3 0) (M 3 1) (M 3 2) (M 3 4) (M 4 0) (M 4 1) (M 4 2) (M 4 4) := by
    have h := det4i_eq (M.submatrix Fin.succ (3 : Fin 5).succAbove)
    simp only [Matrix.submatrix_apply] at h
    exact h.symm
  have s4 : (M.submatrix Fin.succ (4 : Fin 5).succAbove).det =
      det4i (M 1 0) (M 1 1) (M 1 2) (M 1 3) (M 2 0) (M 2 1) (M 2 2) (M 2 3)
        (M 3 0) (M 3 1) (M 3 2) (M 3 3) (M 4 0) (M 4 1) (M 4 2) (M 4 3) := by
    have h := det4i_eq (M.submatrix Fin.succ (4 : Fin 5).succAbove)
    simp only [Matrix.submatrix_apply] at h
    exact h.symm
  simp only [Fin.succAbove_zero] at s0 s1 s2 s3 s4 ⊢
  rw [s0, s1, s2, s3, s4]
  simp [Fin.val_zero]
  ring

private def det4b (r0 r1 r2 r3 : Nat) : Int :=
  det4i
    (bitAt r0 0) (bitAt r0 1) (bitAt r0 2) (bitAt r0 3)
    (bitAt r1 0) (bitAt r1 1) (bitAt r1 2) (bitAt r1 3)
    (bitAt r2 0) (bitAt r2 1) (bitAt r2 2) (bitAt r2 3)
    (bitAt r3 0) (bitAt r3 1) (bitAt r3 2) (bitAt r3 3)

private def det5b (r0 r1 r2 r3 r4 : Nat) : Int :=
  det5i
    (bitAt r0 0) (bitAt r0 1) (bitAt r0 2) (bitAt r0 3) (bitAt r0 4)
    (bitAt r1 0) (bitAt r1 1) (bitAt r1 2) (bitAt r1 3) (bitAt r1 4)
    (bitAt r2 0) (bitAt r2 1) (bitAt r2 2) (bitAt r2 3) (bitAt r2 4)
    (bitAt r3 0) (bitAt r3 1) (bitAt r3 2) (bitAt r3 3) (bitAt r3 4)
    (bitAt r4 0) (bitAt r4 1) (bitAt r4 2) (bitAt r4 3) (bitAt r4 4)

private def eq4RowGo (f : Nat → Nat → Int) (i0 i1 i2 i3 : Nat)
    (seen : Int) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (c0, c1, c2, c3) :: rest =>
    let d := Int.natAbs (det4i
      (f i0 c0) (f i0 c1) (f i0 c2) (f i0 c3)
      (f i1 c0) (f i1 c1) (f i1 c2) (f i1 c3)
      (f i2 c0) (f i2 c1) (f i2 c2) (f i2 c3)
      (f i3 c0) (f i3 c1) (f i3 c2) (f i3 c3))
    if d == 0 then eq4RowGo f i0 i1 i2 i3 seen rest
    else if seen == 0 then eq4RowGo f i0 i1 i2 i3 d rest
    else if (d : Int) == seen then eq4RowGo f i0 i1 i2 i3 seen rest
    else false

private def eq4Row (cols4 : List (Nat × Nat × Nat × Nat)) (f : Nat → Nat → Int)
    (i0 i1 i2 i3 : Nat) : Bool :=
  eq4RowGo f i0 i1 i2 i3 0 cols4

private def eq5RowGo (f : Nat → Nat → Int) (i0 i1 i2 i3 i4 : Nat)
    (seen : Int) : List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (c0, c1, c2, c3, c4) :: rest =>
    let d := Int.natAbs (det5i
      (f i0 c0) (f i0 c1) (f i0 c2) (f i0 c3) (f i0 c4)
      (f i1 c0) (f i1 c1) (f i1 c2) (f i1 c3) (f i1 c4)
      (f i2 c0) (f i2 c1) (f i2 c2) (f i2 c3) (f i2 c4)
      (f i3 c0) (f i3 c1) (f i3 c2) (f i3 c3) (f i3 c4)
      (f i4 c0) (f i4 c1) (f i4 c2) (f i4 c3) (f i4 c4))
    if d == 0 then eq5RowGo f i0 i1 i2 i3 i4 seen rest
    else if seen == 0 then eq5RowGo f i0 i1 i2 i3 i4 d rest
    else if (d : Int) == seen then eq5RowGo f i0 i1 i2 i3 i4 seen rest
    else false

private def eq5Row (f : Nat → Nat → Int) (i0 i1 i2 i3 i4 : Nat) : Bool :=
  eq5RowGo f i0 i1 i2 i3 i4 0
    [(0,1,2,3,4),(0,1,2,3,5),(0,1,2,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)]

private def check4Cand (r0 r1 r2 r3 : Nat) : Bool :=
  let d := det4b r0 r1 r2 r3
  if !(d == 2 || d == -2) then true
  else
    let f (i j : Nat) : Int :=
      if i == 0 || j == 0 then 1
      else
        let r := match i with | 1 => r0 | 2 => r1 | 3 => r2 | _ => r3
        pmBitAt r (j - 1)
    let cols4 := [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4)]
    !(cols4.all fun (a,b,c,e) => eq4Row cols4 f a b c e)

private def check4W (w r0 : Nat) : Bool :=
  let cands := (List.range 16).filter fun r => popcount4 r >= w && r != r0
  let rec go3 : List Nat → Bool
    | [] => true
    | r1 :: t1 =>
      let rec go2 : List Nat → Bool
        | [] => true
        | r2 :: t2 => t2.all (check4Cand r0 r1 r2) && go2 t2
      go2 t1 && go3 t1
  go3 cands

private def survivingTuples : List (Nat × Nat × Nat × Nat) :=
  [(3,5,10,20),(3,5,12,18),(3,6,9,20),(3,6,12,17),(5,6,9,18),(5,6,10,17),
   (5,20,23,30),(6,20,23,29),(9,18,29,30),(9,20,27,30),(10,17,29,30),
   (10,20,27,29),(12,17,27,30),(12,18,27,29)]

private def check5Cand (r0 r1 r2 r3 r4 : Nat) : Bool :=
  let d := det5b r0 r1 r2 r3 r4
  if !(d == 2 || d == -2) then true
  else
    let f (i j : Nat) : Int :=
      if i == 0 || j == 0 then 1
      else
        let r := match i with | 1 => r0 | 2 => r1 | 3 => r2 | 4 => r3 | _ => r4
        pmBitAt r (j - 1)
    let cols4 :=
      [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),
       (0,2,3,4),(0,2,3,5),(0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),
       (1,2,4,5),(1,3,4,5),(2,3,4,5)]
    let ok4 := cols4.all fun (a,b,c,e) => eq4Row cols4 f a b c e
    if !ok4 then true
    else
      let ok5 := [(0,1,2,3,4),(0,1,2,3,5),(0,1,2,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)].all
        fun (a,b,c,e,g) => eq5Row f a b c e g
      if !ok5 then true
      else r0 == 24 && survivingTuples.contains (r1, r2, r3, r4)

private def cwSorted (w r0 r1 r2 r3 r4 : Nat) : Bool :=
  let cw (j : Nat) : Nat :=
    (if Nat.testBit r0 j then 1 else 0) +
    (if Nat.testBit r1 j then 1 else 0) +
    (if Nat.testBit r2 j then 1 else 0) +
    (if Nat.testBit r3 j then 1 else 0) +
    (if Nat.testBit r4 j then 1 else 0)
  let c0 := cw 0; let c1 := cw 1; let c2 := cw 2; let c3 := cw 3; let c4 := cw 4
  match 5 - w with
  | 1 => c1 <= c2 && c2 <= c3 && c3 <= c4
  | 2 => c0 <= c1 && c2 <= c3 && c3 <= c4
  | 3 => c0 <= c1 && c1 <= c2 && c3 <= c4
  | 4 => c0 <= c1 && c1 <= c2 && c2 <= c3
  | _ => true

private def checkWRange (w r0 lo1 hi1 lo2 hi2 : Nat) : Bool :=
  let cands := (List.range 32).filter fun r => popcount5 r >= w && r != r0
  let rec go4 : List Nat → Bool
    | [] => true
    | r1 :: t1 =>
      if r1 < lo1 || r1 >= hi1 then go4 t1
      else
        let rec go3 : List Nat → Bool
          | [] => true
          | r2 :: t2 =>
            if r2 < lo2 || r2 >= hi2 then go3 t2
            else
              let rec go2 : List Nat → Bool
                | [] => true
                | r3 :: t3 =>
                  t3.all (fun r4 => !cwSorted w r0 r1 r2 r3 r4 || check5Cand r0 r1 r2 r3 r4) && go2 t3
              go2 t2 && go3 t2
        go3 t1 && go4 t1
  go4 cands

private lemma k4_w1 : check4W 1 8 = true := by decide
private lemma k4_w2 : check4W 2 12 = true := by decide
private lemma k4_w3 : check4W 3 14 = true := by decide

private lemma k5_w1_1a1 : checkWRange 1 16 0 2 0 4 = true := by decide
private lemma k5_w1_1a2 : checkWRange 1 16 0 2 4 7 = true := by decide
private lemma k5_w1_1a3 : checkWRange 1 16 0 2 7 10 = true := by decide
private lemma k5_w1_1b : checkWRange 1 16 0 2 10 20 = true := by decide
private lemma k5_w1_1c : checkWRange 1 16 0 2 20 32 = true := by decide
private lemma k5_w1_2a : checkWRange 1 16 2 4 0 16 = true := by decide
private lemma k5_w1_2b : checkWRange 1 16 2 4 16 32 = true := by decide
private lemma k5_w1_a3 : checkWRange 1 16 4 6 0 32 = true := by decide
private lemma k5_w1_a4a : checkWRange 1 16 6 7 0 32 = true := by decide
private lemma k5_w1_a4b : checkWRange 1 16 7 8 0 32 = true := by decide
private lemma k5_w1_b1 : checkWRange 1 16 8 10 0 32 = true := by decide
private lemma k5_w1_b2 : checkWRange 1 16 10 12 0 32 = true := by decide
private lemma k5_w1_b3 : checkWRange 1 16 12 14 0 32 = true := by decide
private lemma k5_w1_b4 : checkWRange 1 16 14 16 0 32 = true := by decide
private lemma k5_w1_c1 : checkWRange 1 16 16 18 0 32 = true := by decide
private lemma k5_w1_c2 : checkWRange 1 16 18 20 0 32 = true := by decide
private lemma k5_w1_c3 : checkWRange 1 16 20 22 0 32 = true := by decide
private lemma k5_w1_c4 : checkWRange 1 16 22 24 0 32 = true := by decide
private lemma k5_w1_d1 : checkWRange 1 16 24 28 0 32 = true := by decide
private lemma k5_w1_d2 : checkWRange 1 16 28 32 0 32 = true := by decide
private lemma k5_w2_3a : checkWRange 2 24 3 4 0 12 = true := by decide
private lemma k5_w2_3b : checkWRange 2 24 3 4 12 32 = true := by decide
private lemma k5_w2_5a : checkWRange 2 24 5 6 0 14 = true := by decide
private lemma k5_w2_5b : checkWRange 2 24 5 6 14 32 = true := by decide
private lemma k5_w2_rest1a : checkWRange 2 24 6 8 0 32 = true := by decide
private lemma k5_w2_rest1b : checkWRange 2 24 8 10 0 32 = true := by decide
private lemma k5_w2_rest2 : checkWRange 2 24 10 15 0 32 = true := by decide
private lemma k5_w2_rest3 : checkWRange 2 24 15 32 0 32 = true := by decide
private lemma k5_w3_a : checkWRange 3 28 0 13 0 32 = true := by decide
private lemma k5_w3_b : checkWRange 3 28 13 20 0 32 = true := by decide
private lemma k5_w3_c : checkWRange 3 28 20 32 0 32 = true := by decide
private lemma k5_w4 : checkWRange 4 30 0 32 0 32 = true := by decide

private lemma bool4_testBit : ∀ b0 b1 b2 b3 : Bool, ∀ j : Fin 4,
    Nat.testBit
      ((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) +
       (if b2 = true then 4 else 0) + (if b3 = true then 8 else 0)) j.val =
      (match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3) := by
  decide

private lemma bool4_popcount : ∀ b0 b1 b2 b3 : Bool,
    popcount4 ((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) +
      (if b2 = true then 4 else 0) + (if b3 = true then 8 else 0)) =
      (if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) +
      (if b2 = true then 1 else 0) + (if b3 = true then 1 else 0) := by
  decide

private lemma bool5_testBit : ∀ b0 b1 b2 b3 b4 : Bool, ∀ j : Fin 5,
    Nat.testBit
      ((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) +
       (if b2 = true then 4 else 0) + (if b3 = true then 8 else 0) +
       (if b4 = true then 16 else 0)) j.val =
      (match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4) := by
  decide

private lemma bool5_popcount : ∀ b0 b1 b2 b3 b4 : Bool,
    popcount5 ((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) +
      (if b2 = true then 4 else 0) + (if b3 = true then 8 else 0) +
      (if b4 = true then 16 else 0)) =
      (if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) +
      (if b2 = true then 1 else 0) + (if b3 = true then 1 else 0) +
      (if b4 = true then 1 else 0) := by
  decide

private lemma eq4RowGo_of_all_eq (f : Nat → Nat → Int) (i0 i1 i2 i3 : Nat) (v : Nat) :
    ∀ (seen : Int) (L : List (Nat × Nat × Nat × Nat)),
      (seen = 0 ∨ seen = (v : Int)) →
      (∀ t ∈ L, let d := Int.natAbs (det4i
        (f i0 t.1) (f i0 t.2.1) (f i0 t.2.2.1) (f i0 t.2.2.2)
        (f i1 t.1) (f i1 t.2.1) (f i1 t.2.2.1) (f i1 t.2.2.2)
        (f i2 t.1) (f i2 t.2.1) (f i2 t.2.2.1) (f i2 t.2.2.2)
        (f i3 t.1) (f i3 t.2.1) (f i3 t.2.2.1) (f i3 t.2.2.2));
        d ≠ 0 → d = v) →
      eq4RowGo f i0 i1 i2 i3 seen L = true
  | _, [], _, _ => rfl
  | seen, (c0, c1, c2, c3) :: rest, hseen, hall => by
    dsimp [eq4RowGo]
    set d := Int.natAbs (det4i
      (f i0 c0) (f i0 c1) (f i0 c2) (f i0 c3)
      (f i1 c0) (f i1 c1) (f i1 c2) (f i1 c3)
      (f i2 c0) (f i2 c1) (f i2 c2) (f i2 c3)
      (f i3 c0) (f i3 c1) (f i3 c2) (f i3 c3))
    have hd : d ≠ 0 → d = v := hall (c0, c1, c2, c3) (by simp)
    have hrest : ∀ t ∈ rest, _ := fun t ht => hall t (by simp [ht])
    by_cases hd0 : d = 0
    · rw [if_pos (by simp [hd0])]
      exact eq4RowGo_of_all_eq f i0 i1 i2 i3 v seen rest hseen hrest
    · rw [if_neg (by simp [hd0])]
      have hdv : d = v := hd hd0
      by_cases hs0 : seen = 0
      · rw [if_pos (by simp [hs0])]
        exact eq4RowGo_of_all_eq f i0 i1 i2 i3 v d rest (Or.inr (by simp [hdv])) hrest
      · rw [if_neg (by simp [hs0])]
        have hseq : seen = (v : Int) := hseen.resolve_left hs0
        rw [if_pos (by simp [hdv, hseq])]
        exact eq4RowGo_of_all_eq f i0 i1 i2 i3 v seen rest hseen hrest

private lemma eq5RowGo_of_all_eq (f : Nat → Nat → Int) (i0 i1 i2 i3 i4 : Nat) (v : Nat) :
    ∀ (seen : Int) (L : List (Nat × Nat × Nat × Nat × Nat)),
      (seen = 0 ∨ seen = (v : Int)) →
      (∀ t ∈ L, let d := Int.natAbs (det5i
        (f i0 t.1) (f i0 t.2.1) (f i0 t.2.2.1) (f i0 t.2.2.2.1) (f i0 t.2.2.2.2)
        (f i1 t.1) (f i1 t.2.1) (f i1 t.2.2.1) (f i1 t.2.2.2.1) (f i1 t.2.2.2.2)
        (f i2 t.1) (f i2 t.2.1) (f i2 t.2.2.1) (f i2 t.2.2.2.1) (f i2 t.2.2.2.2)
        (f i3 t.1) (f i3 t.2.1) (f i3 t.2.2.1) (f i3 t.2.2.2.1) (f i3 t.2.2.2.2)
        (f i4 t.1) (f i4 t.2.1) (f i4 t.2.2.1) (f i4 t.2.2.2.1) (f i4 t.2.2.2.2));
        d ≠ 0 → d = v) →
      eq5RowGo f i0 i1 i2 i3 i4 seen L = true
  | _, [], _, _ => rfl
  | seen, (c0, c1, c2, c3, c4) :: rest, hseen, hall => by
    dsimp [eq5RowGo]
    set d := Int.natAbs (det5i
      (f i0 c0) (f i0 c1) (f i0 c2) (f i0 c3) (f i0 c4)
      (f i1 c0) (f i1 c1) (f i1 c2) (f i1 c3) (f i1 c4)
      (f i2 c0) (f i2 c1) (f i2 c2) (f i2 c3) (f i2 c4)
      (f i3 c0) (f i3 c1) (f i3 c2) (f i3 c3) (f i3 c4)
      (f i4 c0) (f i4 c1) (f i4 c2) (f i4 c3) (f i4 c4))
    have hd : d ≠ 0 → d = v := hall (c0, c1, c2, c3, c4) (by simp)
    have hrest : ∀ t ∈ rest, _ := fun t ht => hall t (by simp [ht])
    by_cases hd0 : d = 0
    · rw [if_pos (by simp [hd0])]
      exact eq5RowGo_of_all_eq f i0 i1 i2 i3 i4 v seen rest hseen hrest
    · rw [if_neg (by simp [hd0])]
      have hdv : d = v := hd hd0
      by_cases hs0 : seen = 0
      · rw [if_pos (by simp [hs0])]
        exact eq5RowGo_of_all_eq f i0 i1 i2 i3 i4 v d rest (Or.inr (by simp [hdv])) hrest
      · rw [if_neg (by simp [hs0])]
        have hseq : seen = (v : Int) := hseen.resolve_left hs0
        rw [if_pos (by simp [hdv, hseq])]
        exact eq5RowGo_of_all_eq f i0 i1 i2 i3 i4 v seen rest hseen hrest

private lemma eq4Row_of_isTEInterlace {m : ℕ} (hm : m < 6) {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    (hte : IsTEInterlace A) (f : Nat → Nat → Int)
    (hf : ∀ i j : Fin (m + 1), A i j = f i.val j.val)
    (cols4 : List (Nat × Nat × Nat × Nat))
    (hcols : ∀ t ∈ cols4, t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧ t.2.2.2 < m + 1)
    {i0 i1 i2 i3 : Nat} (hi0 : i0 < i1) (hi1 : i1 < i2) (hi2 : i2 < i3) (hi3 : i3 < m + 1) :
    eq4Row cols4 f i0 i1 i2 i3 = true := by
  let rFn : Fin 4 → Fin (m + 1) :=
    ![⟨i0, by omega⟩, ⟨i1, by omega⟩, ⟨i2, by omega⟩, ⟨i3, by omega⟩]
  have hrInj : rFn.Injective := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [rFn, Fin.ext_iff] at hxy ⊢ <;> omega
  have heqMod : IsEquimodular (A.submatrix rFn id) :=
    hte.1.2.2 4 rFn hrInj (hte.1.2.1.comp rFn hrInj)
  let detOf (t : Nat × Nat × Nat × Nat) : Int :=
    det4i
      (f i0 t.1) (f i0 t.2.1) (f i0 t.2.2.1) (f i0 t.2.2.2)
      (f i1 t.1) (f i1 t.2.1) (f i1 t.2.2.1) (f i1 t.2.2.2)
      (f i2 t.1) (f i2 t.2.1) (f i2 t.2.2.1) (f i2 t.2.2.2)
      (f i3 t.1) (f i3 t.2.1) (f i3 t.2.2.1) (f i3 t.2.2.2)
  have hdet_eq (t : Nat × Nat × Nat × Nat) (ht : t ∈ cols4) :
      ∃ cFn : Fin 4 → Fin (m + 1), cFn.Injective ∧
        detOf t = ((A.submatrix rFn id).submatrix id cFn).det := by
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hcols t ht
    let cFn : Fin 4 → Fin (m + 1) :=
      ![⟨t.1, by omega⟩, ⟨t.2.1, by omega⟩, ⟨t.2.2.1, by omega⟩, ⟨t.2.2.2, by omega⟩]
    have hcInj : cFn.Injective := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [cFn, Fin.ext_iff] at hxy ⊢ <;> omega
    refine ⟨cFn, hcInj, ?_⟩
    have hm_eq := det4i_eq ((A.submatrix rFn id).submatrix id cFn)
    simp only [Matrix.submatrix_apply, id_eq, rFn, cFn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, hf] at hm_eq
    exact hm_eq
  by_cases hex : ∃ t ∈ cols4, Int.natAbs (detOf t) ≠ 0
  · obtain ⟨t₀, ht₀, hne₀⟩ := hex
    obtain ⟨c₀, hc₀, hdet₀⟩ := hdet_eq t₀ ht₀
    refine eq4RowGo_of_all_eq f i0 i1 i2 i3 (Int.natAbs (detOf t₀)) 0 cols4 (Or.inl rfl) ?_
    intro t ht
    dsimp only
    intro hne
    obtain ⟨c, hc, hdet⟩ := hdet_eq t ht
    have h0a : ((A.submatrix rFn id).submatrix id c).det ≠ 0 := by
      rw [← hdet]; exact Int.natAbs_ne_zero.mp hne
    have h0b : ((A.submatrix rFn id).submatrix id c₀).det ≠ 0 := by
      rw [← hdet₀]; exact Int.natAbs_ne_zero.mp hne₀
    have habs := heqMod.2 c c₀ hc hc₀ h0a h0b
    rw [← hdet, ← hdet₀] at habs
    have hnat := congrArg Int.natAbs habs
    simp only [Int.natAbs_abs] at hnat
    exact hnat
  · push Not at hex
    refine eq4RowGo_of_all_eq f i0 i1 i2 i3 0 0 cols4 (Or.inl rfl) ?_
    intro t ht
    dsimp only
    intro hne
    exact (hne (hex t ht)).elim

private lemma eq5Row_of_isTEInterlace {A : Matrix (Fin 6) (Fin 6) ℤ}
    (hte : IsTEInterlace A) (f : Nat → Nat → Int)
    (hf : ∀ i j : Fin 6, A i j = f i.val j.val)
    {i0 i1 i2 i3 i4 : Nat} (hi0 : i0 < i1) (hi1 : i1 < i2) (hi2 : i2 < i3) (hi3 : i3 < i4)
    (hi4 : i4 < 6) :
    eq5Row f i0 i1 i2 i3 i4 = true := by
  let cols5 : List (Nat × Nat × Nat × Nat × Nat) :=
    [(0,1,2,3,4),(0,1,2,3,5),(0,1,2,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)]
  have hcols : ∀ t ∈ cols5, t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧
      t.2.2.2.1 < t.2.2.2.2 ∧ t.2.2.2.2 < 6 := by decide
  let rFn : Fin 5 → Fin 6 :=
    ![⟨i0, by omega⟩, ⟨i1, by omega⟩, ⟨i2, by omega⟩, ⟨i3, by omega⟩, ⟨i4, by omega⟩]
  have hrInj : rFn.Injective := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [rFn, Fin.ext_iff] at hxy ⊢ <;> omega
  have heqMod : IsEquimodular (A.submatrix rFn id) :=
    hte.1.2.2 5 rFn hrInj (hte.1.2.1.comp rFn hrInj)
  let detOf (t : Nat × Nat × Nat × Nat × Nat) : Int :=
    det5i
      (f i0 t.1) (f i0 t.2.1) (f i0 t.2.2.1) (f i0 t.2.2.2.1) (f i0 t.2.2.2.2)
      (f i1 t.1) (f i1 t.2.1) (f i1 t.2.2.1) (f i1 t.2.2.2.1) (f i1 t.2.2.2.2)
      (f i2 t.1) (f i2 t.2.1) (f i2 t.2.2.1) (f i2 t.2.2.2.1) (f i2 t.2.2.2.2)
      (f i3 t.1) (f i3 t.2.1) (f i3 t.2.2.1) (f i3 t.2.2.2.1) (f i3 t.2.2.2.2)
      (f i4 t.1) (f i4 t.2.1) (f i4 t.2.2.1) (f i4 t.2.2.2.1) (f i4 t.2.2.2.2)
  have hdet_eq (t : Nat × Nat × Nat × Nat × Nat) (ht : t ∈ cols5) :
      ∃ cFn : Fin 5 → Fin 6, cFn.Injective ∧
        detOf t = ((A.submatrix rFn id).submatrix id cFn).det := by
    obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hcols t ht
    let cFn : Fin 5 → Fin 6 :=
      ![⟨t.1, by omega⟩, ⟨t.2.1, by omega⟩, ⟨t.2.2.1, by omega⟩, ⟨t.2.2.2.1, by omega⟩, ⟨t.2.2.2.2, by omega⟩]
    have hcInj : cFn.Injective := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [cFn, Fin.ext_iff] at hxy ⊢ <;> omega
    refine ⟨cFn, hcInj, ?_⟩
    have hm_eq := det5i_eq ((A.submatrix rFn id).submatrix id cFn)
    simp only [Matrix.submatrix_apply, id_eq, rFn, cFn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, hf] at hm_eq
    exact hm_eq
  by_cases hex : ∃ t ∈ cols5, Int.natAbs (detOf t) ≠ 0
  · obtain ⟨t₀, ht₀, hne₀⟩ := hex
    obtain ⟨c₀, hc₀, hdet₀⟩ := hdet_eq t₀ ht₀
    refine eq5RowGo_of_all_eq f i0 i1 i2 i3 i4 (Int.natAbs (detOf t₀)) 0 cols5 (Or.inl rfl) ?_
    intro t ht
    dsimp only
    intro hne
    obtain ⟨c, hc, hdet⟩ := hdet_eq t ht
    have h0a : ((A.submatrix rFn id).submatrix id c).det ≠ 0 := by
      rw [← hdet]; exact Int.natAbs_ne_zero.mp hne
    have h0b : ((A.submatrix rFn id).submatrix id c₀).det ≠ 0 := by
      rw [← hdet₀]; exact Int.natAbs_ne_zero.mp hne₀
    have habs := heqMod.2 c c₀ hc hc₀ h0a h0b
    rw [← hdet, ← hdet₀] at habs
    have hnat := congrArg Int.natAbs habs
    simp only [Int.natAbs_abs] at hnat
    exact hnat
  · push Not at hex
    refine eq5RowGo_of_all_eq f i0 i1 i2 i3 i4 0 0 cols5 (Or.inl rfl) ?_
    intro t ht
    dsimp only
    intro hne
    exact (hne (hex t ht)).elim

private lemma list_all_iff {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.all p = true ↔ ∀ x ∈ l, p x = true
  | [] => by simp
  | a :: t => by simp [list_all_iff p t]

private lemma check4W_elim {w r0 r1 r2 r3 : Nat}
    (hcheck : check4W w r0 = true)
    (hr1 : popcount4 r1 ≥ w ∧ r1 ≠ r0 ∧ r1 < 16)
    (hr2 : popcount4 r2 ≥ w ∧ r2 ≠ r0 ∧ r2 < 16)
    (hr3 : popcount4 r3 ≥ w ∧ r3 ≠ r0 ∧ r3 < 16)
    (h12 : r1 < r2) (h23 : r2 < r3) :
    check4Cand r0 r1 r2 r3 = true := by
  unfold check4W at hcheck
  set cands := (List.range 16).filter fun r => popcount4 r >= w && r != r0
  have hmem (r : Nat) (hr : popcount4 r ≥ w ∧ r ≠ r0 ∧ r < 16) : r ∈ cands := by
    simp [cands, List.mem_filter, List.mem_range, hr.1, hr.2.1, hr.2.2]
  have hsorted : cands.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  have go3_mem : ∀ l : List Nat, l.Pairwise (· < ·) → check4W.go3 r0 l = true →
      ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a < b → b < c → check4Cand r0 a b c = true := by
    intro l
    induction l with
    | nil => intro _ _ _ ha; exact (List.not_mem_nil ha).elim
    | cons x xs ih =>
      intro hp hgo a ha b hb c hc hab hbc
      dsimp [check4W.go3] at hgo
      obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp hgo
      have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      have hxlt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hp).1
      have go2_mem : ∀ l2 : List Nat, l2.Pairwise (· < ·) → check4W.go3.go2 r0 x l2 = true →
          ∀ u ∈ l2, ∀ v ∈ l2, u < v → check4Cand r0 x u v = true := by
        intro l2
        induction l2 with
        | nil => intro _ _ _ hu; exact (List.not_mem_nil hu).elim
        | cons y ys ihy =>
          intro hp2 hgo2 u hu v hv huv
          dsimp [check4W.go3.go2] at hgo2
          obtain ⟨hyall, hygo⟩ := Bool.and_eq_true_iff.mp hgo2
          have hys : ys.Pairwise (· < ·) := (List.pairwise_cons.mp hp2).2
          have hylt : ∀ z ∈ ys, y < z := (List.pairwise_cons.mp hp2).1
          rcases List.mem_cons.mp hu with rfl | hu'
          · rcases List.mem_cons.mp hv with rfl | hv'
            · omega
            · exact (list_all_iff _ ys).mp hyall v hv'
          · rcases List.mem_cons.mp hv with rfl | hv'
            · have := hylt u hu'; omega
            · exact ihy hys hygo u hu' v hv' huv
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by omega)
        have hc' : c ∈ xs := (List.mem_cons.mp hc).resolve_left (by omega)
        exact go2_mem xs hxs h2 b hb' c hc' hbc
      · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by have := hxlt a ha'; omega)
        have hc' : c ∈ xs := (List.mem_cons.mp hc).resolve_left (by have := hxlt a ha'; omega)
        exact ih hxs h3 a ha' b hb' c hc' hab hbc
  exact go3_mem cands hsorted hcheck r1 (hmem r1 hr1) r2 (hmem r2 hr2) r3 (hmem r3 hr3) h12 h23

private lemma checkWRange_elim {w r0 lo1 hi1 lo2 hi2 r1 r2 r3 r4 : Nat}
    (hcheck : checkWRange w r0 lo1 hi1 lo2 hi2 = true)
    (hr1 : popcount5 r1 ≥ w ∧ r1 ≠ r0 ∧ r1 < 32)
    (hr2 : popcount5 r2 ≥ w ∧ r2 ≠ r0 ∧ r2 < 32)
    (hr3 : popcount5 r3 ≥ w ∧ r3 ≠ r0 ∧ r3 < 32)
    (hr4 : popcount5 r4 ≥ w ∧ r4 ≠ r0 ∧ r4 < 32)
    (h12 : r1 < r2) (h23 : r2 < r3) (h34 : r3 < r4)
    (hlo1 : lo1 ≤ r1 ∧ r1 < hi1) (hlo2 : lo2 ≤ r2 ∧ r2 < hi2)
    (hcw : cwSorted w r0 r1 r2 r3 r4 = true) :
    check5Cand r0 r1 r2 r3 r4 = true := by
  unfold checkWRange at hcheck
  set cands := (List.range 32).filter fun r => popcount5 r >= w && r != r0
  have hmem (r : Nat) (hr : popcount5 r ≥ w ∧ r ≠ r0 ∧ r < 32) : r ∈ cands := by
    simp [cands, List.mem_filter, List.mem_range, hr.1, hr.2.1, hr.2.2]
  have hsorted : cands.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have go4_mem : ∀ l : List Nat, l.Pairwise (· < ·) →
      checkWRange.go4 w r0 lo1 hi1 lo2 hi2 l = true →
      ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l,
        a < b → b < c → c < d → lo1 ≤ a → a < hi1 → lo2 ≤ b → b < hi2 →
        cwSorted w r0 a b c d = true → check5Cand r0 a b c d = true := by
    intro l
    induction l with
    | nil => intro _ _ _ ha; exact (List.not_mem_nil ha).elim
    | cons x xs ih =>
      intro hp hgo a ha b hb c hc d hd hab hbc hcd hla hha hlb hhb hcw'
      dsimp [checkWRange.go4] at hgo
      have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      have hxlt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hp).1
      by_cases hskip : x < lo1 ∨ x ≥ hi1
      · rw [if_pos (by simp [hskip])] at hgo
        have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (by rintro rfl; omega)
        have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by have := hxlt a ha'; omega)
        have hc' : c ∈ xs := (List.mem_cons.mp hc).resolve_left (by have := hxlt a ha'; omega)
        have hd' : d ∈ xs := (List.mem_cons.mp hd).resolve_left (by have := hxlt a ha'; omega)
        exact ih hxs hgo a ha' b hb' c hc' d hd' hab hbc hcd hla hha hlb hhb hcw'
      · rw [if_neg (by simp [hskip])] at hgo
        obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp hgo
        rcases List.mem_cons.mp ha with rfl | ha'
        · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by omega)
          have hc' : c ∈ xs := (List.mem_cons.mp hc).resolve_left (by omega)
          have hd' : d ∈ xs := (List.mem_cons.mp hd).resolve_left (by omega)
          have go3_mem : ∀ l3 : List Nat, l3.Pairwise (· < ·) →
              checkWRange.go4.go3 w r0 lo2 hi2 a l3 = true →
              ∀ u ∈ l3, ∀ v ∈ l3, ∀ y ∈ l3, u < v → v < y → lo2 ≤ u → u < hi2 →
              cwSorted w r0 a u v y = true → check5Cand r0 a u v y = true := by
            intro l3
            induction l3 with
            | nil => intro _ _ _ hu; exact (List.not_mem_nil hu).elim
            | cons p ps ihp =>
              intro hp3 hgo3 u hu v hv y hy huv hvy hlu hhu hcwp
              dsimp [checkWRange.go4.go3] at hgo3
              have hps : ps.Pairwise (· < ·) := (List.pairwise_cons.mp hp3).2
              have hplt : ∀ z ∈ ps, p < z := (List.pairwise_cons.mp hp3).1
              by_cases hskip2 : p < lo2 ∨ p ≥ hi2
              · rw [if_pos (by simp [hskip2])] at hgo3
                have hu' : u ∈ ps := (List.mem_cons.mp hu).resolve_left (by rintro rfl; omega)
                have hv' : v ∈ ps := (List.mem_cons.mp hv).resolve_left (by have := hplt u hu'; omega)
                have hy' : y ∈ ps := (List.mem_cons.mp hy).resolve_left (by have := hplt u hu'; omega)
                exact ihp hps hgo3 u hu' v hv' y hy' huv hvy hlu hhu hcwp
              · rw [if_neg (by simp [hskip2])] at hgo3
                obtain ⟨h2, h3'⟩ := Bool.and_eq_true_iff.mp hgo3
                rcases List.mem_cons.mp hu with rfl | hu'
                · have hv' : v ∈ ps := (List.mem_cons.mp hv).resolve_left (by omega)
                  have hy' : y ∈ ps := (List.mem_cons.mp hy).resolve_left (by omega)
                  have go2_mem : ∀ l2 : List Nat, l2.Pairwise (· < ·) →
                      checkWRange.go4.go3.go2 w r0 a u l2 = true →
                      ∀ v' ∈ l2, ∀ y' ∈ l2, v' < y' → cwSorted w r0 a u v' y' = true →
                      check5Cand r0 a u v' y' = true := by
                    intro l2
                    induction l2 with
                    | nil => intro _ _ _ hv2; exact (List.not_mem_nil hv2).elim
                    | cons q qs ihq =>
                      intro hp2 hgo2 v' hv' y' hy' hvy' hcwq
                      dsimp [checkWRange.go4.go3.go2] at hgo2
                      obtain ⟨hqall, hqgo⟩ := Bool.and_eq_true_iff.mp hgo2
                      have hqs : qs.Pairwise (· < ·) := (List.pairwise_cons.mp hp2).2
                      have hqlt : ∀ z ∈ qs, q < z := (List.pairwise_cons.mp hp2).1
                      rcases List.mem_cons.mp hv' with rfl | hv''
                      · have hy'' : y' ∈ qs := (List.mem_cons.mp hy').resolve_left (by omega)
                        have hres := (list_all_iff _ qs).mp hqall y' hy''
                        simp [hcwq] at hres
                        exact hres
                      · have hy'' : y' ∈ qs := (List.mem_cons.mp hy').resolve_left (by have := hqlt v' hv''; omega)
                        exact ihq hqs hqgo v' hv'' y' hy'' hvy' hcwq
                  exact go2_mem ps hps h2 v hv' y hy' hvy hcwp
                · have hv' : v ∈ ps := (List.mem_cons.mp hv).resolve_left (by have := hplt u hu'; omega)
                  have hy' : y ∈ ps := (List.mem_cons.mp hy).resolve_left (by have := hplt u hu'; omega)
                  exact ihp hps h3' u hu' v hv' y hy' huv hvy hlu hhu hcwp
          exact go3_mem xs hxs h3 b hb' c hc' d hd' hbc hcd hlb hhb hcw'
        · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (by have := hxlt a ha'; omega)
          have hc' : c ∈ xs := (List.mem_cons.mp hc).resolve_left (by have := hxlt a ha'; omega)
          have hd' : d ∈ xs := (List.mem_cons.mp hd).resolve_left (by have := hxlt a ha'; omega)
          exact ih hxs h4 a ha' b hb' c hc' d hd' hab hbc hcd hla hha hlb hhb hcw'
  exact go4_mem cands hsorted hcheck r1 (hmem r1 hr1) r2 (hmem r2 hr2) r3 (hmem r3 hr3) r4 (hmem r4 hr4)
    h12 h23 h34 hlo1.1 hlo1.2 hlo2.1 hlo2.2 hcw

private lemma k5_w1_all {r1 r2 r3 r4 : Nat}
    (hr1 : popcount5 r1 ≥ 1 ∧ r1 ≠ 16 ∧ r1 < 32)
    (hr2 : popcount5 r2 ≥ 1 ∧ r2 ≠ 16 ∧ r2 < 32)
    (hr3 : popcount5 r3 ≥ 1 ∧ r3 ≠ 16 ∧ r3 < 32)
    (hr4 : popcount5 r4 ≥ 1 ∧ r4 ≠ 16 ∧ r4 < 32)
    (h12 : r1 < r2) (h23 : r2 < r3) (h34 : r3 < r4)
    (hcw : cwSorted 1 16 r1 r2 r3 r4 = true) :
    check5Cand 16 r1 r2 r3 r4 = true := by
  by_cases h2 : r1 < 2
  · by_cases h2a : r2 < 4
    · exact checkWRange_elim k5_w1_1a1 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨Nat.zero_le _, h2⟩ ⟨Nat.zero_le _, h2a⟩ hcw
    · by_cases h2a2 : r2 < 7
      · exact checkWRange_elim k5_w1_1a2 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨Nat.zero_le _, h2⟩ ⟨by omega, h2a2⟩ hcw
      · by_cases h2a3 : r2 < 10
        · exact checkWRange_elim k5_w1_1a3 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨Nat.zero_le _, h2⟩ ⟨by omega, h2a3⟩ hcw
        · by_cases h2b : r2 < 20
          · exact checkWRange_elim k5_w1_1b hr1 hr2 hr3 hr4 h12 h23 h34 ⟨Nat.zero_le _, h2⟩ ⟨by omega, h2b⟩ hcw
          · exact checkWRange_elim k5_w1_1c hr1 hr2 hr3 hr4 h12 h23 h34 ⟨Nat.zero_le _, h2⟩ ⟨by omega, hr2.2.2⟩ hcw
  · by_cases h4 : r1 < 4
    · by_cases h2a : r2 < 16
      · exact checkWRange_elim k5_w1_2a hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h4⟩ ⟨Nat.zero_le _, h2a⟩ hcw
      · exact checkWRange_elim k5_w1_2b hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h4⟩ ⟨by omega, hr2.2.2⟩ hcw
    · by_cases h6 : r1 < 6
      · exact checkWRange_elim k5_w1_a3 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h6⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
      · by_cases h7 : r1 < 7
        · exact checkWRange_elim k5_w1_a4a hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h7⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
        · by_cases h8 : r1 < 8
          · exact checkWRange_elim k5_w1_a4b hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h8⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
          · by_cases h10 : r1 < 10
            · exact checkWRange_elim k5_w1_b1 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h10⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
            · by_cases h12' : r1 < 12
              · exact checkWRange_elim k5_w1_b2 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h12'⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
              · by_cases h14 : r1 < 14
                · exact checkWRange_elim k5_w1_b3 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h14⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
                · by_cases h16 : r1 < 16
                  · exact checkWRange_elim k5_w1_b4 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h16⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
                  · by_cases h18 : r1 < 18
                    · exact checkWRange_elim k5_w1_c1 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h18⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
                    · by_cases h20 : r1 < 20
                      · exact checkWRange_elim k5_w1_c2 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h20⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
                      · by_cases h22 : r1 < 22
                        · exact checkWRange_elim k5_w1_c3 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h22⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
                        · by_cases h24 : r1 < 24
                          · exact checkWRange_elim k5_w1_c4 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h24⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
                          · by_cases h28 : r1 < 28
                            · exact checkWRange_elim k5_w1_d1 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, h28⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
                            · exact checkWRange_elim k5_w1_d2 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, hr1.2.2⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw

private lemma k5_w2_all {r1 r2 r3 r4 : Nat}
    (hr1 : popcount5 r1 ≥ 2 ∧ r1 ≠ 24 ∧ r1 < 32)
    (hr2 : popcount5 r2 ≥ 2 ∧ r2 ≠ 24 ∧ r2 < 32)
    (hr3 : popcount5 r3 ≥ 2 ∧ r3 ≠ 24 ∧ r3 < 32)
    (hr4 : popcount5 r4 ≥ 2 ∧ r4 ≠ 24 ∧ r4 < 32)
    (h12 : r1 < r2) (h23 : r2 < r3) (h34 : r3 < r4)
    (hcw : cwSorted 2 24 r1 r2 r3 r4 = true) :
    check5Cand 24 r1 r2 r3 r4 = true := by
  by_cases h3 : r1 = 3
  · by_cases h2b : r2 < 12
    · exact checkWRange_elim k5_w2_3a hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, by omega⟩ ⟨Nat.zero_le _, h2b⟩ hcw
    · exact checkWRange_elim k5_w2_3b hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, by omega⟩ ⟨by omega, hr2.2.2⟩ hcw
  · by_cases h5 : r1 = 5
    · by_cases h2b : r2 < 14
      · exact checkWRange_elim k5_w2_5a hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, by omega⟩ ⟨Nat.zero_le _, h2b⟩ hcw
      · exact checkWRange_elim k5_w2_5b hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, by omega⟩ ⟨by omega, hr2.2.2⟩ hcw
    · by_cases hlt10 : r1 < 10
      · have hge6 : 6 ≤ r1 := by
          have : ∀ r < 32, popcount5 r ≥ 2 → r ≠ 3 → r ≠ 5 → r < 10 → 6 ≤ r := by decide
          exact this _ hr1.2.2 hr1.1 h3 h5 hlt10
        by_cases hlt8 : r1 < 8
        · exact checkWRange_elim k5_w2_rest1a hr1 hr2 hr3 hr4 h12 h23 h34 ⟨hge6, hlt8⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
        · exact checkWRange_elim k5_w2_rest1b hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, hlt10⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
      · by_cases hlt15 : r1 < 15
        · exact checkWRange_elim k5_w2_rest2 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, hlt15⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
        · exact checkWRange_elim k5_w2_rest3 hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, hr1.2.2⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw

private lemma k5_w3_all {r1 r2 r3 r4 : Nat}
    (hr1 : popcount5 r1 ≥ 3 ∧ r1 ≠ 28 ∧ r1 < 32)
    (hr2 : popcount5 r2 ≥ 3 ∧ r2 ≠ 28 ∧ r2 < 32)
    (hr3 : popcount5 r3 ≥ 3 ∧ r3 ≠ 28 ∧ r3 < 32)
    (hr4 : popcount5 r4 ≥ 3 ∧ r4 ≠ 28 ∧ r4 < 32)
    (h12 : r1 < r2) (h23 : r2 < r3) (h34 : r3 < r4)
    (hcw : cwSorted 3 28 r1 r2 r3 r4 = true) :
    check5Cand 28 r1 r2 r3 r4 = true := by
  by_cases hlt13 : r1 < 13
  · exact checkWRange_elim k5_w3_a hr1 hr2 hr3 hr4 h12 h23 h34 ⟨Nat.zero_le _, hlt13⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
  · by_cases hlt20 : r1 < 20
    · exact checkWRange_elim k5_w3_b hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, hlt20⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw
    · exact checkWRange_elim k5_w3_c hr1 hr2 hr3 hr4 h12 h23 h34 ⟨by omega, hr1.2.2⟩ ⟨Nat.zero_le _, hr2.2.2⟩ hcw

private lemma check5Cand_elim {r0 r1 r2 r3 r4 : Nat}
    (hck : check5Cand r0 r1 r2 r3 r4 = true)
    (hd : (det5b r0 r1 r2 r3 r4 == 2 || det5b r0 r1 r2 r3 r4 == -2) = true)
    (h4 : (([(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),
        (0,2,3,4),(0,2,3,5),(0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),
        (1,2,4,5),(1,3,4,5),(2,3,4,5)] : List (Nat × Nat × Nat × Nat)).all
        fun (a,b,c,e) => eq4Row
          [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),
           (0,2,3,4),(0,2,3,5),(0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),
           (1,2,4,5),(1,3,4,5),(2,3,4,5)]
          (fun i j => if i == 0 || j == 0 then 1 else
            pmBitAt (match i with | 1 => r0 | 2 => r1 | 3 => r2 | 4 => r3 | _ => r4) (j - 1))
          a b c e) = true)
    (h5 : (([(0,1,2,3,4),(0,1,2,3,5),(0,1,2,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)] :
        List (Nat × Nat × Nat × Nat × Nat)).all fun (a,b,c,e,g) =>
      eq5Row (fun i j => if i == 0 || j == 0 then 1 else
        pmBitAt (match i with | 1 => r0 | 2 => r1 | 3 => r2 | 4 => r3 | _ => r4) (j - 1))
        a b c e g) = true) :
    r0 = 24 ∧ (r1, r2, r3, r4) ∈ survivingTuples := by
  dsimp only [check5Cand] at hck
  rw [hd] at hck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
  rw [h4] at hck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
  rw [h5] at hck
  simpa using hck

end KernelAndBridge

section Witnesses

private def equivFromFin6 (σf τf : Fin 6 → Fin 6) (ε δ : Fin 6 → ℤ)
    (r0 r1 r2 r3 r4 : Nat)
    (hσ : σf.Injective) (hτ : τf.Injective)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (heq : ∀ i j : Fin 6,
      (if i.val == 0 || j.val == 0 then (1 : ℤ)
       else pmBitAt (match i.val with | 1 => r0 | 2 => r1 | 3 => r2 | 4 => r3 | _ => r4) (j.val - 1)) =
      ε i * δ j * M₆ (σf i) (τf j)) :
    ∀ B : Matrix (Fin 5) (Fin 5) ℤ,
      (∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4) j.val) →
      IsEquivalent M₆ (borderedCore' B) := by
  intro B hB
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ)
  let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτ)
  refine ⟨σ, τ, ε, δ, hε, hδ, fun i j => ?_⟩
  cases i using Fin.cases with
  | zero =>
    have h1 := heq 0 j
    simp only [Fin.val_zero, beq_self_eq_true, Bool.true_or, ↓reduceIte] at h1
    simpa [borderedCore', show σ 0 = σf 0 from rfl, show τ j = τf j from rfl] using h1
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      have h1 := heq i'.succ 0
      simp only [Fin.val_zero, beq_self_eq_true, Bool.or_true, ↓reduceIte] at h1
      simpa [borderedCore', show σ i'.succ = σf i'.succ from rfl, show τ 0 = τf 0 from rfl] using h1
    | succ j' =>
      have h1 := heq i'.succ j'.succ
      have h0 : ((i'.succ : Fin 6).val == 0 || (j'.succ : Fin 6).val == 0) = false := by simp
      rw [h0] at h1
      dsimp at h1
      have hσi : σ i'.succ = σf i'.succ := rfl
      have hτj : τ j'.succ = τf j'.succ := rfl
      rw [hσi, hτj, ← h1]
      simp only [borderedCore', Matrix.of_apply, Fin.cases_succ, Fin.val_succ, Nat.add_sub_cancel]
      rw [hB i' j']
      fin_cases i' <;> (simp [bitAt, pmBitAt]; split_ifs <;> ring)

private lemma wit_1 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 3 | 2 => 5 | 3 => 10 | _ => 20) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 2, 4, 5, 3, 1] ![0, 1, 2, 5, 3, 4] ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
    24 3 5 10 20 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_2 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 3 | 2 => 5 | 3 => 12 | _ => 18) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 2, 4, 5, 1, 3] ![0, 1, 2, 5, 4, 3] ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
    24 3 5 12 18 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_3 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 3 | 2 => 6 | 3 => 9 | _ => 20) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 1, 4, 3, 5, 2] ![0, 1, 2, 3, 5, 4] ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
    24 3 6 9 20 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_4 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 3 | 2 => 6 | 3 => 12 | _ => 17) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 1, 4, 3, 2, 5] ![0, 1, 2, 3, 4, 5] ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
    24 3 6 12 17 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_5 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 5 | 2 => 6 | 3 => 9 | _ => 18) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 1, 4, 3, 5, 2] ![0, 1, 3, 2, 5, 4] ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
    24 5 6 9 18 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_6 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 5 | 2 => 6 | 3 => 10 | _ => 17) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 1, 4, 3, 2, 5] ![0, 1, 3, 2, 4, 5] ![1, 1, 1, 1, 1, 1] ![1, 1, 1, 1, 1, 1]
    24 5 6 10 17 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_7 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 5 | 2 => 20 | 3 => 23 | _ => 30) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 1, 3, 2, 5, 4] ![1, 2, 0, 3, 5, 4] ![1, 1, 1, 1, -1, -1] ![1, 1, 1, 1, 1, 1]
    24 5 20 23 30 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_8 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 6 | 2 => 20 | 3 => 23 | _ => 29) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 1, 3, 2, 5, 4] ![1, 0, 2, 3, 5, 4] ![1, 1, 1, 1, -1, -1] ![1, 1, 1, 1, 1, 1]
    24 6 20 23 29 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_9 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 9 | 2 => 18 | 3 => 29 | _ => 30) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 2, 3, 1, 5, 4] ![1, 2, 5, 0, 3, 4] ![1, 1, 1, 1, -1, -1] ![1, 1, 1, 1, 1, 1]
    24 9 18 29 30 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_10 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 9 | 2 => 20 | 3 => 27 | _ => 30) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 2, 3, 1, 5, 4] ![1, 2, 0, 5, 3, 4] ![1, 1, 1, 1, -1, -1] ![1, 1, 1, 1, 1, 1]
    24 9 20 27 30 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_11 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 10 | 2 => 17 | 3 => 29 | _ => 30) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 2, 1, 3, 5, 4] ![1, 2, 5, 0, 4, 3] ![1, 1, 1, 1, -1, -1] ![1, 1, 1, 1, 1, 1]
    24 10 17 29 30 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_12 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 10 | 2 => 20 | 3 => 27 | _ => 29) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 2, 3, 1, 5, 4] ![1, 0, 2, 5, 3, 4] ![1, 1, 1, 1, -1, -1] ![1, 1, 1, 1, 1, 1]
    24 10 20 27 29 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_13 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 12 | 2 => 17 | 3 => 27 | _ => 30) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 2, 1, 3, 5, 4] ![1, 2, 0, 5, 4, 3] ![1, 1, 1, 1, -1, -1] ![1, 1, 1, 1, 1, 1]
    24 12 17 27 30 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

private lemma wit_14 (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j : Fin 5, B i j = bitAt (match i.val with | 0 => 24 | 1 => 12 | 2 => 18 | 3 => 27 | _ => 29) j.val) :
    IsEquivalent M₆ (borderedCore' B) :=
  equivFromFin6 ![0, 2, 1, 3, 5, 4] ![1, 0, 2, 5, 4, 3] ![1, 1, 1, 1, -1, -1] ![1, 1, 1, 1, 1, 1]
    24 12 18 27 29 (by decide) (by decide) (by decide) (by decide) (by decide) B hB

end Witnesses

end OMA.Proof_arxiv_2504_05930_R1_H1

open Matrix OMA.S_arxiv_2504_05930 OMA.Proof_arxiv_2504_05930_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2504_05930_R1.H1 := by
  intro m hm B hB hdet hte
  have hB_ne : B.det ≠ 0 := by intro hz; rw [hz, abs_zero] at hdet; norm_num at hdet
  rcases hm with rfl | rfl
  · exfalso
    obtain ⟨σ, τ, w, hw1, hw4, hrow0, hwg, hrc, _, _⟩ :=
      exists_canonical_perm (m := 4) (by omega) (by omega) B hB hB_ne
    let B' := B.submatrix σ τ
    have hB'01 : ∀ i j : Fin 4, B' i j = 0 ∨ B' i j = 1 := fun i j => hB (σ i) (τ j)
    have hdet' : |B'.det| = 2 := by rw [abs_det_submatrix_perm]; exact hdet
    have hB'_ne : B'.det ≠ 0 := by intro hz; rw [hz, abs_zero] at hdet'; norm_num at hdet'
    have heqB : IsEquivalent (borderedCore' B) (borderedCore' B') := isEquivalent_borderedCore_perm B σ τ
    have hte' : IsTEInterlace (borderedCore' B') := isTEInterlace_of_isEquivalent heqB hte
    have hrow_code_spec (i : Fin 4) :
        (∀ j : Fin 4, B' i j = bitAt (rowCode B' i) j.val ∧
          1 - 2 * B' i j = pmBitAt (rowCode B' i) j.val) ∧
        popcount4 (rowCode B' i) = rowWeight B' i := by
      have hc : rowCode B' i =
          (if decide (B' i 0 = 1) = true then 1 else 0) +
          (if decide (B' i 1 = 1) = true then 2 else 0) +
          (if decide (B' i 2 = 1) = true then 4 else 0) +
          (if decide (B' i 3 = 1) = true then 8 else 0) := by
        simp [rowCode, Fin.sum_univ_four]
      rw [hc]
      refine ⟨fun j => ?_, ?_⟩
      · have htb := bool4_testBit (decide (B' i 0 = 1)) (decide (B' i 1 = 1))
          (decide (B' i 2 = 1)) (decide (B' i 3 = 1)) j
        dsimp [bitAt, pmBitAt]
        rw [htb]
        rcases hB'01 i j with h | h <;> fin_cases j <;> (dsimp at h; simp [h])
      · rw [bool4_popcount]
        unfold rowWeight
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_four]
        simp
    have hrc0 : rowCode B' 0 = (if w = 1 then 8 else if w = 2 then 12 else 14) := by
      have hw123 : w = 1 ∨ w = 2 ∨ w = 3 := by omega
      have hr0_vals : ∀ j : Fin 4, B' 0 j = if j.val < 4 - w then 0 else 1 := hrow0
      rcases hw123 with rfl | rfl | rfl <;>
        simp [rowCode, Fin.sum_univ_four, hr0_vals]
    have hdet4b : det4b (rowCode B' 0) (rowCode B' 1) (rowCode B' 2) (rowCode B' 3) = B'.det := by
      have hm := det4i_eq B'
      dsimp [det4b]
      have hb (i j : Fin 4) := (hrow_code_spec i).1 j |>.1
      simpa [hb] using hm
    have heq4_all : ∀ a b c e : Nat, a < b → b < c → c < e → e < 5 →
        eq4Row [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4)]
          (fun i j => if i == 0 || j == 0 then 1 else
            pmBitAt (match i with | 1 => rowCode B' 0 | 2 => rowCode B' 1 | 3 => rowCode B' 2 | _ => rowCode B' 3) (j - 1))
          a b c e = true := by
      intro a b c e hab hbc hce he5
      refine eq4Row_of_isTEInterlace (m := 4) (by omega) hte' _ (fun i j => ?_)
        [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4)] (by decide) hab hbc hce he5
      cases i using Fin.cases with
      | zero => simp [borderedCore']
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [borderedCore']
        | succ j' =>
          simp only [borderedCore', Matrix.of_apply, Fin.cases_succ, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, Bool.false_eq_true, ↓reduceIte,
            Nat.add_sub_cancel]
          fin_cases i' <;> exact (hrow_code_spec _).1 j' |>.2
    have hcheck4 : check4Cand (rowCode B' 0) (rowCode B' 1) (rowCode B' 2) (rowCode B' 3) = false := by
      have hc0 := heq4_all 0 1 2 3 (by omega) (by omega) (by omega) (by omega)
      have hc1 := heq4_all 0 1 2 4 (by omega) (by omega) (by omega) (by omega)
      have hc2 := heq4_all 0 1 3 4 (by omega) (by omega) (by omega) (by omega)
      have hc3 := heq4_all 0 2 3 4 (by omega) (by omega) (by omega) (by omega)
      have hc4 := heq4_all 1 2 3 4 (by omega) (by omega) (by omega) (by omega)
      dsimp [check4Cand]
      rw [hdet4b]
      have hds : (B'.det == 2 || B'.det == -2) = true := by
        rcases abs_eq (by omega : (0 : ℤ) ≤ 2) |>.mp hdet' with h | h <;> simp [h]
      rw [hds, hc0, hc1, hc2, hc3, hc4]
      rfl
    have hrk (i : Fin 4) (hi : 0 < i.val) :
        popcount4 (rowCode B' i) ≥ w ∧ rowCode B' i ≠ rowCode B' 0 ∧ rowCode B' i < 16 := by
      refine ⟨?_, ?_, rowCode_lt_two_pow B' i⟩
      · rw [(hrow_code_spec i).2]; exact hwg i
      · intro heq
        have hinj := rowCode_inj_of_det_ne_zero hB'01 hB'_ne
        have h0i : i = 0 := hinj heq
        rw [h0i] at hi
        simp at hi
    have h12 : rowCode B' 1 < rowCode B' 2 := hrc 1 2 (by simp) (by decide)
    have h23 : rowCode B' 2 < rowCode B' 3 := hrc 2 3 (by simp) (by decide)
    have hfalse : False := by
      have hw123 : w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hw123 with rfl | rfl | rfl
      · have hrc0_eq : rowCode B' 0 = 8 := by rw [hrc0]; decide
        have hrk' := hrk
        simp only [hrc0_eq] at hrk'
        have hk := check4W_elim k4_w1 (hrk' 1 (by decide)) (hrk' 2 (by decide)) (hrk' 3 (by decide)) h12 h23
        rw [← hrc0_eq] at hk
        exact Bool.false_ne_true (hcheck4.symm.trans hk)
      · have hrc0_eq : rowCode B' 0 = 12 := by rw [hrc0]; decide
        have hrk' := hrk
        simp only [hrc0_eq] at hrk'
        have hk := check4W_elim k4_w2 (hrk' 1 (by decide)) (hrk' 2 (by decide)) (hrk' 3 (by decide)) h12 h23
        rw [← hrc0_eq] at hk
        exact Bool.false_ne_true (hcheck4.symm.trans hk)
      · have hrc0_eq : rowCode B' 0 = 14 := by rw [hrc0]; decide
        have hrk' := hrk
        simp only [hrc0_eq] at hrk'
        have hk := check4W_elim k4_w3 (hrk' 1 (by decide)) (hrk' 2 (by decide)) (hrk' 3 (by decide)) h12 h23
        rw [← hrc0_eq] at hk
        exact Bool.false_ne_true (hcheck4.symm.trans hk)
    exact hfalse
  · obtain ⟨σ, τ, w, hw1, hw5, hrow0, hwg, hrc, hcw1, hcw2⟩ :=
      exists_canonical_perm (m := 5) (by omega) (by omega) B hB hB_ne
    let B' := B.submatrix σ τ
    have hB'01 : ∀ i j : Fin 5, B' i j = 0 ∨ B' i j = 1 := fun i j => hB (σ i) (τ j)
    have hdet' : |B'.det| = 2 := by rw [abs_det_submatrix_perm]; exact hdet
    have hB'_ne : B'.det ≠ 0 := by intro hz; rw [hz, abs_zero] at hdet'; norm_num at hdet'
    have heqB : IsEquivalent (borderedCore' B) (borderedCore' B') := isEquivalent_borderedCore_perm B σ τ
    have hte' : IsTEInterlace (borderedCore' B') := isTEInterlace_of_isEquivalent heqB hte
    have hrow_code_spec (i : Fin 5) :
        (∀ j : Fin 5, B' i j = bitAt (rowCode B' i) j.val ∧
          1 - 2 * B' i j = pmBitAt (rowCode B' i) j.val) ∧
        popcount5 (rowCode B' i) = rowWeight B' i := by
      have hc : rowCode B' i =
          (if decide (B' i 0 = 1) = true then 1 else 0) +
          (if decide (B' i 1 = 1) = true then 2 else 0) +
          (if decide (B' i 2 = 1) = true then 4 else 0) +
          (if decide (B' i 3 = 1) = true then 8 else 0) +
          (if decide (B' i 4 = 1) = true then 16 else 0) := by
        simp [rowCode, Fin.sum_univ_five]
      rw [hc]
      refine ⟨fun j => ?_, ?_⟩
      · have htb := bool5_testBit (decide (B' i 0 = 1)) (decide (B' i 1 = 1))
          (decide (B' i 2 = 1)) (decide (B' i 3 = 1)) (decide (B' i 4 = 1)) j
        dsimp [bitAt, pmBitAt]
        rw [htb]
        rcases hB'01 i j with h | h <;> fin_cases j <;> (dsimp at h; simp [h])
      · rw [bool5_popcount]
        unfold rowWeight
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_five]
        simp
    have hrc0 : rowCode B' 0 =
        (if w = 1 then 16 else if w = 2 then 24 else if w = 3 then 28 else 30) := by
      have hw1234 : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
      have hr0_vals : ∀ j : Fin 5, B' 0 j = if j.val < 5 - w then 0 else 1 := hrow0
      rcases hw1234 with rfl | rfl | rfl | rfl <;>
        simp [rowCode, Fin.sum_univ_five, hr0_vals]
    have hdet5b : det5b (rowCode B' 0) (rowCode B' 1) (rowCode B' 2) (rowCode B' 3) (rowCode B' 4) = B'.det := by
      have hm := det5i_eq B'
      dsimp [det5b]
      have hb (i j : Fin 5) := (hrow_code_spec i).1 j |>.1
      simpa [hb] using hm
    let f5 (i j : Nat) : Int :=
      if i == 0 || j == 0 then 1
      else pmBitAt (match i with | 1 => rowCode B' 0 | 2 => rowCode B' 1 | 3 => rowCode B' 2 | 4 => rowCode B' 3 | _ => rowCode B' 4) (j - 1)
    have hf5 (i j : Fin 6) : borderedCore' B' i j = f5 i.val j.val := by
      cases i using Fin.cases with
      | zero => simp [borderedCore', f5]
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [borderedCore', f5]
        | succ j' =>
          simp only [borderedCore', Matrix.of_apply, Fin.cases_succ, f5, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, Bool.false_eq_true, ↓reduceIte,
            Nat.add_sub_cancel]
          fin_cases i' <;> exact (hrow_code_spec _).1 j' |>.2
    let cols4_5 : List (Nat × Nat × Nat × Nat) :=
      [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),
       (0,2,3,4),(0,2,3,5),(0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),
       (1,2,4,5),(1,3,4,5),(2,3,4,5)]
    have heq4_all : ∀ t ∈ cols4_5, eq4Row cols4_5 f5 t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
      intro t ht
      have hbounds : ∀ x ∈ cols4_5, x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧ x.2.2.2 < 6 := by decide
      obtain ⟨h01, h12, h23, h36⟩ := hbounds t ht
      exact eq4Row_of_isTEInterlace (m := 5) (by omega) hte' f5 hf5 cols4_5 hbounds h01 h12 h23 h36
    have heq5_all : ∀ t ∈ ([(0,1,2,3,4),(0,1,2,3,5),(0,1,2,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)] :
        List (Nat × Nat × Nat × Nat × Nat)),
        eq5Row f5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true := by
      intro t ht
      have hbounds : ∀ x ∈ ([(0,1,2,3,4),(0,1,2,3,5),(0,1,2,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)] :
          List (Nat × Nat × Nat × Nat × Nat)),
          x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2.1 ∧ x.2.2.2.1 < x.2.2.2.2 ∧ x.2.2.2.2 < 6 := by decide
      obtain ⟨h01, h12, h23, h34, h46⟩ := hbounds t ht
      exact eq5Row_of_isTEInterlace hte' f5 hf5 h01 h12 h23 h34 h46
    have hcw_eq (j : Fin 5) :
        (if Nat.testBit (rowCode B' 0) j.val then 1 else 0) +
        (if Nat.testBit (rowCode B' 1) j.val then 1 else 0) +
        (if Nat.testBit (rowCode B' 2) j.val then 1 else 0) +
        (if Nat.testBit (rowCode B' 3) j.val then 1 else 0) +
        (if Nat.testBit (rowCode B' 4) j.val then 1 else 0) = colWeight B' j := by
      have htb (i : Fin 5) : (if Nat.testBit (rowCode B' i) j.val then 1 else 0) = if B' i j = 1 then 1 else 0 := by
        have hbi := (hrow_code_spec i).1 j |>.1
        dsimp [bitAt] at hbi
        by_cases hbit : Nat.testBit (rowCode B' i) j.val = true
        · simp [hbit] at hbi ⊢; simp [hbi]
        · simp [hbit] at hbi ⊢; simp [hbi]
      rw [htb 0, htb 1, htb 2, htb 3, htb 4]
      unfold colWeight
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_five]
    have hcw_sorted : cwSorted w (rowCode B' 0) (rowCode B' 1) (rowCode B' 2) (rowCode B' 3) (rowCode B' 4) = true := by
      dsimp [cwSorted]
      have h01' (j₁ j₂ : Fin 5) (hlt : j₁ < j₂) (hj₂ : j₂.val < 5 - w) : colWeight B' j₁ ≤ colWeight B' j₂ :=
        hcw1 j₁ j₂ hlt hj₂
      have h23' (j₁ j₂ : Fin 5) (hj₁ : 5 - w ≤ j₁.val) (hlt : j₁ < j₂) : colWeight B' j₁ ≤ colWeight B' j₂ :=
        hcw2 j₁ j₂ hj₁ hlt
      have hcw0 := hcw_eq 0
      have hcw1' := hcw_eq 1
      have hcw2' := hcw_eq 2
      have hcw3' := hcw_eq 3
      have hcw4' := hcw_eq 4
      simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 5).val = 2 from rfl,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl] at hcw0 hcw1' hcw2' hcw3' hcw4'
      have hw1234 : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
      rcases hw1234 with rfl | rfl | rfl | rfl <;>
        simp only [Nat.reduceSub, Bool.and_eq_true, decide_eq_true_eq, hcw0, hcw1', hcw2', hcw3', hcw4']
      · exact ⟨⟨h01' 0 1 (by decide) (by decide), h01' 1 2 (by decide) (by decide)⟩, h01' 2 3 (by decide) (by decide)⟩
      · exact ⟨⟨h01' 0 1 (by decide) (by decide), h01' 1 2 (by decide) (by decide)⟩, h23' 3 4 (by decide) (by decide)⟩
      · exact ⟨⟨h01' 0 1 (by decide) (by decide), h23' 2 3 (by decide) (by decide)⟩, h23' 3 4 (by decide) (by decide)⟩
      · exact ⟨⟨h23' 1 2 (by decide) (by decide), h23' 2 3 (by decide) (by decide)⟩, h23' 3 4 (by decide) (by decide)⟩
    have hrk (i : Fin 5) (hi : 0 < i.val) :
        popcount5 (rowCode B' i) ≥ w ∧ rowCode B' i ≠ rowCode B' 0 ∧ rowCode B' i < 32 := by
      refine ⟨?_, ?_, rowCode_lt_two_pow B' i⟩
      · rw [(hrow_code_spec i).2]; exact hwg i
      · intro heq
        have hinj := rowCode_inj_of_det_ne_zero hB'01 hB'_ne
        have h0i : i = 0 := hinj heq
        rw [h0i] at hi
        simp at hi
    have h12 : rowCode B' 1 < rowCode B' 2 := hrc 1 2 (by simp) (by decide)
    have h23 : rowCode B' 2 < rowCode B' 3 := hrc 2 3 (by simp) (by decide)
    have h34 : rowCode B' 3 < rowCode B' 4 := hrc 3 4 (by simp) (by decide)
    have hds : (det5b (rowCode B' 0) (rowCode B' 1) (rowCode B' 2) (rowCode B' 3) (rowCode B' 4) == 2 ||
        det5b (rowCode B' 0) (rowCode B' 1) (rowCode B' 2) (rowCode B' 3) (rowCode B' 4) == -2) = true := by
      rw [hdet5b]
      rcases abs_eq (by omega : (0 : ℤ) ≤ 2) |>.mp hdet' with h | h <;> simp [h]
    have h4b : (cols4_5.all fun (a,b,c,e) => eq4Row cols4_5 f5 a b c e) = true :=
      (list_all_iff _ cols4_5).mpr heq4_all
    have h5b : (([(0,1,2,3,4),(0,1,2,3,5),(0,1,2,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)] :
        List (Nat × Nat × Nat × Nat × Nat)).all fun (a,b,c,e,g) => eq5Row f5 a b c e g) = true :=
      (list_all_iff _ _).mpr heq5_all
    have hck : check5Cand (rowCode B' 0) (rowCode B' 1) (rowCode B' 2) (rowCode B' 3) (rowCode B' 4) = true := by
      have hw1234 : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
      rcases hw1234 with rfl | rfl | rfl | rfl
      · have hrc0_eq : rowCode B' 0 = 16 := by rw [hrc0]; decide
        have hrk' := hrk
        simp only [hrc0_eq] at hrk'
        have hcw' := hcw_sorted
        rw [hrc0_eq] at hcw' ⊢
        exact k5_w1_all (hrk' 1 (by decide)) (hrk' 2 (by decide)) (hrk' 3 (by decide)) (hrk' 4 (by decide))
          h12 h23 h34 hcw'
      · have hrc0_eq : rowCode B' 0 = 24 := by rw [hrc0]; decide
        have hrk' := hrk
        simp only [hrc0_eq] at hrk'
        have hcw' := hcw_sorted
        rw [hrc0_eq] at hcw' ⊢
        exact k5_w2_all (hrk' 1 (by decide)) (hrk' 2 (by decide)) (hrk' 3 (by decide)) (hrk' 4 (by decide))
          h12 h23 h34 hcw'
      · have hrc0_eq : rowCode B' 0 = 28 := by rw [hrc0]; decide
        have hrk' := hrk
        simp only [hrc0_eq] at hrk'
        have hcw' := hcw_sorted
        rw [hrc0_eq] at hcw' ⊢
        exact k5_w3_all (hrk' 1 (by decide)) (hrk' 2 (by decide)) (hrk' 3 (by decide)) (hrk' 4 (by decide))
          h12 h23 h34 hcw'
      · have hrc0_eq : rowCode B' 0 = 30 := by rw [hrc0]; decide
        have hrk' := hrk
        simp only [hrc0_eq] at hrk'
        have hcw' := hcw_sorted
        rw [hrc0_eq] at hcw' ⊢
        exact checkWRange_elim k5_w4 (hrk' 1 (by decide)) (hrk' 2 (by decide)) (hrk' 3 (by decide)) (hrk' 4 (by decide))
          h12 h23 h34 ⟨Nat.zero_le _, (hrk' 1 (by decide)).2.2⟩ ⟨Nat.zero_le _, (hrk' 2 (by decide)).2.2⟩ hcw'
    have hsurv : rowCode B' 0 = 24 ∧
        (rowCode B' 1, rowCode B' 2, rowCode B' 3, rowCode B' 4) ∈ survivingTuples :=
      check5Cand_elim hck hds h4b h5b
    obtain ⟨hc0, hmem⟩ := hsurv
    have hmatch : ∀ (r1 r2 r3 r4 : Nat),
        rowCode B' 1 = r1 → rowCode B' 2 = r2 → rowCode B' 3 = r3 → rowCode B' 4 = r4 →
        ∀ i j : Fin 5,
          B' i j = bitAt (match i.val with | 0 => 24 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4) j.val := by
      intro r1 r2 r3 r4 hr1 hr2 hr3 hr4 i j
      fin_cases i
      · simp [(hrow_code_spec 0).1 j |>.1, hc0]
      · simp [(hrow_code_spec 1).1 j |>.1, hr1]
      · simp [(hrow_code_spec 2).1 j |>.1, hr2]
      · simp [(hrow_code_spec 3).1 j |>.1, hr3]
      · simp [(hrow_code_spec 4).1 j |>.1, hr4]
    have heqM6 : IsEquivalent M₆ (borderedCore' B') := by
      simp only [survivingTuples, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact wit_1 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_2 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_3 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_4 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_5 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_6 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_7 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_8 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_9 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_10 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_11 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_12 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_13 B' (hmatch _ _ _ _ h1 h2 h3 h4)
      · exact wit_14 B' (hmatch _ _ _ _ h1 h2 h3 h4)
    exact isEquivalent_trans' heqM6 (isEquivalent_symm' heqB)

