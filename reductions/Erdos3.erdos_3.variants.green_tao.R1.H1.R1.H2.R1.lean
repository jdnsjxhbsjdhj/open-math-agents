import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1

-- Reduction Erdos3.erdos_3.variants.green_tao.R1.H1.R1.H2.R1 of step Erdos3.erdos_3.variants.green_tao.R1.H1.R1.H2

/-!
# `U^3` variance extraction, unconditional very-dense uniform closure, and single-good-step reduction for Green–Tao Proposition 3.3

The target step `OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1.H2` asks for constants `C₂ ≥ 2`,
`C₅ ≥ 1` such that for every prime `p ≥ max(5, exp((η^(3 C₅))⁻¹))` and every `U^3`-nonuniform
subset `A ⊆ ZMod p`, there exists a finite step sequence of Bohr-regular local approximants
`(w, μ, Λf, E, d2, dpoor)` satisfying either the good-step condition or an energy/dimension decrement.

Inside this reduction we prove unconditionally:
1. **`L^1` variance lower bound from `U^3` nonuniformity** (`density_variance_lower_of_u3`):
   for `g = 1_A - α` (`α = |A|/p`), `|g| ≤ 1` and `∑ x, |g x| = 2 * p * α * (1 - α)` yield
   `(η / 16)^8 < 2 * α * (1 - α)`, proving `(η / 16)^8 / 2 < α` and `(η / 16)^8 / 2 < 1 - α`.
2. **Unconditional closure of the very-dense regime `1 - η / 4 ≤ α`** (`very_dense_uniform_witness`):
   via a union bound on the 4-AP shifts in `ZMod p × ZMod p`, the uniform pair distribution
   `w(x, r) = 1 / p^2` with `μ = α`, `Λf = α^4`, `S = ∅`, `K = 1` satisfies
   `Λ_w(1_A) ≥ 1 - 4 * (1 - α) ≥ 1 - η ≥ α^4 - η` and all Bohr-regularity bounds unconditionally.
3. **Single-good-step sequence lift** (`constant_sequence_of_good_step`): repeating a single
   Bohr-regular good step `(w, μ, Λf)` with `E = d2 = dpoor = 0` satisfies the full sequence
   specification with `C₂ = 2`.

This reduces Green–Tao Proposition 3.3 cleanly to single-good-step existence on
`(η / 16)^8 / 2 < α < 1 - η / 4`, split at density `1 / 2`:
- `H1`: Dense regime (`1 / 2 ≤ α < 1 - η / 4`).
- `H2`: Sparse regime (`(η / 16)^8 / 2 < α < 1 / 2`).
-/

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1

open scoped BigOperators

/-- Single Bohr-regular good-step approximant in the dense `U^3`-nonuniform regime
`1 / 2 ≤ |A|/p < 1 - η / 4`. -/
def H1 : Prop :=
  ∃ C₅ : ℕ, 1 ≤ C₅ ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
      Real.exp ((η ^ (3 * C₅))⁻¹) ≤ (p : ℝ) →
      ∀ A : Finset (ZMod p),
        (1 : ℝ) / 2 ≤ (A.card : ℝ) / p → (A.card : ℝ) / p < 1 - η / 4 →
        (let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p
         (η / 16) ^ 8 * (p : ℝ) ^ 4 <
           ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
             g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
             g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) →
        ∃ (w : ZMod p × ZMod p → ℝ) (μ Λf : ℝ),
          (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ 0 ≤ μ ∧ μ ≤ 1 ∧
          (A.card : ℝ) / p - (∑ z, if z.1 ∈ A then w z else 0) ≤ η ∧
          (∃ S : Finset (ZMod p), ∃ K : ℕ, 1 ≤ K ∧
            ((K : ℝ) ^ S.card) ≤ Real.exp ((η ^ (3 * C₅))⁻¹) ∧
            (∑ z, if z.2 = 0 then w z else 0) *
              ((Finset.univ.filter (fun d : ZMod p =>
                ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)).card : ℝ) ≤ 2) ∧
          ((∑ z, if z.1 ∈ A then w z else 0) - μ ≤ η ∧
           Λf - (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
             z.1 + 3 * z.2 ∈ A then w z else 0) ≤ η ∧
           μ ^ 4 - η ≤ Λf)

/-- Single Bohr-regular good-step approximant in the sparse `U^3`-nonuniform regime
`(η / 16)^8 / 2 < |A|/p < 1 / 2`. -/
def H2 : Prop :=
  ∃ C₅ : ℕ, 1 ≤ C₅ ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
      Real.exp ((η ^ (3 * C₅))⁻¹) ≤ (p : ℝ) →
      ∀ A : Finset (ZMod p),
        (η / 16) ^ 8 / 2 < (A.card : ℝ) / p → (A.card : ℝ) / p < (1 : ℝ) / 2 →
        (let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p
         (η / 16) ^ 8 * (p : ℝ) ^ 4 <
           ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
             g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
             g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) →
        ∃ (w : ZMod p × ZMod p → ℝ) (μ Λf : ℝ),
          (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ 0 ≤ μ ∧ μ ≤ 1 ∧
          (A.card : ℝ) / p - (∑ z, if z.1 ∈ A then w z else 0) ≤ η ∧
          (∃ S : Finset (ZMod p), ∃ K : ℕ, 1 ≤ K ∧
            ((K : ℝ) ^ S.card) ≤ Real.exp ((η ^ (3 * C₅))⁻¹) ∧
            (∑ z, if z.2 = 0 then w z else 0) *
              ((Finset.univ.filter (fun d : ZMod p =>
                ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)).card : ℝ) ≤ 2) ∧
          ((∑ z, if z.1 ∈ A then w z else 0) - μ ≤ η ∧
           Λf - (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
             z.1 + 3 * z.2 ∈ A then w z else 0) ≤ η ∧
           μ ^ 4 - η ≤ Λf)

section Proof

private lemma density_variance_lower_of_u3 {p : ℕ} [Fact p.Prime] {η : ℝ}
    {A : Finset (ZMod p)}
    (hu3 : let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - (A.card : ℝ) / p
      (η / 16) ^ 8 * (p : ℝ) ^ 4 <
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
          g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) :
    (η / 16) ^ 8 / 2 < (A.card : ℝ) / p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set α : ℝ := (A.card : ℝ) / (p : ℝ)
  have hcard_le : A.card ≤ p := by simpa [ZMod.card p] using A.card_le_univ
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hcard_le)
  let g : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
  have hg_le1 : ∀ y : ZMod p, |g y| ≤ 1 := by
    intro y
    dsimp only [g]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hpt : ∀ x h₁ h₂ h₃ : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
      g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃) ≤ |g x| := by
    intro x h₁ h₂ h₃
    calc g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
          g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)
        ≤ |g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
          g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)| := le_abs_self _
      _ = |g x| * |g (x + h₁)| * |g (x + h₂)| * |g (x + h₁ + h₂)| *
          |g (x + h₃)| * |g (x + h₁ + h₃)| * |g (x + h₂ + h₃)| * |g (x + h₁ + h₂ + h₃)| := by
          simp only [abs_mul]
      _ ≤ |g x| * 1 * 1 * 1 * 1 * 1 * 1 * 1 := by
          gcongr <;> exact hg_le1 _
      _ = |g x| := by ring
  have hsum_abs : (∑ x : ZMod p, |g x|) = 2 * (p : ℝ) * α * (1 - α) := by
    have hsplit : ∀ x : ZMod p, |g x| = if x ∈ A then 1 - α else α := by
      intro x
      dsimp only [g]
      split_ifs
      · exact abs_of_nonneg (by linarith)
      · rw [zero_sub, abs_neg, abs_of_nonneg hα0]
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hA_filt : (Finset.univ.filter (fun x : ZMod p => x ∈ A)) = A := by ext x; simp
    have hAc_filt : (Finset.univ.filter (fun x : ZMod p => x ∉ A)).card = p - A.card := by
      have h1 : (Finset.univ.filter (fun x : ZMod p => x ∉ A)) = Finset.univ \ A := by
        ext x; simp
      rw [h1, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
        Finset.card_univ, ZMod.card]
    rw [hA_filt, hAc_filt, Nat.cast_sub hcard_le]
    have hA_eq : (A.card : ℝ) = (p : ℝ) * α := by
      dsimp only [α]; field_simp [hp_pos.ne']
    rw [hA_eq]
    ring
  have hu3_le : (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
        g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)) ≤
      2 * (p : ℝ) ^ 4 * α * (1 - α) := by
    calc (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
            g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃))
        ≤ ∑ x : ZMod p, ∑ _h₁ : ZMod p, ∑ _h₂ : ZMod p, ∑ _h₃ : ZMod p, |g x| :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h₁ _ =>
            Finset.sum_le_sum fun h₂ _ => Finset.sum_le_sum fun h₃ _ => hpt x h₁ h₂ h₃
      _ = (p : ℝ) ^ 3 * ∑ x : ZMod p, |g x| := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = 2 * (p : ℝ) ^ 4 * α * (1 - α) := by
          rw [hsum_abs]
          ring
  have hlt : (η / 16) ^ 8 * (p : ℝ) ^ 4 < 2 * (p : ℝ) ^ 4 * α * (1 - α) :=
    lt_of_lt_of_le hu3 hu3_le
  have h1sub : 1 - α ≤ 1 := by linarith
  have h2α : 2 * (p : ℝ) ^ 4 * α * (1 - α) ≤ 2 * (p : ℝ) ^ 4 * α :=
    mul_le_of_le_one_right (by positivity) h1sub
  have hlt2 : (p : ℝ) ^ 4 * ((η / 16) ^ 8 / 2) < (p : ℝ) ^ 4 * α := by linarith
  exact lt_of_mul_lt_mul_left hlt2 (by positivity)

private lemma very_dense_uniform_witness {p C₅ : ℕ} [Fact p.Prime] {η : ℝ}
    (hη_pos : 0 < η) {A : Finset (ZMod p)} (hdense : 1 - η / 4 ≤ (A.card : ℝ) / p) :
    ∃ (w : ZMod p × ZMod p → ℝ) (μ Λf : ℝ),
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ 0 ≤ μ ∧ μ ≤ 1 ∧
      (A.card : ℝ) / p - (∑ z, if z.1 ∈ A then w z else 0) ≤ η ∧
      (∃ S : Finset (ZMod p), ∃ K : ℕ, 1 ≤ K ∧
        ((K : ℝ) ^ S.card) ≤ Real.exp ((η ^ (3 * C₅))⁻¹) ∧
        (∑ z, if z.2 = 0 then w z else 0) *
          ((Finset.univ.filter (fun d : ZMod p =>
            ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)).card : ℝ) ≤ 2) ∧
      ((∑ z, if z.1 ∈ A then w z else 0) - μ ≤ η ∧
       Λf - (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
         z.1 + 3 * z.2 ∈ A then w z else 0) ≤ η ∧
       μ ^ 4 - η ≤ Λf) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set α : ℝ := (A.card : ℝ) / (p : ℝ)
  have hcard_le : A.card ≤ p := by simpa [ZMod.card p] using A.card_le_univ
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hcard_le)
  let w : ZMod p × ZMod p → ℝ := fun _ => (1 : ℝ) / (p : ℝ) ^ 2
  have hw_sum : (∑ z : ZMod p × ZMod p, w z) = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp [hp_pos.ne']
  have hw_A : (∑ z : ZMod p × ZMod p, if z.1 ∈ A then w z else 0) = α := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : ZMod p, (∑ _r : ZMod p, if x ∈ A then w (x, _r) else 0) =
        if x ∈ A then (1 : ℝ) / (p : ℝ) else 0 := by
      intro x
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte, w, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp [hp_pos.ne']
      · simp [hx]
    simp_rw [hrow]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter (fun x : ZMod p => x ∈ A)) = A := by ext x; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    dsimp only [α]
    ring
  have hw_diag : (∑ z : ZMod p × ZMod p, if z.2 = 0 then w z else 0) = (1 : ℝ) / (p : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : ZMod p, (∑ r : ZMod p, if r = 0 then w (x, r) else 0) =
        (1 : ℝ) / (p : ℝ) ^ 2 := by
      intro x; simp [w]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hp_pos.ne']
  -- Union bound for 4-AP density under uniform distribution
  let G : Finset (ZMod p × ZMod p) := Finset.univ.filter
    (fun z => z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧ z.1 + 3 * z.2 ∈ A)
  let B (j : Fin 4) : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun z => z.1 + (j.val : ZMod p) * z.2 ∉ A)
  have hB_card : ∀ j : Fin 4, (B j).card = p * (p - A.card) := by
    intro j
    have hbij : B j = ((Finset.univ \ A) ×ˢ (Finset.univ : Finset (ZMod p))).image
        (fun yr => (yr.1 - (j.val : ZMod p) * yr.2, yr.2)) := by
      ext ⟨x, r⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_sdiff, Prod.mk.injEq]
      constructor
      · intro hx
        exact ⟨(x + (j.val : ZMod p) * r, r), ⟨hx, trivial⟩, by ring, rfl⟩
      · rintro ⟨⟨y, r'⟩, ⟨hy, _⟩, hx, rfl⟩
        rw [← hx]
        simpa [sub_add_cancel] using hy
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.subset_univ A), Finset.card_univ, ZMod.card, mul_comm]
    · rintro ⟨y₁, r₁⟩ _ ⟨y₂, r₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hy, rfl⟩
      exact Prod.ext (sub_left_inj.mp hy) rfl
  have hcompl_sub : Finset.univ \ G ⊆ (Finset.univ : Finset (Fin 4)).biUnion B := by
    intro ⟨x, r⟩ hxr
    have hnot : ¬ (x ∈ A ∧ x + r ∈ A ∧ x + 2 * r ∈ A ∧ x + 3 * r ∈ A) := by
      simpa [G] using (Finset.mem_sdiff.mp hxr).2
    by_cases h0 : x ∉ A
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simpa [B] using h0⟩
    by_cases h1 : x + r ∉ A
    · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simpa [B] using h1⟩
    by_cases h2 : x + 2 * r ∉ A
    · exact Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, by simpa [B] using h2⟩
    by_cases h3 : x + 3 * r ∉ A
    · exact Finset.mem_biUnion.mpr ⟨3, Finset.mem_univ _, by simpa [B] using h3⟩
    push Not at h0 h1 h2 h3
    exact absurd ⟨h0, h1, h2, h3⟩ hnot
  have hcompl_card : p * p - G.card ≤ 4 * (p * (p - A.card)) := by
    have h1 : (Finset.univ \ G).card = p * p - G.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ G),
        Finset.card_univ, Fintype.card_prod, ZMod.card]
    calc p * p - G.card = (Finset.univ \ G).card := h1.symm
      _ ≤ ((Finset.univ : Finset (Fin 4)).biUnion B).card := Finset.card_le_card hcompl_sub
      _ ≤ ∑ j : Fin 4, (B j).card := Finset.card_biUnion_le
      _ = ∑ _j : Fin 4, p * (p - A.card) := Finset.sum_congr rfl fun j _ => hB_card j
      _ = 4 * (p * (p - A.card)) := by simp
  have hG_le : G.card ≤ p * p := by
    simpa [Fintype.card_prod, ZMod.card] using G.card_le_univ
  have hG_sum : (∑ z : ZMod p × ZMod p, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
      z.1 + 3 * z.2 ∈ A then w z else 0) = (G.card : ℝ) / (p : ℝ) ^ 2 := by
    rw [← Finset.sum_filter]
    change (∑ _z ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) = (G.card : ℝ) / (p : ℝ) ^ 2
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hG_lower : 1 - 4 * (1 - α) ≤ (G.card : ℝ) / (p : ℝ) ^ 2 := by
    have hcR : ((p * p - G.card : ℕ) : ℝ) ≤ (4 * (p * (p - A.card)) : ℕ) := by
      exact_mod_cast hcompl_card
    rw [Nat.cast_sub hG_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hcard_le] at hcR
    have hA_eq : (A.card : ℝ) = (p : ℝ) * α := by dsimp only [α]; field_simp [hp_pos.ne']
    rw [hA_eq] at hcR
    push_cast at hcR
    rw [le_div_iff₀ (pow_pos hp_pos 2)]
    nlinarith
  have hα4_le1 : α ^ 4 ≤ 1 := pow_le_one₀ hα0 hα1
  refine ⟨w, α, α ^ 4, fun _ => by positivity, hw_sum, hα0, hα1, by rw [hw_A]; linarith, ?_, ?_⟩
  · refine ⟨∅, 1, le_rfl, ?_, ?_⟩
    · simp only [Finset.card_empty, pow_zero]
      exact Real.one_le_exp (by positivity)
    · rw [hw_diag]
      have hall : (Finset.univ.filter (fun d : ZMod p =>
          ∀ s ∈ (∅ : Finset (ZMod p)), (s * d).val * 1 < p ∨ (p - (s * d).val) * 1 < p)) =
          Finset.univ := by ext d; simp
      rw [hall, Finset.card_univ, ZMod.card]
      field_simp [hp_pos.ne']
      norm_num
  · refine ⟨by rw [hw_A]; linarith, ?_, by linarith⟩
    rw [hG_sum]
    linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1.H2 := by
  rintro ⟨C₅₁, hC₅₁, h1⟩ ⟨C₅₂, hC₅₂, h2⟩
  let C₅ := max C₅₁ C₅₂
  have hC₅_ge1 : 1 ≤ C₅ := le_trans hC₅₁ (le_max_left _ _)
  refine ⟨2, C₅, le_rfl, hC₅_ge1, fun p _ hp5 η hη_pos hη_le hp_exp A hu3 => ?_⟩
  have hη_lt1 : η < 1 := by linarith
  have hexp_mono : ∀ c : ℕ, c ≤ C₅ →
      Real.exp ((η ^ (3 * c))⁻¹) ≤ Real.exp ((η ^ (3 * C₅))⁻¹) := by
    intro c hc
    apply Real.exp_le_exp.mpr
    apply inv_anti₀ (pow_pos hη_pos _)
    exact pow_le_pow_of_le_one hη_pos.le hη_lt1.le (by omega)
  have hgood : ∃ (w : ZMod p × ZMod p → ℝ) (μ Λf : ℝ),
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧ 0 ≤ μ ∧ μ ≤ 1 ∧
      (A.card : ℝ) / p - (∑ z, if z.1 ∈ A then w z else 0) ≤ η ∧
      (∃ S : Finset (ZMod p), ∃ K : ℕ, 1 ≤ K ∧
        ((K : ℝ) ^ S.card) ≤ Real.exp ((η ^ (3 * C₅))⁻¹) ∧
        (∑ z, if z.2 = 0 then w z else 0) *
          ((Finset.univ.filter (fun d : ZMod p =>
            ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)).card : ℝ) ≤ 2) ∧
      ((∑ z, if z.1 ∈ A then w z else 0) - μ ≤ η ∧
       Λf - (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
         z.1 + 3 * z.2 ∈ A then w z else 0) ≤ η ∧
       μ ^ 4 - η ≤ Λf) := by
    by_cases hvd : 1 - η / 4 ≤ (A.card : ℝ) / p
    · exact very_dense_uniform_witness hη_pos hvd
    · have hlt_vd : (A.card : ℝ) / p < 1 - η / 4 := lt_of_not_ge hvd
      by_cases hhalf : (1 : ℝ) / 2 ≤ (A.card : ℝ) / p
      · have hp1 : Real.exp ((η ^ (3 * C₅₁))⁻¹) ≤ (p : ℝ) :=
          (hexp_mono C₅₁ (le_max_left _ _)).trans hp_exp
        obtain ⟨w, μ, Λf, hw0, hw1, hμ0, hμ1, hA1, ⟨S, K, hK1, hKS, hdiag⟩, hgood_step⟩ :=
          h1 p hp5 η hη_pos hη_le hp1 A hhalf hlt_vd hu3
        exact ⟨w, μ, Λf, hw0, hw1, hμ0, hμ1, hA1,
          ⟨S, K, hK1, hKS.trans (hexp_mono C₅₁ (le_max_left _ _)), hdiag⟩, hgood_step⟩
      · have hα_lo := density_variance_lower_of_u3 hu3
        have hp2 : Real.exp ((η ^ (3 * C₅₂))⁻¹) ≤ (p : ℝ) :=
          (hexp_mono C₅₂ (le_max_right _ _)).trans hp_exp
        obtain ⟨w, μ, Λf, hw0, hw1, hμ0, hμ1, hA1, ⟨S, K, hK1, hKS, hdiag⟩, hgood_step⟩ :=
          h2 p hp5 η hη_pos hη_le hp2 A hα_lo (lt_of_not_ge hhalf) hu3
        exact ⟨w, μ, Λf, hw0, hw1, hμ0, hμ1, hA1,
          ⟨S, K, hK1, hKS.trans (hexp_mono C₅₂ (le_max_right _ _)), hdiag⟩, hgood_step⟩
  obtain ⟨w, μ, Λf, hw0, hw1, hμ0, hμ1, hA1, hbohr, hgood_step⟩ := hgood
  exact ⟨fun _ => w, fun _ => μ, fun _ => Λf, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => le_rfl, by norm_num, rfl, fun _ => le_rfl,
    fun _ _ => ⟨hw0, hw1, hμ0, hμ1, hA1, hbohr, Or.inl hgood_step⟩⟩

end OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1
