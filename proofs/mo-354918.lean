import OMAStatements.S_mo_354918

-- Credit: @xor2k (first proof, PR #343340)
-- Credit: @a458312 (independent shorter proof)

/-!
# Elliptic gamma products

The equations are the classical identities (11)–(14) of Felder and Varchenko,
Theorem 3.1, https://arxiv.org/pdf/math/9907061#page=5.
We also check unconditional convergence over ℕ × ℕ of the product of quotients.
The numerator may have zero factors. All divisions of limits use nonvanishing
of the denominator product, proved separately by absolute convergence.
The periods τ, σ are taken in the upper half-plane, which carries the
positivity of their imaginary parts.
-/

namespace GammaGrid

noncomputable section

variable (z τ σ : ℂ)

def e := Complex.exp (2 * Real.pi * Complex.I * z)
def term (i : ℕ × ℕ) := 1 - e (i.1 * τ + i.2 * σ + z)
def line (k : ℕ) := 1 - e (k * σ + z)
def grid := ∏' i, term z τ σ i
def row := ∏' k, line z σ k
def regular := ∀ j k : ℕ, e (j * τ + k * σ + z) ≠ 1
def ratio (i : ℕ × ℕ) :=
    (1 - e (((i.1 + 1 : ℕ) : ℂ) * τ + ((i.2 + 1 : ℕ) : ℂ) * σ - z)) / term z τ σ i
def elliptic := ∏' i, ratio z τ σ i
def theta := ∏' k, line z σ k * (1 - e (((k + 1 : ℕ) : ℂ) * σ - z))

end

variable {z w : ℂ} {τ σ : UpperHalfPlane}

lemma geo : Summable (‖e τ‖ ^ ·) :=
  summable_geometric_of_lt_one (norm_nonneg _) τ.norm_exp_two_pi_I_lt_one

lemma multiple (j : ℕ) : e (j * z) = e z ^ j := by
  rw [e, e, ← Complex.exp_nat_mul]
  ring_nf

lemma add : e (z + w) = e z * e w := by
  simp [e, mul_add, Complex.exp_add]

lemma row_ok : HasProd (line z σ) (row z σ) := by
  unfold line row
  simp only [sub_eq_add_neg]
  exact (multipliable_one_add_of_summable
    (by simpa [add, multiple] using (@geo σ).mul_right ‖e z‖)).hasProd

lemma abs_grid : Summable fun i : ℕ × ℕ => ‖-e (i.1 * τ + i.2 * σ + z)‖ := by
  simpa [add, multiple] using ((@geo τ).mul_of_nonneg (@geo σ)
    (fun _ => pow_nonneg (norm_nonneg _) _) fun _ => pow_nonneg (norm_nonneg _) _).mul_right ‖e z‖

lemma grid_ok : HasProd (term z τ σ) (grid z τ σ) ∧ (regular z τ σ → grid z τ σ ≠ 0) := by
  unfold term grid
  simp only [sub_eq_add_neg]
  exact ⟨(multipliable_one_add_of_summable abs_grid).hasProd,
    fun hz => tprod_one_add_ne_zero_of_summable (fun _ => mt add_neg_eq_zero.1 (hz _ _).symm) abs_grid⟩

/-- Separate exactly the first row. No division at a zero of a numerator. -/
def splitRow : (ℕ ⊕ ℕ × ℕ) ≃ ℕ × ℕ where
  toFun := Sum.elim (0, ·) (Prod.map (· + 1) id)
  invFun := fun
    | (0, k) => .inl k
    | (j + 1, k) => .inr (j, k)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

lemma split_grid (z : ℂ) : grid z τ σ = row z σ * grid (z + τ) τ σ := by
  have l : (term z τ σ ∘ splitRow) ∘ Sum.inl = line z σ :=
    funext fun k => by simp [term, line, splitRow]
  have r : (term z τ σ ∘ splitRow) ∘ Sum.inr = term (z + τ) τ σ :=
    funext fun i => by simp [term, splitRow]; ring_nf
  exact (splitRow.hasProd_iff.1 ((l ▸ row_ok).sum (r ▸ grid_ok.1))).tprod_eq

lemma split_theta : theta z σ = row z σ * row (σ - z) σ :=
  .trans (tprod_congr fun _ => by push_cast [line]; ring_nf) (row_ok.mul row_ok).tprod_eq

lemma quotient (hz : grid z τ σ ≠ 0) :
    HasProd (ratio z τ σ) (grid (τ + σ - z) τ σ / grid z τ σ) := by
  convert grid_ok.1.div₀ grid_ok.1 hz using 1
  rfl
  funext i
  push_cast [ratio, term]
  ring_nf

lemma symm {τ σ : ℂ} : elliptic z τ σ = elliptic z σ τ :=
  ((Equiv.prodComm ℕ ℕ).tprod_eq _).symm.trans (tprod_congr fun _ => by simp [ratio, term, add_comm])

lemma periodic {τ σ : ℂ} : elliptic (z + 1) τ σ = elliptic z τ σ :=
  tprod_congr fun _ => by simp [ratio, term, e, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub]

lemma shift (hz : regular z τ σ) : elliptic (z + τ) τ σ = theta z σ * elliptic z τ σ := by
  have h := split_grid z ▸ grid_ok.2 hz
  rw [elliptic, elliptic, (quotient (right_ne_zero_of_mul h)).tprod_eq, (quotient (grid_ok.2 hz)).tprod_eq,
    split_theta, split_grid z, split_grid _, ← mul_div_assoc, div_eq_div_iff (right_ne_zero_of_mul h) h]
  ring_nf

lemma shift₂ (hz : regular z τ σ) : elliptic (z + σ) τ σ = theta z τ * elliptic z τ σ := by
  have : regular z σ τ := fun j k => by simpa [add_comm] using hz k j
  rw [symm, shift this, symm]

end GammaGrid

theorem OMA.solution : type_of% @OMA.S_mo_354918.main := by
  intro z τ σ hτ hσ hz
  lift τ to UpperHalfPlane using hτ
  lift σ to UpperHalfPlane using hσ
  exact ⟨(GammaGrid.quotient (GammaGrid.grid_ok.2 hz)).multipliable, GammaGrid.symm, GammaGrid.periodic,
    GammaGrid.shift hz, GammaGrid.shift₂ hz⟩
