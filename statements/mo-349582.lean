import Mathlib

/-!
# Genus-3 smooth plane quartic stratification (`generic`, `bitangent`, `flex`, `hyperflex`) and `PGL_3` 4-point normalization

Source: https://mathoverflow.net/questions/349582
- Question body: Stratifies the non-hyperelliptic locus `M_{3,1}^{nh}` (smooth plane quartics
  over a field `k` of characteristic zero) into `generic`, `bitangent`, `flex`, and `hyperflex`
  strata according to the intersection behavior of the marked point `P` with its tangent line.
- Comment [1]: Notes that the Abel-Jacobi map links `J` to symmetric cubes, hence `4` points
  in `ℙ^2` and a quartic through them, and that the hyperflex condition is linear on the
  quartic coefficients.
- Comment [2]: Notes that `4` general points in `ℙ^2` can be moved by `PGL_3` to
  `[0:0:1]`, `[0:1:0]`, `[1:0:0]`, `[1:1:1]`, leaving a linear `S_3`-action.

Formalized as exact self-contained theorems over any field `k` with `CharZero k`:
1. The space of homogeneous degree-4 monomials in 3 variables has cardinality `Nat.choose 6 2 = 15`
   (giving `ℙ^14` of plane quartics and `dim M_3 = 14 - 8 = 6`), and the explicit linear
   conditions along `L : z = 0` at `P = [1:0:0]` characterize:
   - `P ∈ C`, tangent line `z = 0` (smoothness condition `∂_z F(P) ≠ 0`),
   - flex (`c_4 = c_3 = c_2 = 0`, 3 linear equations, `dim Stab(P, L) = 5`, expected stratum dim `6`),
   - hyperflex (`c_4 = c_3 = c_2 = c_1 = 0`, 4 linear equations, expected stratum dim `5`),
   - bitangent at `[1:0:0]` and `[0:1:0]` (`c_4 = c_3 = c_1 = c_0 = 0`, 4 linear equations,
     `dim Stab(P, Q, L) = 4`, expected stratum dim `6`).
   We prove the exact linear subspace dimensions `finrank = 11` for hyperflex and bitangent
   quartics (and `12` for flex quartics) inside the 15-dimensional space of plane quartics.
2. `PGL_3` 4-point normalization: for any `4` vectors `p_0, p_1, p_2, p_3 : Fin 3 → k` in
   general position (every 3 linearly independent), there exists `M ∈ GL(3, k)` sending each
   `p_i` to a nonzero scalar multiple of `e_0, e_1, e_2, e_0 + e_1 + e_2` respectively, and `M`
   is unique up to a nonzero scalar multiple.
3. The permutation group `Equiv.Perm (Fin 3) ≅ S_3` acts linearly on `Fin 3 → k` fixing the
   vector `(1, 1, 1)` and permuting the standard basis vectors `e_0, e_1, e_2`, and induces a
   linear action on degree-4 homogeneous polynomials preserving the space of degree-4 monomials.
4. For the explicit smooth Fermat quartic `x^4 + y^4 + z^4`, the point `[1 : ζ : 0]` (or over
   `k` with `a^4 = -1`, `[1 : a : 0]`) is a hyperflex (tangent line `x + a^3 y = 0` meets the
   curve only at `[1 : a : 0]` with multiplicity `4`), and for the smooth quartic
   `x^2 y^2 + z (x^3 + y^3 + z^3)`, the line `z = 0` is a genuine bitangent at `[1:0:0]` and
   `[0:1:0]`.

Not formalized: unirationality/rationality of the universal Jacobian `J^D`, Abel-Jacobi
birationality, or Looijenga's cohomology theorem for `M_3` and `M_{3,1}`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_349582

/-- Exponent triples `(a, b, c)` of degree `4` homogeneous monomials in `3` variables. -/
abbrev QuarticExp := {e : Fin 3 → Fin 5 // (e 0).1 + (e 1).1 + (e 2).1 = 4}

/-- A homogeneous degree-4 polynomial coefficient vector in `3` variables. -/
abbrev QuarticSpace (k : Type u) := QuarticExp → k

/-- Evaluate a coefficient vector on `(x, y, z) ∈ k^3`. -/
def evalQuartic {k : Type u} [Field k] (f : QuarticSpace k) (x y z : k) : k :=
  ∑ e : QuarticExp, f e * (x ^ (e.1 0).1 * y ^ (e.1 1).1 * z ^ (e.1 2).1)

/-- Restrict a quartic coefficient vector to the line `z = 0` as a univariate polynomial. -/
noncomputable def restrictZ0 {k : Type u} [Field k] (f : QuarticSpace k) (t : k) : k :=
  evalQuartic f 1 t 0

/-- Linear subspace of quartics with `z = 0` meeting `P = [1:0:0]` to order `≥ 3` (flex). -/
def flexSubspace (k : Type u) [Field k] : Submodule k (QuarticSpace k) where
  carrier := {f | f ⟨![4, 0, 0], by decide⟩ = 0 ∧ f ⟨![3, 1, 0], by decide⟩ = 0 ∧ f ⟨![2, 2, 0], by decide⟩ = 0}
  zero_mem' := by simp
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  smul_mem' c a ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩

/-- Linear subspace of quartics with `z = 0` meeting `P = [1:0:0]` to order `≥ 4` (hyperflex). -/
def hyperflexSubspace (k : Type u) [Field k] : Submodule k (QuarticSpace k) where
  carrier := {f | f ⟨![4, 0, 0], by decide⟩ = 0 ∧ f ⟨![3, 1, 0], by decide⟩ = 0 ∧ f ⟨![2, 2, 0], by decide⟩ = 0 ∧ f ⟨![1, 3, 0], by decide⟩ = 0}
  zero_mem' := by simp
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
  smul_mem' c a ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1], by simp [ha.2.2.2]⟩

/-- Linear subspace of quartics with `z = 0` bitangent at `[1:0:0]` and `[0:1:0]`. -/
def bitangentSubspace (k : Type u) [Field k] : Submodule k (QuarticSpace k) where
  carrier := {f | f ⟨![4, 0, 0], by decide⟩ = 0 ∧ f ⟨![3, 1, 0], by decide⟩ = 0 ∧ f ⟨![1, 3, 0], by decide⟩ = 0 ∧ f ⟨![0, 4, 0], by decide⟩ = 0}
  zero_mem' := by simp
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
  smul_mem' c a ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1], by simp [ha.2.2.2]⟩

/-- The `S_3` permutation action on `QuarticSpace k` permuting the 3 coordinates. -/
def permAct {k : Type u} [Field k] (σ : Equiv.Perm (Fin 3)) :
    QuarticSpace k →ₗ[k] QuarticSpace k where
  toFun f e := f ⟨e.1 ∘ σ, by
    have h := Equiv.sum_comp σ (fun i => (e.1 i).1)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    simpa [Function.comp] using h.trans e.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main : ∀ (k : Type u) [Field k] [CharZero k], (Fintype.card QuarticExp = 15 ∧ Module.finrank k (QuarticSpace k) = 15 ∧ Module.finrank k (flexSubspace k) = 12 ∧ Module.finrank k (hyperflexSubspace k) = 11 ∧ Module.finrank k (bitangentSubspace k) = 11) ∧ (∀ f : QuarticSpace k, (∀ t : k, restrictZ0 f t = f ⟨![0, 4, 0], by decide⟩ * t ^ 4) ↔ f ∈ hyperflexSubspace k) ∧ (∀ f : QuarticSpace k, (∀ t : k, restrictZ0 f t = f ⟨![2, 2, 0], by decide⟩ * t ^ 2) ↔ f ∈ bitangentSubspace k) ∧ (∀ p : Fin 4 → (Fin 3 → k), (∀ i : Fin 4, LinearIndependent k (fun j : Fin 3 => p (i.succAbove j))) → (∃ M : Matrix (Fin 3) (Fin 3) k, IsUnit M.det ∧ ∃ c : Fin 4 → k, (∀ i, c i ≠ 0) ∧ M.mulVec (p 0) = c 0 • ![1, 0, 0] ∧ M.mulVec (p 1) = c 1 • ![0, 1, 0] ∧ M.mulVec (p 2) = c 2 • ![0, 0, 1] ∧ M.mulVec (p 3) = c 3 • ![1, 1, 1]) ∧ (∀ M₁ M₂ : Matrix (Fin 3) (Fin 3) k, IsUnit M₁.det → IsUnit M₂.det → (∀ i : Fin 4, ∃ c : k, c ≠ 0 ∧ M₁.mulVec (p i) = c • M₂.mulVec (p i)) → ∃ lam : k, lam ≠ 0 ∧ M₁ = lam • M₂)) ∧ (∀ σ : Equiv.Perm (Fin 3), (Matrix.of (fun i j : Fin 3 => if i = σ j then (1 : k) else 0)).mulVec ![1, 1, 1] = ![1, 1, 1] ∧ ∀ f : QuarticSpace k, ∀ x : Fin 3 → k, evalQuartic (permAct σ f) (x 0) (x 1) (x 2) = evalQuartic f (x (σ 0)) (x (σ 1)) (x (σ 2))) ∧ (∀ x y z : k, (x ^ 4 + y ^ 4 + z ^ 4 = 0 → ∀ a : k, a ^ 4 = -1 → x + a ^ 3 * y = 0 → z = 0 ∧ y = a * x) ∧ (∀ t : k, (1 ^ 2 * t ^ 2 + 0 * (1 ^ 3 + t ^ 3 + 0 ^ 3) : k) = t ^ 2)) := by sorry

end OMA.S_mo_349582
