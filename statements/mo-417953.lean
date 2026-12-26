import Mathlib

/- A concrete consequence of smoothability, in the commuting matrix model of points of affine m space. If a tuple Y of complex n by n matrices is a limit of simultaneously diagonalizable tuples with n distinct joint eigenvalue points (a limit of reduced n point schemes), then the linearized commutator equations at Y have solution space of dimension at least m n + n^2 - n. This is the matrix form of the obstruction dim T_Z Hilb >= m n at smoothable points, obtained by upper semicontinuity. The comparison with the Hilbert scheme tangent space through cyclic vectors is not formalized. -/
namespace OMA.S_mo_417953

/-- Linearization of the equations `[X_i, X_j] = 0` at the tuple `Y`. -/
def lin {m n : ℕ} (Y : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    (Fin m → Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] (Fin m → Fin m → Matrix (Fin n) (Fin n) ℂ) where
  toFun d i j := d i * Y j - Y j * d i + (Y i * d j - d j * Y i)
  map_add' a b := by
    funext i j
    simp only [Pi.add_apply, add_mul, mul_add]
    abel
  map_smul' c a := by
    funext i j
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]

theorem main : ∀ (m n : ℕ) (Y : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (P : ℕ → (Matrix (Fin n) (Fin n) ℂ)ˣ) (p : ℕ → Fin m → Fin n → ℂ)
    (distinct : ∀ k (a b : Fin n), a ≠ b → ∃ i, p k i a ≠ p k i b)
    (lim : ∀ i, Filter.Tendsto
      (fun k => (P k : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (p k i) *
        (((P k)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) Filter.atTop (nhds (Y i))),
    m * n + (n * n - n) ≤ Module.finrank ℂ (LinearMap.ker (lin Y)) := by
  sorry

end OMA.S_mo_417953
