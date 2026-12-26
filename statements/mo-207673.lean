import Mathlib

/-!
# GL(3) x GL(2) Rankin-Selberg integrand with level N and character

Source: https://mathoverflow.net/questions/207673

F is a Maass form for SL(3, Z) (seen as a function on 3 by 3 real matrices, left invariant under
SL(3, Z)), and g has level N with nebentypus chi: g(gamma m) = chi(d) g(m) for gamma in
Gamma_0(N) with lower right entry d. The post asks how to define the Rankin-Selberg integral
of F restricted to GL(2) against g, which is classical only when g has level 1.

The theorem main gives the classical answer and its obstruction. With embed(m) = diag(m, 1):
1. for every unit u mod N there is gamma in Gamma_0(N) with d = u (coset representatives
   of Gamma_1(N) in Gamma_0(N));
2. the restriction F(embed m) is SL(2, Z) invariant and g is Gamma_1(N) invariant;
3. obstruction: if chi is nontrivial, the naive integrand F(embed m) g(m) is Gamma_0(N)
   invariant only where it vanishes, and every Gamma_0(N) translation invariant functional on
   Gamma_1(N) invariant functions (such as the integral over Gamma_1(N) backslash GL(2, R))
   kills it, so the naive integral is identically zero;
4. the fix: with eta = I + E_32 / N in GL(3, Q), the translate F(eta embed(m)) is
   Gamma_1(N) invariant, and its chi projection
   F_chi(m) = sum over units u of chi(u) F(eta embed(gamma_u m))
   (for any choice of representatives gamma_u) makes F_chi(m) g(m) exactly Gamma_0(N)
   invariant, so the integral of F_chi(m) g(m) |det m|^(s - 1/2) over Gamma_0(N) backslash
   GL(2, R) is well defined.
-/

namespace OMA.S_mo_207673

/-- The embedding m to diag(m, 1) of GL(2) into GL(3). -/
def embed (m : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![m 0 0, m 0 1, 0; m 1 0, m 1 1, 0; 0, 0, 1]

/-- The rational unipotent element eta = I + E_32 / N of GL(3). -/
noncomputable def eta (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 1 / (N : ℝ), 1]

/-- An element of SL(2, Z) as a real matrix. -/
def toR2 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)

/-- An element of SL(3, Z) as a real matrix. -/
def toR3 (γ : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (γ : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℝ)

/-- The lower right entry modulo N. -/
def dmod (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N)

/-- The chi projection of the eta translate of F, built from representatives rep u. -/
noncomputable def twisted (N : ℕ) [NeZero N] (χ : MulChar (ZMod N) ℂ)
    (F : Matrix (Fin 3) (Fin 3) ℝ → ℂ) (rep : (ZMod N)ˣ → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (m : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∑ u : (ZMod N)ˣ, χ (u : ZMod N) * F (eta N * embed (toR2 (rep u) * m))

theorem main : ∀ (N : ℕ) [NeZero N] (χ : MulChar (ZMod N) ℂ),
    (∀ u : (ZMod N)ˣ, ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      γ ∈ CongruenceSubgroup.Gamma0 N ∧ dmod N γ = u) ∧
    ∀ (F : Matrix (Fin 3) (Fin 3) ℝ → ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ → ℂ),
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 3) ℤ) m, F (toR3 γ * m) = F m) →
      (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ m, g (toR2 γ * m) = χ (dmod N γ) * g m) →
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) m,
        F (embed (toR2 γ * m)) = F (embed m)) ∧
      (∀ γ ∈ CongruenceSubgroup.Gamma1 N, ∀ m, g (toR2 γ * m) = g m) ∧
      (χ ≠ 1 → ∀ m, (∀ γ ∈ CongruenceSubgroup.Gamma0 N,
        F (embed (toR2 γ * m)) * g (toR2 γ * m) = F (embed m) * g m) →
        F (embed m) * g m = 0) ∧
      (χ ≠ 1 → ∀ I : (Matrix (Fin 2) (Fin 2) ℝ → ℂ) →ₗ[ℂ] ℂ,
        (∀ φ : Matrix (Fin 2) (Fin 2) ℝ → ℂ,
          (∀ γ ∈ CongruenceSubgroup.Gamma1 N, ∀ m, φ (toR2 γ * m) = φ m) →
          ∀ γ ∈ CongruenceSubgroup.Gamma0 N, I (fun m => φ (toR2 γ * m)) = I φ) →
        I (fun m => F (embed m) * g m) = 0) ∧
      (∀ γ ∈ CongruenceSubgroup.Gamma1 N, ∀ m,
        F (eta N * embed (toR2 γ * m)) = F (eta N * embed m)) ∧
      (∀ rep : (ZMod N)ˣ → Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (∀ u, rep u ∈ CongruenceSubgroup.Gamma0 N ∧ dmod N (rep u) = u) →
        ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ m,
          twisted N χ F rep (toR2 γ * m) * g (toR2 γ * m) = twisted N χ F rep m * g m) := by
  sorry

end OMA.S_mo_207673
