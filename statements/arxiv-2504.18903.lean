import Mathlib

/-!
# Error estimates for piecewise-linear H(div)-conforming divergence-free DG with RK2 for Euler

Source: https://arxiv.org/abs/2504.18903
(Yongbin Han, Yanren Hou, and Xuehua Zhao, "Numerical analysis of an H(div)-conforming
divergence-free DG method with a second-order explicit Runge-Kutta scheme for incompressible flows")

For the 2D incompressible Euler equations discretized by a piecewise-linear (`k = 1`)
`H(div)`-conforming exactly divergence-free DG method with upwind numerical flux and a
second-order explicit Runge-Kutta (Shu-Osher / Heun RK2) time-stepping scheme, the authors
derive an a priori error estimate `O(h^{3/2} + τ^2)` under the restrictive CFL condition
`τ ≲ h^{4/3}` and conjecture that such an error estimate cannot be derived under a standard
CFL condition `τ ≲ h`.

This file formalizes:
1. Exact 2D affine scalar and vector fields, `div`, `curl` (rotated gradient), directional
   derivative, and the broken affine solenoidal `H(div)`-conforming space `V_h` with slip
   boundary condition.
2. Shape-regular 2D triangulations with vertices, triangles, interior edges, boundary edges,
   exact midpoint `L²` inner product, upwind jump seminorm, and continuous `P₁` potential lift
   with zero boundary values.
3. The two-stage explicit RK2 error evolution with frozen cell velocity, upwind stabilization,
   and smooth-solution truncation/nonlinear bounds.
4. The conjecture (`theorem main`): there do not exist mesh-independent constants
   `c₀, C, h₀ > 0` such that for every admissible scheme with `0 < h ≤ h₀` and standard CFL
   condition `τ ≤ c₀ h`, the squared `L²` error at final time `T = N τ` satisfies
   `‖e^N‖² ≤ C (h³ + τ⁴)`.
-/

namespace OMA.S_arxiv_2504_18903

open scoped BigOperators

/-- A vector in `ℝ²`. -/
abbrev Vec2 := ℝ × ℝ

/-- Euclidean dot product on `ℝ²`. -/
def dot (u v : Vec2) : ℝ := u.1 * v.1 + u.2 * v.2

/-- 2D scalar cross product `u₁ v₂ - u₂ v₁`. -/
def cross (u v : Vec2) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Counterclockwise 90° rotation `(-v₂, v₁)`. -/
def rot (v : Vec2) : Vec2 := (-v.2, v.1)

/-- Squared Euclidean norm on `ℝ²`. -/
def normSq (v : Vec2) : ℝ := dot v v

/-- An affine scalar function `ψ(x, y) = c + gx * x + gy * y` on `ℝ²`. -/
structure Affine1 where
  c : ℝ
  gx : ℝ
  gy : ℝ

/-- Pointwise evaluation of an affine scalar function. -/
def Affine1.eval (ψ : Affine1) (p : Vec2) : ℝ := ψ.c + ψ.gx * p.1 + ψ.gy * p.2

/-- Constant gradient `(∂ₓ ψ, ∂ᵧ ψ)`. -/
def Affine1.grad (ψ : Affine1) : Vec2 := (ψ.gx, ψ.gy)

/-- Constant rotated gradient `∇⊥ ψ = (-∂ᵧ ψ, ∂ₓ ψ)`. -/
def Affine1.curl (ψ : Affine1) : Vec2 := rot ψ.grad

/-- A constant scalar function as an `Affine1`. -/
def Affine1.const (a : ℝ) : Affine1 := ⟨a, 0, 0⟩

/-- An affine vector field `v(x, y) = (v₁(x, y), v₂(x, y))` on `ℝ²`. -/
structure Affine2 where
  v1 : Affine1
  v2 : Affine1

/-- Pointwise evaluation of an affine vector field. -/
def Affine2.eval (v : Affine2) (p : Vec2) : Vec2 := (v.v1.eval p, v.v2.eval p)

/-- Constant divergence `∂ₓ v₁ + ∂ᵧ v₂`. -/
def Affine2.div (v : Affine2) : ℝ := v.v1.gx + v.v2.gy

/-- Constant directional derivative `(u · ∇) v` of an affine vector field along `u`. -/
def Affine2.dirDeriv (u : Vec2) (v : Affine2) : Vec2 :=
  (u.1 * v.v1.gx + u.2 * v.v1.gy, u.1 * v.v2.gx + u.2 * v.v2.gy)

/-- A constant vector field as an `Affine2`. -/
def Affine2.const (a : Vec2) : Affine2 := ⟨Affine1.const a.1, Affine1.const a.2⟩

/-- Pointwise addition of broken affine vector fields. -/
def Affine2.add (u v : Affine2) : Affine2 :=
  ⟨⟨u.v1.c + v.v1.c, u.v1.gx + v.v1.gx, u.v1.gy + v.v1.gy⟩,
   ⟨u.v2.c + v.v2.c, u.v2.gx + v.v2.gx, u.v2.gy + v.v2.gy⟩⟩

/-- Scalar multiplication of an affine vector field. -/
def Affine2.smul (s : ℝ) (v : Affine2) : Affine2 :=
  ⟨⟨s * v.v1.c, s * v.v1.gx, s * v.v1.gy⟩,
   ⟨s * v.v2.c, s * v.v2.gx, s * v.v2.gy⟩⟩

/-- The stream-function-like broken affine potential `ψ = u × v` for a frozen velocity `u`. -/
def potential (u : Vec2) (v : Affine2) : Affine1 :=
  ⟨u.1 * v.v2.c - u.2 * v.v1.c,
   u.1 * v.v2.gx - u.2 * v.v1.gx,
   u.1 * v.v2.gy - u.2 * v.v1.gy⟩

/-- A boundary edge of the triangulation. -/
structure BdryEdge (K V : Type) where
  tri : K
  vA : V
  vB : V
  len : ℝ
  normal : Vec2
  len_pos : 0 < len
  normal_unit : normSq normal = 1

/-- A shape-regular, quasi-uniform 2D triangulation of mesh size `h` with bounded vertex valence
and continuous `P₁` Lagrange lift. -/
structure Mesh where
  V : Type
  K : Type
  F : Type
  B : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finK : Fintype K]
  [decK : DecidableEq K]
  [finF : Fintype F]
  [decF : DecidableEq F]
  [finB : Fintype B]
  [decB : DecidableEq B]
  h : ℝ
  σ : ℝ
  h_pos : 0 < h
  σ_ge_one : 1 ≤ σ
  pos : V → Vec2
  isBdryV : V → Bool
  vert : K → Fin 3 → V
  area : K → ℝ
  area_pos : ∀ k, 0 < area k
  area_lower : ∀ k, h ^ 2 / σ ≤ area k
  area_upper : ∀ k, area k ≤ σ * h ^ 2
  left : F → K
  right : F → K
  vA : F → V
  vB : F → V
  len : F → ℝ
  normal : F → Vec2
  len_pos : ∀ f, 0 < len f
  len_lower : ∀ f, h / σ ≤ len f
  len_upper : ∀ f, len f ≤ σ * h
  normal_unit : ∀ f, normSq (normal f) = 1
  bdry : B → BdryEdge K V
  bdry_len_upper : ∀ b, (bdry b).len ≤ σ * h
  bdry_vA_isBdry : ∀ b, isBdryV (bdry b).vA = true
  bdry_vB_isBdry : ∀ b, isBdryV (bdry b).vB = true
  /-- Continuous piecewise-linear (`P₁`) Lagrange interpolation of nodal values. -/
  liftP1 : (V → ℝ) → K → Affine1
  liftP1_eval : ∀ φ k i, (liftP1 φ k).eval (pos (vert k i)) = φ (vert k i)
  liftP1_curl_hdiv : ∀ φ f,
    dot ((liftP1 φ (left f)).curl - (liftP1 φ (right f)).curl) (normal f) = 0
  liftP1_curl_slip : ∀ φ b,
    (∀ v, isBdryV v = true → φ v = 0) →
    dot (liftP1 φ (bdry b).tri).curl (bdry b).normal = 0
  liftP1_grad_sq_le : ∀ φ k,
    normSq (liftP1 φ k).grad ≤ σ / h ^ 2 * ∑ i : Fin 3, (φ (vert k i)) ^ 2
  /-- Vertex-star stability of the Oswald averaging operator (bounded valence & star connectivity):
  for every broken affine scalar field `ψ` and its vertex-star continuous `P₁` recovery `ψ̃` with
  zero boundary values, the squared jump `h⁻¹ ‖ψ - ψ̃‖²` (represented via nodal differences on each
  triangle) is controlled by the interior edge jumps plus boundary vertex values. -/
  star_oswald_bound : ∀ (ψ : K → Affine1) (ψtilde : V → ℝ),
    (∀ v, isBdryV v = false →
      ∃ (w : K → ℝ),
        (∀ k, 0 ≤ w k) ∧ (∑ k : K, w k = 1) ∧
        ψtilde v = ∑ k : K, w k * (ψ k).eval (pos v)) →
    (∀ v, isBdryV v = true → ψtilde v = 0) →
    ∑ k : K, area k * (σ / h ^ 2) * ∑ i : Fin 3,
      ((ψ k).eval (pos (vert k i)) - ψtilde (vert k i)) ^ 2
    ≤ σ / h * (∑ f : F, len f *
        (((ψ (left f)).eval (pos (vA f)) - (ψ (right f)).eval (pos (vA f))) ^ 2 +
         ((ψ (left f)).eval (pos (vB f)) - (ψ (right f)).eval (pos (vB f))) ^ 2) +
       ∑ b : B, (bdry b).len *
        (((ψ (bdry b).tri).eval (pos (bdry b).vA)) ^ 2 +
         ((ψ (bdry b).tri).eval (pos (bdry b).vB)) ^ 2))
  /-- Inverse bound for broken affine scalar gradient minus `P₁` recovery. -/
  grad_diff_bound : ∀ (ψ : K → Affine1) (ψtilde : V → ℝ),
    ∑ k : K, area k * normSq ((ψ k).grad - (liftP1 ψtilde k).grad)
    ≤ ∑ k : K, area k * (σ / h ^ 2) * ∑ i : Fin 3,
        ((ψ k).eval (pos (vert k i)) - ψtilde (vert k i)) ^ 2
  /-- Discrete trace inequality at interior edge endpoints. -/
  trace_edge_left : ∀ (e : K → Affine2),
    ∑ f : F, len f *
      (normSq ((e (left f)).eval (pos (vA f))) + normSq ((e (left f)).eval (pos (vB f))))
    ≤ σ / h * ∑ k : K, area k / 3 *
      ∑ i : Fin 3, normSq ((e k).eval (pos (vert k i)))
  /-- Discrete trace inequality at boundary edge endpoints. -/
  trace_bdry : ∀ (e : K → Affine2),
    ∑ b : B, (bdry b).len *
      (normSq ((e (bdry b).tri).eval (pos (bdry b).vA)) +
       normSq ((e (bdry b).tri).eval (pos (bdry b).vB)))
    ≤ σ / h * ∑ k : K, area k / 3 *
      ∑ i : Fin 3, normSq ((e k).eval (pos (vert k i)))

instance (m : Mesh) : Fintype m.V := m.finV
instance (m : Mesh) : DecidableEq m.V := m.decV
instance (m : Mesh) : Fintype m.K := m.finK
instance (m : Mesh) : DecidableEq m.K := m.decK
instance (m : Mesh) : Fintype m.F := m.finF
instance (m : Mesh) : DecidableEq m.F := m.decF
instance (m : Mesh) : Fintype m.B := m.finB
instance (m : Mesh) : DecidableEq m.B := m.decB

/-- Midpoint of the edge opposite vertex `i` in triangle `k`. -/
noncomputable def Mesh.mid (m : Mesh) (k : m.K) (i : Fin 3) : Vec2 :=
  let a := m.pos (m.vert k ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)
  let b := m.pos (m.vert k ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩)
  ((a.1 + b.1) / 2, (a.2 + b.2) / 2)

/-- Exact `L²(Ω)` inner product on broken affine vector fields via the 3-point midpoint rule. -/
noncomputable def Mesh.l2Inner (m : Mesh) (u v : m.K → Affine2) : ℝ :=
  ∑ k : m.K, m.area k / 3 * ∑ i : Fin 3, dot ((u k).eval (m.mid k i)) ((v k).eval (m.mid k i))

/-- Exact `L²(Ω)` squared norm on broken affine vector fields. -/
noncomputable def Mesh.l2NormSq (m : Mesh) (u : m.K → Affine2) : ℝ := m.l2Inner u u

/-- Exact cell-wise divergence-free condition. -/
def Mesh.IsDivFree (m : Mesh) (e : m.K → Affine2) : Prop :=
  ∀ k : m.K, (e k).div = 0

/-- `H(div)`-conformity across interior edges. -/
def Mesh.IsHdiv (m : Mesh) (e : m.K → Affine2) : Prop :=
  ∀ f : m.F,
    dot ((e (m.left f)).eval (m.pos (m.vA f)) - (e (m.right f)).eval (m.pos (m.vA f)))
        (m.normal f) = 0 ∧
    dot ((e (m.left f)).eval (m.pos (m.vB f)) - (e (m.right f)).eval (m.pos (m.vB f)))
        (m.normal f) = 0

/-- Slip boundary condition `e · n = 0` on boundary edges. -/
def Mesh.IsSlipBC (m : Mesh) (e : m.K → Affine2) : Prop :=
  ∀ b : m.B,
    dot ((e (m.bdry b).tri).eval (m.pos (m.bdry b).vA)) (m.bdry b).normal = 0 ∧
    dot ((e (m.bdry b).tri).eval (m.pos (m.bdry b).vB)) (m.bdry b).normal = 0

/-- Membership in the piecewise-linear `H(div)`-conforming divergence-free DG space `V_h`. -/
def Mesh.InVh (m : Mesh) (e : m.K → Affine2) : Prop :=
  m.IsDivFree e ∧ m.IsHdiv e ∧ m.IsSlipBC e

/-- The upwind jump seminorm squared on interior edges for a frozen velocity `uBar`. -/
def Mesh.upwindSeminormSq (m : Mesh) (uBar : m.K → Vec2) (e : m.K → Affine2) : ℝ :=
  ∑ f : m.F, m.len f * |dot (uBar (m.right f)) (m.normal f)| *
    (normSq ((e (m.left f)).eval (m.pos (m.vA f)) - (e (m.right f)).eval (m.pos (m.vA f))) +
     normSq ((e (m.left f)).eval (m.pos (m.vB f)) - (e (m.right f)).eval (m.pos (m.vB f))))

/-- Vertex-star average (Oswald recovery) of a broken affine scalar field with zero boundary values. -/
def Mesh.oswald (m : Mesh) (ψ : m.K → Affine1) (w : m.V → m.K → ℝ) (v : m.V) : ℝ :=
  if m.isBdryV v then 0 else ∑ k : m.K, w v k * (ψ k).eval (m.pos v)

/-- The discrete divergence-free test correction `r = h ∇⊥ ψ̃` built from a nodal potential `ψ̃`. -/
def Mesh.potentialField (m : Mesh) (ψtilde : m.V → ℝ) : m.K → Affine2 :=
  fun k => Affine2.const (m.h • (m.liftP1 ψtilde k).curl)

/-- Uniform problem parameters for the 2D incompressible Euler `BDM₁`-DG + RK2 error analysis. -/
structure Params where
  /-- Regularity / quasi-uniformity constant bound `σ ≤ σ₀`. -/
  σ₀ : ℝ
  /-- Smooth exact solution bound `‖u‖_{L∞} ≤ U` and Lipschitz bound. -/
  U : ℝ
  /-- Final simulation time `T`. -/
  T : ℝ
  /-- Initial projection error constant: `‖e⁰‖² ≤ C₀ h³`. -/
  C₀ : ℝ
  /-- Upwind dissipation constant `α > 0` in the Shu-Osher RK2 energy identity. -/
  α : ℝ
  /-- Residual bound constant in the first RK2 stage. -/
  CR : ℝ
  /-- Linear Grönwall constant from the smooth exact velocity gradient and consistency. -/
  CL : ℝ
  /-- Truncation / approximation constant multiplying `τ (h³ + τ⁴)`. -/
  CT : ℝ
  /-- Coefficient of `‖g^n + (τ/h) r^n‖²` in the RK2 energy identity. -/
  CG : ℝ
  /-- Nonlinear perturbation constant multiplying `√M h^{1/2} τ ‖e^n‖²`. -/
  CN : ℝ
  σ₀_ge_one : 1 ≤ σ₀
  U_pos : 0 < U
  T_pos : 0 < T
  C₀_nonneg : 0 ≤ C₀
  α_pos : 0 < α
  CR_nonneg : 0 ≤ CR
  CL_nonneg : 0 ≤ CL
  CT_nonneg : 0 ≤ CT
  CG_pos : 0 < CG
  CN_nonneg : 0 ≤ CN

/-- An admissible RK2 error trajectory on a triangulation `m` with time step `τ` and `N` steps. -/
structure RK2Run (p : Params) where
  m : Mesh
  τ : ℝ
  N : ℕ
  σ_le : m.σ ≤ p.σ₀
  τ_pos : 0 < τ
  final_time : (N : ℝ) * τ ≤ p.T
  /-- Discrete error sequence `e^n ∈ V_h`. -/
  e : ℕ → m.K → Affine2
  /-- First-stage RK2 increment `g^n ∈ V_h`. -/
  g : ℕ → m.K → Affine2
  /-- Frozen cell velocity `ū^n` at step `n`. -/
  uBar : ℕ → m.K → Vec2
  /-- Vertex-star averaging weights for Oswald recovery at each vertex. -/
  starW : m.V → m.K → ℝ
  starW_nonneg : ∀ v k, 0 ≤ starW v k
  starW_sum : ∀ v, ∑ k : m.K, starW v k = 1
  e_in_Vh : ∀ n, m.InVh (e n)
  g_in_Vh : ∀ n, m.InVh (g n)
  e_init : m.l2NormSq (e 0) ≤ p.C₀ * m.h ^ 3
  /-- Smooth velocity bounds for the frozen cell velocity `ū^n`. -/
  uBar_bound : ∀ n k, normSq (uBar n k) ≤ p.U ^ 2
  uBar_jump : ∀ n f, normSq (uBar n (m.left f) - uBar n (m.right f)) ≤ (p.U * m.h) ^ 2
  uBar_bdry_normal : ∀ n b, |dot (uBar n (m.bdry b).tri) (m.bdry b).normal| ≤ p.U * m.h
  /-- Equivalence of vertex-averaged norm and exact midpoint `L²` norm for affine fields. -/
  vert_equiv_l2 : ∀ (v : m.K → Affine2),
    ∑ k : m.K, m.area k / 3 * ∑ i : Fin 3, normSq ((v k).eval (m.pos (m.vert k i)))
    ≤ p.σ₀ * m.l2NormSq v
  /-- First-stage RK2 error equation tested against any `v ∈ V_h`, with `ψ = ū × e` and
  `∇⊥ ψ = (ū · ∇) e`. -/
  stage1_eq : ∀ n (v : m.K → Affine2), m.InVh v →
    |m.l2Inner (g n) v +
     τ * ∑ k : m.K, m.area k / 3 * ∑ i : Fin 3,
       dot ((e n k).dirDeriv (uBar n k)) ((v k).eval (m.mid k i))|
    ≤ τ * p.CR * Real.sqrt (m.l2NormSq (e n) + m.h ^ 3 + τ ^ 4) * Real.sqrt (m.l2NormSq v)
  /-- Shu-Osher RK2 energy inequality for one step `n → n+1`, given a bootstrap bound `M`. -/
  rk2_energy : ∀ (M : ℝ), 0 ≤ M → ∀ n, n < N →
    m.l2NormSq (e n) ≤ M * m.h ^ 3 →
    m.l2NormSq (e (n + 1)) - m.l2NormSq (e n) + p.α * τ * m.upwindSeminormSq (uBar n) (e n)
    ≤ (p.CL + p.CN * Real.sqrt M * Real.sqrt m.h) * τ * m.l2NormSq (e n) +
      p.CT * τ * (m.h ^ 3 + τ ^ 4) +
      p.CG * m.l2NormSq (fun k => (g n k).add (Affine2.smul (τ / m.h)
        (m.potentialField (m.oswald (fun j => potential (uBar n j) (e n j)) starW) k)))

/-- **Conjecture of Han–Hou–Zhao (arXiv:2504.18903)**:
there exists an admissible parameter regime for the piecewise-linear (`k = 1`)
`H(div)`-conforming divergence-free DG method with explicit RK2 time-stepping for the 2D
incompressible Euler equations in which the `O(h^{3/2} + τ²)` error estimate cannot be derived
under a standard CFL condition `τ ≤ c₀ h` with mesh-independent constants. -/
theorem main :
    ∃ p : Params,
      ¬ ∃ (c₀ C h₀ : ℝ), 0 < c₀ ∧ 0 < C ∧ 0 < h₀ ∧
        ∀ r : RK2Run p, r.m.h ≤ h₀ → r.τ ≤ c₀ * r.m.h →
          r.m.l2NormSq (r.e r.N) ≤ C * (r.m.h ^ 3 + r.τ ^ 4) := by
  sorry

end OMA.S_arxiv_2504_18903
