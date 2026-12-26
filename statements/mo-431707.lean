import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler steps, backpropagation, and the limits of 24-bit image data

Source: Alberto Carraro, https://mathoverflow.net/questions/431707
Credit: @siddsg7

The question specifies no architecture, loss or accuracy metric. We
answer two precise aspects. There is an exact correspondence of steps
with a suitable loss. Image data alone cannot in general give arbitrarily
accurate recovery of the underlying concentrations as K grows.

For the positive result let I index pixels times the two species.
Give neighboring pixels in each channel edge weights D / mesh² and
couple the two species at each site by a common weight c. Use zero on
other edges. Then rate is the five-point diffusion stencil with affine
reactions bᵢ + rᵢ uᵢ + c(u_other - uᵢ). Missing exterior edges implement
zero flux. We allow every finite symmetric weight system. The network
takes K decoded images, pools by averaging and adds a learned bias
per output coordinate. Backpropagation computes the partial derivatives
of the displayed energy loss. A full gradient update with learning rate
h gives exactly an explicit Euler step of size h on the network output,
at every iteration. This is an identity, without a stability assumption.

For the negative result use two heat equations, unit diffusion, zero
reactions, unit pixels and concentration range [0,256]. Both species
equal the same constant c in (0,1), at all times. These are bounded
stationary solutions. Euler preserves them exactly and every pixel lies
strictly in bin zero in both channels. For any image-only learner of
one concentration, one of c = 1/4 and c = 3/4 gives absolute error at
least 1/4 for arbitrarily large K. The same network and algorithm may
therefore match solver steps perfectly without a general consistency
guarantee. A related desk note by @dr-jun considers a different question
of identifying coupling constants when the states themselves coincide.
-/

namespace OMA.S_mo_431707
noncomputable section
open Finset
variable {I : Type} [Fintype I]

def rate (w : I → I → ℝ) (r b u : I → ℝ) (i : I) :=
  b i + r i * u i + ∑ j, w i j * (u j - u i)

def step (w : I → I → ℝ) (r b : I → ℝ) (h : ℝ) (u : I → ℝ) (i : I) :=
  u i + h * rate w r b u i

def loss (w : I → I → ℝ) (r b u : I → ℝ) :=
  ∑ i, (-(b i * u i) - r i * u i ^ 2 / 2 +
    ∑ j, w i j * (u i - u j)^2 / 4)

def net {K : ℕ} (Y : Fin K → I → ℝ) (θ : I → ℝ) (i : I) :=
  (∑ k, Y k i) / K + θ i

def grad [DecidableEq I] {K : ℕ} (Y : Fin K → I → ℝ) (w : I → I → ℝ)
    (r b θ : I → ℝ) (i : I) :=
  deriv (fun t : ℝ => loss w r b (net Y (fun j => θ j + t * if j = i then 1 else 0))) 0

def train [DecidableEq I] {K : ℕ} (Y : Fin K → I → ℝ) (w : I → I → ℝ)
    (r b : I → ℝ) (h : ℝ) (θ : I → ℝ) (i : I) :=
  θ i - h * grad Y w r b θ i

def Correspondence : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (K : ℕ), 0 < K →
  ∀ (Y : Fin K → I → ℝ) (w : I → I → ℝ), (∀ i j, w i j = w j i) →
  ∀ (r b θ : I → ℝ) (h : ℝ) (n : ℕ),
    net Y ((train Y w r b h)^[n] θ) = (step w r b h)^[n] (net Y θ)

def Heat (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, HasDerivAt (u x y)
    (deriv (deriv (fun s => u s y t)) x + deriv (deriv (fun s => u x s t)) y) t

def pixel (u : ℝ → ℝ → ℝ → ℝ) (i j : ℕ) :=
  ∫ x in (i:ℝ)..(i+1:ℝ), ∫ y in (j:ℝ)..(j+1:ℝ), u x y 0

abbrev RGB := Fin 256 × Fin 256 × Fin 256

def data (c : ℝ) (K N M : ℕ) : Fin K → Fin N → Fin M → RGB :=
  fun _ i j =>
    let v : Fin 256 := Fin.ofNat 256 ⌊pixel (fun _ _ _ => c) i.val j.val⌋₊
    (v,v,255)

def Obstruction : Prop :=
  (∀ c : ℝ, 0 < c → c < 1 →
    Heat (fun _ _ _ => c) ∧
    (∀ (I : Type) [Fintype I] (w : I → I → ℝ) (h : ℝ) (n : ℕ),
      (step w 0 0 h)^[n] (fun _ => c) = fun _ => c) ∧
    (∀ K N M : ℕ, data c K N M = fun _ _ _ => (0,0,255))) ∧
  ∀ N M : ℕ, 0 < N → 0 < M →
    ∀ L : (K : ℕ) → (Fin K → Fin N → Fin M → RGB) → ℝ,
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ n : ℕ, ∃ K : ℕ, n < K ∧ 1/4 ≤ |L K (data c K N M) - c|

def Claim : Prop := Correspondence ∧ Obstruction

theorem main : Claim := by
  sorry

end
end OMA.S_mo_431707
