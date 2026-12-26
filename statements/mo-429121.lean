import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Explicit universal constants in the Naor–Neiman argument

Source: https://mathoverflow.net/questions/429121
Credit: AB_IM (question), Naor and Neiman (embedding argument),
@siddsg7 (explicit estimates and proof).
Reference: https://arxiv.org/pdf/1012.2307, Section 3.

One sufficient choice is c = 1024 in N = ⌈c log K / θ⌉ and a distortion
prefactor 2^27 on (log K / ε)^(1+3θ). These generous bounds use natural
logs. The inequality for N in the question points the wrong way.

Here are the interfaces to the published argument. The question asks
for its numerical constants. No new probabilistic embedding theorem
is needed.

* Write κ = log K, L = log(κ/ε), β = 1−ε, τ as in (15).
  In (21) put a = 64κ/τ. Split at the last j with τ^(j/β) ≥ a d.
  The coarser terms have geometric bound (a d)^β/(1−τ^(ε/β))
  and the finer ones (a d)^β/(1−τ), also if the first part is empty.
  The first estimate below bounds the coefficient of d^β by A.
* Take a net of radius δ_i = (τ^(i+1)/(8A))^(1/β) at scale i,
  a harmless tightening in (27). Use 2τ^(i/β) < d ≤ 2τ^((i−1)/β).
  Since δ_i ≤ τ^(i/β)/8 the net pair belongs to (28). Transferring
  the two ends costs at most τ^(i+1)/4. Thus on the good event at
  least half the coordinates give ≥ τ^(i+1)/4 before normalization.
  This yields a lower coefficient τ²/16. The last estimate below
  bounds the resulting distortion.
* Both endpoints of every neighbor in (45) lie within
  r = 8τ^((i−1)/β) of the first endpoint, by the triangle inequality
  and 3+4τ^(1/β)+3 ≤ 8. This also covers the original pair.
  The ratio 4r/δ_i is exactly 32 (8A/τ²)^(1/β). After m doublings
  of the cover its radii are ≤ δ_i/4, so each ball contains at most
  one net point. Hence the degree plus one is at most K^(2m).
* Use the conditional estimate (48) and the local lemma as in Lemma
  3.3. The third estimate below explicitly bounds the degree exponent.
  The next checks the entire numerical local lemma condition for every
  allowed parameter, including K = 2. The equivalence at the end
  gives the correct threshold for any degree bound D on degree plus one.
-/

namespace OMA.S_mo_429121
open Real
noncomputable section

def Claim : Prop :=
  ∀ K ε θ : ℝ, 2 ≤ K → 0 < ε → ε < 1/2 → 0 < θ → θ < 1 →
    let κ := log K
    let L := log (κ/ε)
    let τ := exp (-θ*L)/32
    let β := 1-ε
    let A := 8192 * exp ((1+θ)*L)
    let m := ⌈58 + 12*L⌉₊
    let N := ⌈1024*κ/θ⌉₊
    (64*κ/τ)^β * (1/(1-τ^(ε/β)) + 1/(1-τ)) ≤ A ∧
    32 * (8*A/τ^2)^(1/β) ≤ (2:ℝ)^m ∧
    2*(m:ℝ) ≤ 496*L ∧
    exp 1 * (ε/κ)^(θ*(N:ℝ)/2) * K^(2*m) ≤ 1 ∧
    16*A/τ^2 ≤ 2^27 * (κ/ε)^(1+3*θ) ∧
    ∀ D n : ℝ, 0 < D →
      (exp 1 * (ε/κ)^(θ*n/2) * D ≤ 1 ↔ 2*(1+log D)/(θ*L) ≤ n)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_429121
