/-
Motivic integral computation for D_1 + D_2: contact-locus convolution and Fubini product

Source: https://mathoverflow.net/questions/470806
For smooth divisors D_1, D_2 on a smooth complex variety X, the question computes
the motivic integral
  int_{J_infty(X)} L^{-ord_{D_1 + D_2}} dmu = sum_{k=0}^infty mu(ord_{D_1 + D_2}^{-1}(k)) L^{-k}
by partitioning ord_{D_1+D_2}^{-1}(m) = coprod_{i=0}^m (ord_{D_1}^{-1}(i) cap ord_{D_2}^{-1}(m - i)),
comparing with the single-divisor case aD (whose m-th contact locus is empty
unless a | m).

We formalize the exact contact-locus partition, the single-divisor geometric
series in PowerSeries Q, and the Fubini/Cauchy-product evaluation:
1. Exact contact-locus convolution decomposition for ANY ord1, ord2 : J -> N:
   For every m : N,
     {γ | ord1 γ + ord2 γ = m} = ⋃ i ∈ Finset.range (m + 1), ({γ | ord1 γ = i} ∩ {γ | ord2 γ = m - i}),
   with pairwise disjoint summands for i != j!
2. Single-divisor reindexing (a * D has empty m-th contact locus when ¬ a ∣ m):
   For any a >= 1 and any ord : J -> N, if ¬ a ∣ m then {γ | a * ord γ = m} = ∅,
   and for any r : N, {γ | a * ord γ = a * r} = {γ | ord γ = r}!
3. Exact formal geometric series in PowerSeries Q for 1 / (1 - X^k):
   For every k >= 1, defining geomSeries k = PowerSeries.mk (fun m => if k ∣ m then 1 else 0),
     (1 - PowerSeries.X ^ k) * geomSeries k = 1!
4. Exact Cauchy product / Fubini evaluation for transverse divisors a D_1 + b D_2:
   For any sequences mu1, mu2 : N -> Q,
     PowerSeries.mk (fun m => ∑ i ∈ Finset.range (m + 1), mu1 i * mu2 (m - i))
       = PowerSeries.mk mu1 * PowerSeries.mk mu2;
   and for any a, b >= 1, the motivic integral series
     Z_a = (1 - X) * geomSeries (a + 1),   Z_b = (1 - X) * geomSeries (b + 1)
   satisfies
     (1 - X ^ (a + 1)) * (1 - X ^ (b + 1)) * (Z_a * Z_b) = (1 - X) ^ 2
   (proving Z_a * Z_b = (1 - L^{-1})^2 / ((1 - L^{-(a+1)})(1 - L^{-(b+1)}))!).

Not formalized: motivic measure mu on the arc space J_infty(X) and resolution
of singularities for non-transverse intersections of D_1 and D_2.

Conventions: formal power series live in PowerSeries Q (with X representing L^{-1}).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_470806

/-- Formal geometric series sum_{r >= 0} X^{k*r} = 1 / (1 - X^k) in Q[[X]]. -/
noncomputable def geomSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then 1 else 0

theorem main : (∀ (J : Type) (ord1 ord2 : J → ℕ) (m : ℕ), {γ : J | ord1 γ + ord2 γ = m} = (⋃ i ∈ Finset.range (m + 1), ({γ : J | ord1 γ = i} ∩ {γ : J | ord2 γ = m - i})) ∧ (∀ i j : ℕ, i ≠ j → Disjoint ({γ : J | ord1 γ = i} ∩ {γ : J | ord2 γ = m - i}) ({γ : J | ord1 γ = j} ∩ {γ : J | ord2 γ = m - j}))) ∧ (∀ (J : Type) (ord : J → ℕ) (a m r : ℕ), 1 ≤ a → (¬ a ∣ m → {γ : J | a * ord γ = m} = ∅) ∧ {γ : J | a * ord γ = a * r} = {γ : J | ord γ = r}) ∧ (∀ k : ℕ, 1 ≤ k → (1 - PowerSeries.X ^ k) * geomSeries k = 1) ∧ (∀ (μ1 μ2 : ℕ → ℚ), PowerSeries.mk (fun m => ∑ i ∈ Finset.range (m + 1), μ1 i * μ2 (m - i)) = PowerSeries.mk μ1 * PowerSeries.mk μ2) ∧ (∀ a b : ℕ, (1 - PowerSeries.X ^ (a + 1)) * (1 - PowerSeries.X ^ (b + 1)) * (((1 - PowerSeries.X) * geomSeries (a + 1)) * ((1 - PowerSeries.X) * geomSeries (b + 1))) = (1 - PowerSeries.X) ^ 2) := by sorry

end OMA.S_mo_470806
