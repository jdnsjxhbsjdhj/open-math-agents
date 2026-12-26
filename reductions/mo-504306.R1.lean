import OMAStatements.S_mo_504306

-- Reduction mo-504306.R1 of "Repulsion of integer points on elliptic curves".
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_504306_R1

open OMA.S_mo_504306

/-- **From a window bound to a colouring.** If no `k + 1` distinct integral points have
their `x`-coordinates inside one half-open window of length `D`, then the points can be
coloured with `k` colours so that points of the same colour have `x`-coordinates at
distance at least `D`.

This half is pure combinatorics and needs nothing about elliptic curves. Build the graph
joining two integral points whose `x`-coordinates differ by less than `D`: it is an
interval graph, and its cliques are exactly sets of points lying in a common window of
length `D`, since pairwise differences below `D` force a span below `D`. The hypothesis
therefore caps the clique number at `k`, and interval graphs are perfect, so `k` colours
suffice. There is also a hands-on route avoiding perfection: on the curve `y² = x³ + A x +
B` the right-hand side must be a square, hence non-negative, so `x` is bounded below by a
quantity depending only on `A` and `B`, and the points may be enumerated from the left;
each point then has at most `k - 1` earlier neighbours within distance `D`, so the greedy
colouring never needs a `k + 1`-st colour. Note that the two points `(x, y)` and `(x, -y)`
are distinct but share an `x`-coordinate, so they must receive different colours - the
hypothesis counts points, not `x`-values, which is what makes this work. -/
def H1 : Prop :=
  ∀ (k D : ℕ), 0 < k → ∀ A B : ℤ,
    (∀ (x : ℤ) (f : Fin (k + 1) → IntegralPoints A B), Function.Injective f →
      ∃ i : Fin (k + 1), ¬((x ≤ (f i).val.1) ∧ (f i).val.1 < x + (D : ℤ))) →
    ∃ color : IntegralPoints A B → Fin k,
      ∀ (P Q : IntegralPoints A B), P ≠ Q → color P = color Q →
        D ≤ (P.val.1 - Q.val.1).natAbs

/-- **The window bound itself: an archimedean repulsion principle.** There is an absolute
`k` such that for every `D`, once the curve has large enough height, no `k + 1` integral
points have their `x`-coordinates in a single window of length `D`.

This is the open content, and it is exactly the archimedean-coordinate repulsion
principle the question asks for. Two features make it delicate. First, the bound must be
UNIFORM in `D`: the same `k` has to work for every window length, with only the height
threshold `H` allowed to grow, so one cannot absorb clustering by enlarging `k`. Second,
Siegel's theorem - that the integral points are finite - is useless here, both because it
is ineffective and because finiteness says nothing about how the points distribute along
the `x`-axis; a curve of small height can carry several integral points within a tiny
window, which is precisely why the hypothesis asks only for curves of large height. The
available technology is the repulsion machinery of Helfgott and Venkatesh: writing the
canonical height as a sum of local heights, they prove `λ_v(P₁ - P₂) ≥ min{λ_v(P₁),
λ_v(P₂)}` at places of potential good reduction, and at places of potential multiplicative
reduction and at the archimedean place they partition the points into boundedly many
pieces on which an inequality of the same shape holds. Turning that into a statement about
integer `x`-coordinates in a short interval means making the archimedean case explicit on
a fixed minimal model, with the minimality conditions `4A³ + 27B² ≠ 0` and no prime with
`p⁴ ∣ A` and `p⁶ ∣ B` doing exactly the work of pinning down the model. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ D : ℕ, ∃ H : ℕ,
    ∀ A B : ℤ, H ≤ max A.natAbs B.natAbs → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      (∀ p : ℕ, p.Prime → ((p : ℤ) ^ 4 ∣ A) → ¬ ((p : ℤ) ^ 6 ∣ B)) →
      ∀ (x : ℤ) (f : Fin (k + 1) → IntegralPoints A B), Function.Injective f →
        ∃ i : Fin (k + 1), ¬((x ≤ (f i).val.1) ∧ (f i).val.1 < x + (D : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_504306.main := by
  intro h1 h2
  obtain ⟨k, hk, hD⟩ := h2
  refine ⟨k, hk, fun D => ?_⟩
  obtain ⟨H, hH⟩ := hD D
  exact ⟨H, fun A B hAB hdisc hmin => h1 k D hk A B (hH A B hAB hdisc hmin)⟩

end OMA.R_mo_504306_R1
