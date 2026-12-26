import Mathlib

/-!
# Trapping a particle: exit time through a tunnel depends on the trap only via its size

Source: https://mathoverflow.net/questions/179660
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

A particle walks at random in a tunnel which ends in a region Y; does the
shape of Y affect the mean time to leave through the other end?

Scope. This is the exact answer for the discrete model: simple random walk
on an arbitrary finite graph G (tunnel together with the trap Y, of any
shape), where the exit e is a vertex whose only neighbour is the tunnel
vertex s. The function h is any solution of the mean hitting time
equations: h e = 0 and, at every other vertex, h v is one plus the average
of h over the neighbours of v (written multiplied by the degree). The
theorem says that the mean exit time from s is exactly twice the number of
edges minus one. So it is independent of the shape of Y and depends only
on its size, measured by the number of edges (the discrete area); at a
fixed number of vertices, adding edges inside Y makes the trap slower.
The continuous analogue is the flux identity for the mean exit time u
(Laplacian of u equal to minus two, reflecting walls): the cross section
average of u in the tunnel depends on Y only through its area. Brownian
motion in a planar domain itself is not formalized here.
-/

namespace OMA.S_mo_179660

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (e s : V) (h : V → ℝ),
      (∀ w, G.Adj e w ↔ w = s) → h e = 0 →
      (∀ v, v ≠ e →
        (G.degree v : ℝ) * h v = G.degree v + ∑ w ∈ G.neighborFinset v, h w) →
      h s = 2 * (G.edgeFinset.card : ℝ) - 1 := by
  sorry

end OMA.S_mo_179660
