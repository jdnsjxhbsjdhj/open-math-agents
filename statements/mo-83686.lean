/-
Equivariant sheaf invariants, Reynolds exactness, and char-p obstruction on [X / G]

Source: https://mathoverflow.net/questions/83686
Reading Deligne-Mumford section 4, the question asks how coherent sheaves and
sheaf cohomology work on a Deligne-Mumford stack (e.g. a quotient stack [X / G]
with finite stabilizer group G, where H^0([X / G], F) = H^0(X, F)^G and in
characteristic 0 the invariants functor (-)^G is exact).

We formalize the exact Reynolds-averaging exactness theorem for linear
representations of a finite group G over a field k with (|G| : k) != 0,
contrasted with the characteristic-p failure over ZMod 2:
1. G-invariant submodule invSub k G V = { v : V | forall g : G, g • v = v },
   together with G-invariance of ker f and range f for every G-equivariant
   linear map f : V ->ₗ[k] W.
2. Reynolds averaging operator reynolds k G v = (Fintype.card G : k)⁻¹ • sum_g g • v
   when (Fintype.card G : k) != 0:
   - reynolds maps every vector into invSub k G V;
   - reynolds fixes every vector already in invSub k G V (hence is idempotent);
   - reynolds commutes with every G-equivariant linear map f : V ->ₗ[k] W;
   - exactness of (-)^G: if f : V ->ₗ[k] W is G-equivariant and surjective, then
     for every w in invSub k G W there exists v in invSub k G V with f v = w
     (reflecting vanishing of higher group cohomology H^i(G, V) = 0 for i >= 1
     on tame Deligne-Mumford stacks!).
3. Characteristic-2 failure (wild quotient stack): for G = Multiplicative (ZMod 2)
   acting on ZMod 2 x ZMod 2 by swapping coordinates, the G-equivariant map
   f(x, y) = x + y onto the trivial representation ZMod 2 is surjective, yet
   vanishes identically on all G-invariant vectors (so (-)^G fails to be
   right-exact when char k ∣ |G|!).

Not formalized: etale descent for coherent sheaves on arbitrary
Deligne-Mumford stacks (Laumon-Moret-Bailly, Champs Algebriques).

Conventions: Fields k, finite groups G, and representations V, W live in Type u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_83686

/-- Invariant submodule { v : V | ∀ g : G, g • v = v } of a linear G-representation. -/
def invSub (k G V : Type u) [Field k] [Group G]
    [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V] :
    Submodule k V where
  carrier := { v | ∀ g : G, g • v = v }
  zero_mem' := fun g => smul_zero g
  add_mem' := fun {a b} ha hb g => by rw [smul_add, ha g, hb g]
  smul_mem' := fun c {a} ha g => by rw [smul_comm, ha g]

/-- Reynolds averaging operator (|G| : k)⁻¹ • ∑ g : G, g • v. -/
noncomputable def reynolds (k G V : Type u) [Field k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [DistribMulAction G V] (v : V) : V :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, g • v

/-- Coordinate swap action of Multiplicative (ZMod 2) on ZMod 2 x ZMod 2. -/
def swapAct (g : Multiplicative (ZMod 2)) (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if g = 1 then p else (p.2, p.1)

/-- Sum map (x, y) |-> x + y over ZMod 2. -/
def zmod2Sum : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun p := p.1 + p.2
  map_add' a b := add_add_add_comm a.1 b.1 a.2 b.2
  map_smul' c a := (mul_add c a.1 a.2).symm

theorem main : (∀ (k G V W : Type u) [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V] [AddCommGroup W] [Module k W] [DistribMulAction G W] [SMulCommClass G k W] (f : V →ₗ[k] W), (∀ (g : G) (v : V), f (g • v) = g • f v) → (∀ (g : G) (v : V), v ∈ LinearMap.ker f → g • v ∈ LinearMap.ker f) ∧ (∀ (g : G) (w : W), w ∈ LinearMap.range f → g • w ∈ LinearMap.range f) ∧ ((Fintype.card G : k) ≠ 0 → (∀ v : V, reynolds k G V v ∈ invSub k G V) ∧ (∀ v : V, v ∈ invSub k G V → reynolds k G V v = v) ∧ (∀ v : V, reynolds k G V (reynolds k G V v) = reynolds k G V v) ∧ (∀ v : V, f (reynolds k G V v) = reynolds k G W (f v)) ∧ (Function.Surjective f → ∀ w ∈ invSub k G W, ∃ v ∈ invSub k G V, f v = w))) ∧ ((∀ g p, zmod2Sum (swapAct g p) = zmod2Sum p) ∧ Function.Surjective zmod2Sum ∧ ¬ (∀ w : ZMod 2, ∃ p : ZMod 2 × ZMod 2, (∀ g, swapAct g p = p) ∧ zmod2Sum p = w)) := by sorry

end OMA.S_mo_83686
