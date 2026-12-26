import Mathlib

/-!
# Nearby cycles as the direct image under a collapsing map

Source: https://mathoverflow.net/questions/404422

The post recalls the geometric description of nearby cycles (Goresky--MacPherson): for a proper stratified map f : X -> D the nearby cycles
psi_f(F) = i^* j~_* j~^* F, with j~ the map to X from the pullback of X to the universal cover of the punctured disc, are the direct image r_*(F | X_t)
under a retraction r of a nearby fibre onto the special fibre. It asks how this is subsumed by the algebraic, sheaf-theoretic formalism.

The theorem derives the geometric description from the sheaf-theoretic definition, for sheaves of sets (hence for the degree 0 part of nearby cycles
of any abelian sheaf). The geometric input is recorded in Collapse: X retracts onto the special fibre Z by R; (R, rho) is a closed map (which holds
when X is proper over the disc); and the pullback of X to the covering T of the punctured disc is a product Y x T, compatibly with R. T can be the half-open
interval, i.e. a ray, or the universal cover of the punctured disc: only the connectedness of the sets h < delta is used. The sheaf on X outside Z, pulled back
to Y x T, is the pullback of a sheaf G on the fibre Y; this is what constructibility gives along the trivialisation.

Statement: at every point z of Z the canonical map from the stalk of r_* G to the stalk of i^* j_* (pr^* G) is bijective. A sheaf of sets G is given by
its etale space p : E -> Y, a local homeomorphism; its sections are the continuous sections of p.
-/

open Topology

namespace OMA.S_mo_404422

/-- The geometry near the special fibre Z of X, trivialised along T. -/
structure Collapse (X Z Y T : Type) [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace T] where
  /-- the inclusion of the special fibre -/
  i : Z → X
  /-- the retraction onto the special fibre -/
  R : X → Z
  /-- the distance to the special fibre, that is, the absolute value of f -/
  rho : X → ℝ
  /-- the absolute value on the covering T of the punctured disc -/
  h : T → ℝ
  /-- the map from the pullback of X to T, identified with Y x T, to X -/
  j : Y × T → X
  /-- the collapsing map from the nearby fibre to the special fibre -/
  r : Y → Z
  cont_i : Continuous i
  cont_R : Continuous R
  cont_rho : Continuous rho
  cont_h : Continuous h
  cont_j : Continuous j
  cont_r : Continuous r
  R_i : ∀ z, R (i z) = z
  rho_zero : ∀ x, rho x = 0 ↔ x ∈ Set.range i
  closed : IsClosedMap fun x => (R x, rho x)
  h_pos : ∀ t, 0 < h t
  h_conn : ∀ d > 0, IsConnected {t | h t < d}
  R_j : ∀ y t, R (j (y, t)) = r y
  rho_j : ∀ y t, rho (j (y, t)) = h t

variable {X Z Y T E : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace T] [TopologicalSpace E]

/-- Representatives of germs at z of sections of r_* G: a section of G over the preimage under r of an open neighbourhood V of z. -/
structure PreGermY (K : Collapse X Z Y T) (p : E → Y) (z : Z) where
  V : Set Z
  open_V : IsOpen V
  mem : z ∈ V
  s : K.r ⁻¹' V → E
  cont : Continuous s
  sec : ∀ y, p (s y) = y

/-- Representatives of germs at i(z) of sections of j_* pr^* G: a section of pr^* G over the preimage under j of an open neighbourhood U of i(z). -/
structure PreGermX (K : Collapse X Z Y T) (p : E → Y) (z : Z) where
  U : Set X
  open_U : IsOpen U
  mem : K.i z ∈ U
  s : K.j ⁻¹' U → E
  cont : Continuous s
  sec : ∀ q, p (s q) = q.1.1

/-- Two sections of r_* G have the same germ at z if they agree over a smaller neighbourhood of z. -/
def EqvY (K : Collapse X Z Y T) (p : E → Y) (z : Z) (a b : PreGermY K p z) : Prop :=
  ∃ W : Set Z, IsOpen W ∧ z ∈ W ∧ ∀ y (ha : y ∈ K.r ⁻¹' a.V) (hb : y ∈ K.r ⁻¹' b.V), K.r y ∈ W → a.s ⟨y, ha⟩ = b.s ⟨y, hb⟩

/-- Two sections of j_* pr^* G have the same germ at i(z) if they agree over a smaller neighbourhood of i(z). -/
def EqvX (K : Collapse X Z Y T) (p : E → Y) (z : Z) (a b : PreGermX K p z) : Prop :=
  ∃ W : Set X, IsOpen W ∧ K.i z ∈ W ∧ ∀ q (ha : q ∈ K.j ⁻¹' a.U) (hb : q ∈ K.j ⁻¹' b.U), K.j q ∈ W → a.s ⟨q, ha⟩ = b.s ⟨q, hb⟩

/-- The stalk of r_* G at z. -/
def StalkY (K : Collapse X Z Y T) (p : E → Y) (z : Z) : Type := Quot (EqvY K p z)

/-- The stalk of the nearby cycles i^* j_* pr^* G at z. -/
def StalkX (K : Collapse X Z Y T) (p : E → Y) (z : Z) : Type := Quot (EqvX K p z)

/-- The canonical map: a section of G over the preimage of V under r is pulled back to the preimage of the open set R^(-1)(V) under j. -/
def pull (K : Collapse X Z Y T) (p : E → Y) (z : Z) (a : PreGermY K p z) : PreGermX K p z where
  U := K.R ⁻¹' a.V
  open_U := a.open_V.preimage K.cont_R
  mem := by rw [Set.mem_preimage, K.R_i]; exact a.mem
  s := fun q => a.s ⟨q.1.1, show K.r q.1.1 ∈ a.V from (K.R_j q.1.1 q.1.2) ▸ (show K.R (K.j (q.1.1, q.1.2)) ∈ a.V from q.2)⟩
  cont := a.cont.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
    fun q => show K.r q.1.1 ∈ a.V from (K.R_j q.1.1 q.1.2) ▸ (show K.R (K.j (q.1.1, q.1.2)) ∈ a.V from q.2))
  sec := fun q => a.sec _

/-- The canonical map on stalks. -/
def comparison (K : Collapse X Z Y T) (p : E → Y) (z : Z) : StalkY K p z → StalkX K p z :=
  Quot.map (pull K p z) (by
    rintro a b ⟨W, hW, hz, h⟩
    refine ⟨K.R ⁻¹' W, hW.preimage K.cont_R, by rw [Set.mem_preimage, K.R_i]; exact hz, fun q ha hb hq => h _ _ _ ?_⟩
    show K.r q.1 ∈ W
    exact (K.R_j q.1 q.2) ▸ (show K.R (K.j (q.1, q.2)) ∈ W from hq))

theorem main :
    ∀ (X Z Y T E : Type) [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace T] [TopologicalSpace E]
      (K : Collapse X Z Y T) (p : E → Y), IsLocalHomeomorph p →
      ∀ z : Z, Equivalence (EqvY K p z) ∧ Equivalence (EqvX K p z) ∧ Function.Bijective (comparison K p z) := by
  sorry

end OMA.S_mo_404422
