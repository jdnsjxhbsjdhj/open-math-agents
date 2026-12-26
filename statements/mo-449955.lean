import Mathlib

/-!
# Split Lie 2-algebroids depend on the splitting: the change of splitting action

Source: https://mathoverflow.net/questions/449955

Over a point a Lie 2-algebroid is a Lie 2-algebra, i.e. a degree 2 NQ-manifold over a point. A
split presentation of it is a 2-term L-infinity algebra (V0, V1, d, [.,.], l3) in the sense of
Baez and Crans (Higher dimensional algebra VI, Lemma 33): TwoTerm stores d (linear), the brackets
b x y = [x, y] on V0 and a x h = [x, h] for x in V0, h in V1 (so [h, x] = - a x h and
[h, k] = 0), and l3; IsLInf is the list of axioms (a) to (i) of Lemma 33 with multilinearity.
IsHom is an L-infinity homomorphism (Definition 34): a chain map (f0, f1) and a skew bilinear f2.

A change of splitting of the degree 2 coordinates, xi -> xi + omega(theta, theta), is a skew
bilinear omega : V0 x V0 -> V1. It transforms the split structure into twist V omega, with
[x, y]' = [x, y] + d omega(x, y), [x, h]' = [x, h] + omega(x, d h) and l3' given below.

main proves:
1. for every split structure V satisfying the axioms and skew omega, (id, id, omega) : twist V omega -> V and
   (id, id, -omega) : V -> twist V omega are L-infinity homomorphisms (mutually inverse, their
   composites have zero quadratic part), so all twists present the same Lie 2-algebra;
2. twisting is an action of the additive group of skew forms: twist V 0 = V and
   twist (twist V omega) omega' = twist V (omega + omega');
3. an explicit example over any field: the abelian structure on V0 = k^2, V1 = k, d h = (h, 0),
   and its twist by the determinant are both Lie 2-algebras (axioms (a) to (i)); the twisted
   bracket on V0 is nonzero, and there is no strict isomorphism (f2 = 0, f0 injective or
   surjective) between them in either direction.
So a split Lie 2-algebra(oid) carries strictly more data than the underlying Lie 2-algebra(oid):
the brackets depend on the chosen splitting, and the choices form an orbit of this action.
-/

namespace OMA.S_mo_449955

/-- Split data of a 2-term L-infinity algebra. -/
structure TwoTerm (k V0 V1 : Type) [Field k] [AddCommGroup V0] [Module k V0] [AddCommGroup V1]
    [Module k V1] where
  d : V1 →ₗ[k] V0
  b : V0 → V0 → V0
  a : V0 → V1 → V1
  l3 : V0 → V0 → V0 → V1

variable {k V0 V1 W0 W1 : Type} [Field k] [AddCommGroup V0] [Module k V0] [AddCommGroup V1]
  [Module k V1] [AddCommGroup W0] [Module k W0] [AddCommGroup W1] [Module k W1]

/-- The axioms of a 2-term L-infinity algebra (Baez-Crans, Lemma 33). -/
def IsLInf (V : TwoTerm k V0 V1) : Prop :=
  (∀ x y z, V.b (x + y) z = V.b x z + V.b y z) ∧ (∀ (c : k) x y, V.b (c • x) y = c • V.b x y) ∧
  (∀ x y h, V.a (x + y) h = V.a x h + V.a y h) ∧ (∀ (c : k) x h, V.a (c • x) h = c • V.a x h) ∧
  (∀ x h h', V.a x (h + h') = V.a x h + V.a x h') ∧ (∀ (c : k) x h, V.a x (c • h) = c • V.a x h) ∧
  (∀ x y z w, V.l3 (x + y) z w = V.l3 x z w + V.l3 y z w) ∧
  (∀ (c : k) x z w, V.l3 (c • x) z w = c • V.l3 x z w) ∧
  (∀ x y, V.b x y = - V.b y x) ∧
  (∀ x y z, V.l3 x y z = - V.l3 y x z ∧ V.l3 x y z = - V.l3 x z y) ∧
  (∀ x h, V.d (V.a x h) = V.b x (V.d h)) ∧
  (∀ h h', V.a (V.d h) h' = - V.a (V.d h') h) ∧
  (∀ x y z, V.d (V.l3 x y z) = - V.b (V.b x y) z + V.b (V.b x z) y + V.b x (V.b y z)) ∧
  (∀ x y h, V.l3 (V.d h) x y = - V.a (V.b x y) h - V.a y (V.a x h) + V.a x (V.a y h)) ∧
  (∀ w x y z, - V.a z (V.l3 w x y) - V.a x (V.l3 w y z) + V.l3 (V.b w y) x z +
      V.l3 (V.b x z) w y =
    - V.a y (V.l3 w x z) - V.a w (V.l3 x y z) + V.l3 (V.b w x) y z + V.l3 (V.b w z) x y +
      V.l3 (V.b x y) w z + V.l3 (V.b y z) w x)

/-- L-infinity homomorphisms of 2-term L-infinity algebras (Baez-Crans, Definition 34). -/
def IsHom (V : TwoTerm k V0 V1) (W : TwoTerm k W0 W1) (f0 : V0 →ₗ[k] W0) (f1 : V1 →ₗ[k] W1)
    (f2 : V0 → V0 → W1) : Prop :=
  (∀ h, f0 (V.d h) = W.d (f1 h)) ∧ (∀ x y, f2 x y = - f2 y x) ∧
  (∀ x y z, f2 (x + y) z = f2 x z + f2 y z) ∧ (∀ (c : k) x y, f2 (c • x) y = c • f2 x y) ∧
  (∀ x y, W.d (f2 x y) = f0 (V.b x y) - W.b (f0 x) (f0 y)) ∧
  (∀ x h, f2 x (V.d h) = f1 (V.a x h) - W.a (f0 x) (f1 h)) ∧
  (∀ x y z, - W.a (f0 z) (f2 x y) + f2 (V.b x y) z + f1 (V.l3 x y z) =
    W.l3 (f0 x) (f0 y) (f0 z) + W.a (f0 x) (f2 y z) - W.a (f0 y) (f2 x z) + f2 x (V.b y z) +
      f2 (V.b x z) y)

/-- The split structure after the change of splitting omega. -/
def twist (V : TwoTerm k V0 V1) (ω : V0 →ₗ[k] V0 →ₗ[k] V1) : TwoTerm k V0 V1 where
  d := V.d
  b := fun x y => V.b x y + V.d (ω x y)
  a := fun x h => V.a x h + ω x (V.d h)
  l3 := fun x y z => V.l3 x y z + V.a x (ω y z) - V.a y (ω x z) + V.a z (ω x y) +
    ω x (V.b y z + V.d (ω y z)) + ω (V.b x z + V.d (ω x z)) y - ω (V.b x y + V.d (ω x y)) z

/-- The abelian example: V0 = k^2, V1 = k, d h = (h, 0), all brackets zero. -/
def abelian (k : Type) [Field k] : TwoTerm k (k × k) k where
  d := LinearMap.inl k k k
  b := fun _ _ => 0
  a := fun _ _ => 0
  l3 := fun _ _ _ => 0

/-- The determinant as a skew form k^2 x k^2 -> k. -/
def det2 (k : Type) [Field k] : (k × k) →ₗ[k] (k × k) →ₗ[k] k :=
  LinearMap.mk₂ k (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem main :
    (∀ (k V0 V1 : Type) [Field k] [AddCommGroup V0] [Module k V0] [AddCommGroup V1]
      [Module k V1] (V : TwoTerm k V0 V1) (ω : V0 →ₗ[k] V0 →ₗ[k] V1),
      (∀ x y, ω x y = - ω y x) → IsLInf V →
      IsHom (twist V ω) V LinearMap.id LinearMap.id (fun x y => ω x y) ∧
      IsHom V (twist V ω) LinearMap.id LinearMap.id (fun x y => - ω x y) ∧
      (∀ x y, - ω x y + ω x y = 0)) ∧
    (∀ (k V0 V1 : Type) [Field k] [AddCommGroup V0] [Module k V0] [AddCommGroup V1]
      [Module k V1] (V : TwoTerm k V0 V1) (ω ω' : V0 →ₗ[k] V0 →ₗ[k] V1),
      (∀ x y, ω x y = - ω y x) → IsLInf V →
      twist V 0 = V ∧ twist (twist V ω) ω' = twist V (ω + ω')) ∧
    (∀ (k : Type) [Field k],
      IsLInf (abelian k) ∧ IsLInf (twist (abelian k) (det2 k)) ∧
      (∀ x y, (abelian k).b x y = 0) ∧ (twist (abelian k) (det2 k)).b (1, 0) (0, 1) ≠ 0 ∧
      (¬ ∃ (f0 : (k × k) →ₗ[k] (k × k)) (f1 : k →ₗ[k] k), Function.Injective f0 ∧
        IsHom (twist (abelian k) (det2 k)) (abelian k) f0 f1 (fun _ _ => 0)) ∧
      (¬ ∃ (f0 : (k × k) →ₗ[k] (k × k)) (f1 : k →ₗ[k] k), Function.Surjective f0 ∧
        IsHom (abelian k) (twist (abelian k) (det2 k)) f0 f1 (fun _ _ => 0))) := by
  sorry

end OMA.S_mo_449955
