import Mathlib

/-!
# Golod-Shafarevich groups with vanishing L2-Betti numbers

Source: https://mathoverflow.net/questions/285397

The question asks what is known about L2-Betti numbers of Golod-Shafarevich groups. The theorem
shows that the Golod-Shafarevich condition alone forces no L2-Betti number to be nonzero: for every
d at least 2 the group G d = (free group of rank d) x Z is a Golod-Shafarevich group for every prime
p, while its reduced L2-homology vanishes in every degree.

The Golod-Shafarevich condition is the usual one: a finite presentation whose relators have degrees
deg i in the Zassenhaus p-filtration and 1 - |X| t + sum t^(deg i) < 0 for some t in (0,1).
The L2-homology is that of the complex of the presentation with generators x_1, ..., x_d, z and
relators [x_i, z], tensored with l2(G). This presentation complex is the product of a wedge of
circles and a circle, hence a classifying space of G, so there is no homology in other degrees.
-/

namespace OMA.S_mo_285397

/-- The span of the elements `g - 1` in the group algebra over `ZMod p` of a free group. -/
noncomputable def augSpan (p : ℕ) (X : Type) :
    Submodule (ZMod p) (MonoidAlgebra (ZMod p) (FreeGroup X)) :=
  Submodule.span (ZMod p) (Set.range fun g : FreeGroup X => MonoidAlgebra.of (ZMod p) _ g - 1)

/-- `w` has degree at least `n` in the Zassenhaus `p`-filtration: `w - 1` lies in the `n`-th power
of the augmentation ideal. -/
def ZassenhausGE (p : ℕ) {X : Type} (n : ℕ) (w : FreeGroup X) : Prop :=
  MonoidAlgebra.of (ZMod p) _ w - 1 ∈ augSpan p X ^ n

/-- `G` has a finite presentation which satisfies the Golod-Shafarevich condition for `p`. -/
def IsGolodShafarevich (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (X I : Type) (_ : Fintype X) (_ : Fintype I) (r : I → FreeGroup X) (deg : I → ℕ),
    (∀ i, 1 ≤ deg i ∧ ZassenhausGE p (deg i) (r i)) ∧
    Nonempty (G ≃* PresentedGroup (Set.range r)) ∧
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 - (Fintype.card X : ℝ) * t + ∑ i, t ^ deg i < 0

/-- The Hilbert space of square summable functions on `G`. -/
noncomputable abbrev L2 (G : Type) := lp (fun _ : G => ℂ) 2

/-- Right multiplication by the group element `g` on square summable functions. -/
noncomputable def rmul {G : Type} [Group G] (g : G) : L2 G →ₗᵢ[ℂ] L2 G where
  toFun f := ⟨fun x => f (x * g⁻¹), by
    have h := lp.memℓp f
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num)] at h ⊢
    exact (Equiv.mulRight g⁻¹).summable_iff.2 h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact (Equiv.mulRight g⁻¹).tsum_eq fun x => ‖f x‖ ^ (2 : ENNReal).toReal

/-- The direct product of the free group of rank `d` and the infinite cyclic group. -/
abbrev G (d : ℕ) := FreeGroup (Fin d) × Multiplicative ℤ

/-- The free generators. -/
def x {d : ℕ} (i : Fin d) : G d := (FreeGroup.of i, 1)

/-- The central generator. -/
def z {d : ℕ} : G d := (1, Multiplicative.ofAdd 1)

/-- The first differential: the generator `s` of the presentation goes to `s - 1`. -/
noncomputable def d1 {d : ℕ} (w : (Fin d → L2 (G d)) × L2 (G d)) : L2 (G d) :=
  ∑ i, (rmul (x i) (w.1 i) - w.1 i) + (rmul z w.2 - w.2)

/-- The second differential, given by the Fox derivatives of the relators `[x i, z]`: they are
`1 - z` with respect to `x i`, and `x i - 1` with respect to `z`. -/
noncomputable def d2 {d : ℕ} (b : Fin d → L2 (G d)) : (Fin d → L2 (G d)) × L2 (G d) :=
  (fun i => b i - rmul z (b i), ∑ i, (rmul (x i) (b i) - b i))

theorem main : ∀ d : ℕ, 2 ≤ d →
    (∀ p : ℕ, p.Prime → IsGolodShafarevich p (G d)) ∧
    DenseRange (d1 (d := d)) ∧
    {w | d1 (d := d) w = 0} = closure (Set.range d2) ∧
    Function.Injective (d2 (d := d)) := by
  sorry

end OMA.S_mo_285397
