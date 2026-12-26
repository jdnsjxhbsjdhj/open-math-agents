import Mathlib

/-!
# Sections of the pro-étale sheaves Z_l and Q_l: locally constant vs continuous maps (MO 358845)

Source: https://mathoverflow.net/questions/358845
Claim lives in: comments [8], [1], and [0] on the question:
- [8]: "Z_l and Q_l are not constant sheaves; rather they carry a topology that affect the
  sections over a pro-étale cover."
- [1]: "Yes: the sections over U are continuous maps U -> Q_l, so when U has finitely many
  components (e.g. U is of finite type over X) then this is the usual definition of a locally
  constant function (i.e. constant on each component)."
- [0]: "are sections of H^0(Q_l) over a connected U -> X étale still Q_l (even if the sections
  over a weakly étale U -> X are something else)?"

Conventions mapped to Mathlib:
- `ℤ_[ℓ]` (`PadicInt ℓ`) and `ℚ_[ℓ]` (`Padic ℓ`) carry their `ℓ`-adic metric topologies.
- Continuous sections are `C(U, ℤ_[ℓ])` and `C(U, ℚ_[ℓ])`; locally constant sections are
  `LocallyConstant U ℤ_[ℓ]` and `LocallyConstant U ℚ_[ℓ]`.
- Connected components are `ConnectedComponents U`, and `f` constant on each component means
  `∀ x y, connectedComponent x = connectedComponent y → f x = f y`.

Statement:
For any prime `ℓ` (`Fact ℓ.Prime`) and any universe `u`:
1. **Connected spaces (comment [0]):** For every topological space `U : Type u` with
   `[ConnectedSpace U]`, every `f : C(U, ℚ_[ℓ])` is constant (hence locally constant), and
   `C(U, ℚ_[ℓ])` is in bijection with `ℚ_[ℓ]` (via evaluation at a point, inverse = constant map);
   likewise `C(U, ℤ_[ℓ]) ≃ ℤ_[ℓ]`.
2. **Finitely many connected components (comment [1]):** For every topological space `U : Type u`
   with `[Finite (ConnectedComponents U)]`, the natural map
   `LocallyConstant U ℚ_[ℓ] → C(U, ℚ_[ℓ])` is bijective (every continuous map is locally constant
   and constant on each connected component), and `C(U, ℚ_[ℓ])` is in bijection with
   `ConnectedComponents U → ℚ_[ℓ]`; likewise for `ℤ_[ℓ]`.
3. **Pro-étale / profinite warning (comment [8]):** On the profinite space `ℤ_[ℓ]` (with its
   `ℓ`-adic topology), the inclusion `LocallyConstant ℤ_[ℓ] ℤ_[ℓ] → C(ℤ_[ℓ], ℤ_[ℓ])` is not
   surjective (the identity map `ℤ_[ℓ] → ℤ_[ℓ]` is continuous but not locally constant), and
   the inclusion `LocallyConstant ℤ_[ℓ] ℚ_[ℓ] → C(ℤ_[ℓ], ℚ_[ℓ])` is likewise not surjective
   (the coercion `ℤ_[ℓ] ↪ ℚ_[ℓ]` is continuous but not locally constant).

What is not stated:
This formalizes the comparison between continuous and locally constant sections of `ℤ_[ℓ]` and
`ℚ_[ℓ]` from comments [8], [1], and [0]. It does not formalize the pro-étale site itself or the
hypercover Čech-to-derived spectral sequence for `ℓ`-adic sheaves.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_358845

theorem main : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∀ (U : Type u) [TopologicalSpace U] [ConnectedSpace U], (∀ f : C(U, ℚ_[ℓ]), IsLocallyConstant f ∧ ∀ x y : U, f x = f y) ∧ Nonempty (C(U, ℚ_[ℓ]) ≃ ℚ_[ℓ]) ∧ Nonempty (C(U, ℤ_[ℓ]) ≃ ℤ_[ℓ])) ∧ (∀ (U : Type u) [TopologicalSpace U] [Finite (ConnectedComponents U)], Function.Bijective (fun f : LocallyConstant U ℚ_[ℓ] => (f : C(U, ℚ_[ℓ]))) ∧ Function.Bijective (fun f : LocallyConstant U ℤ_[ℓ] => (f : C(U, ℤ_[ℓ]))) ∧ (∀ f : C(U, ℚ_[ℓ]), IsLocallyConstant f ∧ ∀ x y : U, connectedComponent x = connectedComponent y → f x = f y) ∧ Nonempty (C(U, ℚ_[ℓ]) ≃ (ConnectedComponents U → ℚ_[ℓ])) ∧ Nonempty (C(U, ℤ_[ℓ]) ≃ (ConnectedComponents U → ℤ_[ℓ]))) ∧ (¬ Function.Surjective (fun f : LocallyConstant ℤ_[ℓ] ℤ_[ℓ] => (f : C(ℤ_[ℓ], ℤ_[ℓ])))) ∧ (¬ Function.Surjective (fun f : LocallyConstant ℤ_[ℓ] ℚ_[ℓ] => (f : C(ℤ_[ℓ], ℚ_[ℓ])))) := by sorry

end OMA.S_mo_358845
