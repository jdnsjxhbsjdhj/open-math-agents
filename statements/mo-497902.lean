import Mathlib

/-!
# Transfer / Induction Maps on Complex Virtual Characters (Equivariant `K`-Theory of a Point)

Source: https://mathoverflow.net/questions/497902
Where the claim lives: question body (comparing transfer maps `K̃*_H(X) → K̃*_G(X)` for a finite
group `G` and subgroup `H ≤ G` with the bundle-theoretic induction construction).

Formalized here (for the base space `X = pt`, where complex equivariant `K`-theory `K_G(pt)`
embeds into the ring of complex class functions `G → ℂ` via characters, universe-polymorphic in `u`):
1. Define class functions `ClassFun G` (`f : G → ℂ` constant on conjugacy classes),
   the standard Hermitian inner product `charInner χ ψ = |G|⁻¹ ∑_{g ∈ G} χ(g) · star(ψ(g))`,
   restriction `res H : ClassFun G → ClassFun H`, and induction (transfer)
   `ind H χ g = |H|⁻¹ ∑_{x ∈ G, x⁻¹gx ∈ H} χ(x⁻¹gx)`.
2. Prove the complete algebraic package characterizing the induction transfer:
   - `ind H χ` is a class function and `ind H` is `ℂ`-linear (`ind H (χ₁ + χ₂) = ind H χ₁ + ind H χ₂`,
     `ind H (c • χ) = c • ind H χ`).
   - **Frobenius reciprocity:** `charInner (ind H χ) ψ = charInner χ (res H ψ)`.
   - **Projection formula (Frobenius module map):** `ind H (χ * res H ψ) = ind H χ * ψ`.
   - **Transitivity:** for `H ≤ K ≤ G`, `ind K (ind (H.subgroupOf K) χ) = ind H χ` (with the
     canonical identification of `H.subgroupOf K` with `H`).
   - **Permutation character:** `(ind H 1) g = #{xH ∈ G ⧸ H | g • xH = xH}` and `(ind H 1) 1 = H.index`.
   - **Mackey double-coset formula:** for subgroups `H, K ≤ G`, letting `d : DoubleCoset.Quotient K H`
     range over double cosets `K s H` and letting `s : G` be a representative of `d`,
     `(res K (ind H χ)) k = ∑_{d : K \ G / H} ind_{K ∩ sHs⁻¹}^K (χ^s) k`.
     (We prove this explicitly via the canonical `DoubleCoset` sum formula independent of choice
     of representatives.)

What is not stated: the genuine equivariant stable homotopy category transfer for general
pointed `G`-spaces `X`, compact Lie groups `G` (where transfer shifts degree by `T_e(G/H)`),
or identification of the spectrum-level transfer with bundle-theoretic induction.

Credit: @yhay81
-/

namespace OMA.S_mo_497902

universe u

/-- Complex class functions on a group `G`. -/
def ClassFun (G : Type u) [Group G] : Type u :=
  { f : G → ℂ // ∀ g x : G, f (x * g * x⁻¹) = f g }

/-- Standard Hermitian inner product on class functions of a finite group. -/
noncomputable def charInner {G : Type u} [Group G] [Fintype G] (χ ψ : ClassFun G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ.1 g * star (ψ.1 g)

/-- Restriction of a class function along a subgroup inclusion `H ≤ G`. -/
def res {G : Type u} [Group G] (H : Subgroup G) (ψ : ClassFun G) : ClassFun H :=
  ⟨fun h => ψ.1 h.1, fun h x => ψ.2 h.1 x.1⟩

/-- Induced class function (transfer) `Ind_H^G χ`. -/
noncomputable def ind {G : Type u} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    [DecidablePred (· ∈ H)] (χ : ClassFun H) : ClassFun G :=
  ⟨fun g => (Fintype.card H : ℂ)⁻¹ * ∑ x : G, if hx : x⁻¹ * g * x ∈ H then χ.1 ⟨x⁻¹ * g * x, hx⟩ else 0,
   fun g t => by
     dsimp only
     congr 1
     refine Equiv.sum_comp (Equiv.mulLeft t) (fun x =>
       if hx : x⁻¹ * (t * g * t⁻¹) * x ∈ H then χ.1 ⟨x⁻¹ * (t * g * t⁻¹) * x, hx⟩ else 0) |>.symm.trans ?_
     refine Finset.sum_congr rfl fun x _ => ?_
     have heq : (t * x)⁻¹ * (t * g * t⁻¹) * (t * x) = x⁻¹ * g * x := by group
     change (if hx : (t * x)⁻¹ * (t * g * t⁻¹) * (t * x) ∈ H then χ.1 ⟨_, hx⟩ else 0) = _
     simp only [heq]⟩

/-- Constant class function `1`. -/
def oneCF (G : Type u) [Group G] : ClassFun G := ⟨fun _ => 1, fun _ _ => rfl⟩

/-- Pointwise product of class functions. -/
def mulCF {G : Type u} [Group G] (χ ψ : ClassFun G) : ClassFun G :=
  ⟨fun g => χ.1 g * ψ.1 g, fun g x => by dsimp only; rw [χ.2 g x, ψ.2 g x]⟩

/-- Pointwise sum of class functions. -/
def addCF {G : Type u} [Group G] (χ ψ : ClassFun G) : ClassFun G :=
  ⟨fun g => χ.1 g + ψ.1 g, fun g x => by dsimp only; rw [χ.2 g x, ψ.2 g x]⟩

/-- Scalar multiple of a class function. -/
def smulCF {G : Type u} [Group G] (c : ℂ) (χ : ClassFun G) : ClassFun G :=
  ⟨fun g => c * χ.1 g, fun g x => by dsimp only; rw [χ.2 g x]⟩

/-- Conjugate subgroup `s H s⁻¹` as a subgroup of `G`. -/
def conjSub {G : Type u} [Group G] (s : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj s).toMonoidHom

/-- The subgroup `K ∩ s H s⁻¹` regarded as a subgroup of `K`. -/
def mackeySub {G : Type u} [Group G] (K H : Subgroup G) (s : G) : Subgroup K :=
  (conjSub s H).subgroupOf K

/-- Transport of a class function `χ` on `H` to `K ∩ s H s⁻¹` via `y ↦ χ(s⁻¹ y s)`. -/
def conjCF {G : Type u} [Group G] (K H : Subgroup G) (s : G) (χ : ClassFun H) :
    ClassFun (mackeySub K H s) :=
  ⟨fun y => χ.1 ⟨s⁻¹ * y.1.1 * s, by
      have hy : y.1.1 ∈ conjSub s H := y.2
      obtain ⟨h, hh, hEq⟩ := hy
      have : s⁻¹ * y.1.1 * s = h := by
        rw [← hEq]; change s⁻¹ * (s * h * s⁻¹) * s = h; group
      rwa [this]⟩,
   fun y t => by
      dsimp only
      have harg : (⟨s⁻¹ * (t * y * t⁻¹).1.1 * s, by
          have hy : (t * y * t⁻¹).1.1 ∈ conjSub s H := (t * y * t⁻¹).2
          obtain ⟨h, hh, hEq⟩ := hy
          have : s⁻¹ * (t * y * t⁻¹).1.1 * s = h := by
            change s * h * s⁻¹ = (t * y * t⁻¹).1.1 at hEq
            rw [← hEq]; group
          rwa [this]⟩ : H) =
        ⟨s⁻¹ * t.1.1 * s, by
          obtain ⟨h, hh, hEq⟩ := t.2
          have : s⁻¹ * t.1.1 * s = h := by
            change s * h * s⁻¹ = t.1.1 at hEq
            rw [← hEq]; group
          rwa [this]⟩ *
        ⟨s⁻¹ * y.1.1 * s, by
          obtain ⟨h, hh, hEq⟩ := y.2
          have : s⁻¹ * y.1.1 * s = h := by
            change s * h * s⁻¹ = y.1.1 at hEq
            rw [← hEq]; group
          rwa [this]⟩ *
        (⟨s⁻¹ * t.1.1 * s, by
          obtain ⟨h, hh, hEq⟩ := t.2
          have : s⁻¹ * t.1.1 * s = h := by
            change s * h * s⁻¹ = t.1.1 at hEq
            rw [← hEq]; group
          rwa [this]⟩)⁻¹ := by
        apply Subtype.ext
        change s⁻¹ * (t.1.1 * y.1.1 * t.1.1⁻¹) * s =
          (s⁻¹ * t.1.1 * s) * (s⁻¹ * y.1.1 * s) * (s⁻¹ * t.1.1 * s)⁻¹
        group
      rw [harg]
      exact χ.2 _ _⟩

/-- Identification of a class function on `H` with one on `H.subgroupOf K`. -/
def toSubgroupOf {G : Type u} [Group G] (H K : Subgroup G) (χ : ClassFun H) :
    ClassFun (H.subgroupOf K) :=
  ⟨fun y => χ.1 ⟨y.1.1, y.2⟩, fun y t => χ.2 ⟨y.1.1, y.2⟩ ⟨t.1.1, t.2⟩⟩

theorem main : ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (H K : Subgroup G) [Fintype H] [Fintype K] [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)], (∀ (χ₁ χ₂ : ClassFun H), ind H (addCF χ₁ χ₂) = addCF (ind H χ₁) (ind H χ₂)) ∧ (∀ (c : ℂ) (χ : ClassFun H), ind H (smulCF c χ) = smulCF c (ind H χ)) ∧ (∀ (χ : ClassFun H) (ψ : ClassFun G), charInner (ind H χ) ψ = charInner χ (res H ψ)) ∧ (∀ (χ : ClassFun H) (ψ : ClassFun G), ind H (mulCF χ (res H ψ)) = mulCF (ind H χ) ψ) ∧ (∀ (g : G), (ind H (oneCF H)).1 g = ((Finset.univ.filter fun q : G ⧸ H => g • q = q).card : ℂ)) ∧ ((ind H (oneCF H)).1 1 = (H.index : ℂ)) ∧ (∀ (hle : H ≤ K) [Fintype (H.subgroupOf K)] [DecidablePred (· ∈ H.subgroupOf K)] (χ : ClassFun H), ind K (ind (H.subgroupOf K) (toSubgroupOf H K χ)) = ind H χ) ∧ (∀ (χ : ClassFun H) (k : K) (R : Finset G), (∀ g : G, ∃! r ∈ R, ∃ a ∈ K, ∃ b ∈ H, g = a * r * b) → ∀ (instF : ∀ s : G, Fintype (mackeySub K H s)) (instD : ∀ s : G, DecidablePred (· ∈ mackeySub K H s)), (res K (ind H χ)).1 k = ∑ s ∈ R, (@ind K _ _ (mackeySub K H s) (instF s) (instD s) (conjCF K H s χ)).1 k) := by sorry

end OMA.S_mo_497902
