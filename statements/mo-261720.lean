import Mathlib

/- Descent for complex analytic spaces, compared with fpqc descent for schemes.

   Four statements, for open subsets of C^n and holomorphic (analytic) maps.

   1. Descent of functions along a ramified covering. Let f : U -> C be holomorphic on an open subset of
      C and nowhere locally constant (that is, flat). A holomorphic function on U which is constant on the
      fibres of f descends to a unique holomorphic function on f(U). No quasi-compactness is needed, while
      for schemes flat and surjective is not enough and quasi-compactness has to be asked for.
   2. Full faithfulness for submersions f : U -> f(U) in any dimension: a matrix of holomorphic functions
      on U which agrees on the two pullbacks to U x_V U, that is, a morphism of the pullbacks of trivial
      bundles compatible with the descent data, comes from a unique holomorphic matrix on f(U).
   3. Effectivity for submersions: a descent datum on the trivial bundle of rank r over U is a matrix G on
      U x_V U, holomorphic and satisfying the cocycle condition. Over a neighbourhood W of every point of
      f(U) it has the form G(x, y) = A(x) B(y) with A, B holomorphic and inverse to each other. So it is
      the pullback of a trivial bundle over W, and the sheaf of invariant sections is free of rank r
      over W: the invariant sections over the preimage of W' are the A (c o f), for a unique holomorphic
      c on W'. This is effective descent for locally free sheaves.
   4. The difficulty. The algebraic proof of descent for quasi-coherent modules uses that functions on
      a fibre product of affines are the algebraic tensor product. This fails for Stein spaces: exp(z w)
      on C x C is not a finite sum of products f(z) g(w). So one needs completed tensor products, and
      coherence or topological hypotheses, where schemes need none.

   Holomorphy on the fibre product is expressed through its points: G(a(t), b(t)) is holomorphic for every
   pair of holomorphic maps a, b from an open subset of some C^m to U with f o a = f o b.

   Scope: smooth spaces and locally free sheaves; coherent sheaves with singularities, singular base
   spaces and flat maps which are not submersions (in dimension above one) are not treated. -/
namespace OMA.S_mo_261720

/-- Complex affine space. -/
abbrev Aff (n : ℕ) : Type := Fin n → ℂ

/-- Matrices with entries holomorphic on `U`. -/
def HolMat {n p q : ℕ} (U : Set (Aff n)) (M : Aff n → Matrix (Fin p) (Fin q) ℂ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun x => M x i j) U

/-- A descent datum for `f` on the trivial bundle of rank `r` over `U`. -/
structure DescentDatum {n m : ℕ} (U : Set (Aff n)) (f : Aff n → Aff m) (r : ℕ)
    (G : Aff n → Aff n → Matrix (Fin r) (Fin r) ℂ) : Prop where
  holomorphic : ∀ (l : ℕ) (T : Set (Aff l)) (a b : Aff l → Aff n), IsOpen T →
    AnalyticOnNhd ℂ a T → AnalyticOnNhd ℂ b T → (∀ t ∈ T, a t ∈ U ∧ b t ∈ U ∧ f (a t) = f (b t)) →
    HolMat T (fun t => G (a t) (b t))
  unit : ∀ x ∈ U, G x x = 1
  cocycle : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, f x = f y → f y = f z → G x y * G y z = G x z

theorem main :
    (∀ (U : Set ℂ) (f h : ℂ → ℂ), IsOpen U → AnalyticOnNhd ℂ f U →
      (∀ z ∈ U, ¬ ∀ᶠ w in nhds z, f w = f z) → AnalyticOnNhd ℂ h U →
      (∀ z ∈ U, ∀ w ∈ U, f z = f w → h z = h w) →
      IsOpen (f '' U) ∧ ∃ g : ℂ → ℂ, (AnalyticOnNhd ℂ g (f '' U) ∧ ∀ z ∈ U, g (f z) = h z) ∧
        ∀ g' : ℂ → ℂ, (∀ z ∈ U, g' (f z) = h z) → Set.EqOn g' g (f '' U)) ∧
    (∀ (n m : ℕ) (U : Set (Aff n)) (f : Aff n → Aff m), IsOpen U → AnalyticOnNhd ℂ f U →
      (∀ x ∈ U, Function.Surjective (fderiv ℂ f x)) →
      IsOpen (f '' U) ∧
      (∀ (p q : ℕ) (M : Aff n → Matrix (Fin p) (Fin q) ℂ), HolMat U M →
        (∀ x ∈ U, ∀ y ∈ U, f x = f y → M x = M y) →
        ∃ N : Aff m → Matrix (Fin p) (Fin q) ℂ, (HolMat (f '' U) N ∧ ∀ x ∈ U, N (f x) = M x) ∧
          ∀ N' : Aff m → Matrix (Fin p) (Fin q) ℂ, (∀ x ∈ U, N' (f x) = M x) →
            Set.EqOn N' N (f '' U)) ∧
      (∀ (r : ℕ) (G : Aff n → Aff n → Matrix (Fin r) (Fin r) ℂ), DescentDatum U f r G →
        ∀ v ∈ f '' U, ∃ W : Set (Aff m), IsOpen W ∧ v ∈ W ∧ W ⊆ f '' U ∧
          ∃ A B : Aff n → Matrix (Fin r) (Fin r) ℂ,
            HolMat (U ∩ f ⁻¹' W) A ∧ HolMat (U ∩ f ⁻¹' W) B ∧
            (∀ x ∈ U ∩ f ⁻¹' W, A x * B x = 1 ∧ B x * A x = 1) ∧
            (∀ x ∈ U ∩ f ⁻¹' W, ∀ y ∈ U ∩ f ⁻¹' W, f x = f y → G x y = A x * B y) ∧
            ∀ W' ⊆ W, IsOpen W' → ∀ s : Aff n → Matrix (Fin r) (Fin 1) ℂ, HolMat (U ∩ f ⁻¹' W') s →
              (∀ x ∈ U ∩ f ⁻¹' W', ∀ y ∈ U ∩ f ⁻¹' W', f x = f y → s x = G x y * s y) →
              ∃ c : Aff m → Matrix (Fin r) (Fin 1) ℂ,
                (HolMat W' c ∧ ∀ x ∈ U ∩ f ⁻¹' W', s x = A x * c (f x)) ∧
                ∀ c' : Aff m → Matrix (Fin r) (Fin 1) ℂ,
                  (∀ x ∈ U ∩ f ⁻¹' W', s x = A x * c' (f x)) → Set.EqOn c' c W')) ∧
    ¬ ∃ (N : ℕ) (f g : Fin N → ℂ → ℂ), ∀ z w : ℂ, Complex.exp (z * w) = ∑ i, f i z * g i w := by
  sorry

end OMA.S_mo_261720
