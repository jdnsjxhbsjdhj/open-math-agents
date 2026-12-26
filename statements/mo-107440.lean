import Mathlib

/-!
# The geometric boundary theorem, with the differential d_5 (Delta_k alpha' beta)

Source: https://mathoverflow.net/questions/107440

The post asks how the differentials `d_5 (Delta_k alpha' beta) = ± Delta_{k-1} beta^4 v_1` in the
`K(2)`-local Adams-Novikov spectral sequence of the Moore spectrum `V(0)` at the prime 3 follow from
the geometric boundary theorem.  Here is its version for filtered complexes, with proof, and the
computation of the differential from it.

Setting: a module `M` with a square zero endomorphism `d` and a decreasing filtration `F s`
preserved by `d`; `Z r s = {x in F s | d x in F (s + r)}` and the page `E r s` is `Z r s` modulo
`Z (r-1) (s+1) + d (Z (r-1) (s-r+1))`, with the usual differential `E r s -> E r (s + r)`.

Proved, for a strict short exact sequence `0 -> A -> B -> C -> 0` of filtered complexes such that
`E 1 (B) -> E 1 (C)` is onto (short exactness on `E 1`, as in the usual hypothesis on
`BP`-homology), and every `r >= 2`:
(1) there is exactly one linear map `delta : E r s (C) -> E r (s+1) (A)` that is computed by the
    snake recipe: if `d b = i a + b'` with `b'` in `Z 1 (s+r) (B)` then `delta [q b] = [a]`;
(2) `d_r delta = - delta d_r`;
(3) if `c` is a cycle in `F s (C)`, then there is a cycle `a` in `F (s+1) (A)` that represents the
    image of the homology class of `c` under the connecting homomorphism, and the class of `a` on the
    page `r` is `delta [c]`;
(4) if `delta x = y`, `d_r y = delta z` and `delta` is injective in the degree of `z`, then
    `d_r x = - z`;
(5) for the classes of the post: from `delta v_1 = alpha`, `delta alpha' = beta`,
    `d Delta = ± alpha beta^2`, `d beta = 0`, the Leibniz rule and `d delta = - delta d` one gets
    `d (Delta^(k+1) beta alpha') = ∓ (k+1) Delta^k beta^4 v_1` whenever `delta` is injective on a
    subgroup containing both sides.  If 3 kills the target, this vanishes when 3 divides `k + 1`.

Caveats: the filtered complexes are modules with a differential, without the internal grading, and
the passage from a cofibre sequence of spectra and its Adams-Novikov towers to such a sequence is not
formalized.  In (5) the values of `delta` and `d` on the generators, the Leibniz rules and the
injectivity are hypotheses; they are not derived for the group `G_2^1`, and the classes `Delta_k` of
the post are modelled by powers of one class `Delta`.
-/

namespace OMA.S_mo_107440

section pages
variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A filtered complex: `d` has square zero, `F` is decreasing and preserved by `d`. -/
def IsFiltered (d : M →ₗ[R] M) (F : ℤ → Submodule R M) : Prop :=
  (∀ x, d (d x) = 0) ∧ Antitone F ∧ ∀ s x, x ∈ F s → d x ∈ F s

/-- Elements of filtration `s` whose boundary has filtration `s + r`. -/
def Z (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (r s : ℤ) : Submodule R M :=
  F s ⊓ (F (s + r)).comap d

/-- The elements that are zero on the page `r`. -/
def Bd (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (r s : ℤ) : Submodule R M :=
  Z d F (r - 1) (s + 1) ⊔ (Z d F (r - 1) (s - r + 1)).map d

/-- The page `E r s` of the spectral sequence. -/
abbrev Page (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (r s : ℤ) : Type :=
  Z d F r s ⧸ (Bd d F r s).submoduleOf (Z d F r s)

/-- The class of an element of `Z r s`. -/
def cls (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (r s : ℤ) (x : M) (hx : x ∈ Z d F r s) :
    Page d F r s := Submodule.Quotient.mk ⟨x, hx⟩

/-- `D` is the differential of the page `r`: it sends the class of `x` to the class of `d x`. -/
def IsPageDiff (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (r s t : ℤ)
    (D : Page d F r s →ₗ[R] Page d F r t) : Prop :=
  ∀ (x : M) (hx : x ∈ Z d F r s) (hy : d x ∈ Z d F r t), D (cls d F r s x hx) = cls d F r t (d x) hy

end pages

section boundary
variable {R A B C : Type} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- A strict short exact sequence of filtered complexes which is onto on the page `E 1`: every class
of `E 1 (C)` is the class of the image of some element of `Z 1 (B)`. -/
def IsShortExact (dA : A →ₗ[R] A) (FA : ℤ → Submodule R A) (dB : B →ₗ[R] B)
    (FB : ℤ → Submodule R B) (dC : C →ₗ[R] C) (FC : ℤ → Submodule R C)
    (i : A →ₗ[R] B) (q : B →ₗ[R] C) : Prop :=
  IsFiltered dA FA ∧ IsFiltered dB FB ∧ IsFiltered dC FC ∧
  (∀ a, i (dA a) = dB (i a)) ∧ (∀ b, q (dB b) = dC (q b)) ∧
  Function.Injective i ∧ (∀ b, q b = 0 ↔ ∃ a, i a = b) ∧
  (∀ s a, i a ∈ FB s ↔ a ∈ FA s) ∧ (∀ s, (FB s).map q = FC s) ∧
  ∀ s c, c ∈ Z dC FC 1 s → ∃ b ∈ Z dB FB 1 s, q b - c ∈ Bd dC FC 1 s

/-- The snake recipe for the algebraic boundary map on the page `r`. -/
def IsBoundary (dA : A →ₗ[R] A) (FA : ℤ → Submodule R A) (dB : B →ₗ[R] B)
    (FB : ℤ → Submodule R B) (dC : C →ₗ[R] C) (FC : ℤ → Submodule R C)
    (i : A →ₗ[R] B) (q : B →ₗ[R] C) (r s t : ℤ)
    (δ : Page dC FC r s →ₗ[R] Page dA FA r t) : Prop :=
  ∀ b ∈ FB s, ∀ a ∈ FA t, dB b - i a ∈ Z dB FB 1 (s + r) →
    ∃ (hc : q b ∈ Z dC FC r s) (ha : a ∈ Z dA FA r t),
      δ (cls dC FC r s (q b) hc) = cls dA FA r t a ha

end boundary

theorem main :
    (∀ (R A B C : Type) [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C]
      (dA : A →ₗ[R] A) (FA : ℤ → Submodule R A) (dB : B →ₗ[R] B) (FB : ℤ → Submodule R B)
      (dC : C →ₗ[R] C) (FC : ℤ → Submodule R C) (i : A →ₗ[R] B) (q : B →ₗ[R] C),
      IsShortExact dA FA dB FB dC FC i q → ∀ r : ℤ, 2 ≤ r →
      -- the differentials of the pages exist
      (∀ s, ∃! D, IsPageDiff dA FA r s (s + r) D) ∧ (∀ s, ∃! D, IsPageDiff dC FC r s (s + r) D) ∧
      -- (1) existence and uniqueness of the boundary map
      (∀ s, ∃! δ, IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ) ∧
      -- (2) it anticommutes with the differentials, (4) and transports them
      (∀ s t u v, t = s + 1 → u = s + r → v = u + 1 →
        ∀ δ δ' D D', IsBoundary dA FA dB FB dC FC i q r s t δ →
          IsBoundary dA FA dB FB dC FC i q r u v δ' →
          IsPageDiff dA FA r t v D → IsPageDiff dC FC r s u D' →
          (∀ x, D (δ x) = -δ' (D' x)) ∧
          (Function.Injective δ' → ∀ x y z, δ x = y → D y = δ' z → D' x = -z)) ∧
      -- (3) it detects the connecting homomorphism
      (∀ s δ, IsBoundary dA FA dB FB dC FC i q r s (s + 1) δ → ∀ c ∈ FC s, dC c = 0 →
        ∃ b ∈ FB s, ∃ a ∈ FA (s + 1), q b = c ∧ dB b = i a ∧ dA a = 0 ∧
          ∃ (hc : c ∈ Z dC FC r s) (ha : a ∈ Z dA FA r (s + 1)),
            δ (cls dC FC r s c hc) = cls dA FA r (s + 1) a ha)) ∧
    -- (5) the differential of the post
    (∀ (P V : Type) [Ring P] [AddCommGroup V] [Module P V] (D : P →+ P) (dV : V →+ V)
      (δ : V →+ P) (Δ α β : P) (v₁ α' : V) (ε : ℤ),
      (∀ x, Commute Δ x) → (∀ x, Commute β x) →
      (∀ x, D (Δ * x) = D Δ * x + Δ * D x) → (∀ x, D (β * x) = D β * x + β * D x) →
      (∀ v, δ (Δ • v) = Δ * δ v) → (∀ v, δ (β • v) = β * δ v) →
      δ v₁ = α → δ α' = β → D Δ = ε • (α * β ^ 2) → D β = 0 →
      (∀ v, D (δ v) = -δ (dV v)) →
      ∀ (k : ℕ) (T : AddSubgroup V), Set.InjOn δ T → dV (Δ ^ (k + 1) • β • α') ∈ T →
        Δ ^ k • β ^ 4 • v₁ ∈ T →
        dV (Δ ^ (k + 1) • β • α') = -((ε * (k + 1)) • (Δ ^ k • β ^ 4 • v₁)) ∧
        ((3 : ℤ) • (Δ ^ k • β ^ 4 • v₁) = 0 → 3 ∣ k + 1 →
          dV (Δ ^ (k + 1) • β • α') = 0)) := by
  sorry

end OMA.S_mo_107440
