import Mathlib

/-!
# Spectral sequence from a stratification by closed subsets (MO 390372)

Source: https://mathoverflow.net/questions/390372
Claim lives in: the question body ("If X is an algebraic variety and X = T_n supset T_{n-1}
supset ... supset T_{-1} = empty is a stratification (edit: filtration) by closed subvarieties,
then there is a spectral sequence E_1^{p,q} = H_c^{p+q}(T_p setminus T_{p-1}) implies
H_c^{p+q}(X).") and comment [4] ("take the filtration of sheaves 0 = Z_{U_n} subseteq ...
subseteq Z_{U_{-1}} = Z_X and take the spectral sequence associated with this filtration
Tag [0BKK] (where U_i = X setminus T_i)").

Conventions mapped to Mathlib:
- A finite closed filtration of a topological space `X : Type u` is `T : ℕ → Set X` with
  `T 0 = ∅`, `T n = Set.univ`, `∀ k, IsClosed (T k)`, and `Monotone T`, with open complements
  `U k := (T k)ᶜ`.
- For any open `U : Set X`, the extension-by-zero subsheaf `ℤ_U` of the constant sheaf `ℤ_X`
  has sections `ZSub U W := { s : LocallyConstant W ℤ // ∀ x : W, x.1 ∉ U → s x = 0 }` on each
  open `W : TopologicalSpace.Opens X`.
- A cochain complex of abelian groups is `K : ℤ → Type u` with `[∀ m, AddCommGroup (K m)]`,
  differentials `d : ∀ m, K m →+ K (m + 1)` with `d (m + 1) (d m x) = 0`, and a finite
  increasing filtration `F : ℕ → ∀ m, AddSubgroup (K m)` with `F 0 = ⊥`, `F n = ⊤`,
  `Monotone F`, and `∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)`.
- With `filtClamp` extending `F` by `⊥` for `p ≤ 0` and `⊤` for `n ≤ p`, the spectral sequence
  pages are `ssE d F r p m := ssZ d F r p m ⧸ (ssD d F r p m).subgroupOf (ssZ d F r p m)`.

Statement:
For any universe `u`:
1. **Sheaf filtration from a closed stratification (comment [4]):**
   For every topological space `X : Type u`, `n : ℕ`, and monotone closed filtration `T : ℕ → Set X`
   with `T 0 = ∅` and `T n = Set.univ`, setting `G k := ZSub ((T (n - k))ᶜ)`:
   - for each `k`, `ZSub ((T k)ᶜ)` satisfies the sheaf gluing axiom on every open cover of every
     open `W` (compatible locally constant sections vanishing outside `(T k)ᶜ` glue uniquely);
   - `G 0 = ⊥`, `G n = ⊤`, and `k₁ ≤ k₂ → G k₁ ≤ G k₂` (giving `0 = ℤ_{U_n} ⊆ ... ⊆ ℤ_{U_0} = ℤ_X`);
   - for each `k` and `x : X`, `ZSub ((T k)ᶜ)` has constant sections `ℤ` near `x` when `x ∉ T k`
     and vanishes at `x` when `x ∈ T k`; and for each `p < n`, on every open `W ∋ x` with
     `x ∈ T (n - p) \ T (n - p - 1)`, evaluation at `x` induces a surjection `G (p + 1) W →+ ℤ`
     killing `G p W`, while for `x ∉ T (n - p) \ T (n - p - 1)` either `x ∈ T (n - p - 1)` (so
     every element of `G (p + 1) W` vanishes at `x`) or `x ∉ T (n - p)` (so `G (p + 1) W` and
     `G p W` agree on the open neighborhood `(T (n - p))ᶜ ⊓ W` of `x`).
2. **Spectral sequence of a finite filtration (Stacks Tag 0BKK):**
   For every cochain complex `(K, d)` of abelian groups in `Type u` with a finite increasing
   filtration `F` of length `n`:
   - **Page 0:** `E_0^{p, m} ≃+ gr^p K^m`.
   - **Differentials:** For every `r : ℕ`, `p, m : ℤ`, there exist additive homomorphisms
     `d_r : E_r^{p, m} →+ E_r^{p - r, m + 1}` with `d_r ∘ d_r = 0`.
   - **Page transition:** For every `r : ℕ`, `p, m : ℤ`,
     `ker(d_r : E_r^{p, m} → E_r^{p - r, m + 1}) ⧸ im(d_r : E_r^{p + r, m - 1} → E_r^{p, m}) ≃+ E_{r + 1}^{p, m}`
     (in particular `E_1^{p, m} ≃+ H^m(gr^p K)`).
   - **Convergence:** For every `r ≥ n`, `1 ≤ p ≤ n`, and `m : ℤ`, `E_r^{p, m} ≃+ gr^p H^m(K)`.

What is not stated:
This formalizes the sheaf filtration `0 = ℤ_{U_n} ⊆ ... ⊆ ℤ_{U_0} = ℤ_X` (with stratum behavior)
and the complete algebraic finite-filtration spectral sequence (pages `E_r`, differentials `d_r`,
page-transition homology isomorphisms, and abutment `E_r ≃+ gr^p H^m(K)` for `r ≥ n`). It does
not construct compactly supported cohomology `H^n_c` of algebraic varieties or apply derived
pushforward `Rf_*` to a compactification.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_390372

def ZSub {X : Type u} [TopologicalSpace X] (U : Set X) (W : TopologicalSpace.Opens X) :
    AddSubgroup (LocallyConstant W ℤ) where
  carrier := { s | ∀ x : W, x.1 ∉ U → s x = 0 }
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := rfl
  neg_mem' ha x hx := by simp [ha x hx]

noncomputable def filtClamp {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] {n : ℕ}
    (F : ℕ → ∀ m, AddSubgroup (K m)) (p m : ℤ) : AddSubgroup (K m) :=
  if p ≤ 0 then ⊥ else if (n : ℤ) ≤ p then ⊤ else F p.toNat m

def idxCast {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] {m₁ m₂ : ℤ} (h : m₁ = m₂) :
    K m₁ ≃+ K m₂ := by
  subst h; exact AddEquiv.refl _

noncomputable def dPrev {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) (m : ℤ) : K (m - 1) →+ K m :=
  (idxCast (show m - 1 + 1 = m by omega)).toAddMonoidHom.comp (d (m - 1))

def ssZ {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] (d : ∀ m, K m →+ K (m + 1)) {n : ℕ}
    (F : ℕ → ∀ m, AddSubgroup (K m)) (r : ℕ) (p m : ℤ) : AddSubgroup (K m) where
  carrier := { x | x ∈ filtClamp (n := n) F p m ∧ d m x ∈ filtClamp (n := n) F (p - r) (m + 1) }
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  neg_mem' ha := ⟨neg_mem ha.1, by rw [map_neg]; exact neg_mem ha.2⟩

noncomputable def ssB {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m))
    (r : ℕ) (p m : ℤ) : AddSubgroup (K m) :=
  if r = 0 then ⊥ else filtClamp (n := n) F p m ⊓ (filtClamp (n := n) F (p + r - 1) (m - 1)).map (dPrev d m)

noncomputable def ssD {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m))
    (r : ℕ) (p m : ℤ) : AddSubgroup (K m) :=
  (if r = 0 then filtClamp (n := n) F (p - 1) m else ssZ (n := n) d F (r - 1) (p - 1) m) ⊔
    ssB (n := n) d F r p m

abbrev ssE {K : ℤ → Type u} [∀ m, AddCommGroup (K m)]
    (d : ∀ m, K m →+ K (m + 1)) {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m))
    (r : ℕ) (p m : ℤ) : Type u :=
  ssZ (n := n) d F r p m ⧸ (ssD (n := n) d F r p m).addSubgroupOf (ssZ (n := n) d F r p m)

noncomputable def ssECast {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] (d : ∀ m, K m →+ K (m + 1)) {n : ℕ}
    (F : ℕ → ∀ m, AddSubgroup (K m)) (r : ℕ) {p₁ p₂ m₁ m₂ : ℤ} (hp : p₁ = p₂) (hm : m₁ = m₂) :
    ssE (n := n) d F r p₁ m₁ ≃+ ssE (n := n) d F r p₂ m₂ := by
  subst hp; subst hm; exact AddEquiv.refl _

theorem main : (∀ {X : Type u} [TopologicalSpace X] (n : ℕ) (T : ℕ → Set X), T 0 = ∅ → T n = Set.univ → (∀ k, IsClosed (T k)) → Monotone T → (∀ (k : ℕ) (W : TopologicalSpace.Opens X) {ι : Type u} (V : ι → TopologicalSpace.Opens X) (hVW : ∀ i, V i ≤ W), (∀ x ∈ W, ∃ i, x ∈ V i) → ∀ (s : ∀ i, ZSub ((T k)ᶜ) (V i)), (∀ i j (x : X) (hi : x ∈ V i) (hj : x ∈ V j), (s i).1 ⟨x, hi⟩ = (s j).1 ⟨x, hj⟩) → ∃! t : ZSub ((T k)ᶜ) W, ∀ i (x : X) (hx : x ∈ V i), t.1 ⟨x, hVW i hx⟩ = (s i).1 ⟨x, hx⟩) ∧ (∀ W : TopologicalSpace.Opens X, ZSub ((T n)ᶜ) W = ⊥ ∧ ZSub ((T 0)ᶜ) W = ⊤ ∧ ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ZSub ((T (n - k₁))ᶜ) W ≤ ZSub ((T (n - k₂))ᶜ) W) ∧ (∀ (k : ℕ) (x : X), (x ∉ T k → ∃ (W : TopologicalSpace.Opens X) (_ : x ∈ W), ∀ c : ℤ, ∃ s : ZSub ((T k)ᶜ) W, ∀ y : W, s.1 y = c) ∧ (x ∈ T k → ∀ (W : TopologicalSpace.Opens X) (s : ZSub ((T k)ᶜ) W) (hx : x ∈ W), s.1 ⟨x, hx⟩ = 0)) ∧ (∀ (p : ℕ), p < n → ∀ (x : X), (x ∈ T (n - p) \ T (n - p - 1) → ∃ (W : TopologicalSpace.Opens X) (hxW : x ∈ W), (∀ c : ℤ, ∃ s : ZSub ((T (n - (p + 1)))ᶜ) W, s.1 ⟨x, hxW⟩ = c) ∧ (∀ s : ZSub ((T (n - p))ᶜ) W, s.1 ⟨x, hxW⟩ = 0)) ∧ (x ∈ T (n - p - 1) → ∀ (W : TopologicalSpace.Opens X) (s : ZSub ((T (n - (p + 1)))ᶜ) W) (hx : x ∈ W), s.1 ⟨x, hx⟩ = 0) ∧ (x ∉ T (n - p) → ∃ (W : TopologicalSpace.Opens X) (_ : x ∈ W), ∀ (s : ZSub ((T (n - (p + 1)))ᶜ) W), s.1 ∈ ZSub ((T (n - p))ᶜ) W))) ∧ (∀ (K : ℤ → Type u) [∀ m, AddCommGroup (K m)] (d : ∀ m, K m →+ K (m + 1)), (∀ m x, d (m + 1) (d m x) = 0) → ∀ (n : ℕ) (F : ℕ → ∀ m, AddSubgroup (K m)), (∀ m, F 0 m = ⊥) → (∀ m, F n m = ⊤) → (∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m) → (∀ p m x, x ∈ F p m → d m x ∈ F p (m + 1)) → (∀ p m, Nonempty (ssE (n := n) d F 0 p m ≃+ (filtClamp (n := n) F p m ⧸ (filtClamp (n := n) F (p - 1) m).addSubgroupOf (filtClamp (n := n) F p m)))) ∧ (∃ dr : ∀ (r : ℕ) (p m : ℤ), ssE (n := n) d F r p m →+ ssE (n := n) d F r (p - r) (m + 1), (∀ r p m x, dr r (p - r) (m + 1) (dr r p m x) = 0) ∧ (∀ r p m, Nonempty (((dr r p m).ker ⧸ ((ssECast (n := n) d F r (show (p + r) - r = p by omega) (show m - 1 + 1 = m by omega)).toAddMonoidHom.comp (dr r (p + r) (m - 1))).range.addSubgroupOf _) ≃+ ssE (n := n) d F (r + 1) p m))) ∧ (∀ r : ℕ, n ≤ r → ∀ p m : ℤ, 1 ≤ p → p ≤ n → Nonempty (ssE (n := n) d F r p m ≃+ ((filtClamp (n := n) F p m).addSubgroupOf (d m).ker ⧸ (((filtClamp (n := n) F (p - 1) m).addSubgroupOf (d m).ker ⊔ (dPrev d m).range.addSubgroupOf (d m).ker).addSubgroupOf ((filtClamp (n := n) F p m).addSubgroupOf (d m).ker)))))) := by sorry

end OMA.S_mo_390372
