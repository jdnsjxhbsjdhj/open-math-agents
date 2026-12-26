import Mathlib

/-!
# Singular cochain filtration and spectral sequence comparison from page r onward (MO 513176)

Source: https://mathoverflow.net/questions/513176
Claim lives in: the question body ("Let f : X -> B be a locally trivial bundle of CW-complexes with
fiber F ... I wonder whether these two spectral sequences are isomorphic starting from the second
term. The first way is as follows. Fix on B a CW-decomposition. Let X_i be the preimage in X of
the i-skeleton. Thus, one obtains a filtration of X by closed subsets X_0 subset X_1 subset ...
It induces a filtration on singular co-chains C^q(X), whose i-th subspace consists of co-chains
gamma : C_q(X) -> Q such that gamma(c) = 0 for all c in C_q(X_i). Then one has a spectral sequence
associated to this filtered complex and converging to the cohomology of X.").

Conventions mapped to Mathlib:
- The standard `q`-simplex is `stdSimplex ℝ (Fin (q + 1))` with its standard subspace topology,
  and the `j`-th face map (`j : Fin (q + 2)`) is the continuous map `simplexFace j` inserting `0`
  at coordinate `j`.
- Singular `q`-cochains with `ℚ` coefficients are `C^q(X) := (C(stdSimplex ℝ (Fin (q + 1)), X) → ℚ)`
  with pointwise `AddCommGroup` structure and coboundary
  `(δ q γ)(σ) := ∑ j : Fin (q + 2), (-1 : ℚ) ^ (j : ℕ) * γ (σ.comp (simplexFace j))`.
- For any map `f : X → B` and monotone filtration `B_0 ⊆ ... ⊆ B_n = univ`, setting
  `X_i := f ⁻¹' B_i`, the subspace `singFilt f B_ i q` consists of cochains `γ` vanishing on every
  singular simplex `σ` whose range lies in `X_{n - i}` (with `singFilt f B_ 0 = ⊥` when
  `X_n = Set.univ`, and `singFilt f B_ (n + 1) = ⊤` when we include the empty subset `X_{-1} = ∅`).
- A finite increasing filtration `F : ℕ → ∀ m, AddSubgroup (K m)` of length `n` on a cochain complex
  `(K, d)` defines the spectral sequence pages
  `ssE d F r p m := ssZ d F r p m ⧸ (ssD d F r p m).addSubgroupOf (ssZ d F r p m)`
  and differentials `ssDr : ssE d F r p m →+ ssE d F r (p - r) (m + 1)`.

Statement:
For any universe `u`:
1. **Singular cochain complex and filtration from `f : X → B`:**
   For every `f : X → B` (with `X, B : Type u`), `n : ℕ`, and monotone `Bfilt : ℕ → Set B` with
   `Bfilt 0 = ∅` and `Bfilt n = Set.univ`:
   - `singCobound` satisfies `δ (q + 1) (δ q γ) = 0` (cochain complex);
   - defining `F i q := { γ | ∀ σ, Set.range σ ⊆ f ⁻¹' Bfilt (n - i) → γ σ = 0 }`, we have
     `F 0 q = ⊥`, `F n q = ⊤`, `Monotone F`, and `γ ∈ F i q → δ q γ ∈ F i (q + 1)` (the coboundary
     preserves the filtration, inducing a finite-filtration spectral sequence);
   - for each `0 ≤ i < n`, `F (i + 1) q ⧸ (F i q).addSubgroupOf (F (i + 1) q)` maps isomorphically
     to the cochains supported on singular `q`-simplices whose range lies in `f ⁻¹' Bfilt (n - i)`
     and does not lie in `f ⁻¹' Bfilt (n - i - 1)`.
2. **Comparison theorem for spectral sequences starting from page `r` (in particular `r = 2`):**
   For any two cochain complexes `(K, dK)` and `(L, dL)` of abelian groups in `Type u` with finite
   increasing filtrations `F, G` of length `n`, and any filtered cochain map `φ : ∀ m, K m →+ L m`
   (commuting with differentials and sending `F p m` into `G p m`):
   - `φ` induces additive homomorphisms `φ_r : ssE dK F r p m →+ ssE dL G r p m` commuting with
     the differentials `ssDr` for all `r : ℕ`, `p, m : ℤ`;
   - if `φ_r` is bijective for all `p, m : ℤ` at some page `r₀ : ℕ` (for instance `r₀ = 2`), then:
     - `φ_r` is bijective for **all** `r ≥ r₀` and all `p, m : ℤ` (so the spectral sequences are
       isomorphic from page `r₀` onward, including differentials!);
     - the induced map on cohomology `H^m(K) →+ H^m(L)` is **bijective** for every `m : ℤ` (and
       induces isomorphisms `gr^p H^m(K) ≃+ gr^p H^m(L)` for all `1 ≤ p ≤ n`).

What is not stated:
This constructs the singular cochain filtration induced by preimages of a filtration on `B` and
proves the complete algebraic spectral-sequence comparison theorem (isomorphism on `E_{r₀}` implies
isomorphism on all `E_r` for `r ≥ r₀` and on the abutment `H^m`). It does not prove the comparison
between the CW-skeletal spectral sequence and the Cartan–Eilenberg sheaf spectral sequence of a
locally trivial bundle of CW-complexes.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_513176

noncomputable def simplexFace {q : ℕ} (j : Fin (q + 2)) :
    C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (q + 2))) :=
  ⟨fun t => ⟨j.insertNth 0 t.1, by
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.succAboveCases j (by simp) (fun k => by simpa using t.2.1 k) i
      · rw [Fin.sum_univ_succAbove _ j]
        simp [t.2.2]⟩,
   continuous_induced_rng.mpr (continuous_pi fun i =>
     Fin.succAboveCases j (by simpa using continuous_const)
       (fun k => by
         change Continuous (fun t : stdSimplex ℝ (Fin (q + 1)) => j.insertNth (α := fun _ => ℝ) 0 t.1 (j.succAbove k))
         have hfun : (fun t : stdSimplex ℝ (Fin (q + 1)) => j.insertNth (α := fun _ => ℝ) 0 t.1 (j.succAbove k)) =
             (fun p : Fin (q + 1) → ℝ => p k) ∘ Subtype.val := by
           funext t; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j 0 t.1 k
         rw [hfun]
         exact (continuous_apply k).comp continuous_subtype_val) i)⟩

abbrev SingCochain (X : Type u) [TopologicalSpace X] (q : ℕ) : Type u :=
  C(stdSimplex ℝ (Fin (q + 1)), X) → ℚ

noncomputable def singCobound (X : Type u) [TopologicalSpace X] (q : ℕ) :
    SingCochain X q →+ SingCochain X (q + 1) :=
  AddMonoidHom.mk'
    (fun γ σ => ∑ j : Fin (q + 2), (-1 : ℚ) ^ (j : ℕ) * γ (σ.comp (simplexFace j)))
    (fun γ₁ γ₂ => by
      funext σ
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])

def singFilt {X B : Type u} [TopologicalSpace X] (f : X → B) (n : ℕ)
    (Bfilt : ℕ → Set B) (i q : ℕ) : AddSubgroup (SingCochain X q) where
  carrier := { γ | ∀ σ : C(stdSimplex ℝ (Fin (q + 1)), X),
    Set.range σ ⊆ f ⁻¹' Bfilt (n - i) → γ σ = 0 }
  add_mem' {a b} ha hb σ hσ := by rw [Pi.add_apply, ha σ hσ, hb σ hσ, add_zero]
  zero_mem' _ _ := rfl
  neg_mem' ha σ hσ := by simp [ha σ hσ]

noncomputable def filtClamp {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] {n : ℕ}
    (F : ℕ → ∀ m, AddSubgroup (K m)) (p m : ℤ) : AddSubgroup (K m) :=
  if p ≤ 0 then ⊥ else if (n : ℤ) ≤ p then ⊤ else F p.toNat m

noncomputable def idxCast {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] {m₁ m₂ : ℤ}
    (h : m₁ = m₂) : K m₁ ≃+ K m₂ := by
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

noncomputable def ssECast {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] (d : ∀ m, K m →+ K (m + 1))
    {n : ℕ} (F : ℕ → ∀ m, AddSubgroup (K m)) (r : ℕ) {p₁ p₂ m₁ m₂ : ℤ} (hp : p₁ = p₂) (hm : m₁ = m₂) :
    ssE (n := n) d F r p₁ m₁ ≃+ ssE (n := n) d F r p₂ m₂ := by
  subst hp; subst hm; exact AddEquiv.refl _

abbrev Cohom {K : ℤ → Type u} [∀ m, AddCommGroup (K m)] (d : ∀ m, K m →+ K (m + 1)) (m : ℤ) :
    Type u :=
  (d m).ker ⧸ (dPrev d m).range.addSubgroupOf (d m).ker

theorem main : (∀ {X B : Type u} [TopologicalSpace X] (f : X → B) (n : ℕ) (Bfilt : ℕ → Set B), Bfilt 0 = ∅ → Bfilt n = Set.univ → Monotone Bfilt → (∀ q γ, singCobound X (q + 1) (singCobound X q γ) = 0) ∧ (∀ q, singFilt f n Bfilt 0 q = ⊥ ∧ singFilt f n Bfilt n q = ⊤ ∧ (∀ {i₁ i₂ : ℕ}, i₁ ≤ i₂ → singFilt f n Bfilt i₁ q ≤ singFilt f n Bfilt i₂ q) ∧ ∀ i γ, γ ∈ singFilt f n Bfilt i q → singCobound X q γ ∈ singFilt f n Bfilt i (q + 1)) ∧ (∀ i q, i < n → Nonempty ((singFilt f n Bfilt (i + 1) q ⧸ (singFilt f n Bfilt i q).addSubgroupOf (singFilt f n Bfilt (i + 1) q)) ≃+ ({ σ : C(stdSimplex ℝ (Fin (q + 1)), X) // Set.range σ ⊆ f ⁻¹' Bfilt (n - i) ∧ ¬ Set.range σ ⊆ f ⁻¹' Bfilt (n - i - 1) } → ℚ)))) ∧ (∀ (K L : ℤ → Type u) [∀ m, AddCommGroup (K m)] [∀ m, AddCommGroup (L m)] (dK : ∀ m, K m →+ K (m + 1)) (dL : ∀ m, L m →+ L (m + 1)), (∀ m x, dK (m + 1) (dK m x) = 0) → (∀ m y, dL (m + 1) (dL m y) = 0) → ∀ (n : ℕ) (F : ℕ → ∀ m, AddSubgroup (K m)) (G : ℕ → ∀ m, AddSubgroup (L m)), (∀ m, F 0 m = ⊥) → (∀ m, F n m = ⊤) → (∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → F p₁ m ≤ F p₂ m) → (∀ p m x, x ∈ F p m → dK m x ∈ F p (m + 1)) → (∀ m, G 0 m = ⊥) → (∀ m, G n m = ⊤) → (∀ {p₁ p₂ : ℕ} (m : ℤ), p₁ ≤ p₂ → G p₁ m ≤ G p₂ m) → (∀ p m y, y ∈ G p m → dL m y ∈ G p (m + 1)) → ∀ (φ : ∀ m, K m →+ L m), (∀ m x, φ (m + 1) (dK m x) = dL m (φ m x)) → (∀ p m x, x ∈ F p m → φ m x ∈ G p m) → ∃ (drK : ∀ (r : ℕ) (p m : ℤ), ssE (n := n) dK F r p m →+ ssE (n := n) dK F r (p - r) (m + 1)) (drL : ∀ (r : ℕ) (p m : ℤ), ssE (n := n) dL G r p m →+ ssE (n := n) dL G r (p - r) (m + 1)) (φE : ∀ (r : ℕ) (p m : ℤ), ssE (n := n) dK F r p m →+ ssE (n := n) dL G r p m) (φH : ∀ m : ℤ, Cohom dK m →+ Cohom dL m), (∀ r p m x, φE r (p - r) (m + 1) (drK r p m x) = drL r p m (φE r p m x)) ∧ (∀ r₀ : ℕ, (∀ p m, Function.Bijective (φE r₀ p m)) → (∀ r : ℕ, r₀ ≤ r → ∀ p m, Function.Bijective (φE r p m)) ∧ (∀ m, Function.Bijective (φH m)) ∧ (∀ p m : ℤ, 1 ≤ p → p ≤ n → Nonempty (((filtClamp (n := n) F p m).addSubgroupOf (dK m).ker ⧸ (((filtClamp (n := n) F (p - 1) m).addSubgroupOf (dK m).ker ⊔ (dPrev dK m).range.addSubgroupOf (dK m).ker).addSubgroupOf ((filtClamp (n := n) F p m).addSubgroupOf (dK m).ker))) ≃+ ((filtClamp (n := n) G p m).addSubgroupOf (dL m).ker ⧸ (((filtClamp (n := n) G (p - 1) m).addSubgroupOf (dL m).ker ⊔ (dPrev dL m).range.addSubgroupOf (dL m).ker).addSubgroupOf ((filtClamp (n := n) G p m).addSubgroupOf (dL m).ker))))))) := by sorry

end OMA.S_mo_513176
