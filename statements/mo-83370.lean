import Mathlib

/-!
# Grayson's `S⁻¹S` Category Construction for Finite-Dimensional Complex Inner Product Spaces

Source: https://mathoverflow.net/questions/83370
Where the claim lives: question body, item (1) (applying Quillen's / Grayson's `S⁻¹S`
construction to the groupoid of finite-dimensional complex inner product spaces with linear
isometric isomorphisms as morphisms: objects are pairs `(V₊, V₋)`, morphisms `(V₊, V₋) → (W₊, W₋)`
are equivalence classes of triples `(A, f₊, f₋)` where `A` is a finite-dimensional complex inner
product space and `f± : V± ⊕ A ≅ W±` are linear isometric isomorphisms, modulo isometric
isomorphisms `α : A ≅ B` compatible with `f±`).

Formalized here:
1. Model the skeleton of finite-dimensional complex inner product spaces by
   `H n := EuclideanSpace ℂ (Fin n)` with morphisms `LinearIsometryEquiv` (`≃ₗᵢ[ℂ]`),
   orthogonal direct sum `orthoSum` on `H (m + n)` via `Fin.append`, and associativity
   isometry `assocH : H (a + (b + c)) ≃ₗᵢ[ℂ] H ((a + b) + c)`.
2. Construct the exact Grayson `S⁻¹S` category `GraysonObj` / `GraysonHom`:
   - Objects are pairs `(v₁, v₂)` representing `(H v₁, H v₂)`.
   - Raw morphisms `(v₁, v₂) → (w₁, w₂)` are triples `(a, f₁, f₂)` with
     `f₁ : H (v₁ + a) ≃ₗᵢ[ℂ] H w₁` and `f₂ : H (v₂ + a) ≃ₗᵢ[ℂ] H w₂`.
   - Equivalence `rawRel` identifies `(a, f₁, f₂)` and `(b, g₁, g₂)` when there exists
     `α : H a ≃ₗᵢ[ℂ] H b` such that `g₁ ∘ (id ⊕ α) = f₁` and `g₂ ∘ (id ⊕ α) = f₂`.
   - Prove `rawRel` is a `Setoid` (`rawSetoid`), define `rawId` and `rawComp`, prove `rawComp`
     respects `rawRel`, and prove all category axioms (`id_comp`, `comp_id`, `assoc`) on the
     quotient `GraysonHom`.
3. Prove the exact connected-component and stabilizer properties of `S⁻¹S`:
   - `Nonempty (GraysonHom u v) ↔ (u.pos : ℤ) - u.neg = (v.pos : ℤ) - v.neg ∧ u.pos ≤ v.pos`.
   - The symmetric-transitive closure `Relation.EqvGen (fun u v => Nonempty (GraysonHom u v))`
     satisfies `↔ (u.pos : ℤ) - u.neg = (v.pos : ℤ) - v.neg` (so `π₀(S⁻¹S) ≃ ℤ`).
   - For every `(m, n)`, the endomorphism monoid `GraysonHom ⟨m, n⟩ ⟨m, n⟩` is in bijection
     with `U(m) × U(n)` (`(H m ≃ₗᵢ[ℂ] H m) × (H n ≃ₗᵢ[ℂ] H n)`) compatibly with composition.

What is not stated: the geometric realization / classifying space homotopy equivalence
`|N(S⁻¹S)| ≃ BU × ℤ` or Segal's `Γ`-space / finite chain-complex model in item (2).

Credit: @yhay81
-/

namespace OMA.S_mo_83370

/-- Standard `n`-dimensional complex inner product space `ℂⁿ`. -/
abbrev H (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- Orthogonal direct sum isomorphism `H m ⊕ H n ≃ₗᵢ[ℂ] H (m + n)` induced by `Fin.append`. -/
noncomputable def orthoSum {m n m' n' : ℕ} (f : H m ≃ₗᵢ[ℂ] H m') (g : H n ≃ₗᵢ[ℂ] H n') :
    H (m + n) ≃ₗᵢ[ℂ] H (m' + n') where
  toFun x :=
    WithLp.toLp 2 (Fin.append (f (WithLp.toLp 2 (x ∘ Fin.castAdd n)))
      (g (WithLp.toLp 2 (x ∘ Fin.natAdd m))))
  invFun y :=
    WithLp.toLp 2 (Fin.append (f.symm (WithLp.toLp 2 (y ∘ Fin.castAdd n')))
      (g.symm (WithLp.toLp 2 (y ∘ Fin.natAdd m'))))
  left_inv x := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left, Function.comp_def]
      change f.symm (f (WithLp.toLp 2 (x.ofLp ∘ Fin.castAdd n))) j = x.ofLp (Fin.castAdd n j)
      rw [f.symm_apply_apply]; rfl
    · intro j
      simp only [Fin.append_right, Function.comp_def]
      change g.symm (g (WithLp.toLp 2 (x.ofLp ∘ Fin.natAdd m))) j = x.ofLp (Fin.natAdd m j)
      rw [g.symm_apply_apply]; rfl
  right_inv y := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left, Function.comp_def]
      change f (f.symm (WithLp.toLp 2 (y.ofLp ∘ Fin.castAdd n'))) j = y.ofLp (Fin.castAdd n' j)
      rw [f.apply_symm_apply]; rfl
    · intro j
      simp only [Fin.append_right, Function.comp_def]
      change g (g.symm (WithLp.toLp 2 (y.ofLp ∘ Fin.natAdd m'))) j = y.ofLp (Fin.natAdd m' j)
      rw [g.apply_symm_apply]; rfl
  map_add' x y := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left, Function.comp_def, PiLp.add_apply]
      have h : WithLp.toLp 2 (fun k => (x + y).ofLp (Fin.castAdd n k)) =
          WithLp.toLp 2 (fun k => x.ofLp (Fin.castAdd n k)) +
            WithLp.toLp 2 (fun k => y.ofLp (Fin.castAdd n k)) := by ext k; rfl
      change (f (WithLp.toLp 2 (fun k => (x + y).ofLp (Fin.castAdd n k)))).ofLp j =
        (f (WithLp.toLp 2 (fun k => x.ofLp (Fin.castAdd n k)))).ofLp j +
          (f (WithLp.toLp 2 (fun k => y.ofLp (Fin.castAdd n k)))).ofLp j
      rw [h, map_add]; rfl
    · intro j
      simp only [Fin.append_right, Function.comp_def, PiLp.add_apply]
      have h : WithLp.toLp 2 (fun k => (x + y).ofLp (Fin.natAdd m k)) =
          WithLp.toLp 2 (fun k => x.ofLp (Fin.natAdd m k)) +
            WithLp.toLp 2 (fun k => y.ofLp (Fin.natAdd m k)) := by ext k; rfl
      change (g (WithLp.toLp 2 (fun k => (x + y).ofLp (Fin.natAdd m k)))).ofLp j =
        (g (WithLp.toLp 2 (fun k => x.ofLp (Fin.natAdd m k)))).ofLp j +
          (g (WithLp.toLp 2 (fun k => y.ofLp (Fin.natAdd m k)))).ofLp j
      rw [h, map_add]; rfl
  map_smul' c x := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left, Function.comp_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h : WithLp.toLp 2 (fun k => (c • x).ofLp (Fin.castAdd n k)) =
          c • WithLp.toLp 2 (fun k => x.ofLp (Fin.castAdd n k)) := by ext k; rfl
      change (f (WithLp.toLp 2 (fun k => (c • x).ofLp (Fin.castAdd n k)))).ofLp j =
        c * (f (WithLp.toLp 2 (fun k => x.ofLp (Fin.castAdd n k)))).ofLp j
      rw [h, map_smul]; rfl
    · intro j
      simp only [Fin.append_right, Function.comp_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h : WithLp.toLp 2 (fun k => (c • x).ofLp (Fin.natAdd m k)) =
          c • WithLp.toLp 2 (fun k => x.ofLp (Fin.natAdd m k)) := by ext k; rfl
      change (g (WithLp.toLp 2 (fun k => (c • x).ofLp (Fin.natAdd m k)))).ofLp j =
        c * (g (WithLp.toLp 2 (fun k => x.ofLp (Fin.natAdd m k)))).ofLp j
      rw [h, map_smul]; rfl
  norm_map' x := by
    have hsq : ∀ (p q : ℕ) (z : H (p + q)),
        ‖z‖ ^ 2 = ‖WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd q)‖ ^ 2 +
          ‖WithLp.toLp 2 (z.ofLp ∘ Fin.natAdd p)‖ ^ 2 := fun p q z => by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_add]
      rfl
    let y : H (m' + n') :=
      WithLp.toLp 2 (Fin.append (f (WithLp.toLp 2 (x.ofLp ∘ Fin.castAdd n))).ofLp
        (g (WithLp.toLp 2 (x.ofLp ∘ Fin.natAdd m))).ofLp)
    have h1 := hsq m' n' y
    have h2 := hsq m n x
    have hL : WithLp.toLp 2 (y.ofLp ∘ Fin.castAdd n') =
        f (WithLp.toLp 2 (x.ofLp ∘ Fin.castAdd n)) := by ext k; simp [y]
    have hR : WithLp.toLp 2 (y.ofLp ∘ Fin.natAdd m') =
        g (WithLp.toLp 2 (x.ofLp ∘ Fin.natAdd m)) := by ext k; simp [y]
    have hsq_eq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [h1, h2, hL, hR, f.norm_map, g.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

/-- Associativity linear isometry `H (a + (b + c)) ≃ₗᵢ[ℂ] H ((a + b) + c)`. -/
noncomputable def assocH (a b c : ℕ) : H (a + (b + c)) ≃ₗᵢ[ℂ] H ((a + b) + c) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (Nat.add_assoc a b c).symm)

/-- Helper identity linear isometry on `H n`. -/
noncomputable abbrev idH (n : ℕ) : H n ≃ₗᵢ[ℂ] H n := LinearIsometryEquiv.refl ℂ (H n)

/-- Objects of Grayson's `S⁻¹S` category: pairs `(v₁, v₂)` representing `(ℂ^{v₁}, ℂ^{v₂})`. -/
structure GraysonObj where
  pos : ℕ
  neg : ℕ

/-- Raw morphisms `(v₁, v₂) → (w₁, w₂)` in `S⁻¹S`: triples `(a, f₁, f₂)`. -/
structure RawHom (v w : GraysonObj) where
  aux : ℕ
  fpos : H (v.pos + aux) ≃ₗᵢ[ℂ] H w.pos
  fneg : H (v.neg + aux) ≃ₗᵢ[ℂ] H w.neg

/-- Equivalence relation on raw morphisms identifying isomorphic `aux` spaces. -/
def rawRel {v w : GraysonObj} (p q : RawHom v w) : Prop :=
  ∃ α : H p.aux ≃ₗᵢ[ℂ] H q.aux,
    (orthoSum (idH v.pos) α).trans q.fpos = p.fpos ∧
    (orthoSum (idH v.neg) α).trans q.fneg = p.fneg

/-- Identity raw morphism `(0, id, id)`. -/
noncomputable def rawId (v : GraysonObj) : RawHom v v := ⟨0, idH v.pos, idH v.neg⟩

/-- Composition of raw morphisms: `(a, f₁, f₂)` followed by `(b, g₁, g₂)` uses `a ⊕ b`. -/
noncomputable def rawComp {u v w : GraysonObj} (p : RawHom u v) (q : RawHom v w) : RawHom u w where
  aux := p.aux + q.aux
  fpos := ((assocH u.pos p.aux q.aux).trans (orthoSum p.fpos (idH q.aux))).trans q.fpos
  fneg := ((assocH u.neg p.aux q.aux).trans (orthoSum p.fneg (idH q.aux))).trans q.fneg

/-- Setoid on `RawHom v w` given by `rawRel`. -/
noncomputable def rawSetoid (v w : GraysonObj) : Setoid (RawHom v w) where
  r := rawRel
  iseqv :=
    let hid : ∀ {m n : ℕ} (x : H (m + n)), orthoSum (idH m) (idH n) x = x := fun x => by
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [orthoSum, idH, Function.comp_def]
      · intro j; simp [orthoSum, idH, Function.comp_def]
    let htr : ∀ {m a b c : ℕ} (α : H a ≃ₗᵢ[ℂ] H b) (β : H b ≃ₗᵢ[ℂ] H c) (x : H (m + a)),
        orthoSum (idH m) (α.trans β) x = orthoSum (idH m) β (orthoSum (idH m) α x) := fun α β x => by
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [orthoSum, idH, Function.comp_def]
      · intro j
        simp only [orthoSum, idH, Function.comp_def, LinearIsometryEquiv.trans_apply,
          LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.append_right]
    ⟨fun p => ⟨idH p.aux,
        LinearIsometryEquiv.ext fun x => by
          change p.fpos (orthoSum (idH v.pos) (idH p.aux) x) = p.fpos x
          rw [hid],
        LinearIsometryEquiv.ext fun x => by
          change p.fneg (orthoSum (idH v.neg) (idH p.aux) x) = p.fneg x
          rw [hid]⟩,
     fun {p q} ⟨α, h1, h2⟩ => ⟨α.symm,
        LinearIsometryEquiv.ext fun x => by
          have hinv : orthoSum (idH v.pos) α (orthoSum (idH v.pos) α.symm x) = x := by
            rw [← htr α.symm α x]
            have : α.symm.trans α = idH q.aux := LinearIsometryEquiv.symm_trans_self α
            rw [this, hid]
          have := DFunLike.congr_fun h1 (orthoSum (idH v.pos) α.symm x)
          simpa [LinearIsometryEquiv.trans_apply, hinv] using this.symm,
        LinearIsometryEquiv.ext fun x => by
          have hinv : orthoSum (idH v.neg) α (orthoSum (idH v.neg) α.symm x) = x := by
            rw [← htr α.symm α x]
            have : α.symm.trans α = idH q.aux := LinearIsometryEquiv.symm_trans_self α
            rw [this, hid]
          have := DFunLike.congr_fun h2 (orthoSum (idH v.neg) α.symm x)
          simpa [LinearIsometryEquiv.trans_apply, hinv] using this.symm⟩,
     fun {p q r} ⟨α, h1, h2⟩ ⟨β, k1, k2⟩ => ⟨α.trans β,
        LinearIsometryEquiv.ext fun x => by
          change r.fpos (orthoSum (idH v.pos) (α.trans β) x) = p.fpos x
          rw [htr α β x]
          exact (DFunLike.congr_fun k1 (orthoSum (idH v.pos) α x)).trans (DFunLike.congr_fun h1 x),
        LinearIsometryEquiv.ext fun x => by
          change r.fneg (orthoSum (idH v.neg) (α.trans β) x) = p.fneg x
          rw [htr α β x]
          exact (DFunLike.congr_fun k2 (orthoSum (idH v.neg) α x)).trans (DFunLike.congr_fun h2 x)⟩⟩

/-- Morphism set `Hom(v, w)` in Grayson's `S⁻¹S` category. -/
def GraysonHom (v w : GraysonObj) : Type := Quotient (rawSetoid v w)

theorem main : (∀ {u v w : GraysonObj} {p p' : RawHom u v} {q q' : RawHom v w}, rawRel p p' → rawRel q q' → rawRel (rawComp p q) (rawComp p' q')) ∧ (∃ (homComp : ∀ {u v w : GraysonObj}, GraysonHom u v → GraysonHom v w → GraysonHom u w), (∀ {u v w : GraysonObj} (p : RawHom u v) (q : RawHom v w), homComp (Quotient.mk _ p) (Quotient.mk _ q) = Quotient.mk _ (rawComp p q)) ∧ (∀ {u v : GraysonObj} (f : GraysonHom u v), homComp (Quotient.mk _ (rawId u)) f = f) ∧ (∀ {u v : GraysonObj} (f : GraysonHom u v), homComp f (Quotient.mk _ (rawId v)) = f) ∧ (∀ {u v w z : GraysonObj} (f : GraysonHom u v) (g : GraysonHom v w) (h : GraysonHom w z), homComp (homComp f g) h = homComp f (homComp g h)) ∧ (∀ (m n : ℕ), ∃ e : (H m ≃ₗᵢ[ℂ] H m) × (H n ≃ₗᵢ[ℂ] H n) ≃ GraysonHom ⟨m, n⟩ ⟨m, n⟩, (∀ fg, e fg = Quotient.mk _ ⟨0, fg.1, fg.2⟩) ∧ (∀ fg₁ fg₂, homComp (e fg₁) (e fg₂) = e (fg₁.1.trans fg₂.1, fg₁.2.trans fg₂.2)))) ∧ (∀ (u v : GraysonObj), Nonempty (GraysonHom u v) ↔ (u.pos : ℤ) - u.neg = (v.pos : ℤ) - v.neg ∧ u.pos ≤ v.pos) ∧ (∀ (u v : GraysonObj), Relation.EqvGen (fun x y => Nonempty (GraysonHom x y)) u v ↔ (u.pos : ℤ) - u.neg = (v.pos : ℤ) - v.neg) := by sorry

end OMA.S_mo_83370
