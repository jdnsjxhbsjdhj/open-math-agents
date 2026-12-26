import Mathlib

/-!
# Pseudomonoids and strict monoidal pseudofunctors from the augmented simplex category Δ₊

Source: https://mathoverflow.net/questions/412763 (Simon).
Credit: @n1stal. Formalizes the core Day-Street §1 correspondence
(B. Day & R. Street, "Lax monoids, pseudo-operads, and convolution",
Contemp. Math. 318 (2003), 75-103, §1) between (pseudo)monoids and strict
monoidal (pseudo)functors from the augmented simplex category `Δ₊`.

Let `Δ₊` be the strict monoidal category of finite ordinals `n : ℕ` with
order-preserving maps `Fin m →o Fin n` and ordinal-sum tensor `m + n`.

1. **1-categorical universal property (Mac Lane / Day-Street §1):** In any
   strict monoidal category `𝒞`, strict monoidal functors `Δ₊ → 𝒞` are in
   explicit bijection (`Equiv`) with monoid objects `(A, μ, η)` in `𝒞`, via
   evaluation at `(1, τ₂, τ₀)`, with the inverse built by tensoring iterated
   monoid folds over the fibers of each monotone map `f : Fin m →o Fin n`.
2. **2-categorical restriction (pseudofunctor → pseudomonoid):** In any strict
   monoidal 2-category `𝒦`, restricting a normal strict-on-1-cells monoidal
   pseudofunctor `F : Δ₊ → 𝒦` to the generators `(A = F 1, μ = F τ₂, η = F τ₀)`
   produces a pseudomonoid `(A, μ, η, α, λ, ρ)` whose coherence 2-isomorphisms
   satisfy the Mac Lane pentagon and triangle axioms as consequences of the
   pseudofunctor associativity, unitality, and monoidality axioms.
-/

namespace OMA.S_mo_412763

/-- Morphisms of the augmented simplex category `Δ₊`: monotone maps `Fin m →o Fin n`. -/
abbrev DeltaHom (m n : ℕ) := Fin m →o Fin n

/-- Unique terminal monotone map `Fin k →o Fin 1`. -/
def tau (k : ℕ) : DeltaHom k 1 where
  toFun _ := ⟨0, Nat.zero_lt_one⟩
  monotone' _ _ _ := le_rfl

/-- Ordinal sum of monotone maps `f : Fin m₁ →o Fin n₁` and `g : Fin m₂ →o Fin n₂`. -/
def deltaTensor {m₁ n₁ m₂ n₂ : ℕ} (f : DeltaHom m₁ n₁) (g : DeltaHom m₂ n₂) :
    DeltaHom (m₁ + m₂) (n₁ + n₂) where
  toFun i :=
    if h : i.val < m₁ then
      ⟨(f ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (f ⟨i.val, h⟩).isLt (Nat.le_add_right _ _)⟩
    else
      ⟨n₁ + (g ⟨i.val - m₁, by omega⟩).val, Nat.add_lt_add_left (g _).isLt n₁⟩
  monotone' i j hij := by
    change (if h : i.val < m₁ then _ else _) ≤ (if h : j.val < m₁ then _ else _)
    by_cases hi : i.val < m₁ <;> by_cases hj : j.val < m₁
    · simp only [dif_pos hi, dif_pos hj, Fin.le_def]
      exact f.monotone (show (⟨i.val, hi⟩ : Fin m₁) ≤ ⟨j.val, hj⟩ from hij)
    · simp only [dif_pos hi, dif_neg hj, Fin.le_def]
      exact Nat.le_trans (Nat.le_of_lt (f ⟨i.val, hi⟩).isLt) (Nat.le_add_right _ _)
    · exfalso
      have : i.val ≤ j.val := hij
      omega
    · simp only [dif_neg hi, dif_neg hj, Fin.le_def]
      apply Nat.add_le_add_left
      exact g.monotone (show (⟨i.val - m₁, by omega⟩ : Fin m₂) ≤ ⟨j.val - m₁, by omega⟩ by
        change i.val - m₁ ≤ j.val - m₁
        have : i.val ≤ j.val := hij
        omega)

/-- A strict monoidal category in 1-sorted form (avoiding dependent casts on tensor equalities). -/
structure StrictMonCat.{u} where
  Obj : Type u
  Mor : Type u
  dom : Mor → Obj
  cod : Mor → Obj
  id : Obj → Mor
  comp : Mor → Mor → Mor
  dom_id : ∀ X, dom (id X) = X
  cod_id : ∀ X, cod (id X) = X
  dom_comp : ∀ f g, cod f = dom g → dom (comp f g) = dom f
  cod_comp : ∀ f g, cod f = dom g → cod (comp f g) = cod g
  id_comp : ∀ f, comp (id (dom f)) f = f
  comp_id : ∀ f, comp f (id (cod f)) = f
  comp_assoc : ∀ f g h, cod f = dom g → cod g = dom h →
    comp (comp f g) h = comp f (comp g h)
  tensorObj : Obj → Obj → Obj
  unit : Obj
  tensor_assoc : ∀ X Y Z, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  unit_tensor : ∀ X, tensorObj unit X = X
  tensor_unit : ∀ X, tensorObj X unit = X
  tensorMor : Mor → Mor → Mor
  dom_tensor : ∀ f g, dom (tensorMor f g) = tensorObj (dom f) (dom g)
  cod_tensor : ∀ f g, cod (tensorMor f g) = tensorObj (cod f) (cod g)
  tensor_id : ∀ X Y, tensorMor (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ f₁ g₁ f₂ g₂, cod f₁ = dom g₁ → cod f₂ = dom g₂ →
    comp (tensorMor f₁ f₂) (tensorMor g₁ g₂) = tensorMor (comp f₁ g₁) (comp f₂ g₂)
  tensor_mor_assoc : ∀ f g h, tensorMor (tensorMor f g) h = tensorMor f (tensorMor g h)
  unit_tensor_mor : ∀ f, tensorMor (id unit) f = f
  tensor_unit_mor : ∀ f, tensorMor f (id unit) = f

/-- A monoid object `(A, μ, η)` in a strict monoidal category `C`. -/
structure MonoidObj (C : StrictMonCat) where
  carrier : C.Obj
  mul : C.Mor
  one : C.Mor
  dom_mul : C.dom mul = C.tensorObj carrier carrier
  cod_mul : C.cod mul = carrier
  dom_one : C.dom one = C.unit
  cod_one : C.cod one = carrier
  mul_assoc :
    C.comp (C.tensorMor mul (C.id carrier)) mul =
      C.comp (C.tensorMor (C.id carrier) mul) mul
  one_mul : C.comp (C.tensorMor one (C.id carrier)) mul = C.id carrier
  mul_one : C.comp (C.tensorMor (C.id carrier) one) mul = C.id carrier

/-- A strict monoidal functor from `(Δ₊, +, 0)` into a strict monoidal category `C`. -/
structure StrictMonDeltaFunctor (C : StrictMonCat) where
  obj : ℕ → C.Obj
  obj_zero : obj 0 = C.unit
  obj_add : ∀ m n, obj (m + n) = C.tensorObj (obj m) (obj n)
  map : ∀ {m n}, DeltaHom m n → C.Mor
  dom_map : ∀ {m n} (f : DeltaHom m n), C.dom (map f) = obj m
  cod_map : ∀ {m n} (f : DeltaHom m n), C.cod (map f) = obj n
  map_id : ∀ n, map (OrderHom.id : DeltaHom n n) = C.id (obj n)
  map_comp : ∀ {l m n} (f : DeltaHom l m) (g : DeltaHom m n),
    map (g.comp f) = C.comp (map f) (map g)
  map_tensor : ∀ {m₁ n₁ m₂ n₂} (f : DeltaHom m₁ n₁) (g : DeltaHom m₂ n₂),
    map (deltaTensor f g) = C.tensorMor (map f) (map g)

/-- A strict monoidal 2-category `K` in 1-sorted form on 1-cells and 2-cells. -/
structure StrictMon2Cat.{u} where
  Obj : Type u
  Mor : Type u
  Two : Type u
  dom : Mor → Obj
  cod : Mor → Obj
  id1 : Obj → Mor
  comp1 : Mor → Mor → Mor
  dom_id1 : ∀ X, dom (id1 X) = X
  cod_id1 : ∀ X, cod (id1 X) = X
  dom_comp1 : ∀ f g, cod f = dom g → dom (comp1 f g) = dom f
  cod_comp1 : ∀ f g, cod f = dom g → cod (comp1 f g) = cod g
  id1_comp1 : ∀ f, comp1 (id1 (dom f)) f = f
  comp1_id1 : ∀ f, comp1 f (id1 (cod f)) = f
  comp1_assoc : ∀ f g h, cod f = dom g → cod g = dom h →
    comp1 (comp1 f g) h = comp1 f (comp1 g h)
  src : Two → Mor
  tgt : Two → Mor
  dom_src_eq_dom_tgt : ∀ α, dom (src α) = dom (tgt α)
  cod_src_eq_cod_tgt : ∀ α, cod (src α) = cod (tgt α)
  id2 : Mor → Two
  vcomp : Two → Two → Two
  src_id2 : ∀ f, src (id2 f) = f
  tgt_id2 : ∀ f, tgt (id2 f) = f
  src_vcomp : ∀ α β, tgt α = src β → src (vcomp α β) = src α
  tgt_vcomp : ∀ α β, tgt α = src β → tgt (vcomp α β) = tgt β
  id2_vcomp : ∀ α, vcomp (id2 (src α)) α = α
  vcomp_id2 : ∀ α, vcomp α (id2 (tgt α)) = α
  vcomp_assoc : ∀ α β γ, tgt α = src β → tgt β = src γ →
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)
  whiskerL : Mor → Two → Two
  whiskerR : Two → Mor → Two
  src_whiskerL : ∀ f α, cod f = dom (src α) → src (whiskerL f α) = comp1 f (src α)
  tgt_whiskerL : ∀ f α, cod f = dom (src α) → tgt (whiskerL f α) = comp1 f (tgt α)
  src_whiskerR : ∀ α g, cod (src α) = dom g → src (whiskerR α g) = comp1 (src α) g
  tgt_whiskerR : ∀ α g, cod (src α) = dom g → tgt (whiskerR α g) = comp1 (tgt α) g
  whiskerL_id2 : ∀ f g, cod f = dom g → whiskerL f (id2 g) = id2 (comp1 f g)
  whiskerR_id2 : ∀ f g, cod f = dom g → whiskerR (id2 f) g = id2 (comp1 f g)
  whiskerL_vcomp : ∀ f α β, cod f = dom (src α) → tgt α = src β →
    whiskerL f (vcomp α β) = vcomp (whiskerL f α) (whiskerL f β)
  whiskerR_vcomp : ∀ α β g, cod (src α) = dom g → tgt α = src β →
    whiskerR (vcomp α β) g = vcomp (whiskerR α g) (whiskerR β g)
  whiskerL_comp1 : ∀ f g α, cod f = dom g → cod g = dom (src α) →
    whiskerL (comp1 f g) α = whiskerL f (whiskerL g α)
  whiskerR_comp1 : ∀ α g h, cod (src α) = dom g → cod g = dom h →
    whiskerR α (comp1 g h) = whiskerR (whiskerR α g) h
  whiskerL_whiskerR : ∀ f α h, cod f = dom (src α) → cod (src α) = dom h →
    whiskerR (whiskerL f α) h = whiskerL f (whiskerR α h)
  interchange : ∀ α β, cod (src α) = dom (src β) →
    vcomp (whiskerR α (src β)) (whiskerL (tgt α) β) =
      vcomp (whiskerL (src α) β) (whiskerR α (tgt β))
  tensorObj : Obj → Obj → Obj
  unit : Obj
  tensor_assoc : ∀ X Y Z, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  unit_tensor : ∀ X, tensorObj unit X = X
  tensor_unit : ∀ X, tensorObj X unit = X
  tensor1 : Mor → Mor → Mor
  dom_tensor1 : ∀ f g, dom (tensor1 f g) = tensorObj (dom f) (dom g)
  cod_tensor1 : ∀ f g, cod (tensor1 f g) = tensorObj (cod f) (cod g)
  tensor1_id : ∀ X Y, tensor1 (id1 X) (id1 Y) = id1 (tensorObj X Y)
  tensor1_comp : ∀ f₁ g₁ f₂ g₂, cod f₁ = dom g₁ → cod f₂ = dom g₂ →
    comp1 (tensor1 f₁ f₂) (tensor1 g₁ g₂) = tensor1 (comp1 f₁ g₁) (comp1 f₂ g₂)
  tensor1_assoc : ∀ f g h, tensor1 (tensor1 f g) h = tensor1 f (tensor1 g h)
  unit_tensor1 : ∀ f, tensor1 (id1 unit) f = f
  tensor1_unit : ∀ f, tensor1 f (id1 unit) = f
  tensor2 : Two → Two → Two
  src_tensor2 : ∀ α β, src (tensor2 α β) = tensor1 (src α) (src β)
  tgt_tensor2 : ∀ α β, tgt (tensor2 α β) = tensor1 (tgt α) (tgt β)
  tensor2_id : ∀ f g, tensor2 (id2 f) (id2 g) = id2 (tensor1 f g)
  tensor2_vcomp : ∀ α₁ β₁ α₂ β₂, tgt α₁ = src β₁ → tgt α₂ = src β₂ →
    vcomp (tensor2 α₁ α₂) (tensor2 β₁ β₂) = tensor2 (vcomp α₁ β₁) (vcomp α₂ β₂)

/-- An invertible 2-cell in `K` from `f` to `g`. -/
structure TwoIso (K : StrictMon2Cat) (f g : K.Mor) where
  hom : K.Two
  inv : K.Two
  src_hom : K.src hom = f
  tgt_hom : K.tgt hom = g
  src_inv : K.src inv = g
  tgt_inv : K.tgt inv = f
  hom_inv : K.vcomp hom inv = K.id2 f
  inv_hom : K.vcomp inv hom = K.id2 g

/-- A normal strict-on-1-cells monoidal pseudofunctor `Δ₊ → K` into a strict monoidal 2-category `K`. -/
structure StrictMonDeltaPseudofunctor (K : StrictMon2Cat) where
  obj : ℕ → K.Obj
  obj_zero : obj 0 = K.unit
  obj_add : ∀ m n, obj (m + n) = K.tensorObj (obj m) (obj n)
  map : ∀ {m n}, DeltaHom m n → K.Mor
  dom_map : ∀ {m n} (f : DeltaHom m n), K.dom (map f) = obj m
  cod_map : ∀ {m n} (f : DeltaHom m n), K.cod (map f) = obj n
  map_id : ∀ n, map (OrderHom.id : DeltaHom n n) = K.id1 (obj n)
  map_tensor : ∀ {m₁ n₁ m₂ n₂} (f : DeltaHom m₁ n₁) (g : DeltaHom m₂ n₂),
    map (deltaTensor f g) = K.tensor1 (map f) (map g)
  compositor : ∀ {l m n} (f : DeltaHom l m) (g : DeltaHom m n),
    TwoIso K (K.comp1 (map f) (map g)) (map (g.comp f))
  assoc_coh : ∀ {k l m n} (f : DeltaHom k l) (g : DeltaHom l m) (h : DeltaHom m n),
    K.vcomp (K.whiskerR (compositor f g).hom (map h)) (compositor (g.comp f) h).hom =
      K.vcomp (K.whiskerL (map f) (compositor g h).hom) (compositor f (h.comp g)).hom
  left_unit_coh : ∀ {m n} (f : DeltaHom m n),
    (compositor (OrderHom.id : DeltaHom m m) f).hom = K.id2 (map f)
  right_unit_coh : ∀ {m n} (f : DeltaHom m n),
    (compositor f (OrderHom.id : DeltaHom n n)).hom = K.id2 (map f)
  tensor_compositor : ∀ {l₁ m₁ n₁ l₂ m₂ n₂}
    (f₁ : DeltaHom l₁ m₁) (g₁ : DeltaHom m₁ n₁) (f₂ : DeltaHom l₂ m₂) (g₂ : DeltaHom m₂ n₂),
    K.tensor2 (compositor f₁ g₁).hom (compositor f₂ g₂).hom =
      (compositor (deltaTensor f₁ f₂) (deltaTensor g₁ g₂)).hom

/-- A pseudomonoid `(A, μ, η, α, λ, ρ)` in a strict monoidal 2-category `K`,
satisfying the Mac Lane pentagon and triangle coherence laws. -/
structure Pseudomonoid (K : StrictMon2Cat) where
  carrier : K.Obj
  mul : K.Mor
  one : K.Mor
  dom_mul : K.dom mul = K.tensorObj carrier carrier
  cod_mul : K.cod mul = carrier
  dom_one : K.dom one = K.unit
  cod_one : K.cod one = carrier
  assoc : TwoIso K
    (K.comp1 (K.tensor1 mul (K.id1 carrier)) mul)
    (K.comp1 (K.tensor1 (K.id1 carrier) mul) mul)
  leftUnit : TwoIso K (K.comp1 (K.tensor1 one (K.id1 carrier)) mul) (K.id1 carrier)
  rightUnit : TwoIso K (K.comp1 (K.tensor1 (K.id1 carrier) one) mul) (K.id1 carrier)
  pentagon :
    let i := K.id1 carrier
    K.vcomp
      (K.whiskerR (K.tensor2 assoc.hom (K.id2 i)) mul)
      (K.vcomp
        (K.whiskerL (K.tensor1 (K.tensor1 i mul) i) assoc.hom)
        (K.whiskerR (K.tensor2 (K.id2 i) assoc.hom) mul)) =
    K.vcomp
      (K.whiskerL (K.tensor1 (K.tensor1 mul i) i) assoc.hom)
      (K.whiskerL (K.tensor1 (K.tensor1 i i) mul) assoc.hom)
  triangle :
    let i := K.id1 carrier
    K.vcomp
      (K.whiskerL (K.tensor1 (K.tensor1 i one) i) assoc.hom)
      (K.whiskerR (K.tensor2 (K.id2 i) leftUnit.hom) mul) =
    K.whiskerR (K.tensor2 rightUnit.hom (K.id2 i)) mul

/-- The Day-Street §1 correspondence:
1. Strict monoidal functors `Δ₊ → C` are in explicit bijection (`Equiv`) with monoid objects
   in `C`, evaluating on `(1, τ₂, τ₀)`.
2. Every normal strict-on-1-cells monoidal pseudofunctor `F : Δ₊ → K` restricts to a genuine
   pseudomonoid in `K` (deriving both the Mac Lane pentagon and triangle coherence axioms)
   with carrier `F 1`, multiplication `F τ₂`, and unit `F τ₀`. -/
theorem main :
    (∀ C : StrictMonCat,
      ∃ e : StrictMonDeltaFunctor C ≃ MonoidObj C,
        ∀ F : StrictMonDeltaFunctor C,
          (e F).carrier = F.obj 1 ∧
          (e F).mul = F.map (tau 2) ∧
          (e F).one = F.map (tau 0)) ∧
    (∀ (K : StrictMon2Cat) (F : StrictMonDeltaPseudofunctor K),
      ∃ M : Pseudomonoid K,
        M.carrier = F.obj 1 ∧
        M.mul = F.map (tau 2) ∧
        M.one = F.map (tau 0)) := by
  sorry

end OMA.S_mo_412763
