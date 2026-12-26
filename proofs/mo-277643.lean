import OMAStatements.S_mo_277643
import Mathlib

import Mathlib

namespace OMA.P277643

/-! ### Exact sequences indexed by a lattice -/

/-- groups `h^n(A, B)` for elements of a lattice, with restrictions and long exact sequences of triples -/
structure Th (L : Type) [Lattice L] where
  h : ℤ → L → L → Type
  [grp : ∀ n A B, AddCommGroup (h n A B)]
  res : ∀ {n : ℤ} {A B A' B' : L}, A ≤ A' → B ≤ B' → h n A' B' →+ h n A B
  res_id : ∀ {n : ℤ} {A B : L} (hA : A ≤ A) (hB : B ≤ B) (x : h n A B), res hA hB x = x
  res_res : ∀ {n : ℤ} {A B A' B' A'' B'' : L} (hA : A ≤ A') (hB : B ≤ B') (hA' : A' ≤ A'') (hB' : B' ≤ B'')
    (x : h n A'' B''), res hA hB (res hA' hB' x) = res (hA.trans hA') (hB.trans hB') x
  δ : ∀ {m n : ℤ}, m + 1 = n → ∀ {A B C : L}, B ≤ A → C ≤ B → h m B C →+ h n A B
  δ_res : ∀ {m n : ℤ} (e : m + 1 = n) {A B C A' B' C' : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (h₁' : B' ≤ A')
    (h₂' : C' ≤ B') (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') (x : h m B' C'),
    res hA hB (δ e h₁' h₂' x) = δ e h₁ h₂ (res hB hC x)
  ex₁ : ∀ {m n : ℤ} (e : m + 1 = n) {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (x : h n A B),
    res le_rfl h₂ x = 0 ↔ ∃ y : h m B C, δ e h₁ h₂ y = x
  ex₂ : ∀ {n : ℤ} {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (x : h n A C),
    res h₁ le_rfl x = 0 ↔ ∃ y : h n A B, res le_rfl h₂ y = x
  ex₃ : ∀ {m n : ℤ} (e : m + 1 = n) {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (x : h m B C),
    δ e h₁ h₂ x = 0 ↔ ∃ y : h m A C, res h₁ le_rfl y = x

instance {L : Type} [Lattice L] (T : Th L) (n : ℤ) (A B : L) : AddCommGroup (T.h n A B) := T.grp n A B

namespace Th

section Basic

variable {L : Type} [Lattice L] (T : Th L)

/-- the group `h^n(A, B)` is zero in all degrees -/
def Z (A B : L) : Prop := ∀ (n : ℤ) (x : T.h n A B), x = 0

lemma Z_self (A : L) : T.Z A A := by
  intro n x
  have := (T.ex₂ (le_refl A) (le_refl A) x).mpr ⟨x, T.res_id _ _ x⟩
  rwa [T.res_id] at this

lemma Z_trans {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (hAB : T.Z A B) (hBC : T.Z B C) : T.Z A C := by
  intro n x
  obtain ⟨y, rfl⟩ := (T.ex₂ h₁ h₂ x).mp (hBC n _)
  rw [hAB n y, map_zero]

lemma Z_left {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (hAC : T.Z A C) (hBC : T.Z B C) : T.Z A B := by
  intro n x
  obtain ⟨y, rfl⟩ := (T.ex₁ (sub_add_cancel n 1) h₁ h₂ x).mp (hAC n _)
  rw [hBC _ y, map_zero]

lemma Z_right {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (hAB : T.Z A B) (hAC : T.Z A C) : T.Z B C := by
  intro n x
  obtain ⟨y, rfl⟩ := (T.ex₃ (rfl : n + 1 = n + 1) h₁ h₂ x).mp (hAB _ _)
  rw [hAC n y, map_zero]

/-- if `h(A, B) = 0`, the restriction from `(A, C)` to `(B, C)` is bijective -/
lemma res_bij {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (hAB : T.Z A B) (n : ℤ) :
    Function.Bijective (T.res h₁ (le_refl C) : T.h n A C →+ T.h n B C) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (T.ex₂ h₁ h₂ x).mp hx
    rw [hAB n y, map_zero]
  · intro x
    exact (T.ex₃ (rfl : n + 1 = n + 1) h₁ h₂ x).mp (hAB _ _)

/-- if `h(B, C) = 0`, the restriction from `(A, B)` to `(A, C)` is bijective -/
lemma res_bij' {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (hBC : T.Z B C) (n : ℤ) :
    Function.Bijective (T.res (le_refl A) h₂ : T.h n A B →+ T.h n A C) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (T.ex₁ (sub_add_cancel n 1) h₁ h₂ x).mp hx
    rw [hBC _ y, map_zero]
  · intro x
    exact (T.ex₂ h₁ h₂ x).mp (hBC _ _)

lemma δ_bij {A B C : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (hAC : T.Z A C) {m n : ℤ} (e : m + 1 = n) :
    Function.Bijective (T.δ e h₁ h₂) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (T.ex₃ e h₁ h₂ x).mp hx
    rw [hAC _ y, map_zero]
  · intro x
    exact (T.ex₁ e h₁ h₂ x).mp (hAC _ _)

/-- excision -/
def Exc : Prop := ∀ (n : ℤ) (A B : L),
  Function.Bijective (T.res le_sup_left inf_le_right : T.h n (A ⊔ B) B →+ T.h n A (A ⊓ B))

variable {T}

lemma Exc.bij (hT : T.Exc) {A B C D : L} (hU : A ⊔ B = C) (hI : A ⊓ B = D) (h₁ : A ≤ C) (h₂ : D ≤ B) (n : ℤ) :
    Function.Bijective (T.res h₁ h₂ : T.h n C B →+ T.h n A D) := by
  subst hU hI; exact hT n A B

lemma Exc.Z_iff (hT : T.Exc) {A B C D : L} (hU : A ⊔ B = C) (hI : A ⊓ B = D) (h : T.Z A D) : T.Z C B := by
  intro n x
  refine (hT.bij hU hI (hU ▸ le_sup_left) (hI ▸ inf_le_right) n).1 ?_
  rw [h n (T.res _ _ x), map_zero]

lemma δ_δ {A B C D : L} (h₁ : B ≤ A) (h₂ : C ≤ B) (h₃ : D ≤ C) {l m n : ℤ} (e : l + 1 = m) (e' : m + 1 = n)
    (x : T.h l C D) : T.δ e' h₁ h₂ (T.δ e h₂ h₃ x) = 0 := by
  have := T.δ_res e' h₁ (h₃.trans h₂) h₁ h₂ le_rfl le_rfl h₃ (T.δ e h₂ h₃ x)
  rw [T.res_id] at this
  rw [this, (T.ex₁ e h₂ h₃ _).mpr ⟨x, rfl⟩, map_zero]

end Basic

/-! ### Attaching cells -/

section Cells

variable {L : Type} [DistribLattice L] [OrderBot L] {T : Th L} (hT : T.Exc) {ι : Type} [DecidableEq ι]
  (c b : ι → L) (W : L)

/-- cells attached to `W` along their boundaries -/
structure Att (S : Finset ι) : Prop where
  bd : ∀ i ∈ S, c i ⊓ W = b i
  disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ⊓ c j ≤ W

variable {c b W}

lemma Att.mono {S S' : Finset ι} (h : Att c b W S) (hS : S' ⊆ S) : Att c b W S' :=
  ⟨fun i hi => h.bd i (hS hi), fun i hi j hj => h.disj i (hS hi) j (hS hj)⟩

lemma Att.inf_eq {S : Finset ι} (h : Att c b W S) {i : ι} (hi : i ∈ S) {S' : Finset ι} (hS : S' ⊆ S)
    (hi' : i ∉ S') : c i ⊓ (W ⊔ S'.sup c) = b i := by
  rw [inf_sup_left, h.bd i hi, sup_eq_left, Finset.sup_inf_distrib_left]
  refine Finset.sup_le fun j hj => ?_
  rw [← h.bd i hi]
  exact le_inf inf_le_left (h.disj i hi j (hS hj) fun e => hi' (e ▸ hj))

lemma Att.b_le {S : Finset ι} (h : Att c b W S) {i : ι} (hi : i ∈ S) : b i ≤ W := h.bd i hi ▸ inf_le_right

lemma Att.b_le_c {S : Finset ι} (h : Att c b W S) {i : ι} (hi : i ∈ S) : b i ≤ c i := h.bd i hi ▸ inf_le_left

lemma c_le {S : Finset ι} {i : ι} (hi : i ∈ S) : c i ≤ W ⊔ S.sup c := (Finset.le_sup hi).trans le_sup_right

include hT in
/-- a class which vanishes on all cells is zero -/
lemma Att.inj : ∀ {S : Finset ι} (h : Att c b W S) {n : ℤ} {U : L} (hU : U = W ⊔ S.sup c) (x : T.h n U W),
    (∀ i (hi : i ∈ S), T.res (hU ▸ c_le hi) (h.b_le hi) x = (0 : T.h n (c i) (b i))) → x = 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro h n U hU x _
    have : U = W := by simpa using hU
    subst this
    exact T.Z_self _ n x
  | insert i S hi ih =>
    intro h n U hU x hx
    have hS : S ⊆ insert i S := Finset.subset_insert _ _
    have hle : W ⊔ S.sup c ≤ U := hU ▸ sup_le_sup_left (Finset.sup_mono hS) _
    have h0 : T.res hle le_rfl x = 0 := by
      refine ih (h.mono hS) rfl _ fun j hj => ?_
      rw [T.res_res]
      exact hx j (hS hj)
    obtain ⟨y, rfl⟩ := (T.ex₂ hle le_sup_left x).mp h0
    have hiS : i ∈ insert i S := Finset.mem_insert_self _ _
    have e1 : c i ⊔ (W ⊔ S.sup c) = U := by rw [hU, Finset.sup_insert]; ac_rfl
    have hb := hT.bij e1 (h.inf_eq hiS hS hi) (hU ▸ c_le hiS) ((h.b_le hiS).trans le_sup_left) n
    have : y = 0 := by
      refine hb.1 ?_
      have := hx i hiS
      rw [T.res_res] at this
      rw [map_zero]; exact this
    rw [this, map_zero]

lemma Att.sup_erase {S : Finset ι} {i : ι} (hi : i ∈ S) :
    c i ⊔ (W ⊔ (S.erase i).sup c) = W ⊔ S.sup c := by
  conv_rhs => rw [← Finset.insert_erase hi, Finset.sup_insert]
  ac_rfl

include hT in
/-- a class on one cell extends by zero -/
lemma Att.ext {S : Finset ι} (h : Att c b W S) {n : ℤ} {U : L} (hU : U = W ⊔ S.sup c) {i : ι} (hi : i ∈ S)
    (y : T.h n (c i) (b i)) : ∃ x : T.h n U W, T.res (hU ▸ c_le hi) (h.b_le hi) x = y ∧
      ∀ j (hj : j ∈ S), j ≠ i → T.res (hU ▸ c_le hj) (h.b_le hj) x = (0 : T.h n (c j) (b j)) := by
  have hb := hT.bij ((Att.sup_erase hi).trans hU.symm) (h.inf_eq hi (Finset.erase_subset _ _)
    (Finset.notMem_erase _ _)) (hU ▸ c_le hi) ((h.b_le hi).trans le_sup_left) n
  obtain ⟨z, rfl⟩ := hb.2 y
  refine ⟨T.res le_rfl le_sup_left z, T.res_res _ _ _ _ _, fun j hj hji => ?_⟩
  have hjc : c j ≤ W ⊔ (S.erase i).sup c := c_le (Finset.mem_erase.mpr ⟨hji, hj⟩)
  rw [T.res_res, ← T.res_res le_rfl (h.b_le_c hj) (hU ▸ c_le hj) hjc, T.Z_self _ n (T.res _ hjc z), map_zero]

include hT in
/-- classes on the cells extend -/
lemma Att.surj {S : Finset ι} (h : Att c b W S) {n : ℤ} {U : L} (hU : U = W ⊔ S.sup c)
    (y : ∀ i, T.h n (c i) (b i)) :
    ∃ x : T.h n U W, ∀ i (hi : i ∈ S), T.res (hU ▸ c_le hi) (h.b_le hi) x = y i := by
  choose f hf hf' using fun i : S => h.ext hT hU i.2 (y i.1)
  refine ⟨∑ i : S, f i, fun i hi => ?_⟩
  rw [map_sum, Finset.sum_eq_single (⟨i, hi⟩ : S)]
  · exact hf ⟨i, hi⟩
  · intro j _ hj
    exact hf' j i hi fun e => hj (Subtype.ext e.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

end Cells

end Th
/-! ### Subcomplexes of a simplex and of a complex -/

section Simp

open OMA.S_mo_277643 Finset

variable {V : Type} [Fintype V] [LinearOrder V]

/-- the subcomplexes, the empty face being allowed -/
abbrev LS (V : Type) [LinearOrder V] : Type := LowerSet (Finset V)

/-- the closed simplex -/
abbrev cl (σ : Finset V) : LS V := LowerSet.Iic σ
/-- the boundary of a simplex -/
abbrev bd (σ : Finset V) : LS V := LowerSet.Iio σ

lemma bd_le (σ : Finset V) : bd σ ≤ cl σ := fun s h => (show s < σ from h).le

lemma cl_mono {σ τ : Finset V} (h : τ ⊆ σ) : cl τ ≤ cl σ := fun _ hs => Finset.Subset.trans hs h

/-- all proper faces but the one opposite to `v` -/
def horn (σ : Finset V) (v : V) : LS V :=
  ⟨{s | s ⊆ σ ∧ ∃ w ∈ σ, w ≠ v ∧ w ∉ s}, fun _ _ hst hs =>
    ⟨Finset.Subset.trans hst hs.1, hs.2.imp fun _ hw => ⟨hw.1, hw.2.1, fun h => hw.2.2 (hst h)⟩⟩⟩

/-- the faces of codimension at least two -/
def cod (σ : Finset V) : LS V :=
  ⟨{s | s ⊆ σ ∧ s.card + 2 ≤ σ.card}, fun _ _ hst hs =>
    ⟨Finset.Subset.trans hst hs.1, le_trans (Nat.add_le_add_right (Finset.card_le_card hst) 2) hs.2⟩⟩

variable (K : SimplicialCx V)

/-- the faces with at most `k` vertices -/
def sk (k : ℤ) : LS V :=
  ⟨{s | s = ∅ ∨ (s ∈ K.faces ∧ (s.card : ℤ) ≤ k)}, by
    rintro s t hst (hs | hs)
    · subst hs; exact Or.inl (Finset.subset_empty.mp hst)
    · rcases t.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨K.down s hs.1 t hst h, le_trans (by exact_mod_cast Finset.card_le_card hst) hs.2⟩⟩

lemma horn_le (σ : Finset V) (v : V) : horn σ v ≤ bd σ := by
  rintro s ⟨h, w, hw, _, hws⟩
  exact lt_of_le_of_ne h fun e => hws (e ▸ hw)

lemma cl_erase_le {σ : Finset V} {v : V} (hv : v ∈ σ) : cl (σ.erase v) ≤ bd σ := by
  intro s hs
  exact lt_of_le_of_lt (show s ≤ σ.erase v from hs) (Finset.erase_ssubset hv)

lemma cl_sup_horn {σ : Finset V} {v : V} (hv : v ∈ σ) : cl (σ.erase v) ⊔ horn σ v = bd σ := by
  refine le_antisymm (sup_le (cl_erase_le hv) (horn_le σ v)) fun s hs => ?_
  have hs : s ⊂ σ := hs
  obtain ⟨w, hw, hws⟩ := Finset.exists_of_ssubset hs
  by_cases h : ∃ w ∈ σ, w ≠ v ∧ w ∉ s
  · exact Or.inr ⟨hs.1, h⟩
  · refine Or.inl ?_
    have : w = v := by by_contra h'; exact h ⟨w, hw, h', hws⟩
    subst this
    exact Finset.subset_erase.mpr ⟨hs.1, hws⟩

lemma cl_inf_horn (σ : Finset V) (v : V) : cl (σ.erase v) ⊓ horn σ v = bd (σ.erase v) := by
  ext s
  constructor
  · rintro ⟨h, _, w, hw, hwv, hws⟩
    have h : s ≤ σ.erase v := h
    exact lt_of_le_of_ne h fun e => hws (e ▸ Finset.mem_erase.mpr ⟨hwv, hw⟩)
  · intro h
    have h : s ⊂ σ.erase v := h
    obtain ⟨w, hw, hws⟩ := Finset.exists_of_ssubset h
    rw [Finset.mem_erase] at hw
    exact ⟨h.1, h.1.trans (Finset.erase_subset _ _), w, hw.2, hw.1, hws⟩

/-- a union of closed simplices -/
def Un (σ : Finset V) : List (Finset V) → LS V
  | [] => cl σ
  | τ :: l => cl τ ⊔ Un σ l

lemma mem_Un (σ : Finset V) (l : List (Finset V)) (s : Finset V) :
    s ∈ Un σ l ↔ s ⊆ σ ∨ ∃ τ ∈ l, s ⊆ τ := by
  induction l with
  | nil => simp [Un]
  | cons τ l ih =>
    have : s ∈ Un σ (τ :: l) ↔ s ⊆ τ ∨ s ∈ Un σ l := Iff.rfl
    rw [this, ih]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

lemma cl_inf_Un (σ τ : Finset V) (l : List (Finset V)) :
    cl τ ⊓ Un σ l = Un (σ ∩ τ) (l.map (· ∩ τ)) := by
  ext s
  have : s ∈ cl τ ⊓ Un σ l ↔ s ⊆ τ ∧ s ∈ Un σ l := Iff.rfl
  rw [SetLike.mem_coe, SetLike.mem_coe, this, mem_Un, mem_Un]
  simp only [List.mem_map, exists_exists_and_eq_and, Finset.subset_inter_iff]
  constructor
  · rintro ⟨h, h' | ⟨a, ha, h'⟩⟩
    · exact Or.inl ⟨h', h⟩
    · exact Or.inr ⟨a, ha, h', h⟩
  · rintro (h | ⟨a, ha, h', h⟩)
    · exact ⟨h.2, Or.inl h.1⟩
    · exact ⟨h, Or.inr ⟨a, ha, h'⟩⟩

variable {K} {T : Th (LS V)} (hT : T.Exc) (hK : ∀ σ ∈ K.faces, ∀ v ∈ σ, T.Z (cl σ) (cl {v}))

include hT hK in
/-- a union of simplices with a common vertex has the cohomology of this vertex -/
lemma cone (v : V) : ∀ (k : ℕ) (l : List (Finset V)) (σ : Finset V), l.length = k → σ ∈ K.faces → v ∈ σ →
    (∀ τ ∈ l, τ ∈ K.faces ∧ v ∈ τ) → T.Z (Un σ l) (cl {v}) := by
  intro k
  induction k with
  | zero =>
    intro l σ hl hσ hv _
    obtain rfl : l = [] := List.length_eq_zero_iff.mp hl
    exact hK σ hσ v hv
  | succ k ih =>
    intro l σ hl hσ hv h
    match l, hl with
    | τ :: l, hl =>
      have hl : l.length = k := by simpa using hl
      have hτ := h τ (List.mem_cons_self ..)
      have h' : ∀ τ ∈ l, τ ∈ K.faces ∧ v ∈ τ := fun a ha => h a (List.mem_cons_of_mem _ ha)
      have i1 := ih l σ hl hσ hv h'
      have hvs : v ∈ σ ∩ τ := Finset.mem_inter.mpr ⟨hv, hτ.2⟩
      have i2 := ih (l.map (· ∩ τ)) (σ ∩ τ) (by simpa using hl)
        (K.down σ hσ _ Finset.inter_subset_left ⟨v, hvs⟩) hvs (by
          intro a ha
          obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
          have ha := ha'
          have hva := Finset.mem_inter.mpr ⟨(h' a ha).2, hτ.2⟩
          exact ⟨K.down a (h' a ha).1 _ Finset.inter_subset_left ⟨v, hva⟩, hva⟩)
      rw [← cl_inf_Un] at i2
      have hsub : ∀ ρ, v ∈ ρ → cl {v} ≤ cl ρ := fun ρ hρ => cl_mono (Finset.singleton_subset_iff.mpr hρ)
      have hU : cl {v} ≤ Un σ l := fun s hs => (mem_Un _ _ _).mpr (Or.inl (hsub σ hv hs))
      have i3 : T.Z (cl τ) (cl τ ⊓ Un σ l) :=
        T.Z_left inf_le_left (le_inf (hsub τ hτ.2) hU) (hK τ hτ.1 v hτ.2) i2
      exact T.Z_trans (B := Un σ l) le_sup_right hU (Th.Exc.Z_iff hT rfl rfl i3) i1

include hT hK in
lemma horn_Z {σ : Finset V} (hσ : σ ∈ K.faces) (h2 : 2 ≤ σ.card) {v : V} (hv : v ∈ σ) :
    T.Z (cl σ) (horn σ v) := by
  have hne : (σ.erase v).toList ≠ [] := by
    rw [Ne, Finset.toList_eq_nil, ← Finset.card_eq_zero, Finset.card_erase_of_mem hv]; omega
  obtain ⟨w, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hmem : ∀ u, u ∈ w :: l ↔ u ≠ v ∧ u ∈ σ := fun u => by
    rw [← hl, Finset.mem_toList, Finset.mem_erase]
  have hf : ∀ u ∈ w :: l, σ.erase u ∈ K.faces ∧ v ∈ σ.erase u := fun u hu => by
    have hvu : v ∈ σ.erase u := Finset.mem_erase.mpr ⟨((hmem u).mp hu).1.symm, hv⟩
    exact ⟨K.down σ hσ _ (Finset.erase_subset _ _) ⟨v, hvu⟩, hvu⟩
  have e : horn σ v = Un (σ.erase w) (l.map σ.erase) := by
    ext s
    have : s ∈ horn σ v ↔ s ⊆ σ ∧ ∃ w ∈ σ, w ≠ v ∧ w ∉ s := Iff.rfl
    rw [SetLike.mem_coe, SetLike.mem_coe, this, mem_Un]
    simp only [List.mem_map, exists_exists_and_eq_and, Finset.subset_erase]
    constructor
    · rintro ⟨h, u, hu, huv, hus⟩
      rcases List.mem_cons.mp ((hmem u).mpr ⟨huv, hu⟩) with rfl | h'
      · exact Or.inl ⟨h, hus⟩
      · exact Or.inr ⟨u, h', h, hus⟩
    · rintro (⟨h, h'⟩ | ⟨u, hu, h, h'⟩)
      · have := (hmem w).mp (List.mem_cons_self ..)
        exact ⟨h, w, this.2, this.1, h'⟩
      · have := (hmem u).mp (List.mem_cons_of_mem _ hu)
        exact ⟨h, u, this.2, this.1, h'⟩
  have i := cone hT hK v _ (l.map σ.erase) (σ.erase w) rfl (hf w (List.mem_cons_self ..)).1
    (hf w (List.mem_cons_self ..)).2 (by
      intro τ hτ
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
      exact hf u (List.mem_cons_of_mem _ hu))
  rw [← e] at i
  refine T.Z_left ((horn_le σ v).trans (bd_le σ)) ?_ (hK σ hσ v hv) i
  intro s hs
  have hs : s ⊆ {v} := hs
  have := (hmem w).mp (List.mem_cons_self ..)
  exact ⟨hs.trans (Finset.singleton_subset_iff.mpr hv), w, this.2, this.1, fun h =>
    this.1 (Finset.mem_singleton.mp (hs h))⟩

/-! ### The connecting maps between a simplex and its faces -/

/-- the connecting map from the face opposite to `v` -/
noncomputable def D {τ σ : Finset V} {v : V} (hv : v ∈ σ) (hτ : τ = σ.erase v) {m n : ℤ} (e : m + 1 = n) :
    T.h m (cl τ) (bd τ) →+ T.h n (cl σ) (bd σ) :=
  (T.δ e (bd_le σ) (horn_le σ v)).comp
    (AddEquiv.ofBijective (T.res (A := cl τ) (B := bd τ) (hτ ▸ cl_erase_le hv)
        (by rw [hτ, ← cl_inf_horn]; exact inf_le_right))
      (Th.Exc.bij hT (by rw [hτ]; exact cl_sup_horn hv) (by rw [hτ]; exact cl_inf_horn σ v) _ _ m)).symm.toAddMonoidHom

lemma D_res {τ σ : Finset V} {v : V} (hv : v ∈ σ) (hτ : τ = σ.erase v) {m n : ℤ} (e : m + 1 = n)
    (h₁ : cl τ ≤ bd σ) (h₂ : bd τ ≤ horn σ v) (y : T.h m (bd σ) (horn σ v)) :
    D hT hv hτ e (T.res h₁ h₂ y) = T.δ e (bd_le σ) (horn_le σ v) y := by
  unfold D
  rw [AddMonoidHom.comp_apply]
  congr 1
  exact (AddEquiv.ofBijective _ _).symm_apply_apply y

include hK in
lemma D_bij {τ σ : Finset V} (hσ : σ ∈ K.faces) (h2 : 2 ≤ σ.card) {v : V} (hv : v ∈ σ) (hτ : τ = σ.erase v)
    {m n : ℤ} (e : m + 1 = n) : Function.Bijective (D hT hv hτ e) :=
  (T.δ_bij (bd_le σ) (horn_le σ v) (horn_Z hT hK hσ h2 hv) e).comp (AddEquiv.bijective _)

lemma cod_le (σ : Finset V) : cod σ ≤ bd σ := by
  rintro s ⟨h, h'⟩
  exact lt_of_le_of_ne h fun e => by rw [e] at h'; omega

lemma cod_le_horn (σ : Finset V) (v : V) : cod σ ≤ horn σ v := by
  rintro s ⟨h, h'⟩
  refine ⟨h, ?_⟩
  by_contra hc
  push Not at hc
  have : σ.erase v ⊆ s := fun w hw => hc w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
  have := Finset.card_le_card this
  have := Finset.pred_card_le_card_erase (s := σ) (a := v)
  omega

lemma bd_erase_le {σ : Finset V} {v : V} (hv : v ∈ σ) : bd (σ.erase v) ≤ cod σ := by
  intro s hs
  have hs : s ⊂ σ.erase v := hs
  refine ⟨hs.1.trans (Finset.erase_subset _ _), ?_⟩
  have := Finset.card_lt_card hs
  rw [Finset.card_erase_of_mem hv] at this
  omega

/-- the facets are attached to the faces of codimension two -/
lemma att_facets (σ : Finset V) : Th.Att (fun v => cl (σ.erase v)) (fun v => bd (σ.erase v)) (cod σ) σ where
  bd v hv := by
    refine le_antisymm ?_ (le_inf (bd_le _) (bd_erase_le hv))
    rintro s ⟨h, _, h'⟩
    have h : s ≤ σ.erase v := h
    refine lt_of_le_of_ne h fun e => ?_
    rw [e, Finset.card_erase_of_mem hv] at h'
    omega
  disj v hv w hw hvw := by
    rintro s ⟨h, h'⟩
    have h : s ⊆ σ.erase v := h
    have h' : s ⊆ σ.erase w := h'
    have : s ⊆ (σ.erase v).erase w := fun x hx =>
      Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (h' hx), h hx⟩
    have := Finset.card_le_card this
    have hw' : w ∈ σ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hw⟩
    rw [Finset.card_erase_of_mem hw', Finset.card_erase_of_mem hv] at this
    have h3 : 0 < (σ.erase v).card := Finset.card_pos.mpr ⟨w, hw'⟩
    rw [Finset.card_erase_of_mem hv] at h3
    exact ⟨h.trans (Finset.erase_subset _ _), by omega⟩

lemma bd_eq (σ : Finset V) : bd σ = cod σ ⊔ σ.sup fun v => cl (σ.erase v) := by
  refine le_antisymm (fun s hs => ?_) (sup_le (cod_le σ) (Finset.sup_le fun v hv => cl_erase_le hv))
  have hs : s ⊂ σ := hs
  obtain ⟨w, hw, hws⟩ := Finset.exists_of_ssubset hs
  exact (Th.c_le (c := fun v => cl (σ.erase v)) hw) (show s ⊆ σ.erase w from Finset.subset_erase.mpr ⟨hs.1, hws⟩)

/-- The connecting map of a simplex is the sum of the connecting maps of its facets. -/
lemma δ_eq (σ : Finset V) {m n : ℤ} (e : m + 1 = n) (z : T.h m (bd σ) (cod σ)) :
    T.δ e (bd_le σ) (cod_le σ) z =
      ∑ v : σ, D hT v.2 rfl e (T.res (cl_erase_le v.2) (bd_erase_le v.2) z) := by
  have hle : ∀ v : σ, bd (σ.erase v.1) ≤ horn σ v.1 := fun v => (bd_erase_le v.2).trans (cod_le_horn σ v)
  have hs : ∀ v : σ, ∃ y : T.h m (bd σ) (horn σ v), T.res (cl_erase_le v.2) (hle v) y =
      T.res (cl_erase_le v.2) (bd_erase_le v.2) z := fun v =>
    (Th.Exc.bij hT (cl_sup_horn v.2) (cl_inf_horn σ v.1) (cl_erase_le v.2) (hle v) m).2 _
  choose y hy using hs
  have h0 : z - ∑ v : σ, T.res le_rfl (cod_le_horn σ v) (y v) = 0 := by
    refine (att_facets σ).inj hT (bd_eq σ) _ fun i hi => ?_
    rw [map_sub, map_sum, Finset.sum_eq_single (⟨i, hi⟩ : σ)]
    · rw [T.res_res, sub_eq_zero]
      exact (hy ⟨i, hi⟩).symm
    · intro j _ hj
      have hc : cl (σ.erase i) ≤ horn σ j := by
        intro s hs
        have hs : s ⊆ σ.erase i := hs
        exact ⟨hs.trans (Finset.erase_subset _ _), i, hi, fun e => hj (Subtype.ext e.symm), fun h =>
          Finset.notMem_erase i σ (hs h)⟩
      rw [T.res_res, ← T.res_res le_rfl (bd_le _) (cl_erase_le hi) hc, T.Z_self _ m (T.res _ hc _), map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [sub_eq_zero] at h0
  conv_lhs => rw [h0, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← hy v, D_res]
  have := T.δ_res e (bd_le σ) (cod_le σ) (bd_le σ) (horn_le σ v) le_rfl le_rfl (cod_le_horn σ v) (y v)
  rw [T.res_id] at this
  exact this.symm

/-! ### The skeleta -/

variable (K) in
/-- the faces with `k` vertices -/
noncomputable def lev (k : ℤ) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun σ => σ ∈ K.faces ∧ (σ.card : ℤ) = k

lemma mem_lev {k : ℤ} {σ : Finset V} : σ ∈ lev K k ↔ σ ∈ K.faces ∧ (σ.card : ℤ) = k := by
  simp [lev]

lemma sk_mono {k l : ℤ} (h : k ≤ l) : sk K k ≤ sk K l := by
  rintro s (hs | hs)
  · exact Or.inl hs
  · exact Or.inr ⟨hs.1, hs.2.trans h⟩

lemma cl_le_sk {σ : Finset V} (hσ : σ ∈ K.faces) {k : ℤ} (h : (σ.card : ℤ) ≤ k) : cl σ ≤ sk K k := by
  intro s hs
  exact (sk K k).lower (show s ≤ σ from hs) (Or.inr ⟨hσ, h⟩)

lemma bd_le_sk {σ : Finset V} (hσ : σ ∈ K.faces) {k : ℤ} (h : (σ.card : ℤ) ≤ k + 1) : bd σ ≤ sk K k := by
  intro s hs
  have hs : s ⊂ σ := hs
  rcases s.eq_empty_or_nonempty with h' | h'
  · exact Or.inl h'
  · have := Finset.card_lt_card hs
    exact Or.inr ⟨K.down σ hσ s hs.1 h', by omega⟩

lemma cod_le_sk {σ : Finset V} (hσ : σ ∈ K.faces) {k : ℤ} (h : (σ.card : ℤ) ≤ k + 2) : cod σ ≤ sk K k := by
  rintro s ⟨hs, hs'⟩
  rcases s.eq_empty_or_nonempty with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨K.down σ hσ s hs h', by omega⟩

lemma att_sk (k : ℤ) : Th.Att cl bd (sk K k) (lev K (k + 1)) where
  bd σ hσ := by
    rw [mem_lev] at hσ
    refine le_antisymm ?_ (le_inf (bd_le _) (bd_le_sk hσ.1 hσ.2.le))
    rintro s ⟨h, h'⟩
    have h : s ≤ σ := h
    refine lt_of_le_of_ne h fun e => ?_
    rcases h' with h' | h'
    · exact (K.nonempty σ hσ.1).ne_empty (e ▸ h')
    · have := h'.2; rw [e] at this; omega
  disj σ hσ τ hτ hne := by
    rw [mem_lev] at hσ hτ
    rintro s ⟨h, h'⟩
    have h : s ⊆ σ := h
    have h' : s ⊆ τ := h'
    rcases s.eq_empty_or_nonempty with h0 | h0
    · exact Or.inl h0
    · refine Or.inr ⟨K.down σ hσ.1 s h h0, ?_⟩
      have : s ⊂ σ := lt_of_le_of_ne h fun e => hne (by
        subst e
        refine Finset.eq_of_subset_of_card_le h' ?_
        have := hσ.2.trans hτ.2.symm
        omega)
      have := Finset.card_lt_card this
      omega

lemma sk_eq (k : ℤ) : sk K (k + 1) = sk K k ⊔ (lev K (k + 1)).sup cl := by
  refine le_antisymm (fun s hs => ?_) (sup_le (sk_mono (by omega)) (Finset.sup_le fun σ hσ => ?_))
  · rcases hs with hs | hs
    · exact Or.inl (Or.inl hs)
    · by_cases h : (s.card : ℤ) ≤ k
      · exact Or.inl (Or.inr ⟨hs.1, h⟩)
      · exact (Th.c_le (c := cl) (mem_lev.mpr ⟨hs.1, by omega⟩)) (Finset.Subset.refl s)
  · rw [mem_lev] at hσ
    exact cl_le_sk hσ.1 hσ.2.le

/-- The connecting map between the skeleta, on a simplex. -/
lemma δ_sk {k : ℤ} {σ : Finset V} (hσ : σ ∈ K.faces) (hk : (σ.card : ℤ) = k + 1 + 1) {m n : ℤ} (e : m + 1 = n)
    (x : T.h m (sk K (k + 1)) (sk K k)) (h₁ : cl σ ≤ sk K (k + 1 + 1)) (h₂ : bd σ ≤ sk K (k + 1))
    (h₃ : ∀ v : σ, cl (σ.erase v) ≤ sk K (k + 1)) (h₄ : ∀ v : σ, bd (σ.erase v) ≤ sk K k) :
    T.res h₁ h₂ (T.δ e (sk_mono (by omega)) (sk_mono (by omega)) x) =
      ∑ v : σ, D hT v.2 rfl e (T.res (h₃ v) (h₄ v) x) := by
  rw [T.δ_res e (bd_le σ) (cod_le σ) _ _ h₁ h₂ (cod_le_sk hσ (by omega)) x, δ_eq hT]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [T.res_res]

/-- The connecting maps along the two chains between a simplex and a face of codimension two are opposite. -/
lemma D_anti {σ ρ : Finset V} (hσ : σ ∈ K.faces) {v w : V} (hv : v ∈ σ) (hw : w ∈ σ) (hvw : v ≠ w)
    (hρ : ρ = (σ.erase v).erase w) (hρ' : ρ = (σ.erase w).erase v) (h0 : ρ.Nonempty)
    {l m n : ℤ} (e : l + 1 = m) (e' : m + 1 = n) (y : T.h l (cl ρ) (bd ρ)) :
    D hT hv rfl e' (D hT (Finset.mem_erase.mpr ⟨hvw.symm, hw⟩) hρ e y) +
      D hT hw rfl e' (D hT (Finset.mem_erase.mpr ⟨hvw, hv⟩) hρ' e y) = 0 := by
  have hcv : ∀ u ∈ σ, (σ.erase u).card + 1 = σ.card := fun u hu => Finset.card_erase_add_one hu
  have hwv : w ∈ σ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hw⟩
  have hvw' : v ∈ σ.erase w := Finset.mem_erase.mpr ⟨hvw, hv⟩
  have hcρ : ρ.card + 1 = (σ.erase v).card := by rw [hρ]; exact Finset.card_erase_add_one hwv
  have c1 := hcv v hv
  have hρσ : ρ ⊆ σ := by rw [hρ]; exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hρK : ρ ∈ K.faces := K.down σ hσ ρ hρσ h0
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (ρ.card : ℤ) = k + 1 := ⟨ρ.card - 1, by omega⟩
  have hρl : ρ ∈ lev K (k + 1) := mem_lev.mpr ⟨hρK, hk⟩
  obtain ⟨x, hx, hx'⟩ := (att_sk (K := K) k).ext hT (n := l) (sk_eq k) hρl y
  have hfK : ∀ u ∈ σ, σ.erase u ∈ K.faces := fun u hu => by
    refine K.down σ hσ _ (Finset.erase_subset _ _) (Finset.card_pos.mp ?_)
    have := hcv u hu
    have := Finset.card_pos.mpr h0
    omega
  have hffK : ∀ u ∈ σ, ∀ u' ∈ σ.erase u, (σ.erase u).erase u' ∈ lev K (k + 1) := fun u hu u' hu' => by
    have a := hcv u hu
    have b := Finset.card_erase_add_one hu'
    have c := Finset.card_pos.mpr h0
    exact mem_lev.mpr ⟨K.down σ hσ _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (Finset.card_pos.mp (by omega)), by omega⟩
  have hdd := congrArg (T.res (cl_le_sk hσ (by omega)) (bd_le_sk hσ (by omega)))
    (T.δ_δ (sk_mono (by omega) : sk K (k + 1 + 1) ≤ sk K (k + 1 + 1 + 1)) (sk_mono (by omega) : sk K (k + 1) ≤ _)
      (sk_mono (by omega) : sk K k ≤ _) e e' x)
  have hin : ∀ u (hu : u ∈ σ), T.res (cl_le_sk (hfK u hu) (by have := hcv u hu; omega))
      (bd_le_sk (hfK u hu) (by have := hcv u hu; omega))
      (T.δ e (sk_mono (by omega) : sk K (k + 1) ≤ sk K (k + 1 + 1)) (sk_mono (by omega) : sk K k ≤ _) x) =
      ∑ v' : (σ.erase u : Finset V), D hT v'.2 rfl e (T.res
        (cl_le_sk (mem_lev.mp (hffK u hu v' v'.2)).1 (mem_lev.mp (hffK u hu v' v'.2)).2.le)
        (bd_le_sk (mem_lev.mp (hffK u hu v' v'.2)).1 (mem_lev.mp (hffK u hu v' v'.2)).2.le) x) := by
    intro u hu
    exact δ_sk hT (hfK u hu) (by have := hcv u hu; omega) e x _ _ _ _
  rw [map_zero, δ_sk hT hσ (by omega) e' _ _ _
    (fun u => cl_le_sk (hfK u u.2) (by have := hcv u u.2; omega))
    (fun u => bd_le_sk (hfK u u.2) (by have := hcv u u.2; omega))] at hdd
  have hone : ∀ a (ha : a ∈ σ) b (hb : b ∈ σ.erase a) (hr : ρ = (σ.erase a).erase b),
      T.res (cl_le_sk (hfK a ha) (by have := hcv a ha; omega))
      (bd_le_sk (hfK a ha) (by have := hcv a ha; omega))
      (T.δ e (sk_mono (by omega) : sk K (k + 1) ≤ sk K (k + 1 + 1)) (sk_mono (by omega) : sk K k ≤ _) x) =
      D hT hb hr e y := by
    intro a ha b hb hr
    rw [hin a ha, Finset.sum_eq_single (⟨b, hb⟩ : (σ.erase a : Finset V))]
    · subst hr
      rw [← hx]
    · intro j _ hj
      rw [hx' _ (hffK a ha j j.2) ?_, map_zero]
      rw [hr]
      intro h
      have : j.1 ∈ (σ.erase a).erase b := Finset.mem_erase.mpr ⟨fun e => hj (Subtype.ext e), j.2⟩
      rw [← h] at this
      exact Finset.notMem_erase _ _ this
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_add (⟨v, hv⟩ : σ) ⟨w, hw⟩ (fun h => hvw (congrArg Subtype.val h))] at hdd
  · rw [hone v hv w hwv hρ, hone w hw v hvw' hρ'] at hdd
    exact hdd
  · rintro ⟨u, hu⟩ _ ⟨h1, h2⟩
    rw [hin u hu, Finset.sum_eq_zero, map_zero]
    intro j _
    rw [hx' _ (hffK u hu j j.2) ?_, map_zero]
    intro h
    have hu1 : u ≠ v := fun e => h1 (Subtype.ext e)
    have hu2 : u ≠ w := fun e => h2 (Subtype.ext e)
    have : u ∈ ρ := by rw [hρ]; exact Finset.mem_erase.mpr ⟨hu2, Finset.mem_erase.mpr ⟨hu1, hu⟩⟩
    rw [← h] at this
    exact Finset.notMem_erase u σ (Finset.mem_of_mem_erase this)
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

end Simp
/-! ### The cells of the skeleta -/

section Cochain

open OMA.S_mo_277643 Finset

variable {V : Type} [Fintype V] [LinearOrder V] {K : SimplicialCx V} {T : Th (LS V)} (hT : T.Exc)
  (hK : ∀ σ ∈ K.faces, ∀ v ∈ σ, T.Z (cl σ) (cl {v}))

variable (T) in
/-- change of degree -/
def cst {m n : ℤ} (e : m = n) {A B : LS V} : T.h m A B →+ T.h n A B := e ▸ AddMonoidHom.id _

lemma cst_rfl {m : ℤ} (e : m = m) {A B : LS V} (x : T.h m A B) : cst T e x = x := rfl

lemma cst_bij {m n : ℤ} (e : m = n) {A B : LS V} : Function.Bijective (cst T e : T.h m A B →+ T.h n A B) := by
  subst e; exact Function.bijective_id

/-- the suspension from the cohomology of a simplex to the cohomology relative to the boundary -/
noncomputable def S : (p : ℕ) → (σ : Finset V) → {q n : ℤ} → (e : q + p = n) →
    T.h q (cl σ) (cl ∅) →+ T.h n (cl σ) (bd σ)
  | 0, σ, _, _, e => by
      classical exact if h : bd σ ≤ cl ∅ then (cst T (by simpa using e)).comp (T.res le_rfl h) else 0
  | p + 1, σ, _, _, e => if h : σ.Nonempty then
      (D hT (σ.min'_mem h) rfl (by push_cast at e; omega)).comp
        ((S p (σ.erase (σ.min' h)) rfl).comp (T.res (cl_mono (Finset.erase_subset _ _)) le_rfl)) else 0

lemma bd_le_empty {σ : Finset V} (h : σ.card = 1) : bd σ ≤ cl ∅ := by
  intro s hs
  have hs : s ⊂ σ := hs
  have := Finset.card_lt_card hs
  have : s = ∅ := Finset.card_eq_zero.mp (by omega)
  subst this
  exact Finset.Subset.refl _

lemma empty_le {σ : Finset V} (h : σ.Nonempty) : cl ∅ ≤ bd σ := by
  intro s hs
  have hs : s ⊆ ∅ := hs
  rw [Finset.subset_empty] at hs
  subst hs
  exact Finset.empty_ssubset.mpr h

lemma S_zero {σ : Finset V} (h : σ.card = 1) {q : ℤ} (e : q + (0 : ℕ) = q) (y : T.h q (cl σ) (cl ∅)) :
    S hT 0 σ e y = T.res le_rfl (bd_le_empty h) y := by
  simp only [S, dif_pos (bd_le_empty h)]
  rfl

lemma S_succ {p : ℕ} {σ : Finset V} (h : σ.Nonempty) {q m n : ℤ} (e : q + (p + 1 : ℕ) = n) (e₁ : q + p = m)
    (e₂ : m + 1 = n) (y : T.h q (cl σ) (cl ∅)) :
    S hT (p + 1) σ e y = D hT (σ.min'_mem h) rfl e₂ (S hT p (σ.erase (σ.min' h)) e₁
      (T.res (cl_mono (Finset.erase_subset _ _)) le_rfl y)) := by
  subst e₁
  simp only [S, dif_pos h]
  rfl

include hK in
lemma Z_face {σ τ : Finset V} (hσ : σ ∈ K.faces) (h : τ ⊆ σ) (h0 : τ.Nonempty) : T.Z (cl σ) (cl τ) := by
  obtain ⟨v, hv⟩ := h0
  exact T.Z_left (cl_mono h) (cl_mono (Finset.singleton_subset_iff.mpr hv)) (hK σ hσ v (h hv))
    (hK τ (K.down σ hσ τ h ⟨v, hv⟩) v hv)

include hK in
lemma face_bij {σ τ : Finset V} (hσ : σ ∈ K.faces) (h : τ ⊆ σ) (h0 : τ.Nonempty) (q : ℤ) :
    Function.Bijective (T.res (cl_mono h) (le_refl (cl ∅)) : T.h q (cl σ) (cl ∅) →+ T.h q (cl τ) (cl ∅)) :=
  T.res_bij (cl_mono h) (cl_mono (Finset.empty_subset _)) (Z_face hK hσ h h0) q

include hK in
lemma S_bij : ∀ (p : ℕ) (σ : Finset V), σ ∈ K.faces → σ.card = p + 1 → ∀ {q n : ℤ} (e : q + p = n),
    Function.Bijective (S hT p σ e) := by
  intro p
  induction p with
  | zero =>
    intro σ hσ hc q n e
    obtain rfl : q = n := by simpa using e
    have : (S hT 0 σ e : T.h q (cl σ) (cl ∅) →+ _) = T.res le_rfl (bd_le_empty hc) :=
      AddMonoidHom.ext fun y => S_zero hT hc e y
    rw [this]
    have h2 := empty_le (K.nonempty σ hσ)
    refine Function.bijective_iff_has_inverse.mpr ⟨T.res le_rfl h2, fun y => ?_, fun y => ?_⟩
    · rw [T.res_res, T.res_id]
    · rw [T.res_res, T.res_id]
  | succ p ih =>
    intro σ hσ hc q n e
    have hne := K.nonempty σ hσ
    have hm := σ.min'_mem hne
    have hc' : (σ.erase (σ.min' hne)).card = p + 1 := by rw [Finset.card_erase_of_mem hm, hc]; rfl
    have hne' : (σ.erase (σ.min' hne)).Nonempty := Finset.card_pos.mp (by omega)
    have h1 : (S hT (p + 1) σ e : T.h q (cl σ) (cl ∅) → _) =
        D hT hm rfl (by push_cast at e; omega : (q + p) + 1 = n) ∘ S hT p (σ.erase (σ.min' hne)) rfl ∘
          T.res (cl_mono (Finset.erase_subset _ _)) le_rfl :=
      funext fun y => S_succ hT hne e rfl _ y
    rw [h1]
    exact (D_bij hT hK hσ (by omega) hm rfl _).comp ((ih _ (K.down σ hσ _ (Finset.erase_subset _ _) hne') hc' rfl).comp
      (face_bij hK hσ (Finset.erase_subset _ _) hne' q))

/-- The suspensions of a simplex along its facets agree up to the incidence numbers. -/
lemma S_sign : ∀ (p : ℕ) (σ : Finset V), σ ∈ K.faces → σ.card = p + 2 → ∀ v (hv : v ∈ σ) {q m n : ℤ}
    (e : q + p = m) (e₂ : m + 1 = n) (e₃ : q + (p + 1 : ℕ) = n) (y : T.h q (cl σ) (cl ∅)),
    D hT hv rfl e₂ (S hT p (σ.erase v) e (T.res (cl_mono (Finset.erase_subset _ _)) le_rfl y)) =
      (-1 : ℤ) ^ (σ.filter fun w => w < v).card • S hT (p + 1) σ e₃ y := by
  intro p
  induction p with
  | zero =>
    intro σ hσ hc v hv q m n e e₂ e₃ y
    have hne := K.nonempty σ hσ
    have hm := σ.min'_mem hne
    rw [S_succ hT hne e₃ e e₂]
    by_cases hvm : v = σ.min' hne
    · subst hvm
      have : (σ.filter fun w => w < σ.min' hne) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun w hw => not_lt.mpr (σ.min'_le w hw)
      rw [this, Finset.card_empty, pow_zero, one_smul]
    · have hlt : σ.min' hne < v := lt_of_le_of_ne (σ.min'_le v hv) (Ne.symm hvm)
      have hel : ∀ u ∈ σ, u = σ.min' hne ∨ u = v := by
        intro u hu
        by_contra h
        push Not at h
        have : ({σ.min' hne, v, u} : Finset V) ⊆ σ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have := Finset.card_le_card this
        rw [Finset.card_eq_three.mpr ⟨_, _, _, Ne.symm hvm, h.1.symm, h.2.symm, rfl⟩] at this
        omega
      have hfl : (σ.filter fun w => w < v) = {σ.min' hne} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, huv⟩
          exact (hel u hu).resolve_right huv.ne
        · rintro rfl; exact ⟨hm, hlt⟩
      rw [hfl, Finset.card_singleton, pow_one, neg_smul, one_smul, eq_neg_iff_add_eq_zero]
      obtain rfl : q = m := by simpa using e
      have hco : cod σ ≤ cl ∅ := by
        rintro s ⟨_, hs⟩
        have : s = ∅ := Finset.card_eq_zero.mp (by omega)
        subst this; exact Finset.Subset.refl _
      have hz : T.δ e₂ (bd_le σ) (cod_le σ) (T.res (bd_le σ) hco y) = 0 :=
        (T.ex₃ e₂ (bd_le σ) (cod_le σ) _).mpr ⟨T.res le_rfl hco y, T.res_res _ _ _ _ _⟩
      have hc1 : ∀ u ∈ σ, (σ.erase u).card = 1 := fun u hu => by rw [Finset.card_erase_of_mem hu, hc]
      rw [δ_eq hT, Finset.sum_eq_add (⟨v, hv⟩ : σ) ⟨σ.min' hne, hm⟩ (fun h => hvm (congrArg Subtype.val h))] at hz
      · rw [S_zero hT (hc1 v hv), S_zero hT (hc1 _ hm), T.res_res, T.res_res]
        rw [T.res_res, T.res_res] at hz
        exact hz
      · rintro ⟨u, hu⟩ _ ⟨h1, h2⟩
        rcases hel u hu with h | h
        · exact absurd (Subtype.ext h) h2
        · exact absurd (Subtype.ext h) h1
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ p ih =>
    intro σ hσ hc v hv q m n e e₂ e₃ y
    have hne := K.nonempty σ hσ
    have hm := σ.min'_mem hne
    rw [S_succ hT hne e₃ e e₂]
    by_cases hvm : v = σ.min' hne
    · subst hvm
      have : (σ.filter fun w => w < σ.min' hne) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun w hw => not_lt.mpr (σ.min'_le w hw)
      rw [this, Finset.card_empty, pow_zero, one_smul]
    · have hlt : σ.min' hne < v := lt_of_le_of_ne (σ.min'_le v hv) (Ne.symm hvm)
      have hcv : (σ.erase v).card = p + 2 := by rw [Finset.card_erase_of_mem hv, hc]; rfl
      have hcm : (σ.erase (σ.min' hne)).card = p + 2 := by rw [Finset.card_erase_of_mem hm, hc]; rfl
      have hnv : (σ.erase v).Nonempty := Finset.card_pos.mp (by omega)
      have hnm : (σ.erase (σ.min' hne)).Nonempty := Finset.card_pos.mp (by omega)
      have hmv : σ.min' hne ∈ σ.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvm, hm⟩
      have hvm' : v ∈ σ.erase (σ.min' hne) := Finset.mem_erase.mpr ⟨hvm, hv⟩
      have hmin : (σ.erase v).min' hnv = σ.min' hne :=
        le_antisymm (Finset.min'_le _ _ hmv) (Finset.le_min' _ _ _ fun w hw =>
          σ.min'_le w (Finset.mem_of_mem_erase hw))
      have hfl : (σ.filter fun w => w < v).card = ((σ.erase (σ.min' hne)).filter fun w => w < v).card + 1 := by
        rw [Finset.filter_erase, Finset.card_erase_add_one]
        exact Finset.mem_filter.mpr ⟨hm, hlt⟩
      have hmK := K.down σ hσ _ (Finset.erase_subset (σ.min' hne) _) hnm
      have hl : (q + p) + 1 = m := by push_cast at e; omega
      have e1 := ih _ hmK hcm v hvm' (rfl : q + (p : ℤ) = q + p) hl e
        (T.res (cl_mono (Finset.erase_subset _ _)) le_rfl y)
      have hrr : ((σ.erase v).erase (σ.min' hne)) = (σ.erase (σ.min' hne)).erase v := Finset.erase_right_comm
      have hn0 : ((σ.erase (σ.min' hne)).erase v).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvm', hcm]; omega)
      have e2 := D_anti hT hσ hv hm hvm hrr.symm rfl hn0 hl e₂
        (S hT p _ rfl (T.res (cl_mono (Finset.erase_subset _ _)) le_rfl
          (T.res (cl_mono (Finset.erase_subset (σ.min' hne) σ)) le_rfl y)))
      rw [e1, map_zsmul] at e2
      rw [hfl, pow_succ, mul_neg, mul_one, neg_smul, eq_neg_iff_add_eq_zero, ← e2]
      congr 1
      rw [S_succ hT hnv e rfl hl]
      congr 1
      have gen : ∀ (w : V) (hw : w = σ.min' hne) (hwv : w ∈ σ.erase v) (ρ : Finset V)
          (hρ : ρ = (σ.erase v).erase w) (h1 : cl ((σ.erase v).erase w) ≤ cl (σ.erase v)) (h2 : cl (σ.erase v) ≤ cl σ)
          (h3 : cl ρ ≤ cl (σ.erase (σ.min' hne))) (h4 : cl (σ.erase (σ.min' hne)) ≤ cl σ),
          D hT hwv rfl hl (S hT p ((σ.erase v).erase w) rfl (T.res h1 le_rfl (T.res h2 le_rfl y))) =
          D hT hwv hρ hl (S hT p ρ rfl (T.res h3 le_rfl (T.res h4 le_rfl y))) := by
        intro w hw hwv ρ hρ h1 h2 h3 h4
        subst hρ
        rw [T.res_res, T.res_res]
      subst_vars
      have hgen := gen _ hmin (Finset.min'_mem _ _) ((σ.erase (σ.min' hne)).erase v) (by rw [hmin, hrr])
        (cl_mono (Finset.erase_subset _ _)) (cl_mono (Finset.erase_subset _ _))
        (cl_mono (Finset.erase_subset _ _)) (cl_mono (Finset.erase_subset _ _))
      rw [hgen]
      congr 1
      congr 1

end Cochain
/-! ### Cochains with local coefficients -/

section Coeff

open OMA.S_mo_277643 Finset

variable {V : Type} [Fintype V] [LinearOrder V] {K : SimplicialCx V} {T : Th (LS V)} (hT : T.Exc)
  (hK : ∀ σ ∈ K.faces, ∀ v ∈ σ, T.Z (cl σ) (cl {v}))

lemma S_idx {p p' : ℕ} (h : p = p') (σ : Finset V) {q n : ℤ} (e : q + p = n) (e' : q + p' = n)
    (y : T.h q (cl σ) (cl ∅)) : S hT p σ e y = S hT p' σ e' y := by subst h; rfl

lemma simp_deg {k q n : ℤ} (e : q + k = n) (σ : Simplex K k) : q + ((σ.1.card - 1 : ℕ) : ℤ) = n := by
  have := σ.2.2
  have := Finset.card_pos.mpr (K.nonempty _ σ.2.1)
  omega

lemma simp_card {k : ℤ} (σ : Simplex K k) : σ.1.card = (σ.1.card - 1) + 1 := by
  have := Finset.card_pos.mpr (K.nonempty _ σ.2.1)
  omega

lemma simp_lev {k : ℤ} (σ : Simplex K k) : σ.1 ∈ lev K (k + 1) := mem_lev.mpr σ.2

/-- the suspension of a simplex, as an isomorphism -/
noncomputable def SE {k q n : ℤ} (e : q + k = n) (σ : Simplex K k) :
    T.h q (cl σ.1) (cl ∅) ≃+ T.h n (cl σ.1) (bd σ.1) :=
  AddEquiv.ofBijective (S hT (σ.1.card - 1) σ.1 (simp_deg e σ)) (S_bij hT hK _ _ σ.2.1 (simp_card σ) _)

lemma SE_apply {k q n : ℤ} (e : q + k = n) (σ : Simplex K k) (y : T.h q (cl σ.1) (cl ∅)) :
    SE hT hK e σ y = S hT (σ.1.card - 1) σ.1 (simp_deg e σ) y := rfl

/-- the relative cohomology of consecutive skeleta as cochains -/
noncomputable def Phi {k q n : ℤ} (e : q + k = n) :
    T.h n (sk K (k + 1)) (sk K k) →+ ∀ σ : Simplex K k, T.h q (cl σ.1) (cl ∅) where
  toFun x σ := (SE hT hK e σ).symm (T.res (cl_le_sk σ.2.1 σ.2.2.le) (bd_le_sk σ.2.1 σ.2.2.le) x)
  map_zero' := by funext σ; rw [map_zero, map_zero]; rfl
  map_add' x y := by funext σ; rw [map_add, map_add]; rfl

lemma Phi_spec {k q n : ℤ} (e : q + k = n) (x : T.h n (sk K (k + 1)) (sk K k)) (σ : Simplex K k) :
    SE hT hK e σ (Phi hT hK e x σ) = T.res (cl_le_sk σ.2.1 σ.2.2.le) (bd_le_sk σ.2.1 σ.2.2.le) x :=
  (SE hT hK e σ).apply_symm_apply _

lemma Phi_bij {k q n : ℤ} (e : q + k = n) : Function.Bijective (Phi hT hK e : T.h n (sk K (k + 1)) (sk K k) →+ _) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine (att_sk (K := K) k).inj hT (sk_eq k) x fun σ hσ => ?_
    have := Phi_spec hT hK e x ⟨σ, mem_lev.mp hσ⟩
    rw [hx] at this
    rw [← this]
    exact map_zero _
  · intro y
    classical
    obtain ⟨x, hx⟩ := (att_sk (K := K) k).surj hT (n := n) (sk_eq k)
      (fun σ => if h : σ ∈ lev K (k + 1) then SE hT hK e ⟨σ, mem_lev.mp h⟩ (y ⟨σ, mem_lev.mp h⟩) else 0)
    refine ⟨x, funext fun σ => (SE hT hK e σ).injective ?_⟩
    rw [Phi_spec, hx σ.1 (simp_lev σ), dif_pos (simp_lev σ)]
    rfl

lemma incidence_erase {σ : Finset V} {v : V} (hv : v ∈ σ) :
    incidence (σ.erase v) σ = (-1) ^ (σ.filter fun w => w < v).card := by
  have : σ \ σ.erase v = {v} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and, not_not]
    constructor
    · rintro ⟨h, h'⟩; by_contra hc; exact h' hc h
    · rintro rfl; exact ⟨hv, fun h => absurd rfl h⟩
  rw [incidence, this, Finset.prod_singleton]

open scoped Classical in
/-- The connecting maps of the skeleta are the simplicial coboundary with local coefficients. -/
lemma Phi_δ {k q m n : ℤ} (e : q + k = m) (e₂ : m + 1 = n) (e₃ : q + (k + 1) = n)
    (x : T.h m (sk K (k + 1)) (sk K k))
    (tr : ∀ {σ τ : Finset V}, τ ⊆ σ → T.h q (cl τ) (cl ∅) →+ T.h q (cl σ) (cl ∅))
    (htr : ∀ {σ τ : Finset V} (h : τ ⊆ σ), σ ∈ K.faces → τ ∈ K.faces → ∀ y, T.res (cl_mono h) le_rfl (tr h y) = y)
    (σ : Simplex K (k + 1)) :
    Phi hT hK e₃ (T.δ e₂ (sk_mono (by omega)) (sk_mono (by omega)) x) σ =
      ∑ τ : Simplex K k, if h : τ.1 ⊆ σ.1 then incidence τ.1 σ.1 • tr h (Phi hT hK e x τ) else 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · have he : ∀ τ : Simplex K k, False := fun τ => by
      have := τ.2.2
      have := Finset.card_pos.mpr (K.nonempty _ τ.2.1)
      omega
    have hs := σ.2.2
    have hsp := Finset.card_pos.mpr (K.nonempty _ σ.2.1)
    have hx : x = 0 := (Phi_bij hT hK e).1 (funext fun τ => (he τ).elim)
    rw [hx, map_zero, map_zero, Finset.sum_eq_zero fun τ _ => (he τ).elim]
    rfl
  have hσc := σ.2.2
  have hcv : ∀ v ∈ σ.1, (σ.1.erase v).card + 1 = σ.1.card := fun u hu => Finset.card_erase_add_one hu
  have hfK : ∀ v ∈ σ.1, σ.1.erase v ∈ K.faces := fun v hv => by
    have := hcv v hv
    exact K.down _ σ.2.1 _ (Finset.erase_subset _ _) (Finset.card_pos.mp (by omega))
  let j : σ.1 → Simplex K k := fun v => ⟨σ.1.erase v, hfK v v.2, by have := hcv v v.2; omega⟩
  have hj : Function.Injective j := fun v w h => by
    have h : σ.1.erase v = σ.1.erase w := congrArg Subtype.val h
    exact Subtype.ext (Finset.erase_injOn σ.1 v.2 w.2 h)
  have hsum : (∑ τ : Simplex K k, if h : τ.1 ⊆ σ.1 then incidence τ.1 σ.1 • tr h (Phi hT hK e x τ) else 0) =
      ∑ v : σ.1, incidence (σ.1.erase v) σ.1 • tr (Finset.erase_subset v.1 σ.1) (Phi hT hK e x (j v)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j)), Finset.sum_image fun _ _ _ _ h => hj h]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [dif_pos (show (j v).1 ⊆ σ.1 from Finset.erase_subset _ _)]
    · intro τ _ hτ
      refine dif_neg fun h => hτ ?_
      have hc := τ.2.2
      have hss : τ.1 ⊂ σ.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => by rw [e] at hc; omega⟩
      obtain ⟨v, hv, hvτ⟩ := Finset.exists_of_ssubset hss
      refine Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨h, hvτ⟩) ?_).symm
      have := hcv v hv
      omega
  rw [hsum]
  refine (SE hT hK e₃ σ).injective ?_
  rw [Phi_spec, δ_sk hT σ.2.1 σ.2.2 e₂ x _ _
    (fun v => cl_le_sk (hfK v v.2) (by have := hcv v v.2; omega))
    (fun v => bd_le_sk (hfK v v.2) (by have := hcv v v.2; omega)), map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨p, hp⟩ : ∃ p : ℕ, σ.1.card = p + 2 := ⟨σ.1.card - 2, by omega⟩
  have hpk : (p : ℤ) = k := by omega
  have h1 := Phi_spec hT hK e x (j v)
  rw [← h1, map_zsmul, incidence_erase v.2, SE_apply, SE_apply,
    S_idx hT (show σ.1.card - 1 = p + 1 by omega) σ.1 _ (by push_cast; omega),
    ← S_sign hT p σ.1 σ.2.1 hp v.1 v.2 (by omega) e₂ (by push_cast; omega), htr _ σ.2.1 (hfK v v.2)]
  congr 1
  exact S_idx hT (by have := hcv v v.2; change (σ.1.erase v).card - 1 = p; omega) _ _ _ _

end Coeff
/-! ### The theory on the subsets of `E` -/

section Sets

open OMA.S_mo_277643

variable {E : Type} [TopologicalSpace E] (𝓣 : CohomologyTheory E)

/-- the pair `(B, C)` of subsets as the subspace pair of the triple `C ⊆ B ⊆ A` -/
def subIncl (A B C : Set E) : ((pairOf A B).sub {x | x.1 ∈ C}).Hom (pairOf B C) where
  toFun x := ⟨x.1.1, x.2⟩
  cont := by
    have : Continuous fun x : {x : A // x.1 ∈ B} => (⟨x.1.1, x.2⟩ : B) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact this
  mapsTo _ hx := hx
  compat _ := rfl

/-- the inverse of `subIncl` -/
def subInv {A B : Set E} (C : Set E) (h : B ≤ A) : (pairOf B C).Hom ((pairOf A B).sub {x | x.1 ∈ C}) where
  toFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  cont := (continuous_subtype_val.subtype_mk _).subtype_mk _
  mapsTo _ hx := hx
  compat _ := rfl

lemma subIncl_inv {A B : Set E} (C : Set E) (h : B ≤ A) (n : ℤ) (x : 𝓣.H n (pairOf B C)) :
    𝓣.pull n (subInv C h) (𝓣.pull n (subIncl A B C) x) = x := by
  rw [← 𝓣.pull_comp]; exact 𝓣.pull_id n _ x

lemma subInv_incl {A B : Set E} (C : Set E) (h : B ≤ A) (n : ℤ)
    (x : 𝓣.H n ((pairOf A B).sub {x | x.1 ∈ C})) :
    𝓣.pull n (subIncl A B C) (𝓣.pull n (subInv C h) x) = x := by
  rw [← 𝓣.pull_comp]; exact 𝓣.pull_id n _ x

/-- a cohomology theory on spaces over `E` gives groups for pairs of subsets of `E` -/
def setTh : Th (Set E) where
  h n A B := 𝓣.H n (pairOf A B)
  res hA hB := 𝓣.pull _ (pairOf.incl hA hB)
  res_id _ _ x := 𝓣.pull_id _ _ x
  res_res hA hB hA' hB' x := (𝓣.pull_comp _ (pairOf.incl hA' hB') (pairOf.incl hA hB) x).symm
  δ {_ _} e {A B C} _ h₂ := (𝓣.δ e (pairOf A B) {x | x.1 ∈ C} fun _ hx => h₂ hx).comp (𝓣.pull _ (subIncl A B C))
  δ_res {m n} e {A B C A' B' C'} h₁ h₂ h₁' h₂' hA hB hC x := by
    have := 𝓣.δ_natural e (pairOf.incl hA hB) {x | x.1 ∈ C} {x | x.1 ∈ C'} (fun _ hx => h₂ hx)
      (fun _ hx => h₂' hx) (fun _ hx => hC hx) (𝓣.pull m (subIncl A' B' C') x)
    refine this.trans ?_
    change _ = 𝓣.δ e (pairOf A B) _ _ (𝓣.pull m (subIncl A B C) (𝓣.pull m (pairOf.incl hB hC) x))
    rw [← 𝓣.pull_comp, ← 𝓣.pull_comp]
    rfl
  ex₁ {m n} e {A B C} h₁ h₂ x := by
    refine (𝓣.exact₁ e (pairOf A B) {x | x.1 ∈ C} (fun _ hx => h₂ hx) x).trans ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨𝓣.pull m (subInv C h₁) y, congrArg _ (subInv_incl 𝓣 C h₁ m y)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
  ex₂ {n} {A B C} h₁ h₂ x := by
    refine Iff.trans ?_ (𝓣.exact₂ n (pairOf A B) {x | x.1 ∈ C} (fun _ hx => h₂ hx) x)
    have e : 𝓣.pull n (pairOf.incl h₁ (le_refl C)) x =
        𝓣.pull n (subInv C h₁) (𝓣.pull n ((pairOf A B).ofSub {x | x.1 ∈ C}) x) :=
      𝓣.pull_comp n ((pairOf A B).ofSub {x | x.1 ∈ C}) (subInv C h₁) x
    rw [e]
    constructor
    · intro h
      rw [← subInv_incl 𝓣 C h₁ n (𝓣.pull n ((pairOf A B).ofSub {x | x.1 ∈ C}) x), h, map_zero]
    · intro h
      rw [h, map_zero]
  ex₃ {m n} e {A B C} h₁ h₂ x := by
    refine (𝓣.exact₃ e (pairOf A B) {x | x.1 ∈ C} (fun _ hx => h₂ hx) (𝓣.pull m (subIncl A B C) x)).trans ?_
    refine exists_congr fun y => ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg (𝓣.pull m (subInv C h₁)) h
      rw [subIncl_inv, ← 𝓣.pull_comp] at this
      exact this
    · rw [← h]
      exact 𝓣.pull_comp m (pairOf.incl h₁ (le_refl C)) (subIncl A B C) y

lemma pair_ext {P Q : PairOver E} {f g : P.Hom Q} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

/-- A subset which deforms into a smaller one, inside `E`, has no cohomology relative to it. -/
lemma deform {S T : Set E} (hTS : T ⊆ S) (G : S × unitInterval → E) (hG : Continuous G)
    (h0 : ∀ x, G (x, 0) = x.1) (hS : ∀ z, G z ∈ S) (h1 : ∀ x, G (x, 1) ∈ T)
    (hT : ∀ (x : S) t, x.1 ∈ T → G (x, t) ∈ T) : (setTh 𝓣).Z S T := by
  intro n x
  let P : PairOver E := pairOf S T
  let c : (P.cylinder G hG).Hom P :=
    ⟨fun z => ⟨G z, hS z⟩, hG.subtype_mk _, fun z hz => hT z.1 z.2 hz, fun _ => rfl⟩
  let g : (P.withMap (fun x => G (x, 1)) (hG.comp (by fun_prop))).Hom (pairOf T T) :=
    ⟨fun x => ⟨G (x, 1), h1 x⟩, (hG.comp (by fun_prop : Continuous fun x : S => (x, (1 : unitInterval)))).subtype_mk _,
      fun x _ => h1 x, fun _ => rfl⟩
  let b : P.Hom (P.withMap (fun x => G (x, 0)) (hG.comp (by fun_prop))) :=
    ⟨fun x => x, continuous_id, fun _ hx => hx, h0⟩
  have hc : 𝓣.pull n c x = 0 := by
    refine (𝓣.homotopy n P G hG 1).1 ?_
    have h2 : 𝓣.pull n (P.atTime G hG 1) (𝓣.pull n c x) = 𝓣.pull n g (𝓣.pull n (pairOf.incl hTS le_rfl) x) :=
      (𝓣.pull_comp n c (P.atTime G hG 1) x).symm.trans (𝓣.pull_comp n (pairOf.incl hTS le_rfl) g x)
    have h3 : 𝓣.pull n (pairOf.incl hTS le_rfl) x = 0 := (setTh 𝓣).Z_self T n _
    exact h2.trans ((congrArg (𝓣.pull n g) h3).trans ((map_zero (𝓣.pull n g)).trans (map_zero _).symm))
  have hid : (c.comp ((P.atTime G hG 0).comp b)) = PairOver.Hom.id P := pair_ext fun x => Subtype.ext (h0 x)
  exact (𝓣.pull_id n P x).symm.trans ((congrArg (fun f => 𝓣.pull n f x) hid).symm.trans
    ((𝓣.pull_comp n c _ x).trans ((congrArg _ hc).trans (map_zero _))))

/-- Excision for two sets of which the second one is closed in the union and has a good neighbourhood. -/
lemma exc_set {A B U C D : Set E} (hC : A ∪ B = C) (hD : A ∩ B = D) (hAC : A ≤ C) (hDB : D ≤ B)
    (hBU : B ⊆ U) (hUC : U ⊆ C) {O : Set E} (hO : IsOpen O)
    (hUO : ∀ x ∈ C, x ∈ U ↔ x ∈ O) (hBc : IsClosed B)
    (z₁ : (setTh 𝓣).Z U B) (z₂ : (setTh 𝓣).Z (A ∩ U) D) (n : ℤ) :
    Function.Bijective ((setTh 𝓣).res hAC hDB : (setTh 𝓣).h n C B →+ (setTh 𝓣).h n A D) := by
  have hUo : IsOpen {x : C | x.1 ∈ U} := by
    have : {x : C | x.1 ∈ U} = Subtype.val ⁻¹' O := by ext x; exact hUO x.1 x.2
    rw [this]; exact hO.preimage continuous_subtype_val
  have hB : IsClosed {x : C | x.1 ∈ B} := hBc.preimage continuous_subtype_val
  let P : PairOver E := pairOf C U
  let Z : Set P.X := {x | x.1 ∉ A}
  have hZ : closure Z ⊆ interior P.A := by
    have h1 : Z ⊆ {x : C | x.1 ∈ B} := fun x hx => by
      exact (hC.symm.subset x.2).resolve_left hx
    refine (closure_minimal h1 hB).trans ?_
    exact Set.Subset.trans (fun x hx => hBU hx) (interior_maximal (Set.Subset.refl _) hUo)
  have hex := 𝓣.excision n P Z hZ
  let k' : (pairOf A (A ∩ U)).Hom (P.remove Z) :=
    ⟨fun y => ⟨⟨y.1, hAC y.2⟩, fun h => h y.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _,
      fun _ hy => hy.2, fun _ => rfl⟩
  let k : (P.remove Z).Hom (pairOf A (A ∩ U)) :=
    ⟨fun y => ⟨y.1.1, not_not.mp y.2⟩, by
      have : Continuous fun y : {y : C // y ∉ {x : C | x.1 ∉ A}} => (⟨y.1.1, not_not.mp y.2⟩ : A) :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      exact this,
      fun y hy => ⟨not_not.mp y.2, hy⟩, fun _ => rfl⟩
  have hk : Function.Bijective (𝓣.pull n k') := by
    refine Function.bijective_iff_has_inverse.mpr ⟨𝓣.pull n k, fun y => ?_, fun y => ?_⟩
    · rw [← 𝓣.pull_comp]; exact 𝓣.pull_id n _ y
    · rw [← 𝓣.pull_comp]; exact 𝓣.pull_id n _ y
  have hAU : A ∩ U ≤ A := Set.inter_subset_left
  have hDU : D ≤ A ∩ U := hD ▸ Set.inter_subset_inter_right A hBU
  have b1 : Function.Bijective ((setTh 𝓣).res hAC Set.inter_subset_right :
      (setTh 𝓣).h n C U →+ (setTh 𝓣).h n A (A ∩ U)) := by
    have : ((setTh 𝓣).res hAC Set.inter_subset_right : (setTh 𝓣).h n C U →+ (setTh 𝓣).h n A (A ∩ U)) =
        ((𝓣.pull n k').comp (𝓣.pull n (P.ofRemove Z)) : 𝓣.H n (pairOf C U) →+ 𝓣.H n (pairOf A (A ∩ U))) := by
      exact AddMonoidHom.ext fun x => 𝓣.pull_comp n (P.ofRemove Z) k' x
    rw [this]
    exact hk.comp hex
  have b2 := (setTh 𝓣).res_bij' hUC hBU z₁ n
  have b3 := (setTh 𝓣).res_bij' hAU hDU z₂ n
  refine (Function.Bijective.of_comp_iff _ b2).mp ?_
  have : ((setTh 𝓣).res hAC hDB : (setTh 𝓣).h n C B →+ (setTh 𝓣).h n A D) ∘
      ((setTh 𝓣).res le_rfl hBU : (setTh 𝓣).h n C U →+ (setTh 𝓣).h n C B) =
      ((setTh 𝓣).res le_rfl hDU : (setTh 𝓣).h n A (A ∩ U) →+ (setTh 𝓣).h n A D) ∘
      ((setTh 𝓣).res hAC Set.inter_subset_right : (setTh 𝓣).h n C U →+ (setTh 𝓣).h n A (A ∩ U)) := by
    funext x
    simp only [Function.comp]
    rw [(setTh 𝓣).res_res, (setTh 𝓣).res_res]
  rw [this]
  exact b3.comp b1

end Sets

/-! ### Deformations in the realization -/

section Geometry

open OMA.S_mo_277643

variable {V : Type} [Fintype V] [LinearOrder V] {K : SimplicialCx V}

lemma mem_supp {x : V → ℝ} {i : V} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

/-- the points supported in a subcomplex -/
def Kset (K : SimplicialCx V) (A : LowerSet (Finset V)) : Set K.Space := {x | supp x.1 ∈ A}

lemma space_nonneg (x : K.Space) (i : V) : 0 ≤ x.1 i := x.2.1 i

lemma space_sum (x : K.Space) : ∑ i, x.1 i = 1 := x.2.2.1

lemma space_pos (x : K.Space) : ∃ i, 0 < x.1 i := by
  obtain ⟨i, hi⟩ := K.nonempty _ x.2.2.2
  exact ⟨i, lt_of_le_of_ne (x.2.1 i) (Ne.symm (mem_supp.mp hi))⟩

open scoped Classical in
/-- the smallest coordinate on a missing face -/
noncomputable def low (B : LowerSet (Finset V)) (N : Finset V) (x : V → ℝ) : ℝ :=
  if h : N ∉ B ∧ N.Nonempty then N.inf' h.2 x else 0

lemma continuous_low (B : LowerSet (Finset V)) (N : Finset V) : Continuous (low B N) := by
  unfold low
  by_cases h : N ∉ B ∧ N.Nonempty
  · simp only [dif_pos h]
    exact Continuous.finset_inf'_apply h.2 fun i _ => continuous_apply i
  · simp only [dif_neg h]
    exact continuous_const

/-- the smallest level above which a point is supported in `B` -/
noncomputable def lvl (B : LowerSet (Finset V)) (x : V → ℝ) : ℝ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun N => low B N x

lemma continuous_lvl (B : LowerSet (Finset V)) : Continuous (lvl B) :=
  Continuous.finset_sup'_apply _ fun N _ => continuous_low B N

lemma low_le_lvl (B : LowerSet (Finset V)) (N : Finset V) (x : V → ℝ) : low B N x ≤ lvl B x :=
  Finset.le_sup' (fun N => low B N x) (Finset.mem_univ N)

lemma lvl_nonneg (B : LowerSet (Finset V)) (x : V → ℝ) : 0 ≤ lvl B x := by
  refine le_trans (le_of_eq ?_) (low_le_lvl B ∅ x)
  rw [low, dif_neg fun h => Finset.not_nonempty_empty h.2]

lemma mem_of_lvl {B : LowerSet (Finset V)} {x : V → ℝ} {M : Finset V} (h0 : M.Nonempty)
    (h : ∀ i ∈ M, lvl B x < x i) : M ∈ B := by
  by_contra hM
  have h1 := low_le_lvl B M x
  rw [low, dif_pos ⟨hM, h0⟩] at h1
  obtain ⟨i, hi, hi'⟩ := M.exists_mem_eq_inf' h0 x
  rw [hi'] at h1
  exact absurd (h i hi) (not_lt.mpr h1)

/-- on a missing face there is a coordinate below the level -/
lemma exists_le_lvl {B : LowerSet (Finset V)} (x : V → ℝ) {N : Finset V} (hN : N ∉ B) (h0 : N.Nonempty) :
    ∃ i ∈ N, x i ≤ lvl B x := by
  by_contra h
  push Not at h
  exact hN (mem_of_lvl h0 h)

lemma lvl_le {B : LowerSet (Finset V)} {x : V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ N, N ∉ B → N.Nonempty → ∃ i ∈ N, x i ≤ t) : lvl B x ≤ t := by
  refine Finset.sup'_le _ _ fun N _ => ?_
  unfold low
  split_ifs with hN
  · obtain ⟨i, hi, hi'⟩ := h N hN.1 hN.2
    exact (Finset.inf'_le _ hi).trans hi'
  · exact ht

lemma lvl_eq_zero_iff {B : LowerSet (Finset V)} (x : K.Space) : lvl B x.1 = 0 ↔ x ∈ Kset K B := by
  constructor
  · intro h
    refine mem_of_lvl (x := x.1) (K.nonempty _ x.2.2.2) fun i hi => ?_
    rw [h]
    exact lt_of_le_of_ne (x.2.1 i) (Ne.symm (mem_supp.mp hi))
  · intro h
    refine le_antisymm (lvl_le le_rfl fun N hN h0 => ?_) (lvl_nonneg _ _)
    by_contra hc
    push Not at hc
    refine hN (B.lower (show N ≤ supp x.1 from fun i hi => mem_supp.mpr (hc i hi).ne') h)

lemma continuous_coe : Continuous fun x : K.Space => x.1 := continuous_subtype_val

lemma isClosed_Kset (B : LowerSet (Finset V)) : IsClosed (Kset K B) := by
  have : Kset K B = (fun x : K.Space => lvl B x.1) ⁻¹' {0} := by
    ext x; exact (lvl_eq_zero_iff x).symm
  rw [this]
  exact isClosed_singleton.preimage ((continuous_lvl B).comp continuous_coe)

/-- the neighbourhood of `B` which deforms into `B` -/
def nbhd (K : SimplicialCx V) (B : LowerSet (Finset V)) : Set K.Space := {x | ∃ i, lvl B x.1 < x.1 i}

lemma isOpen_nbhd (B : LowerSet (Finset V)) : IsOpen (nbhd K B) := by
  have : nbhd K B = ⋃ i, {x : K.Space | lvl B x.1 < x.1 i} := by ext x; simp [nbhd]
  rw [this]
  exact isOpen_iUnion fun i => isOpen_lt ((continuous_lvl B).comp continuous_coe)
    ((continuous_apply i).comp continuous_coe)

lemma Kset_subset_nbhd (B : LowerSet (Finset V)) : Kset K B ⊆ nbhd K B := fun x hx => by
  obtain ⟨i, hi⟩ := space_pos x
  exact ⟨i, by rw [(lvl_eq_zero_iff x).mpr hx]; exact hi⟩

/-- cutting off the coordinates below the level -/
noncomputable def cut (B : LowerSet (Finset V)) (x : V → ℝ) (t : ℝ) (i : V) : ℝ := max (x i - t * lvl B x) 0

noncomputable def cutSum (B : LowerSet (Finset V)) (x : V → ℝ) (t : ℝ) : ℝ := ∑ i, cut B x t i

lemma cut_nonneg (B : LowerSet (Finset V)) (x : V → ℝ) (t : ℝ) (i : V) : 0 ≤ cut B x t i := le_max_right _ _

lemma cutSum_pos {B : LowerSet (Finset V)} {x : V → ℝ} (hx : ∃ i, lvl B x < x i) {t : ℝ} (ht : t ≤ 1) :
    0 < cutSum B x t := by
  obtain ⟨i, hi⟩ := hx
  refine Finset.sum_pos' (fun i _ => cut_nonneg B x t i) ⟨i, Finset.mem_univ _, ?_⟩
  refine lt_max_of_lt_left ?_
  have : t * lvl B x ≤ lvl B x := mul_le_of_le_one_left (lvl_nonneg B x) ht
  linarith

/-- the deformation of the neighbourhood -/
noncomputable def push (B : LowerSet (Finset V)) (x : V → ℝ) (t : ℝ) (i : V) : ℝ := cut B x t i / cutSum B x t

lemma supp_push {B : LowerSet (Finset V)} {x : V → ℝ} (h0 : ∀ i, 0 ≤ x i) {t : ℝ} (ht : 0 ≤ t) :
    supp (push B x t) ⊆ supp x := by
  intro i hi
  rw [mem_supp] at hi ⊢
  intro h
  refine hi ?_
  have : cut B x t i = 0 := by
    refine max_eq_right ?_
    rw [h]
    have := mul_nonneg ht (lvl_nonneg B x)
    linarith
  rw [push, this, zero_div]

lemma push_sum {B : LowerSet (Finset V)} {x : V → ℝ} (hx : ∃ i, lvl B x < x i) {t : ℝ} (ht : t ≤ 1) :
    ∑ i, push B x t i = 1 := by
  simp only [push]
  rw [← Finset.sum_div]
  exact div_self (cutSum_pos hx ht).ne'

lemma supp_push_nonempty {B : LowerSet (Finset V)} {x : V → ℝ} (hx : ∃ i, lvl B x < x i) {t : ℝ} (ht : t ≤ 1) :
    (supp (push B x t)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := push_sum hx ht
  rw [Finset.sum_eq_zero fun i _ => ?_] at h1
  · exact zero_ne_one h1
  · by_contra hi
    have := mem_supp.mpr hi
    rw [h] at this
    exact Finset.notMem_empty _ this

/-- the deformation as a map to the realization -/
noncomputable def pushK (B : LowerSet (Finset V)) (z : nbhd K B × unitInterval) : K.Space :=
  ⟨push B z.1.1.1 z.2.1, fun i => div_nonneg (cut_nonneg _ _ _ _) (cutSum_pos z.1.2 z.2.2.2).le,
    push_sum z.1.2 z.2.2.2, K.down _ z.1.1.2.2.2 _ (supp_push z.1.1.2.1 z.2.2.1)
      (supp_push_nonempty z.1.2 z.2.2.2)⟩

lemma continuous_pushK (B : LowerSet (Finset V)) : Continuous (pushK (K := K) B) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h1 : Continuous fun z : nbhd K B × unitInterval => z.1.1.1 :=
    continuous_coe.comp (continuous_subtype_val.comp continuous_fst)
  have h2 : ∀ i, Continuous fun z : nbhd K B × unitInterval => cut B z.1.1.1 z.2.1 i := fun i =>
    (((continuous_apply i).comp h1).sub ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_lvl B).comp h1))).max continuous_const
  exact (h2 i).div (continuous_finset_sum _ fun i _ => h2 i) fun z => (cutSum_pos z.1.2 z.2.2.2).ne'

lemma pushK_zero {B : LowerSet (Finset V)} (x : nbhd K B) : pushK B (x, 0) = x.1 := by
  have h1 : ∀ i, cut B x.1.1 0 i = x.1.1 i := fun i => by
    rw [cut, zero_mul, sub_zero]; exact max_eq_left (x.1.2.1 i)
  refine Subtype.ext (funext fun i => ?_)
  change cut B x.1.1 0 i / cutSum B x.1.1 0 = x.1.1 i
  rw [cutSum, Finset.sum_congr rfl fun i _ => h1 i, space_sum, h1, div_one]

lemma pushK_nbhd {B : LowerSet (Finset V)} (z : nbhd K B × unitInterval) : pushK B z ∈ nbhd K B := by
  obtain ⟨⟨x, i, hi⟩, t⟩ := z
  have hS := cutSum_pos (B := B) ⟨i, hi⟩ t.2.2
  have hl := lvl_nonneg B x.1
  have htl : t.1 * lvl B x.1 ≤ lvl B x.1 := mul_le_of_le_one_left hl t.2.2
  refine ⟨i, ?_⟩
  change lvl B (push B x.1 t.1) < push B x.1 t.1 i
  refine lt_of_le_of_lt (b := (lvl B x.1 - t.1 * lvl B x.1) / cutSum B x.1 t.1) ?_ ?_
  · refine lvl_le (div_nonneg (sub_nonneg.mpr htl) hS.le) fun N hN h0 => ?_
    obtain ⟨j, hj, hj'⟩ := exists_le_lvl x.1 hN h0
    refine ⟨j, hj, div_le_div_of_nonneg_right ?_ hS.le⟩
    exact max_le (by linarith) (sub_nonneg.mpr htl)
  · refine div_lt_div_of_pos_right ?_ hS
    exact lt_max_of_lt_left (by linarith)

lemma pushK_one {B : LowerSet (Finset V)} (x : nbhd K B) : pushK B (x, 1) ∈ Kset K B := by
  refine mem_of_lvl (x := x.1.1) (supp_push_nonempty x.2 le_rfl) fun i hi => ?_
  have hi : push B x.1.1 1 i ≠ 0 := mem_supp.mp hi
  by_contra h
  refine hi ?_
  have : cut B x.1.1 1 i = 0 := max_eq_right (by rw [one_mul]; linarith)
  rw [push, this, zero_div]

lemma pushK_mem {B C : LowerSet (Finset V)} (z : nbhd K B × unitInterval) (h : z.1.1 ∈ Kset K C) :
    pushK B z ∈ Kset K C := C.lower (supp_push z.1.1.2.1 z.2.2.1) h

/-! ### Lifting deformations to the total space -/

variable {E : Type} [TopologicalSpace E] {π : E → K.Space} (hπ : IsFibration π) (𝓣 : CohomologyTheory E)

include hπ in
/-- A deformation in the base lifts to the total space of a fibration. -/
lemma lift_deform {P Q : Set K.Space} (hQP : Q ⊆ P) (R : P × unitInterval → K.Space) (hR : Continuous R)
    (h0 : ∀ x, R (x, 0) = x.1) (hP : ∀ z, R z ∈ P) (h1 : ∀ x, R (x, 1) ∈ Q)
    (hQ : ∀ (x : P) t, x.1 ∈ Q → R (x, t) ∈ Q) : (setTh 𝓣).Z (π ⁻¹' P) (π ⁻¹' Q) := by
  let q : π ⁻¹' P → P := fun e => ⟨π e.1, e.2⟩
  have hq : Continuous q := (hπ.1.comp continuous_subtype_val).subtype_mk _
  obtain ⟨G, hG, hG0, hGπ⟩ := hπ.2 (π ⁻¹' P) Subtype.val (fun z => R (q z.1, z.2)) continuous_subtype_val
    (hR.comp ((hq.comp continuous_fst).prodMk continuous_snd)) fun y => h0 (q y)
  refine deform 𝓣 (Set.preimage_mono hQP) G hG hG0 (fun z => ?_) (fun x => ?_) fun x t hx => ?_
  · change π (G z) ∈ P
    rw [hGπ]; exact hP _
  · change π (G (x, 1)) ∈ Q
    rw [hGπ]; exact h1 _
  · change π (G (x, t)) ∈ Q
    rw [hGπ]; exact hQ _ _ hx

include hπ in
lemma nbhd_Z (B C : LowerSet (Finset V)) :
    (setTh 𝓣).Z (π ⁻¹' (Kset K C ∩ nbhd K B)) (π ⁻¹' (Kset K (C ⊓ B))) := by
  let i : (Kset K C ∩ nbhd K B : Set K.Space) → nbhd K B := fun x => ⟨x.1, x.2.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  refine lift_deform hπ 𝓣 (fun x hx => ⟨hx.1, Kset_subset_nbhd B hx.2⟩) (fun z => pushK B (i z.1, z.2))
    ((continuous_pushK B).comp ((hi.comp continuous_fst).prodMk continuous_snd)) (fun x => pushK_zero (i x))
    (fun z => ⟨pushK_mem _ z.1.2.1, pushK_nbhd _⟩) (fun x => ⟨pushK_mem _ x.2.1, pushK_one _⟩)
    fun x t hx => ⟨pushK_mem _ hx.1, pushK_mem _ hx.2⟩

include hπ in
/-- Over a simplex the total space deforms to the part over a star-shaped subset. -/
lemma star_Z {σ : Finset V} (hσ : σ ∈ K.faces) (b : K.Space) (hb : supp b.1 ⊆ σ) (Q : Set K.Space)
    (hQ : Q ⊆ Kset K (LowerSet.Iic σ)) (hbQ : b ∈ Q)
    (hs : ∀ x ∈ Q, ∀ t : ℝ, ∀ y : K.Space, (∀ i, y.1 i = (1 - t) * x.1 i + t * b.1 i) → y ∈ Q) :
    (setTh 𝓣).Z (π ⁻¹' (Kset K (LowerSet.Iic σ))) (π ⁻¹' Q) := by
  have hsupp : ∀ (x : K.Space) (t : ℝ), supp x.1 ⊆ σ → supp (fun i => (1 - t) * x.1 i + t * b.1 i) ⊆ σ := by
    intro x t hx i hi
    rw [mem_supp] at hi
    by_contra hc
    have h1 : x.1 i = 0 := by by_contra h; exact hc (hx (mem_supp.mpr h))
    have h2 : b.1 i = 0 := by by_contra h; exact hc (hb (mem_supp.mpr h))
    exact hi (by rw [h1, h2, mul_zero, mul_zero, add_zero])
  have hsum : ∀ (x : K.Space) (t : ℝ), ∑ i, ((1 - t) * x.1 i + t * b.1 i) = 1 := by
    intro x t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, space_sum, space_sum]; ring
  have hne : ∀ (x : K.Space) (t : ℝ), (supp fun i => (1 - t) * x.1 i + t * b.1 i).Nonempty := by
    intro x t
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := hsum x t
    rw [Finset.sum_eq_zero fun i _ => ?_] at h1
    · exact zero_ne_one h1
    · by_contra hi
      have : i ∈ supp fun i => (1 - t) * x.1 i + t * b.1 i := mem_supp.mpr hi
      rw [h] at this
      exact Finset.notMem_empty _ this
  let R : Kset K (LowerSet.Iic σ) × unitInterval → K.Space := fun z =>
    ⟨fun i => (1 - z.2.1) * z.1.1.1 i + z.2.1 * b.1 i,
      fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr z.2.2.2) (z.1.1.2.1 i)) (mul_nonneg z.2.2.1 (b.2.1 i)),
      hsum z.1.1 z.2.1, K.down σ hσ _ (hsupp z.1.1 z.2.1 z.1.2) (hne z.1.1 z.2.1)⟩
  have hR : Continuous R := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 : Continuous fun z : Kset K (LowerSet.Iic σ) × unitInterval => z.1.1.1 i :=
      (continuous_apply i).comp (continuous_coe.comp (continuous_subtype_val.comp continuous_fst))
    have h2 : Continuous fun z : Kset K (LowerSet.Iic σ) × unitInterval => z.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h2).mul h1).add (h2.mul continuous_const)
  refine lift_deform hπ 𝓣 hQ R hR (fun x => ?_) (fun z => hsupp z.1.1 z.2.1 z.1.2) (fun x => ?_) fun x t hx => ?_
  · refine Subtype.ext (funext fun i => ?_)
    change (1 - (0 : ℝ)) * x.1.1 i + 0 * b.1 i = x.1.1 i
    ring
  · have : R (x, 1) = b := by
      refine Subtype.ext (funext fun i => ?_)
      change (1 - (1 : ℝ)) * x.1.1 i + 1 * b.1 i = b.1 i
      ring
    rw [this]; exact hbQ
  · exact hs x.1 hx t.1 _ fun i => rfl

/-! ### The theory on subcomplexes -/

/-- the groups `h^n(E_A, E_B)` for subcomplexes `A` and `B` -/
def cxTh (π : E → K.Space) : Th (LowerSet (Finset V)) where
  h n A B := (setTh 𝓣).h n (π ⁻¹' Kset K A) (π ⁻¹' Kset K B)
  res hA hB := (setTh 𝓣).res (fun _ h => hA h) (fun _ h => hB h)
  res_id _ _ x := (setTh 𝓣).res_id _ _ x
  res_res _ _ _ _ x := (setTh 𝓣).res_res _ _ _ _ x
  δ e _ _ _ h₁ h₂ := (setTh 𝓣).δ e (fun _ h => h₁ h) (fun _ h => h₂ h)
  δ_res e _ _ _ _ _ _ _ _ _ _ _ _ _ x := (setTh 𝓣).δ_res e _ _ _ _ _ _ _ x
  ex₁ e _ _ _ h₁ h₂ x := (setTh 𝓣).ex₁ e (fun _ h => h₁ h) (fun _ h => h₂ h) x
  ex₂ h₁ h₂ x := (setTh 𝓣).ex₂ (fun _ h => h₁ h) (fun _ h => h₂ h) x
  ex₃ e _ _ _ h₁ h₂ x := (setTh 𝓣).ex₃ e (fun _ h => h₁ h) (fun _ h => h₂ h) x

include hπ in
lemma cx_exc : (cxTh 𝓣 π).Exc := by
  intro n A B
  have hπc := hπ.1
  refine exc_set 𝓣 (U := π ⁻¹' (Kset K (A ⊔ B) ∩ nbhd K B)) rfl rfl _ _
    (fun e he => ⟨Or.inr he, Kset_subset_nbhd B he⟩) (fun e he => he.1)
    ((isOpen_nbhd B).preimage hπc) (fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
    ((isClosed_Kset B).preimage hπc) ?_ ?_ n
  · have := nbhd_Z hπ 𝓣 B (A ⊔ B)
    rwa [inf_eq_right.mpr (le_sup_right : B ≤ A ⊔ B)] at this
  · have := nbhd_Z hπ 𝓣 B A
    have e : π ⁻¹' Kset K A ∩ π ⁻¹' (Kset K (A ⊔ B) ∩ nbhd K B) = π ⁻¹' (Kset K A ∩ nbhd K B) := by
      ext x; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Or.inl h.1, h.2⟩⟩
    have h3 : (setTh 𝓣).Z (π ⁻¹' Kset K A ∩ π ⁻¹' (Kset K (A ⊔ B) ∩ nbhd K B)) (π ⁻¹' Kset K (A ⊓ B)) := by
      rw [e]; exact this
    exact h3

/-- the vertex as a point -/
noncomputable def vertex (v : V) (h : {v} ∈ K.faces) : K.Space :=
  ⟨Pi.single v 1, fun i => by by_cases h : i = v <;> simp [Pi.single_apply, h], by simp, by
    have : supp (Pi.single v (1 : ℝ)) = {v} := by
      ext i; rw [mem_supp]; by_cases h : i = v <;> simp [Pi.single_apply, h]
    rw [this]; exact h⟩

lemma supp_vertex (v : V) (h : {v} ∈ K.faces) : supp (vertex v h).1 = {v} := by
  ext i; rw [mem_supp]; by_cases h : i = v <;> simp [vertex, Pi.single_apply, h]

include hπ in
lemma cx_Z (σ : Finset V) (hσ : σ ∈ K.faces) (v : V) (hv : v ∈ σ) :
    (cxTh 𝓣 π).Z (LowerSet.Iic σ) (LowerSet.Iic {v}) := by
  have h1 : ({v} : Finset V) ⊆ σ := Finset.singleton_subset_iff.mpr hv
  have hvK : {v} ∈ K.faces := K.down σ hσ _ h1 (Finset.singleton_nonempty v)
  have hsv := supp_vertex v hvK
  refine star_Z hπ 𝓣 hσ (vertex v hvK) (hsv ▸ h1) (Kset K (LowerSet.Iic {v}))
    (fun x hx => Finset.Subset.trans hx h1) (show supp _ ⊆ {v} from hsv ▸ Finset.Subset.refl _) ?_
  intro x hx t y hy
  have hx : supp x.1 ⊆ {v} := hx
  change supp y.1 ⊆ {v}
  intro i hi
  rw [mem_supp, hy i] at hi
  by_contra hc
  have h1 : x.1 i = 0 := by by_contra h; exact hc (hx (mem_supp.mpr h))
  have h2 : (vertex v hvK).1 i = 0 := by by_contra h; exact hc (hsv ▸ mem_supp.mpr h)
  exact hi (by rw [h1, h2, mul_zero, mul_zero, add_zero])

end Geometry
/-! ### The spectral sequence of a filtration -/

section Spectral

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ComposableArrows

variable {L : Type} [Lattice L] (T : Th L) (Y : ℤ → L) (hY : ∀ i j, i ≤ j → Y j ≤ Y i)

/-- the spectral object of a decreasing filtration -/
noncomputable def SO : SpectralObject AddCommGrpCat.{0} ℤ where
  H n :=
    { obj := fun D => AddCommGrpCat.of (T.h n (Y (D.obj 0)) (Y (D.obj 1)))
      map := fun f => AddCommGrpCat.ofHom (T.res (hY _ _ (leOfHom (f.app 0))) (hY _ _ (leOfHom (f.app 1))))
      map_id := fun D => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
        exact T.res_id _ _ x
      map_comp := fun f g => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
        exact (T.res_res _ _ _ _ x).symm }
  δ' n₀ n₁ h :=
    { app := fun D => AddCommGrpCat.ofHom (T.δ h (hY _ _ (leOfHom (D.map' 0 1))) (hY _ _ (leOfHom (D.map' 1 2))))
      naturality := fun D D' f => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
        exact (T.δ_res h _ _ _ _ (hY _ _ (leOfHom (f.app 0))) (hY _ _ (leOfHom (f.app 1)))
          (hY _ _ (leOfHom (f.app 2))) x).symm }
  exact₁' n₀ n₁ h D := by
    refine exact₂_mk _ (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)) ((ShortComplex.ab_exact_iff _).mpr ?_)
    · exact (T.ex₁ h (hY _ _ (leOfHom (D.map' 0 1))) (hY _ _ (leOfHom (D.map' 1 2))) _).mpr ⟨x, rfl⟩
    · intro x hx
      exact (T.ex₁ h (hY _ _ (leOfHom (D.map' 0 1))) (hY _ _ (leOfHom (D.map' 1 2))) x).mp hx
  exact₂' n D := by
    refine exact₂_mk _ (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)) ((ShortComplex.ab_exact_iff _).mpr ?_)
    · exact (T.ex₂ (hY _ _ (leOfHom (D.map' 0 1))) (hY _ _ (leOfHom (D.map' 1 2))) _).mpr ⟨x, rfl⟩
    · intro x hx
      exact (T.ex₂ (hY _ _ (leOfHom (D.map' 0 1))) (hY _ _ (leOfHom (D.map' 1 2))) x).mp hx
  exact₃' n₀ n₁ h D := by
    refine exact₂_mk _ (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)) ((ShortComplex.ab_exact_iff _).mpr ?_)
    · exact (T.ex₃ h (hY _ _ (leOfHom (D.map' 0 1))) (hY _ _ (leOfHom (D.map' 1 2))) _).mpr ⟨x, rfl⟩
    · intro x hx
      exact (T.ex₃ h (hY _ _ (leOfHom (D.map' 0 1))) (hY _ _ (leOfHom (D.map' 1 2))) x).mp hx

/-- the indices of the `E₁` cohomological spectral sequence -/
def core : SpectralObject.SpectralSequenceDataCore ℤ (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 where
  deg pq := pq.1 + pq.2
  i₀ r pq _ := - pq.1 - r
  i₁ pq := - pq.1 - 1
  i₂ pq := - pq.1
  i₃ r pq _ := - pq.1 + r - 1
  le₀₁ r pq hr := by omega
  le₁₂ pq := by omega
  le₂₃ r pq hr := by omega
  hc := by rintro r pq _ rfl _; dsimp; omega
  hc₀₂ := by rintro r pq _ rfl _; dsimp; omega
  hc₁₃ := by rintro r pq _ rfl _; dsimp; omega
  antitone_i₀ r r' pq hr hrr' := by omega
  monotone_i₃ r r' pq hr hrr' := by omega
  i₀_prev := by rintro r r' pq _ rfl _ _; dsimp; omega
  i₃_next := by rintro r r' pq _ rfl _ _; dsimp; omega

instance : core.HasFirstPageComputation where
  hi₀₁ pq := by dsimp [core]
  hi₂₃ pq := by dsimp [core]; omega

instance (X : SpectralObject AddCommGrpCat.{0} ℤ) : X.HasSpectralSequence core where
  isZero_H_obj_mk₁_i₀_le r r' pq hpq n hn hrr' hr := by
    exfalso
    exact hpq _ rfl
  isZero_H_obj_mk₁_i₃_le r r' pq hpq n hn hrr' hr := by
    exfalso
    exact hpq (pq - (r, 1 - r)) (by simp)

/-- the spectral sequence of a decreasing filtration -/
noncomputable def SS : CohomologicalSpectralSequence AddCommGrpCat.{0} 1 := (SO T Y hY).spectralSequence core

/-- the objects of the first page -/
noncomputable def P1 (pq : ℤ × ℤ) (i₁ i₂ : ℤ) (h₁ : i₁ = - pq.1 - 1) (h₂ : i₂ = - pq.1) (n : ℤ)
    (hn : n = pq.1 + pq.2) :
    (((SS T Y hY).page 1).X pq : AddCommGrpCat.{0}) ≃+ T.h n (Y i₁) (Y i₂) :=
  ((SO T Y hY).spectralSequenceFirstPageXIso core pq i₁ i₂ h₁ h₂ n hn).addCommGroupIsoToAddEquiv

lemma P1_cast (pq : ℤ × ℤ) (i₁ i₂ i₁' i₂' : ℤ) (h₁ : i₁ = - pq.1 - 1) (h₂ : i₂ = - pq.1) (h₁' : i₁' = - pq.1 - 1)
    (h₂' : i₂' = - pq.1) (n : ℤ) (hn : n = pq.1 + pq.2) (ha : Y i₁' ≤ Y i₁) (hb : Y i₂' ≤ Y i₂)
    (x : (((SS T Y hY).page 1).X pq : AddCommGrpCat.{0})) :
    P1 T Y hY pq i₁' i₂' h₁' h₂' n hn x = T.res ha hb (P1 T Y hY pq i₁ i₂ h₁ h₂ n hn x) := by
  obtain rfl : i₁' = i₁ := by omega
  obtain rfl : i₂' = i₂ := by omega
  rw [T.res_id]

/-- the differential of the first page -/
lemma P1_d (pq pq' : ℤ × ℤ) (hpq : (ComplexShape.up' (⟨1, 1 - 1⟩ : ℤ × ℤ)).Rel pq pq') (i j k : ℤ)
    (hi : i = - pq'.1 - 1) (hj : j = - pq.1 - 1) (hj' : j = - pq'.1) (hk : k = - pq.1) (n n' : ℤ)
    (hn : n = pq.1 + pq.2) (hn' : n + 1 = n') (e : n' = pq'.1 + pq'.2) (hij : i ≤ j) (hjk : j ≤ k)
    (x : (((SS T Y hY).page 1).X pq : AddCommGrpCat.{0})) :
    P1 T Y hY pq' i j hi hj' n' e (((SS T Y hY).page 1).d pq pq' x) =
      T.δ hn' (hY _ _ hij) (hY _ _ hjk) (P1 T Y hY pq j k hj hk n hn x) := by
  have h := (SO T Y hY).spectralSequence_first_page_d_eq core pq pq' hpq i j k hi hj hk n n' hn hn'
  have h2 : ((SS T Y hY).page 1).d pq pq' ≫
      ((SO T Y hY).spectralSequenceFirstPageXIso core pq' i j hi hj' n' e).hom =
      ((SO T Y hY).spectralSequenceFirstPageXIso core pq j k hj hk n hn).hom ≫
        (SO T Y hY).δ (homOfLE hij) (homOfLE hjk) n n' hn' := by
    refine (congrArg (· ≫ ((SO T Y hY).spectralSequenceFirstPageXIso core pq' i j hi hj' n' e).hom) h).trans ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f => (AddCommGrpCat.Hom.hom f) x) h2

/-- the homology of a complex of abelian groups in terms of cycles and boundaries -/
lemma homology_quot (S : ShortComplex AddCommGrpCat.{0}) {C : Type} [AddCommGroup C] (φ : S.X₂ ≃+ C)
    (Zc Bc : AddSubgroup C) (hZ : ∀ x, S.g x = 0 ↔ φ x ∈ Zc) (hB : ∀ x, (∃ y, S.f y = x) ↔ φ x ∈ Bc) :
    Nonempty (S.homology ≃+ Zc ⧸ Bc.addSubgroupOf Zc) := by
  let e : AddMonoidHom.ker S.g.hom ≃+ Zc :=
    { toFun := fun x => ⟨φ x.1, (hZ x.1).mp x.2⟩
      invFun := fun y => ⟨φ.symm y.1, (hZ _).mpr (by rw [φ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (map_add φ _ _) }
  refine ⟨S.abHomologyIso.addCommGroupIsoToAddEquiv.trans (QuotientAddGroup.congr _ _ e ?_)⟩
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact (hB _).mp ⟨z, rfl⟩
  · intro hy
    have hy : y.1 ∈ Bc := hy
    obtain ⟨z, hz⟩ := (hB (φ.symm y.1)).mpr (by rw [φ.apply_symm_apply]; exact hy)
    refine ⟨S.abToCycles z, ⟨z, rfl⟩, Subtype.ext ?_⟩
    change φ (S.f z) = y.1
    rw [hz, φ.apply_symm_apply]

/-- The second page as the homology of the first page. -/
lemma page2 (pq₀ pq pq₂ : ℤ × ℤ) (h₀ : (ComplexShape.up' (⟨1, 1 - 1⟩ : ℤ × ℤ)).Rel pq₀ pq)
    (h₂ : (ComplexShape.up' (⟨1, 1 - 1⟩ : ℤ × ℤ)).Rel pq pq₂) {C : Type} [AddCommGroup C]
    (φ : (((SS T Y hY).page 1).X pq : AddCommGrpCat.{0}) ≃+ C) (Zc Bc : AddSubgroup C)
    (hZ : ∀ x, ((SS T Y hY).page 1).d pq pq₂ x = 0 ↔ φ x ∈ Zc)
    (hB : ∀ x, (∃ y, ((SS T Y hY).page 1).d pq₀ pq y = x) ↔ φ x ∈ Bc) :
    Nonempty ((((SS T Y hY).page 2).X pq : AddCommGrpCat.{0}) ≃+ Zc ⧸ Bc.addSubgroupOf Zc) := by
  obtain ⟨e⟩ := homology_quot (((SS T Y hY).page 1).sc' pq₀ pq pq₂) φ Zc Bc hZ hB
  let i1 := (SS T Y hY).iso 1 2 pq
  let i2 := ShortComplex.homologyMapIso (((SS T Y hY).page 1).isoSc' pq₀ pq pq₂
    (ComplexShape.prev_eq' _ h₀) (ComplexShape.next_eq' _ h₂))
  exact ⟨(i1.symm ≪≫ i2).addCommGroupIsoToAddEquiv.trans e⟩

lemma image_iso {A B C : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ C) [Epi a] [Mono b] (f : A →+ C)
    (h : ∀ x, b (a x) = f x) : Nonempty (B ≃+ f.range) := by
  have hb := (AddCommGrpCat.mono_iff_injective b).mp inferInstance
  have ha := (AddCommGrpCat.epi_iff_surjective a).mp inferInstance
  refine ⟨(AddMonoidHom.ofInjective (f := b.hom) hb).trans (AddEquiv.addSubgroupCongr ?_)⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := ha x
    exact ⟨z, (h z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨a z, h z⟩

/-- The pages as images of restriction maps. -/
lemma page_image (r : ℤ) (hr : 1 ≤ r) (p q i₀ i₁ i₂ i₃ : ℤ) (h₀ : i₀ = - p - r) (h₁ : i₁ = - p - 1)
    (h₂ : i₂ = - p) (h₃ : i₃ = - p + r - 1) (h₀₁ : i₀ ≤ i₁) (h₂₃ : i₂ ≤ i₃) :
    Nonempty ((((SS T Y hY).page r hr).X (p, q) : AddCommGrpCat.{0}) ≃+
      (T.res (hY _ _ h₀₁) (hY _ _ h₂₃) : T.h (p + q) (Y i₀) (Y i₂) →+ T.h (p + q) (Y i₁) (Y i₃)).range) := by
  let X := SO T Y hY
  have h₁₂ : i₁ ≤ i₂ := by omega
  let f₁ : i₀ ⟶ i₁ := homOfLE h₀₁
  let f₂ : i₁ ⟶ i₂ := homOfLE h₁₂
  let f₃ : i₂ ⟶ i₃ := homOfLE h₂₃
  let n := p + q
  let a := X.toCycles f₁ f₂ _ rfl n ≫ X.πE f₁ f₂ f₃ (n - 1) n (n + 1)
  let b := X.ιE f₁ f₂ f₃ (n - 1) n (n + 1) ≫ X.fromOpcycles f₂ f₃ _ rfl n
  have hab : a ≫ b = (X.H n).map (twoδ₁Toδ₀ f₁ f₂ _ rfl) ≫ (X.H n).map (twoδ₂Toδ₁ f₂ f₃ _ rfl) := by
    simp only [a, b, Category.assoc]
    rw [X.πE_ιE_assoc f₁ f₂ f₃ (n - 1) n (n + 1) (by omega) rfl, X.p_fromOpcycles, X.toCycles_i_assoc]
  obtain ⟨e⟩ := image_iso a b (T.res (hY _ _ h₀₁) (hY _ _ h₂₃) : T.h (p + q) (Y i₀) (Y i₂) →+ T.h (p + q) (Y i₁) (Y i₃))
    fun x => (congrArg (fun f => (AddCommGrpCat.Hom.hom f) x) hab).trans (T.res_res _ _ _ _ x)
  exact ⟨(X.spectralSequencePageXIso core r hr (p, q) i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ (n - 1) n (n + 1)
    rfl).addCommGroupIsoToAddEquiv.trans e⟩

/-- Images of restriction maps as graded pieces of the filtration by kernels. -/
lemma image_gr {F B C D : L} (hCF : C ≤ F) (hBC : B ≤ C) (hDB : D ≤ B) (n : ℤ) :
    Nonempty ((T.res hCF hDB : T.h n F B →+ T.h n C D).range ≃+
      (T.res (hBC.trans hCF) (le_refl D) : T.h n F D →+ T.h n B D).ker ⧸
        (T.res hCF (le_refl D) : T.h n F D →+ T.h n C D).ker.addSubgroupOf
          (T.res (hBC.trans hCF) (le_refl D) : T.h n F D →+ T.h n B D).ker) := by
  let f : (T.res (hBC.trans hCF) (le_refl D) : T.h n F D →+ T.h n B D).ker →+ T.h n C D :=
    (T.res hCF (le_refl D)).comp (AddSubgroup.subtype _)
  have hf : f.range = (T.res hCF hDB : T.h n F B →+ T.h n C D).range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := (T.ex₂ (hBC.trans hCF) hDB x.1).mp x.2
      refine ⟨z, ?_⟩
      change _ = T.res hCF (le_refl D) x.1
      rw [← hz, T.res_res]
    · rintro ⟨z, rfl⟩
      refine ⟨⟨T.res le_rfl hDB z, (T.ex₂ (hBC.trans hCF) hDB _).mpr ⟨z, rfl⟩⟩, ?_⟩
      exact T.res_res _ _ _ _ z
  exact ⟨((QuotientAddGroup.quotientKerEquivRange f).trans (AddEquiv.addSubgroupCongr hf)).symm⟩

end Spectral
/-! ### Assembly -/

/-- a restriction factoring through a trivial pair is zero -/
lemma res_factor {L : Type} [Lattice L] (T : Th L) {n : ℤ} {A B A' B' : L} (hA : A ≤ A') (hB : B ≤ B')
    (h : A ≤ B') (hF : B' ≤ A') (x : T.h n A' B') : T.res hA hB x = 0 := by
  have h1 : T.res hF le_rfl x = 0 := T.Z_self _ _ _
  rw [← T.res_res h hB hF le_rfl x, h1, map_zero]

section Final

open OMA.S_mo_277643 Finset

variable {V : Type} [Fintype V] [LinearOrder V] {K : SimplicialCx V} {E : Type} [TopologicalSpace E]
  {π : E → K.Space} (hπ : IsFibration π) (𝓣 : CohomologyTheory E)

lemma cl_empty_sub (e : E) (h : e ∈ π ⁻¹' Kset K (cl ∅)) : False := by
  have h : supp (π e).1 ⊆ ∅ := h
  exact (K.nonempty _ (π e).2.2.2).ne_empty (Finset.subset_empty.mp h)

/-- the cohomology of the part over a simplex, in the two notations -/
noncomputable def psi (q : ℤ) (σ : Finset V) :
    (cxTh 𝓣 π).h q (cl σ) (cl ∅) ≃+ 𝓣.on q (overSimplex π σ) where
  toFun := (setTh 𝓣).res (A := overSimplex π σ) (B := ∅) (fun _ h => h) (Set.empty_subset _)
  invFun := (setTh 𝓣).res (A' := overSimplex π σ) (B' := ∅) (fun _ h => h) (fun e h => (cl_empty_sub e h).elim)
  left_inv x := ((setTh 𝓣).res_res _ _ _ _ x).trans ((setTh 𝓣).res_id _ _ x)
  right_inv x := ((setTh 𝓣).res_res _ _ _ _ x).trans ((setTh 𝓣).res_id _ _ x)
  map_add' x y := ((setTh 𝓣).res (A := overSimplex π σ) (B := ∅) (fun _ h => h) (Set.empty_subset _)).map_add x y

lemma psi_res (q : ℤ) {σ τ : Finset V} (h : τ ⊆ σ) (x : (cxTh 𝓣 π).h q (cl σ) (cl ∅)) :
    psi 𝓣 q τ ((cxTh 𝓣 π).res (cl_mono h) le_rfl x) = restrFace 𝓣 π q h (psi 𝓣 q σ x) :=
  ((setTh 𝓣).res_res _ _ _ _ x).trans ((setTh 𝓣).res_res _ _ _ _ x).symm

include hπ in
lemma restrFace_bij (q : ℤ) {σ τ : Finset V} (h : τ ⊆ σ) (hσ : σ ∈ K.faces) (hτ : τ ∈ K.faces) :
    Function.Bijective (restrFace 𝓣 π q h) := by
  have h1 := face_bij (cx_Z hπ 𝓣) hσ h (K.nonempty τ hτ) q
  have h2 : (restrFace 𝓣 π q h : _ → _) ∘ psi 𝓣 q σ = psi 𝓣 q τ ∘ (cxTh 𝓣 π).res (cl_mono h) le_rfl :=
    funext fun x => (psi_res 𝓣 q h x).symm
  refine (Function.Bijective.of_comp_iff _ (psi 𝓣 q σ).bijective).mp ?_
  rw [h2]
  exact (psi 𝓣 q τ).bijective.comp h1

include hπ in
lemma restrFace_transport (q : ℤ) {σ τ : Finset V} (h : τ ⊆ σ) (hσ : σ ∈ K.faces) (hτ : τ ∈ K.faces)
    (y : 𝓣.on q (overSimplex π τ)) : restrFace 𝓣 π q h (transport 𝓣 π q h y) = y := by
  unfold transport
  rw [dif_pos (restrFace_bij hπ 𝓣 q h hσ hτ)]
  exact (AddEquiv.ofBijective (restrFace 𝓣 π q h) (restrFace_bij hπ 𝓣 q h hσ hτ)).apply_symm_apply y

include hπ in
lemma fibre_bij (q : ℤ) (σ : Finset V) (b : K.Space) (h : π ⁻¹' {b} ⊆ overSimplex π σ) (hσ : σ ∈ K.faces)
    (hb : supp b.1 ⊆ σ) : Function.Bijective (𝓣.restr q h) := by
  have hz : (setTh 𝓣).Z (overSimplex π σ) (π ⁻¹' {b}) :=
    star_Z hπ 𝓣 hσ b hb {b} (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hb) rfl (by
      intro x hx t y hy
      rw [Set.mem_singleton_iff] at hx ⊢
      subst hx
      exact Subtype.ext (funext fun i => by rw [hy i]; ring))
  exact (setTh 𝓣).res_bij h (Set.empty_subset _) hz q

/-- the first page of the spectral sequence as cochains, on the skeleta -/
noncomputable def Theta {k q n : ℤ} (e : q + k = n) :
    (cxTh 𝓣 π).h n (sk K (k + 1)) (sk K k) ≃+ Cochains 𝓣 π q k :=
  (AddEquiv.ofBijective _ (Phi_bij (cx_exc hπ 𝓣) (cx_Z hπ 𝓣) e)).trans
    (AddEquiv.piCongrRight fun σ : Simplex K k => psi 𝓣 q σ.1)

lemma Theta_apply {k q n : ℤ} (e : q + k = n) (x : (cxTh 𝓣 π).h n (sk K (k + 1)) (sk K k)) (σ : Simplex K k) :
    Theta hπ 𝓣 e x σ = psi 𝓣 q σ.1 (Phi (cx_exc hπ 𝓣) (cx_Z hπ 𝓣) e x σ) := rfl

lemma Theta_δ {k q m n : ℤ} (e : q + k = m) (e₂ : m + 1 = n) (e₃ : q + (k + 1) = n)
    (x : (cxTh 𝓣 π).h m (sk K (k + 1)) (sk K k)) :
    Theta hπ 𝓣 e₃ ((cxTh 𝓣 π).δ e₂ (sk_mono (by omega)) (sk_mono (by omega)) x) =
      coboundary 𝓣 π q k (Theta hπ 𝓣 e x) := by
  classical
  funext σ
  rw [Theta_apply, Phi_δ (cx_exc hπ 𝓣) (cx_Z hπ 𝓣) e e₂ e₃ x
    (fun {σ τ} h => ((psi 𝓣 q σ).symm.toAddMonoidHom.comp (transport 𝓣 π q h)).comp (psi 𝓣 q τ).toAddMonoidHom)
    (fun {σ τ} h hσ hτ y => by
      refine (psi 𝓣 q τ).injective ?_
      rw [psi_res]
      refine (congrArg (restrFace 𝓣 π q h) ((psi 𝓣 q σ).apply_symm_apply _)).trans ?_
      exact restrFace_transport hπ 𝓣 q h hσ hτ _) σ, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : τ.1 ⊆ σ.1
  · rw [dif_pos h, dif_pos h, map_zsmul]
    congr 1
    exact (psi 𝓣 q σ.1).apply_symm_apply _
  · rw [dif_neg h, dif_neg h, map_zero]

include hπ in
lemma coboundary_coboundary (q p : ℤ) (c : Cochains 𝓣 π q p) :
    coboundary 𝓣 π q (p + 1) (coboundary 𝓣 π q p c) = 0 := by
  obtain ⟨x, rfl⟩ := (Theta hπ 𝓣 (rfl : q + p = q + p)).surjective c
  rw [← Theta_δ hπ 𝓣 rfl (by ring : q + p + 1 = q + (p + 1)) rfl,
    ← Theta_δ hπ 𝓣 rfl (by ring : q + (p + 1) + 1 = q + (p + 1 + 1)) rfl,
    Th.δ_δ (T := cxTh 𝓣 π) (sk_mono (by omega)) (sk_mono (by omega)) (sk_mono (by omega)), map_zero]

/-- the filtration by the skeleta -/
noncomputable def Y (K : SimplicialCx V) (i : ℤ) : LS V := sk K (-i)

lemma hY (i j : ℤ) (h : i ≤ j) : Y K j ≤ Y K i := sk_mono (by omega)

/-- the first page as cochains -/
noncomputable def Xi (p q : ℤ) (i₁ i₂ : ℤ) (h₁ : i₁ = - p - 1) (h₂ : i₂ = - p) :
    (((SS (cxTh 𝓣 π) (Y K) hY).page 1).X (p, q) : AddCommGrpCat.{0}) ≃+ Cochains 𝓣 π q p :=
  ((P1 (cxTh 𝓣 π) (Y K) hY (p, q) i₁ i₂ h₁ h₂ (p + q) rfl).trans
    { toFun := (cxTh 𝓣 π).res (sk_mono (by omega) : sk K (p + 1) ≤ Y K i₁) (sk_mono (by omega) : sk K p ≤ Y K i₂)
      invFun := (cxTh 𝓣 π).res (sk_mono (by omega) : Y K i₁ ≤ sk K (p + 1)) (sk_mono (by omega) : Y K i₂ ≤ sk K p)
      left_inv := fun x => ((cxTh 𝓣 π).res_res _ _ _ _ x).trans ((cxTh 𝓣 π).res_id _ _ x)
      right_inv := fun x => ((cxTh 𝓣 π).res_res _ _ _ _ x).trans ((cxTh 𝓣 π).res_id _ _ x)
      map_add' := map_add _ }).trans (Theta hπ 𝓣 (add_comm q p))

lemma Xi_apply (p q : ℤ) (i₁ i₂ : ℤ) (h₁ : i₁ = - p - 1) (h₂ : i₂ = - p)
    (x : (((SS (cxTh 𝓣 π) (Y K) hY).page 1).X (p, q) : AddCommGrpCat.{0})) :
    Xi hπ 𝓣 p q i₁ i₂ h₁ h₂ x = Theta hπ 𝓣 (add_comm q p)
      ((cxTh 𝓣 π).res (sk_mono (by omega) : sk K (p + 1) ≤ Y K i₁) (sk_mono (by omega) : sk K p ≤ Y K i₂)
        (P1 (cxTh 𝓣 π) (Y K) hY (p, q) i₁ i₂ h₁ h₂ (p + q) rfl x)) := rfl

lemma Xi_d (p q : ℤ) (x : (((SS (cxTh 𝓣 π) (Y K) hY).page 1).X (p, q) : AddCommGrpCat.{0})) :
    Xi hπ 𝓣 (p + 1) q (- (p + 1) - 1) (- p - 1) rfl (by ring)
      (((SS (cxTh 𝓣 π) (Y K) hY).page 1).d (p, q) (p + 1, q) x) =
      coboundary 𝓣 π q p (Xi hπ 𝓣 p q (- p - 1) (- p) rfl rfl x) := by
  have hd := P1_d (cxTh 𝓣 π) (Y K) hY (p, q) (p + 1, q) (by simp [ComplexShape.up']) (- (p + 1) - 1) (- p - 1) (- p)
    rfl rfl (by ring) rfl (p + q) (p + 1 + q) rfl (by ring) rfl (by omega) (by omega) x
  rw [Xi_apply, hd, Xi_apply, ← Theta_δ hπ 𝓣 (add_comm q p) (by ring : p + q + 1 = p + 1 + q) (add_comm q (p + 1))]
  congr 1
  exact (cxTh 𝓣 π).δ_res _ _ _ _ _ _ _ _ _

lemma mem_coboundaryTo (q p : ℤ) (c : Cochains 𝓣 π q (p + 1)) :
    c ∈ coboundaryTo 𝓣 π q (p + 1) ↔ ∃ b, coboundary 𝓣 π q p b = c := by
  have : {c : Cochains 𝓣 π q (p + 1) | ∃ (p' : ℤ) (h : p' + 1 = p + 1) (b : Cochains 𝓣 π q p'),
      c = h ▸ coboundary 𝓣 π q p' b} = ((coboundary 𝓣 π q p).range : Set (Cochains 𝓣 π q (p + 1))) := by
    ext c
    constructor
    · rintro ⟨p', h, b, hb⟩
      obtain rfl : p' = p := by omega
      exact ⟨b, hb.symm⟩
    · rintro ⟨b, hb⟩
      exact ⟨p, rfl, b, hb.symm⟩
  rw [coboundaryTo, this, AddSubgroup.closure_eq]
  rfl

include hπ in
lemma second_page (p q : ℤ) :
    Nonempty ((((SS (cxTh 𝓣 π) (Y K) hY).page 2).X (p, q) : AddCommGrpCat.{0}) ≃+ LocalCohomology 𝓣 π q p) := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by ring⟩
  have hX : ∀ x, Xi hπ 𝓣 (p + 1) q (- (p + 1) - 1) (- p - 1) rfl (by ring) x =
      Xi hπ 𝓣 (p + 1) q (- (p + 1) - 1) (- (p + 1)) rfl rfl x := by
    intro x
    rw [Xi_apply, Xi_apply]
    congr 1
    rw [P1_cast (cxTh 𝓣 π) (Y K) hY (p + 1, q) (- (p + 1) - 1) (- (p + 1)) (- (p + 1) - 1) (- p - 1) rfl rfl rfl
      (by ring) _ rfl le_rfl (sk_mono (by omega))]
    exact (cxTh 𝓣 π).res_res _ _ _ _ _
  refine page2 (cxTh 𝓣 π) (Y K) hY (p, q) (p + 1, q) (p + 1 + 1, q) (by simp [ComplexShape.up'])
    (by simp [ComplexShape.up']) (Xi hπ 𝓣 (p + 1) q (- (p + 1) - 1) (- (p + 1)) rfl rfl) _ _ (fun x => ?_) fun x => ?_
  · rw [AddMonoidHom.mem_ker, ← Xi_d]
    exact (map_eq_zero_iff _ (AddEquiv.injective _)).symm
  · rw [mem_coboundaryTo, ← hX]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (Xi_d hπ 𝓣 p q y).symm⟩
    · rintro ⟨b, hb⟩
      obtain ⟨y, rfl⟩ := (Xi hπ 𝓣 p q (- p - 1) (- p) rfl rfl).surjective b
      rw [← Xi_d] at hb
      exact ⟨y, (Xi hπ 𝓣 (p + 1) q (- (p + 1) - 1) (- p - 1) rfl (by ring)).injective hb⟩

/-! ### Convergence -/

lemma supp_card (e : E) : 1 ≤ (supp (π e).1).card ∧ (supp (π e).1).card ≤ Fintype.card V :=
  ⟨Finset.card_pos.mpr (K.nonempty _ (π e).2.2.2), Finset.card_le_univ _⟩

lemma over_sk (k : ℤ) : π ⁻¹' Kset K (sk K k) = overSkeleton π (k - 1) := by
  ext e
  constructor
  · rintro (h | h)
    · exact absurd h (K.nonempty _ (π e).2.2.2).ne_empty
    · have := h.2
      change ((supp (π e).1).card : ℤ) ≤ k - 1 + 1
      omega
  · intro h
    have h : ((supp (π e).1).card : ℤ) ≤ k - 1 + 1 := h
    exact Or.inr ⟨(π e).2.2.2, by omega⟩

lemma skel_low {p : ℤ} (h : p ≤ -1) : overSkeleton π p = ∅ := by
  ext e
  refine ⟨fun he => ?_, fun he => he.elim⟩
  have he : ((supp (π e).1).card : ℤ) ≤ p + 1 := he
  have := (supp_card (π := π) e).1
  omega

lemma skel_high {p : ℤ} (h : (Fintype.card V : ℤ) ≤ p + 1) : overSkeleton π p = Set.univ := by
  ext e
  refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
  have := (supp_card (π := π) e).2
  change ((supp (π e).1).card : ℤ) ≤ p + 1
  omega

lemma Fil_anti (n p : ℤ) : Fil 𝓣 π n (p + 1) ≤ Fil 𝓣 π n p := by
  intro x hx
  have hsub : overSkeleton π (p - 1) ⊆ overSkeleton π (p + 1 - 1) := fun e he => by
    have he : ((supp (π e).1).card : ℤ) ≤ p - 1 + 1 := he
    change ((supp (π e).1).card : ℤ) ≤ p + 1 - 1 + 1
    omega
  have hx : (setTh 𝓣).res (Set.subset_univ (overSkeleton π (p + 1 - 1))) (le_refl (∅ : Set E)) x = 0 := hx
  change (setTh 𝓣).res (Set.subset_univ (overSkeleton π (p - 1))) (le_refl (∅ : Set E)) x = 0
  rw [← (setTh 𝓣).res_res hsub le_rfl (Set.subset_univ _) le_rfl x, hx, map_zero]

lemma Fil_low (n p : ℤ) (h : p ≤ 0) : Fil 𝓣 π n p = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have gen : ∀ (S : Set E) (hS : S = ∅) (y : (setTh 𝓣).h n S ∅), y = 0 := by
    intro S hS; subst hS; exact (setTh 𝓣).Z_self _ n
  exact gen _ (skel_low (by omega)) _

lemma Fil_high (n p : ℤ) (h : (Fintype.card V : ℤ) ≤ p) : Fil 𝓣 π n p = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have gen : ∀ (S : Set E) (hS : S = Set.univ), (setTh 𝓣).res (Set.subset_univ S) (le_refl (∅ : Set E)) x = 0 → x = 0 := by
    intro S hS h; subst hS; exact ((setTh 𝓣).res_id _ _ x).symm.trans h
  exact gen _ (skel_high (by omega)) hx

lemma gr_transport (n p : ℤ) (F B C D : Set E) (hF : F = Set.univ) (hB : B = overSkeleton π (p - 1))
    (hC : C = overSkeleton π (p + 1 - 1)) (hD : D = ∅) (hCF : C ≤ F) (hBC : B ≤ C) :
    Nonempty (((setTh 𝓣).res (hBC.trans hCF) (le_refl D) : (setTh 𝓣).h n F D →+ (setTh 𝓣).h n B D).ker ⧸
        ((setTh 𝓣).res hCF (le_refl D) : (setTh 𝓣).h n F D →+ (setTh 𝓣).h n C D).ker.addSubgroupOf
          ((setTh 𝓣).res (hBC.trans hCF) (le_refl D) : (setTh 𝓣).h n F D →+ (setTh 𝓣).h n B D).ker ≃+
      Fil 𝓣 π n p ⧸ (Fil 𝓣 π n (p + 1)).addSubgroupOf (Fil 𝓣 π n p)) := by
  subst hF hB hC hD
  exact ⟨AddEquiv.refl _⟩

lemma limit_page (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) (h : (Fintype.card V : ℤ) < r) :
    Nonempty ((((SS (cxTh 𝓣 π) (Y K) hY).page r hr).X (p, q) : AddCommGrpCat.{0}) ≃+
      Fil 𝓣 π (p + q) p ⧸ (Fil 𝓣 π (p + q) (p + 1)).addSubgroupOf (Fil 𝓣 π (p + q) p)) := by
  obtain ⟨e₁⟩ := page_image (cxTh 𝓣 π) (Y K) hY r hr p q (- p - r) (- p - 1) (- p) (- p + r - 1) rfl rfl rfl rfl
    (by omega) (by omega)
  have o0 : π ⁻¹' Kset K (Y K (- p - r)) = overSkeleton π (p + r - 1) := by
    rw [Y, over_sk]; congr 1; ring
  have o1 : π ⁻¹' Kset K (Y K (- p - 1)) = overSkeleton π (p + 1 - 1) := by
    rw [Y, over_sk]; congr 1; ring
  have o2 : π ⁻¹' Kset K (Y K (- p)) = overSkeleton π (p - 1) := by
    rw [Y, over_sk]; congr 1; ring
  have o3 : π ⁻¹' Kset K (Y K (- p + r - 1)) = overSkeleton π (p - r) := by
    rw [Y, over_sk]; congr 1; ring
  by_cases hp : 0 ≤ p ∧ p < Fintype.card V
  · obtain ⟨e₂⟩ := image_gr (cxTh 𝓣 π) (hY (K := K) (- p - r) (- p - 1) (by omega)) (hY (- p - 1) (- p) (by omega))
      (hY (- p) (- p + r - 1) (by omega)) (p + q)
    obtain ⟨e₃⟩ := gr_transport 𝓣 (p + q) p _ _ _ _ (o0.trans (skel_high (by omega))) o2 o1
      (o3.trans (skel_low (by omega))) (fun _ h => hY (K := K) (- p - r) (- p - 1) (by omega) h)
      (fun _ h => hY (K := K) (- p - 1) (- p) (by omega) h)
    exact ⟨(e₁.trans e₂).trans e₃⟩
  · have hs : overSkeleton π (p + 1 - 1) = overSkeleton π (p - 1) := by
      rcases not_and_or.mp hp with hp | hp
      · rw [skel_low (by omega), skel_low (by omega)]
      · rw [skel_high (by omega), skel_high (by omega)]
    have hle : π ⁻¹' Kset K (Y K (- p - 1)) ⊆ π ⁻¹' Kset K (Y K (- p)) := by rw [o1, o2, hs]
    have s1 : Subsingleton ((cxTh 𝓣 π).res (hY (K := K) (- p - r) (- p - 1) (by omega)) (hY (- p) (- p + r - 1) (by omega)) :
        (cxTh 𝓣 π).h (p + q) (Y K (- p - r)) (Y K (- p)) →+
          (cxTh 𝓣 π).h (p + q) (Y K (- p - 1)) (Y K (- p + r - 1))).range := by
      refine ⟨fun a b => ?_⟩
      have hz : ∀ x : (cxTh 𝓣 π).h (p + q) (Y K (- p - r)) (Y K (- p)),
          (cxTh 𝓣 π).res (hY (K := K) (- p - r) (- p - 1) (by omega)) (hY (- p) (- p + r - 1) (by omega)) x = 0 := by
        intro x
        have hF : π ⁻¹' Kset K (Y K (- p)) ⊆ π ⁻¹' Kset K (Y K (- p - r)) := fun _ h =>
          hY (K := K) (- p - r) (- p) (by omega) h
        exact res_factor (setTh 𝓣) _ (fun _ h => hY (K := K) (- p) (- p + r - 1) (by omega) h) hle hF x
      obtain ⟨a, x, rfl⟩ := a
      obtain ⟨b, y, rfl⟩ := b
      exact Subtype.ext ((hz x).trans (hz y).symm)
    have hFil : Fil 𝓣 π (p + q) (p + 1) = Fil 𝓣 π (p + q) p := by
      have gen : ∀ S S' : Set E, S = S' → ((setTh 𝓣).res (Set.subset_univ S) (le_refl (∅ : Set E)) :
          (setTh 𝓣).h (p + q) Set.univ ∅ →+ _).ker =
          ((setTh 𝓣).res (Set.subset_univ S') (le_refl (∅ : Set E)) :
          (setTh 𝓣).h (p + q) Set.univ ∅ →+ _).ker := by
        intro S S' h; subst h; rfl
      exact gen _ _ hs
    have s2 : Subsingleton (Fil 𝓣 π (p + q) p ⧸ (Fil 𝓣 π (p + q) (p + 1)).addSubgroupOf (Fil 𝓣 π (p + q) p)) := by
      rw [hFil, AddSubgroup.addSubgroupOf_self]
      exact QuotientAddGroup.subsingleton_quotient_top
    exact ⟨e₁.trans
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _ }⟩

end Final

end OMA.P277643

open OMA.S_mo_277643 OMA.P277643 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_277643.main := by
  intro V _ _ K E _ π hπ 𝓣
  refine ⟨fun q σ τ h hσ hτ => restrFace_bij hπ 𝓣 q h hσ hτ, fun q σ b h hσ hb => fibre_bij hπ 𝓣 q σ b h hσ hb,
    coboundary_coboundary hπ 𝓣, Fil_anti 𝓣, Fil_low 𝓣, Fil_high 𝓣, SS (cxTh 𝓣 π) (Y K) hY, fun p q => ?_,
    second_page hπ 𝓣, limit_page 𝓣⟩
  exact ⟨Xi hπ 𝓣 p q (- p - 1) (- p) rfl rfl⟩
