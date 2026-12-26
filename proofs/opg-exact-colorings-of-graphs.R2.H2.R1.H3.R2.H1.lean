import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H2_R1_H3_R2
import Mathlib

/-!
# Erickson's Exact Coloring Conjecture in the Strip `5*m < 2*c ≤ 6*m`

Proves `OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1_H3_R2.H1` using:
1. Deterministic `q`-layer affine-strip colorings on `B` inside `K_{a, b}` (via Pigeonhole on `ZMod L`),
   plus flexible bipartite (`d = 0, 1`) and 3-partite finite pattern constructions.
2. A CRT + Pigeonhole prime sieve choosing marker counts `d` avoiding small prime divisors of `m - h - d`.
3. Analytic prime-case analysis for all `m ≥ 1711` (and most smaller `m`):
   - `p ≥ 320`: 4 calls to Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`),
   - `17 ≤ p < 320`: verified prime-subset product bound,
   - small prime/power cases `2, 4, 5, 7, 3, 8, 11, 13` with `q ∈ {3, 4}`.
4. Compact certified witnesses for the remaining bounded cases (`m < 1711`).
-/

namespace EricksonStripH1

open Finset
open scoped Sym2
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2

-- ## Module 1: Generic Finite Pattern Avoidance & q-Layer Affine Strip

lemma mem_palette_iff {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edge : V → V → C) (bg col : C) (U : Finset V) :
    col ∈ insert bg (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2) ↔
      col = bg ∨ ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ edge u v = col := by
  simp only [mem_insert, mem_image, mem_filter, mem_product, Prod.exists]
  aesop

/-- Transfer a symmetric coloring on `Option V` with palette type `C` of cardinality `c`
to `¬ P c m` via `explicitPattern_avoids`. -/
theorem avoid_of_edge {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {c m : ℕ} (hc : Fintype.card C = c)
    (edge : Option V → Option V → C) (hsym : ∀ u v, edge u v = edge v u)
    (hfull : ∀ col : C, col = edge none none ∨ ∃ u v : Option V, u ≠ v ∧ edge u v = col)
    (havoid : ∀ U : Finset (Option V), none ∈ U →
      (insert (edge none none)
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)).card ≠ m) :
    ¬ P c m := by
  classical
  let eV : Option (Fin (Fintype.card V)) ≃ Option V := (Fintype.equivFin V).symm.optionCongr
  let eC : C ≃ Fin c := Fintype.equivFinOfCardEq hc
  let code : Sym2 (Option (Fin (Fintype.card V))) → Fin c :=
    Sym2.lift ⟨fun u v => eC (edge (eV u) (eV v)), fun u v => congrArg eC (hsym _ _)⟩
  let pal (U : Finset (Option V)) : Finset C :=
    insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
  let pal' (U : Finset (Option (Fin (Fintype.card V)))) : Finset (Fin c) :=
    insert (code s(none, none)) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))
  have heV_none : eV none = none := rfl
  have hpal_eq (U : Finset (Option (Fin (Fintype.card V)))) :
      pal' U = (pal (U.image eV)).image eC := by
    ext col
    dsimp only [pal', pal]
    rw [mem_palette_iff (fun u v => code s(u, v)), mem_image]
    constructor
    · rintro (rfl | ⟨u, hu, v, hv, huv, rfl⟩)
      · exact ⟨edge none none, mem_insert_self _ _, rfl⟩
      · refine ⟨edge (eV u) (eV v), ?_, rfl⟩
        rw [mem_palette_iff]
        exact Or.inr ⟨eV u, mem_image_of_mem eV hu, eV v, mem_image_of_mem eV hv,
          eV.injective.ne huv, rfl⟩
    · rintro ⟨col0, hcol0, rfl⟩
      rw [mem_palette_iff] at hcol0
      rcases hcol0 with rfl | ⟨u', hu', v', hv', huv', rfl⟩
      · exact Or.inl rfl
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hv'
        exact Or.inr ⟨u, hu, v, hv, fun h => huv' (congrArg eV h), rfl⟩
  apply explicitPattern_avoids code
  · change pal' univ = univ
    rw [hpal_eq, Finset.image_univ_equiv]
    have hpal_univ : pal univ = univ := by
      ext col
      simp only [mem_univ, iff_true, pal, mem_palette_iff]
      rcases hfull col with rfl | ⟨u, v, huv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, trivial, v, trivial, huv, rfl⟩
    rw [hpal_univ, Finset.image_univ_equiv]
  · intro U hU
    change (pal' U).card ≠ m
    rw [hpal_eq, card_image_of_injective _ eC.injective]
    exact havoid (U.image eV) (heV_none ▸ mem_image_of_mem eV hU)

/-- Slope-based marker coloring on `Fin q × Fin L` producing `d ≤ L` pairwise edge-disjoint
`K_q`-factors whenever `1, ..., q - 1` are all coprime to `L`. -/
def stripSlope {q L d : ℕ} [NeZero L] (u v : Fin q × Fin L) : Option (Fin d) :=
  if u.1 < v.1 then
    let diff : ZMod L := (v.2.val : ZMod L) - (u.2.val : ZMod L)
    let step : ZMod L := ((v.1.val - u.1.val : ℕ) : ZMod L)
    let slope : ZMod L := diff * step⁻¹
    if hs : slope.val < d then some ⟨slope.val, hs⟩ else none
  else if v.1 < u.1 then
    let diff : ZMod L := (u.2.val : ZMod L) - (v.2.val : ZMod L)
    let step : ZMod L := ((u.1.val - v.1.val : ℕ) : ZMod L)
    let slope : ZMod L := diff * step⁻¹
    if hs : slope.val < d then some ⟨slope.val, hs⟩ else none
  else none

lemma stripSlope_symm {q L d : ℕ} [NeZero L] (u v : Fin q × Fin L) :
    stripSlope (d := d) u v = stripSlope (d := d) v u := by
  unfold stripSlope
  by_cases h1 : u.1 < v.1
  · have h2 : ¬ v.1 < u.1 := not_lt_of_gt h1
    simp [h1, h2]
  · by_cases h2 : v.1 < u.1
    · simp [h1, h2]
    · simp [h1, h2]

lemma stripSlope_eq_some_of_fiber {q L d : ℕ} [NeZero L]
    (hcop : ∀ r : ℕ, 1 ≤ r → r < q → Nat.Coprime r L)
    (hdL : d ≤ L) {u v : Fin q × Fin L} (huv : u ≠ v) (col : Fin d)
    (hfiber : (u.2.val : ZMod L) - (u.1.val : ZMod L) * (col.val : ZMod L) =
              (v.2.val : ZMod L) - (v.1.val : ZMod L) * (col.val : ZMod L)) :
    stripSlope (d := d) u v = some col := by
  have hne1 : u.1 ≠ v.1 := by
    intro h1
    apply huv
    have h2z : (u.2.val : ZMod L) = (v.2.val : ZMod L) := by
      rw [h1] at hfiber
      exact sub_left_inj.mp hfiber
    have h2 : u.2.val = v.2.val := by
      have hval := congrArg ZMod.val h2z
      rw [ZMod.val_natCast_of_lt u.2.isLt, ZMod.val_natCast_of_lt v.2.isLt] at hval
      exact hval
    exact Prod.ext h1 (Fin.ext h2)
  have hcol_val : ((col.val : ZMod L)).val = col.val :=
    ZMod.val_natCast_of_lt (lt_of_lt_of_le col.isLt hdL)
  have solve_ordered : ∀ {a b : Fin q × Fin L}, a.1 < b.1 →
      (a.2.val : ZMod L) - (a.1.val : ZMod L) * (col.val : ZMod L) =
      (b.2.val : ZMod L) - (b.1.val : ZMod L) * (col.val : ZMod L) →
      (((b.2.val : ZMod L) - (a.2.val : ZMod L)) * (((b.1.val - a.1.val : ℕ) : ZMod L))⁻¹) =
        (col.val : ZMod L) := by
    intro a b hab hf
    set r : ℕ := b.1.val - a.1.val
    have hr1 : 1 ≤ r := by omega
    have hrq : r < q := by have := b.1.isLt; omega
    have hunit : IsUnit ((r : ℕ) : ZMod L) :=
      (ZMod.isUnit_iff_coprime r L).mpr (hcop r hr1 hrq)
    have hmul : (b.2.val : ZMod L) - (a.2.val : ZMod L) = (r : ZMod L) * (col.val : ZMod L) := by
      have hcast : ((b.1.val : ℕ) : ZMod L) - ((a.1.val : ℕ) : ZMod L) = (r : ZMod L) := by
        have hle : a.1.val ≤ b.1.val := hab.le
        rw [← Nat.cast_sub hle]
      calc (b.2.val : ZMod L) - (a.2.val : ZMod L)
          = ((b.1.val : ZMod L) - (a.1.val : ZMod L)) * (col.val : ZMod L) := by
              linear_combination -hf
        _ = (r : ZMod L) * (col.val : ZMod L) := by rw [hcast]
    rw [hmul, mul_comm (r : ZMod L), mul_assoc, ZMod.mul_inv_of_unit _ hunit, mul_one]
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hsol := solve_ordered hlt hfiber
    unfold stripSlope
    simp only [hlt, ↓reduceIte, hsol, hcol_val, col.isLt, ↓reduceDIte, Fin.eta]
  · have hsol := solve_ordered hgt hfiber.symm
    have hnot : ¬ u.1 < v.1 := not_lt_of_gt hgt
    unfold stripSlope
    simp only [hnot, hgt, ↓reduceIte, hsol, hcol_val, col.isLt, ↓reduceDIte, Fin.eta]

lemma strip_all_markers {q L e d : ℕ} [NeZero L]
    (hcop : ∀ r : ℕ, 1 ≤ r → r < q → Nat.Coprime r L) (hdL : d ≤ L)
    (T : Finset ((Fin q × Fin L) ⊕ Fin e)) (hT : L + e < T.card) (col : Fin d) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧
      ∃ p q' : Fin q × Fin L, u = Sum.inl p ∧ v = Sum.inl q' ∧ stripSlope (d := d) p q' = some col := by
  classical
  let T0 : Finset (Fin q × Fin L) := (univ : Finset (Fin q × Fin L)).filter fun p => Sum.inl p ∈ T
  let T1 : Finset (Fin e) := (univ : Finset (Fin e)).filter fun r => Sum.inr r ∈ T
  have hcard : T.card = T0.card + T1.card := by
    have hunion : T = T0.image Sum.inl ∪ T1.image Sum.inr := by
      ext x
      cases x with
      | inl p => simp [T0, T1]
      | inr r => simp [T0, T1]
    have hdisj : Disjoint (T0.image Sum.inl) (T1.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨p, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨r, _, hr⟩ := mem_image.mp hx2
      cases hr
    rw [hunion, card_union_of_disjoint hdisj,
      card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
  have hT1 : T1.card ≤ e := by
    simpa [Fintype.card_fin] using card_le_univ T1
  have hT0 : (univ : Finset (ZMod L)).card < T0.card := by
    rw [card_univ, ZMod.card L]
    omega
  let f : Fin q × Fin L → ZMod L := fun p => (p.2.val : ZMod L) - (p.1.val : ZMod L) * (col.val : ZMod L)
  obtain ⟨p, hp, q', hq', hpq, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hT0 (fun _ _ => mem_univ _)
  refine ⟨Sum.inl p, (mem_filter.mp hp).2, Sum.inl q', (mem_filter.mp hq').2,
    fun h => hpq (Sum.inl.inj h), p, q', rfl, rfl, ?_⟩
  exact stripSlope_eq_some_of_fiber hcop hdL hpq col hfeq

lemma strip_surjective {q L d : ℕ} [NeZero L]
    (hq : 2 ≤ q) (hcop : ∀ r : ℕ, 1 ≤ r → r < q → Nat.Coprime r L) (hdL : d ≤ L) (col : Fin d) :
    ∃ p q' : Fin q × Fin L, p ≠ q' ∧ stripSlope (d := d) p q' = some col := by
  let p : Fin q × Fin L := (⟨0, by omega⟩, ⟨0, NeZero.pos L⟩)
  let q' : Fin q × Fin L := (⟨1, by omega⟩, ⟨col.val, lt_of_lt_of_le col.isLt hdL⟩)
  have hpq : p ≠ q' := by
    intro h
    have := congrArg (fun z : Fin q × Fin L => z.1.val) h
    norm_num [p, q'] at this
  refine ⟨p, q', hpq, stripSlope_eq_some_of_fiber hcop hdL hpq col ?_⟩
  simp [p, q']

/-- Edge coloring mode on the left side `A` of size `a`. -/
inductive ModeA : Type
  | empty : ModeA
  | rainbow : ModeA
  | mono : ModeA
  deriving DecidableEq

def ModeA.val (mA : ModeA) (x : ℕ) : ℕ :=
  match mA with
  | .empty => 0
  | .rainbow => x.choose 2
  | .mono => if 2 ≤ x then 1 else 0

def ModeA.Col (mA : ModeA) (a : ℕ) : Type :=
  match mA with
  | .empty => Empty
  | .rainbow => { p : Finset (Fin a) // p.card = 2 }
  | .mono => Unit

instance instFintypeModeACol (mA : ModeA) (a : ℕ) : Fintype (mA.Col a) := by
  cases mA <;> dsimp [ModeA.Col] <;> infer_instance

instance instDecEqModeACol (mA : ModeA) (a : ℕ) : DecidableEq (mA.Col a) := by
  cases mA <;> dsimp [ModeA.Col] <;> infer_instance

lemma ModeA.card_col (mA : ModeA) {a : ℕ} (ha2 : mA = .mono → 2 ≤ a) :
    Fintype.card (mA.Col a) = mA.val a := by
  cases mA with
  | empty =>
    dsimp only [ModeA.Col, ModeA.val]
    exact Fintype.card_empty
  | rainbow =>
    simp only [ModeA.Col, ModeA.val]
    have hsub : Fintype.card { p : Finset (Fin a) // p.card = 2 } =
        ((univ : Finset (Fin a)).powersetCard 2).card := by
      rw [Fintype.card_subtype]
      congr 1; ext s; simp
    rw [hsub, card_powersetCard, card_univ, Fintype.card_fin]
  | mono =>
    simp [ModeA.Col, ModeA.val, ha2 rfl]

def edgeAMode (mA : ModeA) {a : ℕ} (u v : Fin a) (huv : u ≠ v) : Option (mA.Col a) :=
  match mA with
  | .empty => none
  | .rainbow => some ⟨{u, v}, card_pair huv⟩
  | .mono => some ()

lemma edgeAMode_symm (mA : ModeA) {a : ℕ} (u v : Fin a) (huv : u ≠ v) :
    edgeAMode mA u v huv = edgeAMode mA v u (Ne.symm huv) := by
  cases mA with
  | empty => rfl
  | rainbow =>
    dsimp only [edgeAMode]
    congr 1
    exact Subtype.ext (pair_comm u v)
  | mono => rfl

/-- Master `q`-layer affine strip avoidance theorem on `K_{a, b}` with `b = q * L + e`,
`d` marker colors inside `B` (`d ≤ L`), base `h ∈ {1, 2}`, and `mA : ModeA`. -/
theorem avoid_qlayer {c m q a L e d h : ℕ} {mA : ModeA}
    (hq : 2 ≤ q) (hL : 0 < L) (hdL : d ≤ L)
    (hcop : ∀ r : ℕ, 1 ≤ r → r < q → Nat.Coprime r L)
    (hh : h = 1 ∨ h = 2) (ha2 : mA = .mono → 2 ≤ a)
    (hc : c = h + mA.val a + d + a * (q * L + e))
    (h0 : h + d < m)
    (hA_alone : ∀ x : ℕ, x ≤ a → 1 + mA.val x ≠ m)
    (hsmall : ∀ x : ℕ, 1 ≤ x → x ≤ a → h + d + mA.val x + x * (L + e) < m)
    (hdiv : ∀ x : ℕ, 1 ≤ x → x ≤ a → ∀ y : ℕ, L + e < y → y ≤ q * L + e →
      h + d + mA.val x + x * y ≠ m) :
    ¬ P c m := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  let B := (Fin q × Fin L) ⊕ Fin e
  let V := Fin a ⊕ B
  let C := Fin h ⊕ mA.Col a ⊕ Fin d ⊕ (Fin a × B)
  have hB_card : Fintype.card B = q * L + e := by simp [B]
  have hC_card : Fintype.card C = c := by
    simp only [C, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      ModeA.card_col mA ha2, hB_card, hc]
    ring
  have hh1 : 1 ≤ h := by rcases hh with rfl | rfl <;> omega
  let bg : C := Sum.inl ⟨0, by omega⟩
  let mark : C := Sum.inl ⟨h - 1, by omega⟩
  have hbg_mark : ∀ z : Fin h, Sum.inl z = bg ∨ Sum.inl z = mark := by
    intro z
    rcases hh with rfl | rfl
    · left; dsimp only [bg]; congr 1; ext; have := z.isLt; omega
    · by_cases hz : z.val = 0
      · left; dsimp only [bg]; congr 1; exact Fin.ext hz
      · right; dsimp only [mark]; congr 1; apply Fin.ext; dsimp; have hzlt : z.val < 2 := z.isLt; omega
  let edgeA (u v : Fin a) : C :=
    if huv : u = v then bg
    else match edgeAMode mA u v huv with
    | none => bg
    | some col => Sum.inr (Sum.inl col)
  have edgeA_symm (u v : Fin a) : edgeA u v = edgeA v u := by
    by_cases huv : u = v
    · subst v; rfl
    · simp only [edgeA, dif_neg huv, dif_neg (Ne.symm huv), edgeAMode_symm mA u v huv]
  let edgeB : B → B → C
    | Sum.inl p, Sum.inl q' =>
      match stripSlope (d := d) p q' with
      | some col => Sum.inr (Sum.inr (Sum.inl col))
      | none => bg
    | _, _ => bg
  have edgeB_symm (u v : B) : edgeB u v = edgeB v u := by
    cases u <;> cases v <;> simp only [edgeB]
    rw [stripSlope_symm]
  let edge : Option V → Option V → C
    | none, none => bg
    | none, some (Sum.inl _) => bg
    | some (Sum.inl _), none => bg
    | none, some (Sum.inr _) => mark
    | some (Sum.inr _), none => mark
    | some (Sum.inl u), some (Sum.inl v) => edgeA u v
    | some (Sum.inr u), some (Sum.inr v) => edgeB u v
    | some (Sum.inl u), some (Sum.inr v) => Sum.inr (Sum.inr (Sum.inr (u, v)))
    | some (Sum.inr v), some (Sum.inl u) => Sum.inr (Sum.inr (Sum.inr (u, v)))
  have hsym : ∀ u v : Option V, edge u v = edge v u := by
    intro u v
    rcases u with _ | (u | u) <;> rcases v with _ | (v | v)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact edgeA_symm u v
    · rfl
    · rfl
    · rfl
    · exact edgeB_symm u v
  have hB_nonempty : Nonempty B := ⟨Sum.inl (⟨0, by omega⟩, ⟨0, hL⟩)⟩
  apply avoid_of_edge hC_card edge hsym
  · intro col
    rcases col with z | (ea | (mk | ⟨u, v⟩))
    · rcases hbg_mark z with h1 | h2
      · left; exact h1
      · right
        obtain ⟨b0⟩ := hB_nonempty
        exact ⟨none, some (Sum.inr b0), by simp, h2.symm⟩
    · right
      cases mA with
      | empty => exact Empty.elim ea
      | rainbow =>
        obtain ⟨u, v, huv, hs⟩ := card_eq_two.mp ea.2
        refine ⟨some (Sum.inl u), some (Sum.inl v), fun h => huv (Sum.inl.inj (Option.some.inj h)), ?_⟩
        change edgeA u v = Sum.inr (Sum.inl ea)
        simp only [edgeA, dif_neg huv, edgeAMode]
        congr 2
        exact Subtype.ext hs.symm
      | mono =>
        have ha2' := ha2 rfl
        let u : Fin a := ⟨0, by omega⟩
        let v : Fin a := ⟨1, by omega⟩
        have huv : u ≠ v := by intro he; have := congrArg Fin.val he; norm_num [u, v] at this
        refine ⟨some (Sum.inl u), some (Sum.inl v), fun h => huv (Sum.inl.inj (Option.some.inj h)), ?_⟩
        change edgeA u v = Sum.inr (Sum.inl ea)
        simp only [edgeA, dif_neg huv, edgeAMode]
        cases ea
        rfl
    · right
      obtain ⟨p, q', hpq, hcol⟩ := strip_surjective hq hcop hdL mk
      refine ⟨some (Sum.inr (Sum.inl p)), some (Sum.inr (Sum.inl q')),
        fun h => hpq (Sum.inl.inj (Sum.inr.inj (Option.some.inj h))), ?_⟩
      change edgeB (Sum.inl p) (Sum.inl q') = _
      simp [edgeB, hcol]
    · right
      exact ⟨some (Sum.inl u), some (Sum.inr v), by simp, rfl⟩
  · intro U hU
    let S : Finset (Fin a) := (univ : Finset (Fin a)).filter fun u => some (Sum.inl u) ∈ U
    let T : Finset B := (univ : Finset B).filter fun v => some (Sum.inr v) ∈ U
    let pal : Finset C :=
      insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
    let P_h : Finset (Fin h) := univ.filter fun z => Sum.inl z ∈ pal
    let P_A : Finset (mA.Col a) := univ.filter fun z => Sum.inr (Sum.inl z) ∈ pal
    let P_d : Finset (Fin d) := univ.filter fun z => Sum.inr (Sum.inr (Sum.inl z)) ∈ pal
    let P_AB : Finset (Fin a × B) := univ.filter fun z => Sum.inr (Sum.inr (Sum.inr z)) ∈ pal
    have hpal_card : pal.card = P_h.card + P_A.card + P_d.card + P_AB.card := by
      have hdecomp : pal =
          P_h.image Sum.inl ∪
          (P_A.image (fun z => Sum.inr (Sum.inl z)) ∪
          (P_d.image (fun z => Sum.inr (Sum.inr (Sum.inl z))) ∪
           P_AB.image (fun z => Sum.inr (Sum.inr (Sum.inr z))))) := by
        ext x
        rcases x with z | (z | (z | z)) <;> simp [C, P_h, P_A, P_d, P_AB]
      rw [hdecomp, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
      · dsimp only [C]
        rw [card_image_of_injective _ Sum.inl_injective,
            card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
            card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))),
            card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))]
        ring
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx1; obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
        rcases mem_union.mp hx2 with hx2 | hx2
        · obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
        · obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
        rcases mem_union.mp hx2 with hx2 | hx2
        · obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
        · rcases mem_union.mp hx2 with hx2 | hx2
          · obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
          · obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
    have hPAB : P_AB = S ×ˢ T := by
      ext ⟨u, v⟩
      simp only [P_AB, mem_filter, mem_univ, true_and, mem_product, S, T, pal, mem_palette_iff]
      constructor
      · rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
        · cases hbg
        · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
          · cases hed
          · cases hed
          · cases hed
          · cases hed
          · rcases eq_or_ne u1 u2 with rfl | hu12
            · simp [edge, edgeA, bg] at hed
            · simp only [edge, edgeA, dif_neg hu12, bg] at hed
              split at hed <;> cases hed
          · simp only [edge] at hed
            have hu : u1 = u := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed)))
            have hv : v2 = v := congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed)))
            subst hu; subst hv; exact ⟨hw1, hw2⟩
          · cases hed
          · simp only [edge] at hed
            have hu : u2 = u := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed)))
            have hv : v1 = v := congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed)))
            subst hu; subst hv; exact ⟨hw2, hw1⟩
          · rcases v1 with p | p <;> rcases v2 with q' | q' <;> simp only [edge, edgeB, bg] at hed
            · split at hed <;> cases hed
            · cases hed
            · cases hed
            · cases hed
      · rintro ⟨hu, hv⟩
        exact Or.inr ⟨some (Sum.inl u), hu, some (Sum.inr v), hv, by simp, rfl⟩
    have hPAB_card : P_AB.card = S.card * T.card := by rw [hPAB, card_product]
    have hPA_card : P_A.card = mA.val S.card := by
      cases mA with
      | empty =>
        have h0 : P_A = ∅ := by ext z; exact Empty.elim z
        simp [h0, ModeA.val]
      | rainbow =>
        have heq : P_A.card = (S.powersetCard 2).card := by
          refine Finset.card_bij (fun (z : ModeA.Col .rainbow a) _ => z.val) ?_ ?_ ?_
          · intro z hz
            have hmem := (mem_filter.mp hz).2
            rw [mem_palette_iff] at hmem
            rcases hmem with hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · cases hed
              · cases hed
              · cases hed
              · simp only [edge, edgeA, bg] at hed
                have hu12 : u1 ≠ u2 := fun he => hne (by simp [he])
                simp only [dif_neg hu12, edgeAMode] at hed
                have hzeq := Sum.inl.inj (Sum.inr.inj hed)
                rw [← hzeq, mem_powersetCard]
                refine ⟨?_, card_pair hu12⟩
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, hw1⟩
                · exact mem_filter.mpr ⟨mem_univ _, hw2⟩
              · cases hed
              · cases hed
              · cases hed
              · rcases v1 with p | p <;> rcases v2 with q' | q' <;> simp only [edge, edgeB, bg] at hed
                · split at hed <;> cases hed
                · cases hed
                · cases hed
                · cases hed
          · intro z1 _ z2 _ hval; exact Subtype.ext hval
          · intro s hs
            obtain ⟨hsS, hscard⟩ := mem_powersetCard.mp hs
            obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hscard
            let elem : ModeA.Col .rainbow a := ⟨{u, v}, card_pair huv⟩
            refine ⟨elem, ?_, rfl⟩
            change elem ∈ (univ : Finset (ModeA.Col .rainbow a)).filter (fun z => Sum.inr (Sum.inl z) ∈ pal)
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            dsimp only [pal]
            rw [mem_palette_iff]
            right
            refine ⟨some (Sum.inl u), (mem_filter.mp (hsS (by simp))).2,
              some (Sum.inl v), (mem_filter.mp (hsS (by simp))).2,
              fun h => huv (Sum.inl.inj (Option.some.inj h)), ?_⟩
            simp [edge, edgeA, dif_neg huv, edgeAMode, elem]
        rw [heq, card_powersetCard, ModeA.val]
      | mono =>
        simp only [ModeA.val]
        by_cases hS2 : 2 ≤ S.card
        · simp only [hS2, ↓reduceIte]
          obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < S.card)
          have hPA_univ : P_A = univ := by
            ext z
            simp only [mem_univ, iff_true, P_A, mem_filter, true_and]
            dsimp only [pal]
            rw [mem_palette_iff]
            right
            refine ⟨some (Sum.inl u), (mem_filter.mp hu).2, some (Sum.inl v), (mem_filter.mp hv).2,
              fun h => huv (Sum.inl.inj (Option.some.inj h)), ?_⟩
            cases z
            simp [edge, edgeA, edgeAMode, huv]
          rw [hPA_univ, card_univ, ModeA.card_col .mono ha2]
          simp [ModeA.val, ha2 rfl]
        · simp only [hS2, ↓reduceIte]
          have hPA_emp : P_A = ∅ := by
            ext z
            simp only [notMem_empty, iff_false, P_A, mem_filter, mem_univ, true_and]
            dsimp only [pal]
            rw [mem_palette_iff]
            rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · cases hed
              · cases hed
              · cases hed
              · have hu12 : u1 ≠ u2 := fun he => hne (by simp [he])
                have h2 : 2 ≤ S.card := by
                  have hsub : ({u1, u2} : Finset (Fin a)) ⊆ S := by
                    intro x hx
                    simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact mem_filter.mpr ⟨mem_univ _, hw1⟩
                    · exact mem_filter.mpr ⟨mem_univ _, hw2⟩
                  simpa [card_pair hu12] using card_le_card hsub
                exact hS2 h2
              · cases hed
              · cases hed
              · cases hed
              · rcases v1 with p | p <;> rcases v2 with q' | q' <;> simp only [edge, edgeB, bg] at hed
                · split at hed <;> cases hed
                · cases hed
                · cases hed
                · cases hed
          rw [hPA_emp, card_empty]
    have hPh_card : P_h.card = if T.Nonempty then h else 1 := by
      by_cases hT : T.Nonempty
      · simp only [hT, ↓reduceIte]
        have hPh_univ : P_h = univ := by
          ext z
          simp only [mem_univ, iff_true, P_h, mem_filter, true_and]
          rw [mem_palette_iff]
          rcases hbg_mark z with h1 | h2
          · exact Or.inl h1
          · obtain ⟨b0, hb0⟩ := hT
            exact Or.inr ⟨none, hU, some (Sum.inr b0), (mem_filter.mp hb0).2, by simp, h2.symm⟩
        rw [hPh_univ, card_univ, Fintype.card_fin]
      · simp only [hT, ↓reduceIte]
        have hPh_sing : P_h = {⟨0, by omega⟩} := by
          ext z
          simp only [mem_singleton, P_h, mem_filter, mem_univ, true_and]
          rw [mem_palette_iff]
          constructor
          · rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
            · exact Sum.inl.inj hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · exact absurd rfl hne
              · exact Sum.inl.inj hed.symm
              · exact absurd ⟨v2, mem_filter.mpr ⟨mem_univ _, hw2⟩⟩ hT
              · exact Sum.inl.inj hed.symm
              · simp only [edge, edgeA, bg] at hed
                split_ifs at hed with hu12
                · exact Sum.inl.inj hed.symm
                · cases hmo : edgeAMode mA u1 u2 hu12 <;> simp only [hmo] at hed
                  · exact Sum.inl.inj hed.symm
                  · cases hed
              · cases hed
              · exact absurd ⟨v1, mem_filter.mpr ⟨mem_univ _, hw1⟩⟩ hT
              · cases hed
              · exact absurd ⟨v1, mem_filter.mpr ⟨mem_univ _, hw1⟩⟩ hT
          · rintro rfl; exact Or.inl rfl
        rw [hPh_sing, card_singleton]
    have hPd_le : P_d.card ≤ d := by simpa [Fintype.card_fin] using card_le_univ P_d
    have hPd_empty : ¬ T.Nonempty → P_d.card = 0 := by
      intro hT
      have h0 : P_d = ∅ := by
        ext mk
        simp only [notMem_empty, iff_false, P_d, mem_filter, mem_univ, true_and]
        rw [mem_palette_iff]
        rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
        · cases hbg
        · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
          · cases hed
          · cases hed
          · cases hed
          · cases hed
          · rcases eq_or_ne u1 u2 with rfl | hu12
            · simp [edge, edgeA, bg] at hed
            · simp only [edge, edgeA, dif_neg hu12, bg] at hed
              split at hed <;> cases hed
          · cases hed
          · cases hed
          · cases hed
          · exact hT ⟨v1, mem_filter.mpr ⟨mem_univ _, hw1⟩⟩
      rw [h0, card_empty]
    rw [hpal_card, hPh_card, hPA_card, hPAB_card]
    have hSa : S.card ≤ a := by simpa [Fintype.card_fin] using card_le_univ S
    have hTb : T.card ≤ q * L + e := by simpa [hB_card] using card_le_univ T
    by_cases hTne : T.Nonempty
    · simp only [hTne, ↓reduceIte]
      by_cases hSne : S.card = 0
      · rw [hSne]
        have hf0 : mA.val 0 = 0 := by cases mA <;> simp [ModeA.val]
        rw [hf0, zero_mul]
        omega
      · have hS1 : 1 ≤ S.card := by omega
        by_cases hbig : L + e < T.card
        · have hPd_eq : P_d.card = d := by
            have hPd_univ : P_d = univ := by
              ext col
              simp only [mem_univ, iff_true, P_d, mem_filter, true_and]
              rw [mem_palette_iff]
              obtain ⟨u, hu, v, hv, huv, p, q', rfl, rfl, hcol⟩ := strip_all_markers hcop hdL T hbig col
              exact Or.inr ⟨some (Sum.inr (Sum.inl p)), (mem_filter.mp hu).2,
                some (Sum.inr (Sum.inl q')), (mem_filter.mp hv).2,
                fun h => huv (Sum.inr.inj (Option.some.inj h)),
                by simp [edge, edgeB, hcol]⟩
            rw [hPd_univ, card_univ, Fintype.card_fin]
          rw [hPd_eq]
          have hne := hdiv S.card hS1 hSa T.card hbig hTb
          omega
        · have hle : T.card ≤ L + e := by omega
          have hlt := hsmall S.card hS1 hSa
          have hmul : S.card * T.card ≤ S.card * (L + e) := Nat.mul_le_mul_left S.card hle
          omega
    · simp only [hTne, ↓reduceIte]
      have hT0 : T.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hTne)
      rw [hPd_empty hTne, hT0, mul_zero, add_zero, add_zero]
      exact hA_alone S.card hSa

-- ## Module 2: Generalized CRT + Pigeonhole Sieve & Layer Decomposition

lemma card_filter_mod_zero_le {K q : ℕ} (hq : 0 < q) (r : ℕ) :
    ((univ : Finset (Fin K)).filter fun j => (r + j.val) % q = 0).card ≤ (K + q - 1) / q := by
  let F := (univ : Finset (Fin K)).filter fun j => (r + j.val) % q = 0
  have hinj : Set.InjOn (fun j : Fin K => j.val / q) (F : Set (Fin K)) := by
    intro j1 hj1 j2 hj2 hdiv
    have h1 := (mem_filter.mp hj1).2
    have h2 := (mem_filter.mp hj2).2
    have h1' : (r % q + j1.val % q) % q = 0 := by rwa [← Nat.add_mod]
    have h2' : (r % q + j2.val % q) % q = 0 := by rwa [← Nat.add_mod]
    have hr := Nat.mod_lt r hq
    have hm1 := Nat.mod_lt j1.val hq
    have hm2 := Nat.mod_lt j2.val hq
    have hmod_eq_zero : ∀ x : ℕ, x < q → (r % q + x) % q = 0 → r % q + x = 0 ∨ r % q + x = q := by
      intro x hx h0
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
      have hk2 : k = 0 ∨ k = 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
        · exact Or.inl rfl
        · have hlt2 : k < 2 := by nlinarith
          omega
      rcases hk2 with rfl | rfl <;> omega
    have hmod1 := hmod_eq_zero (j1.val % q) hm1 h1'
    have hmod2 := hmod_eq_zero (j2.val % q) hm2 h2'
    have hmod : j1.val % q = j2.val % q := by omega
    apply Fin.ext
    have e1 := Nat.div_add_mod j1.val q
    have e2 := Nat.div_add_mod j2.val q
    dsimp only at hdiv
    rw [hdiv, hmod] at e1
    omega
  have hsub : F.image (fun j : Fin K => j.val / q) ⊆ Finset.range ((K + q - 1) / q) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [mem_range]
    have hj : j.val < K := j.isLt
    have h2 : j.val / q * q ≤ j.val := Nat.div_mul_le_self j.val q
    have hlt : j.val / q * q + q ≤ K + q - 1 := by omega
    have hle : (j.val / q + 1) * q ≤ K + q - 1 := by linarith
    have hdiv : j.val / q + 1 ≤ (K + q - 1) / q := (Nat.le_div_iff_mul_le hq).mpr hle
    omega
  calc F.card = (F.image (fun j : Fin K => j.val / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((K + q - 1) / q)).card := card_le_card hsub
    _ = (K + q - 1) / q := card_range _

/-- Generalized CRT + Pigeonhole Sieve. -/
theorem exists_sieved_d {a M K r m0 : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hM : 0 < M) (hK : 0 < K)
    (hcop : Nat.Coprime a M)
    (hS : ∀ q ∈ S, q.Prime ∧ Nat.Coprime q a ∧ Nat.Coprime q M)
    (hpig : ∑ q ∈ S, (K + q - 1) / q < K)
    (hm0 : K * a * M ≤ m0) :
    ∃ d : ℕ, d < K * a * M ∧ d % a = r % a ∧
      (∀ q : ℕ, q.Prime → q ∣ M → ¬ q ∣ (m0 - d)) ∧
      (∀ q ∈ S, ¬ q ∣ (m0 - d)) := by
  classical
  have hcrt := Nat.chineseRemainder hcop r (m0 - 1)
  let d0 : ℕ := hcrt.val % (a * M)
  have hd0_lt : d0 < a * M := Nat.mod_lt _ (Nat.mul_pos ha hM)
  have hd0_mod_a : d0 % a = r % a := by
    have h1 : d0 ≡ hcrt.val [MOD a] :=
      (Nat.mod_modEq hcrt.val (a * M)).of_dvd (dvd_mul_right a M)
    exact h1.trans hcrt.property.1
  have hd0_mod_M : d0 % M = (m0 - 1) % M := by
    have h1 : d0 ≡ hcrt.val [MOD M] :=
      (Nat.mod_modEq hcrt.val (a * M)).of_dvd (dvd_mul_left M a)
    exact h1.trans hcrt.property.2
  let df (j : Fin K) : ℕ := d0 + j.val * (a * M)
  have hdf_lt (j : Fin K) : df j < K * a * M := by
    have hj : j.val + 1 ≤ K := j.isLt
    have h1 : (j.val + 1) * (a * M) ≤ K * (a * M) := Nat.mul_le_mul_right (a * M) hj
    dsimp [df]
    linarith [mul_assoc K a M]
  let bad (q : ℕ) : Finset (Fin K) := univ.filter fun j => q ∣ (m0 - df j)
  have hbad_card (q : ℕ) (hqS : q ∈ S) : (bad q).card ≤ (K + q - 1) / q := by
    obtain ⟨hqP, hqa, hqM⟩ := hS q hqS
    have : NeZero q := ⟨hqP.ne_zero⟩
    have hq_cop : Nat.Coprime (a * M) q := (hqa.symm).mul_left hqM.symm
    have hunit : IsUnit ((a * M : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime (a * M) q).mpr hq_cop
    let target : ZMod q := (((m0 - d0 : ℕ) : ZMod q)) * (((a * M : ℕ) : ZMod q))⁻¹
    let r0 : ℕ := (-target).val
    have hsub : bad q ⊆ univ.filter fun j : Fin K => (r0 + j.val) % q = 0 := by
      intro j hj
      have hdvd : q ∣ (m0 - df j) := (mem_filter.mp hj).2
      have hle : df j ≤ m0 := le_trans (hdf_lt j).le hm0
      have hz : ((m0 - df j : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hcast : ((m0 - df j : ℕ) : ZMod q) =
          ((m0 - d0 : ℕ) : ZMod q) - (j.val : ZMod q) * ((a * M : ℕ) : ZMod q) := by
        have heq : (m0 - df j) + j.val * (a * M) = m0 - d0 := by
          dsimp only [df] at hle ⊢
          omega
        have hc := congrArg (fun n : ℕ => (n : ZMod q)) heq
        rw [Nat.cast_add, Nat.cast_mul] at hc
        linear_combination hc
      rw [hcast] at hz
      have hjeq : (j.val : ZMod q) = target := by
        have h1 : (j.val : ZMod q) * ((a * M : ℕ) : ZMod q) = ((m0 - d0 : ℕ) : ZMod q) :=
          (sub_eq_zero.mp hz).symm
        calc (j.val : ZMod q)
            = (j.val : ZMod q) * ((a * M : ℕ) : ZMod q) * (((a * M : ℕ) : ZMod q))⁻¹ := by
                rw [mul_assoc, ZMod.mul_inv_of_unit _ hunit, mul_one]
          _ = target := by rw [h1]
      have hsum : ((r0 + j.val : ℕ) : ZMod q) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, hjeq, neg_add_cancel]
      exact mem_filter.mpr ⟨mem_univ _, Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsum)⟩
    exact (card_le_card hsub).trans (card_filter_mod_zero_le hqP.pos r0)
  have hunion_lt : (S.biUnion bad).card < (univ : Finset (Fin K)).card := by
    rw [card_univ, Fintype.card_fin]
    calc (S.biUnion bad).card
        ≤ ∑ q ∈ S, (bad q).card := card_biUnion_le
      _ ≤ ∑ q ∈ S, (K + q - 1) / q := sum_le_sum hbad_card
      _ < K := hpig
  obtain ⟨j, -, hjnot⟩ := exists_mem_notMem_of_card_lt_card hunion_lt
  refine ⟨df j, hdf_lt j, ?_, ?_, ?_⟩
  · dsimp [df]
    rw [show j.val * (a * M) = a * (j.val * M) by ring, Nat.add_mul_mod_self_left, hd0_mod_a]
  · intro q hqP hqM hdvd
    have hle : df j ≤ m0 := le_trans (hdf_lt j).le hm0
    have h1 : m0 ≥ 1 := by
      have : 1 ≤ K * a * M := Nat.mul_pos (Nat.mul_pos hK ha) hM
      omega
    have hmodM : (m0 - df j) % M = 1 % M := by
      have hdfM : df j % M = (m0 - 1) % M := by
        dsimp [df]
        rw [show j.val * (a * M) = M * (j.val * a) by ring, Nat.add_mul_mod_self_left, hd0_mod_M]
      have hadd : (m0 - df j) + df j = (m0 - 1) + 1 := by omega
      have hcon : (m0 - df j) + df j ≡ (m0 - 1) + 1 [MOD M] := by rw [hadd]
      have hcon2 : (m0 - df j) + (m0 - 1) ≡ (m0 - 1) + 1 [MOD M] :=
        (Nat.ModEq.add_left (m0 - df j) hdfM.symm).trans hcon
      rw [add_comm (m0 - df j) (m0 - 1)] at hcon2
      exact Nat.ModEq.add_left_cancel' (m0 - 1) hcon2
    have hq_mod : (m0 - df j) % q = 1 % q := Nat.ModEq.of_dvd hqM hmodM
    have hq_zero : (m0 - df j) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h1q : 1 % q = 1 := Nat.mod_eq_of_lt hqP.one_lt
    omega
  · intro q hqS hdvd
    exact hjnot (mem_biUnion.mpr ⟨q, hqS, mem_filter.mpr ⟨mem_univ _, hdvd⟩⟩)

/-- Every `b ≥ 4` decomposes as `b = 4 * L + e` with `0 < L`, `e ≤ 15`, and `∀ r, 1 ≤ r → r < 4 → Coprime r L`. -/
lemma exists_4layer {b : ℕ} (hb : 4 ≤ b) :
    ∃ L e : ℕ, 0 < L ∧ e ≤ 15 ∧ b = 4 * L + e ∧
      (∀ r : ℕ, 1 ≤ r → r < 4 → Nat.Coprime r L) := by
  by_cases hb16 : b < 16
  · refine ⟨1, b - 4, by omega, by omega, by omega, fun r _ _ => Nat.coprime_one_right r⟩
  · let k := b / 4
    have hk4 : 4 ≤ k := by omega
    let δ := match k % 6 with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | _ => 0
    have hδ : δ ≤ 3 := by dsimp [δ]; split <;> omega
    let L := k - δ
    have hLpos : 0 < L := by omega
    have hLmod : L % 6 = 1 ∨ L % 6 = 5 := by
      dsimp [L, δ]
      have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
      rcases hmod with h | h | h | h | h | h <;> simp [h] <;> omega
    refine ⟨L, b - 4 * L, hLpos, by omega, by omega, ?_⟩
    intro r hr1 hr4
    have hr : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr with rfl | rfl | rfl
    · exact Nat.coprime_one_left L
    · exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)
    · exact Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr (by omega)

/-- Every `b ≥ 3` decomposes as `b = 3 * L + e` with `0 < L`, `e ≤ 5`, and `∀ r, 1 ≤ r → r < 3 → Coprime r L`. -/
lemma exists_3layer {b : ℕ} (hb : 3 ≤ b) :
    ∃ L e : ℕ, 0 < L ∧ e ≤ 5 ∧ b = 3 * L + e ∧
      (∀ r : ℕ, 1 ≤ r → r < 3 → Nat.Coprime r L) := by
  by_cases hb6 : b < 6
  · refine ⟨1, b - 3, by omega, by omega, by omega, fun r _ _ => Nat.coprime_one_right r⟩
  · let k := b / 3
    have hk2 : 2 ≤ k := by omega
    let L := if k % 2 = 1 then k else k - 1
    have hLpos : 0 < L := by dsimp [L]; split_ifs <;> omega
    have hLodd : L % 2 = 1 := by dsimp [L]; split_ifs <;> omega
    refine ⟨L, b - 3 * L, hLpos, by dsimp [L]; split_ifs <;> omega,
      by dsimp [L]; split_ifs <;> omega, ?_⟩
    intro r hr1 hr3
    have hr : r = 1 ∨ r = 2 := by omega
    rcases hr with rfl | rfl
    · exact Nat.coprime_one_left L
    · exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)

/-- Convenience wrapper: given `a ≥ 4`, `d` with `a ∣ c - 1 - d`, no divisor `x ∈ [2, a]` of `m - 1 - d`,
and either the `q = 4` or `q = 3` arithmetic inequality, proves `¬ P c m`. -/
theorem avoid_emptyA_of_d {c m a d : ℕ}
    (ha : 4 ≤ a) (hc_le : c ≤ 3 * m) (hm_gt : 1 + d < m)
    (hdvd : a ∣ c - 1 - d) (hc_ge : 1 + d ≤ c)
    (hndvd : ∀ x : ℕ, 2 ≤ x → x ≤ a → ¬ x ∣ (m - 1 - d))
    (hlayer : (4 * a * d + d + 15 * a + 1 ≤ c ∧ 3 * d + 45 * a + 3 < 4 * m - c) ∨
              (3 * a * d + d + 5 * a + 1 ≤ c ∧ 2 * d + 10 * a + 2 < 3 * m - c)) :
    ¬ P c m := by
  let b := (c - 1 - d) / a
  have hab : a * b = c - 1 - d := Nat.mul_div_cancel' hdvd
  have hb_lt : b < m - 1 - d := by
    have : 4 * b ≤ a * b := Nat.mul_le_mul_right b ha
    rcases hlayer with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb_ge : 4 * d + 15 ≤ b := by
      have : a * (4 * d + 15) ≤ a * b := by
        have heq : a * (4 * d + 15) = 4 * a * d + 15 * a := by ring
        omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    obtain ⟨L, e, hLpos, he15, hbe, hcop⟩ := exists_4layer (by omega : 4 ≤ b)
    have hdL : d ≤ L := by omega
    apply avoid_qlayer (q := 4) (a := a) (L := L) (e := e) (d := d) (h := 1) (mA := .empty)
      (by omega) hLpos hdL hcop (Or.inl rfl) (by simp)
    · simp only [ModeA.val]; rw [← hbe, hab]; omega
    · omega
    · intro x _; simp only [ModeA.val]; omega
    · intro x _ hxa
      simp only [ModeA.val, add_zero]
      have hxle : x * (L + e) ≤ a * (L + e) := Nat.mul_le_mul_right (L + e) hxa
      have hae : a * e ≤ 15 * a := by
        have := Nat.mul_le_mul_left a he15
        linarith
      have h4 : 4 * (a * (L + e)) = a * (4 * L + e) + 3 * (a * e) := by ring
      rw [← hbe, hab] at h4
      omega
    · intro x hx1 hxa y _ hyb heq
      simp only [ModeA.val, add_zero] at heq
      by_cases hx2 : 2 ≤ x
      · exact hndvd x hx2 hxa ⟨y, by omega⟩
      · have hx1' : x = 1 := by omega
        subst hx1'; omega
  · have hb_ge : 3 * d + 5 ≤ b := by
      have : a * (3 * d + 5) ≤ a * b := by
        have heq : a * (3 * d + 5) = 3 * a * d + 5 * a := by ring
        omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    obtain ⟨L, e, hLpos, he5, hbe, hcop⟩ := exists_3layer (by omega : 3 ≤ b)
    have hdL : d ≤ L := by omega
    apply avoid_qlayer (q := 3) (a := a) (L := L) (e := e) (d := d) (h := 1) (mA := .empty)
      (by omega) hLpos hdL hcop (Or.inl rfl) (by simp)
    · simp only [ModeA.val]; rw [← hbe, hab]; omega
    · omega
    · intro x _; simp only [ModeA.val]; omega
    · intro x _ hxa
      simp only [ModeA.val, add_zero]
      have hxle : x * (L + e) ≤ a * (L + e) := Nat.mul_le_mul_right (L + e) hxa
      have hae : a * e ≤ 5 * a := by
        have := Nat.mul_le_mul_left a he5
        linarith
      have h3 : 3 * (a * (L + e)) = a * (3 * L + e) + 2 * (a * e) := by ring
      rw [← hbe, hab] at h3
      omega
    · intro x hx1 hxa y _ hyb heq
      simp only [ModeA.val, add_zero] at heq
      by_cases hx2 : 2 ≤ x
      · exact hndvd x hx2 hxa ⟨y, by omega⟩
      · have hx1' : x = 1 := by omega
        subst hx1'; omega

-- ## Module 3: Large Least-Missing Prime `p ≥ 17` (100% Analytic)

/-- For `p ≥ 320`, four descending calls to Bertrand's postulate yield 4 distinct primes
`5 ≤ q₁ < q₂ < q₃ < q₄ < p` with `q₁ * q₂ * q₃ * q₄ ≥ 100 * p ^ 2`. -/
lemma four_bertrand_primes {p : ℕ} (hp : 320 ≤ p) :
    ∃ q1 q2 q3 q4 : ℕ, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧ q4.Prime ∧
      5 ≤ q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < q4 ∧ q4 < p ∧ 100 * p ^ 2 ≤ q1 * q2 * q3 * q4 := by
  obtain ⟨q4, hq4p, hq4lo, hq4hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) (by omega)
  obtain ⟨q3, hq3p, hq3lo, hq3hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 4) (by omega)
  obtain ⟨q2, hq2p, hq2lo, hq2hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 8) (by omega)
  obtain ⟨q1, hq1p, hq1lo, hq1hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 16) (by omega)
  refine ⟨q1, q2, q3, q4, hq1p, hq2p, hq3p, hq4p, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have h1 : p ≤ 16 * q1 := by omega
  have h2 : p ≤ 8 * q2 := by omega
  have h3 : p ≤ 4 * q3 := by omega
  have h4 : p ≤ 2 * q4 := by omega
  have hprod : p * p * (p * p) ≤ 1024 * (q1 * q2 * q3 * q4) := by
    have h12 : p * p ≤ (16 * q1) * (8 * q2) := Nat.mul_le_mul h1 h2
    have h34 : p * p ≤ (4 * q3) * (2 * q4) := Nat.mul_le_mul h3 h4
    have h1234 := Nat.mul_le_mul h12 h34
    calc p * p * (p * p)
        ≤ (16 * q1) * (8 * q2) * ((4 * q3) * (2 * q4)) := h1234
      _ = 1024 * (q1 * q2 * q3 * q4) := by ring
  have hbig : 102400 * (p * p) ≤ p * p * (p * p) := by
    have hp2 : 102400 ≤ p * p := by
      calc 102400 = 320 * 320 := by norm_num
        _ ≤ p * p := Nat.mul_le_mul hp hp
    exact Nat.mul_le_mul_right (p * p) hp2
  have hsq : p ^ 2 = p * p := by ring
  rw [hsq]
  omega

/-- For every prime `17 ≤ p < 320`, four explicit prime quadruples cover the entire range
`[17, 320)` with zero heavy kernel reduction. -/
lemma med_prime_subset {p : ℕ} (hp17 : 17 ≤ p) (hp320 : p < 320) (hp : p.Prime) :
    ∃ S : Finset ℕ, S.card = 4 ∧ (∀ q ∈ S, q.Prime ∧ q < p ∧ 4 < q) ∧
      4 * (4 * p + 1) * (5 * p) + 8 * p ≤ 5 * (∏ q ∈ S, q) ∧
      45 * p < ∏ q ∈ S, q := by
  have hp_ne18 : p ≠ 18 := fun h => by subst h; exact absurd hp (by decide)
  by_cases h1 : p = 17
  · subst h1
    refine ⟨{5, 7, 11, 13}, by decide, ?_, by decide, by decide⟩
    intro q hq; fin_cases hq <;> exact ⟨by decide, by omega, by omega⟩
  · by_cases h2 : p ≤ 32
    · have hp19 : 19 ≤ p := by omega
      refine ⟨{7, 11, 13, 17}, by decide, ?_, ?_, ?_⟩
      · intro q hq; fin_cases hq <;> exact ⟨by decide, by omega, by omega⟩
      · have hprod : ∏ q ∈ ({7, 11, 13, 17} : Finset ℕ), q = 17017 := by decide
        rw [hprod]
        have hp2 : p * p ≤ 32 * 32 := Nat.mul_le_mul h2 h2
        have hlin : 4 * (4 * p + 1) * (5 * p) + 8 * p = 80 * (p * p) + 28 * p := by ring
        rw [hlin]; omega
      · have hprod : ∏ q ∈ ({7, 11, 13, 17} : Finset ℕ), q = 17017 := by decide
        rw [hprod]; omega
    · by_cases h3 : p ≤ 156
      · have hp33 : 33 ≤ p := by omega
        refine ⟨{19, 23, 29, 31}, by decide, ?_, ?_, ?_⟩
        · intro q hq; fin_cases hq <;> exact ⟨by decide, by omega, by omega⟩
        · have hprod : ∏ q ∈ ({19, 23, 29, 31} : Finset ℕ), q = 392863 := by decide
          rw [hprod]
          have hp2 : p * p ≤ 156 * 156 := Nat.mul_le_mul h3 h3
          have hlin : 4 * (4 * p + 1) * (5 * p) + 8 * p = 80 * (p * p) + 28 * p := by ring
          rw [hlin]; omega
        · have hprod : ∏ q ∈ ({19, 23, 29, 31} : Finset ℕ), q = 392863 := by decide
          rw [hprod]; omega
      · have hp157 : 157 ≤ p := by omega
        refine ⟨{131, 137, 139, 149}, by decide, ?_, ?_, ?_⟩
        · intro q hq; fin_cases hq <;> exact ⟨by decide, by omega, by omega⟩
        · have hprod : ∏ q ∈ ({131, 137, 139, 149} : Finset ℕ), q = 371700317 := by decide
          rw [hprod]
          have hp2 : p * p ≤ 320 * 320 := Nat.mul_le_mul (by omega) (by omega)
          have hlin : 4 * (4 * p + 1) * (5 * p) + 8 * p = 80 * (p * p) + 28 * p := by ring
          rw [hlin]; omega
        · have hprod : ∏ q ∈ ({131, 137, 139, 149} : Finset ℕ), q = 371700317 := by decide
          rw [hprod]; omega

/-- Master analytic theorem for all pairs `(c, m)` in `5*m < 2*c ≤ 6*m` whose least prime
`p ∤ (c - m)` satisfies `p ≥ 17`. -/
theorem avoid_large_least_prime {c m p : ℕ}
    (hm8 : 8 ≤ m) (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hp : p.Prime) (hp17 : 17 ≤ p) (hndvd : ¬ p ∣ (c - m))
    (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ (c - m)) :
    ¬ P c m := by
  let Pset := (Finset.range p).filter Nat.Prime
  let P_all := ∏ q ∈ Pset, q
  have hPall_dvd : P_all ∣ (c - m) := by
    apply Finset.prod_primes_dvd
    · intro q hq; exact (mem_filter.mp hq).2.prime
    · intro q hq
      have hq' := mem_filter.mp hq
      exact hmin q hq'.2 (mem_range.mp hq'.1)
  have hg_pos : 0 < c - m := by omega
  have hPall_le : P_all ≤ c - m := Nat.le_of_dvd hg_pos hPall_dvd
  -- Obtain S ⊆ Pset with |S| = 4, ∀ q ∈ S, 4 < q, and factored product bounds
  have hS_ex : ∃ S : Finset ℕ, S ⊆ Pset ∧ S.card = 4 ∧ (∀ q ∈ S, 4 < q) ∧
      4 * (4 * p + 1) * (5 * p) + 8 * p ≤ 5 * (∏ q ∈ S, q) ∧
      45 * p < ∏ q ∈ S, q := by
    by_cases hp320 : p < 320
    · obtain ⟨S, hScard, hSprop, h1, h2⟩ := med_prime_subset hp17 hp320 hp
      refine ⟨S, ?_, hScard, fun q hq => (hSprop q hq).2.2, h1, h2⟩
      intro q hq
      obtain ⟨hqp, hqlt, _⟩ := hSprop q hq
      exact mem_filter.mpr ⟨mem_range.mpr hqlt, hqp⟩
    · have hp320' : 320 ≤ p := by omega
      obtain ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, h5, h12, h23, h34, h4p, hprod⟩ :=
        four_bertrand_primes hp320'
      let S : Finset ℕ := {q1, q2, q3, q4}
      have hSsub : S ⊆ Pset := by
        intro q hq
        simp only [S, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;>
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), by assumption⟩
      have hScard : S.card = 4 := by
        simp only [S]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        all_goals simp; omega
      have hSprod : ∏ q ∈ S, q = q1 * q2 * q3 * q4 := by
        simp only [S]
        rw [prod_insert, prod_insert, prod_insert, prod_singleton]
        · ring
        all_goals simp; omega
      refine ⟨S, hSsub, hScard, ?_, ?_, ?_⟩
      · intro q hq
        simp only [S, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> omega
      · rw [hSprod]
        have hp_sq : 320 * p ≤ p * p := Nat.mul_le_mul_right p hp320'
        have hsq : p ^ 2 = p * p := by ring
        rw [hsq] at hprod
        have hlin : 4 * (4 * p + 1) * (5 * p) + 8 * p = 80 * (p * p) + 28 * p := by ring
        rw [hlin]
        omega
      · rw [hSprod]
        have hp_sq : 320 * p ≤ p * p := Nat.mul_le_mul_right p hp320'
        have hsq : p ^ 2 = p * p := by ring
        rw [hsq] at hprod
        omega
  obtain ⟨S, hSsub, hScard, hS4, hB1, hB2⟩ := hS_ex
  let M := ∏ q ∈ Pset \ S, q
  let prodS := ∏ q ∈ S, q
  have hM_mul_prodS : M * prodS = P_all := Finset.prod_sdiff hSsub
  have h2M : 2 ∣ M := Finset.dvd_prod_of_mem _ (mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩, fun h => by have := hS4 2 h; omega⟩)
  have h3M : 3 ∣ M := Finset.dvd_prod_of_mem _ (mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_three⟩, fun h => by have := hS4 3 h; omega⟩)
  have h6M : 6 ∣ M := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2M h3M
  have hMpos : 0 < M := Finset.prod_pos fun q hq => (mem_filter.mp (sdiff_subset hq)).2.pos
  have hM6 : 6 ≤ M := Nat.le_of_dvd hMpos h6M
  let dmax := 5 * p * M - 1
  have h5pM_pos : 1 ≤ 5 * p * M := Nat.mul_pos (Nat.mul_pos (by omega) hp.pos) hMpos
  have h1 : 4 * p * dmax + dmax + 15 * p + 1 ≤ c := by
    have h4c : 5 * (M * prodS) ≤ 4 * c := by
      have : M * prodS ≤ 2 * m := by omega
      omega
    have hlhs : 4 * (4 * p * dmax + dmax + 15 * p + 1) =
        4 * (4 * p + 1) * (5 * p) * M + 44 * p := by
      have : 4 * p * dmax + dmax + 15 * p + 1 = (4 * p + 1) * (5 * p * M) + 11 * p := by
        dsimp only [dmax]
        zify [h5pM_pos]
        ring
      linarith
    have h44 : 44 * p ≤ 8 * p * M := by
      have := Nat.mul_le_mul_left (8 * p) hM6
      linarith
    have hstep : 4 * (4 * p + 1) * (5 * p) * M + 8 * p * M ≤ 5 * (M * prodS) := by
      calc 4 * (4 * p + 1) * (5 * p) * M + 8 * p * M
          = (4 * (4 * p + 1) * (5 * p) + 8 * p) * M := by ring
        _ ≤ (5 * prodS) * M := Nat.mul_le_mul_right M hB1
        _ = 5 * (M * prodS) := by ring
    omega
  have h2 : 3 * dmax + 45 * p + 3 < 4 * m - c := by
    have h2m : M * prodS ≤ 2 * (4 * m - c) := by omega
    have h3eq : 3 * dmax + 45 * p + 3 = 15 * p * M + 45 * p := by
      have : 3 * (5 * p * M) = 15 * p * M := by ring
      dsimp only [dmax]; omega
    have hlhs : 2 * (3 * dmax + 45 * p + 3) = 30 * p * M + 90 * p := by
      have : 2 * (15 * p * M) = 30 * p * M := by ring
      omega
    have h90 : 90 * p ≤ 15 * p * M := by
      have := Nat.mul_le_mul_left (15 * p) hM6
      linarith
    have hmul : 45 * p * M < M * prodS := by
      calc 45 * p * M < prodS * M := Nat.mul_lt_mul_of_pos_right hB2 hMpos
        _ = M * prodS := mul_comm _ _
    have hsum : 30 * p * M + 15 * p * M = 45 * p * M := by ring
    omega
  have hcop_pM : Nat.Coprime p M := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := mem_filter.mp (sdiff_subset hq)
    exact (Nat.coprime_primes hp hq'.2).mpr (by have := mem_range.mp hq'.1; omega)
  have hS_props : ∀ q ∈ S, q.Prime ∧ Nat.Coprime q p ∧ Nat.Coprime q M := by
    intro q hq
    have hqP := mem_filter.mp (hSsub hq)
    refine ⟨hqP.2, (Nat.coprime_primes hqP.2 hp).mpr (by have := mem_range.mp hqP.1; omega), ?_⟩
    apply Nat.Coprime.prod_right
    intro q' hq'
    have hne : q ≠ q' := fun he => (mem_sdiff.mp hq').2 (he ▸ hq)
    exact (Nat.coprime_primes hqP.2 (mem_filter.mp (sdiff_subset hq')).2).mpr hne
  have hpig : ∑ q ∈ S, (5 + q - 1) / q < 5 := by
    have heach : ∀ q ∈ S, (5 + q - 1) / q ≤ 1 := by
      intro q hq
      have hq4 := hS4 q hq
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    calc ∑ q ∈ S, (5 + q - 1) / q
        ≤ ∑ _q ∈ S, 1 := sum_le_sum heach
      _ = S.card := by simp
      _ = 4 := hScard
      _ < 5 := by omega
  have hm0 : 5 * p * M ≤ m - 1 := by
    have : 2 * (4 * m - c) < 3 * m := by omega
    dsimp only [dmax] at h2
    omega
  obtain ⟨d, hd_lt, hd_mod, hM_ndvd, hS_ndvd⟩ :=
    exists_sieved_d (a := p) (M := M) (K := 5) (r := c - 1) (m0 := m - 1) (S := S)
      hp.pos hMpos (by omega) hcop_pM hS_props hpig hm0
  have hd_le : d ≤ dmax := by dsimp only [dmax]; omega
  have hdvd_p : p ∣ c - 1 - d := by
    have hle : d ≤ c - 1 := by omega
    exact (Nat.modEq_iff_dvd' hle).mp hd_mod
  apply avoid_emptyA_of_d (a := p) (d := d) (by omega) hhi (by omega) hdvd_p (by omega)
  · intro x hx2 hxp hdvd_x
    by_cases hxp_eq : x = p
    · subst x
      have hcd : p ∣ c - 1 - d := hdvd_p
      have hmd : p ∣ m - 1 - d := hdvd_x
      have hsub : c - m = (c - 1 - d) - (m - 1 - d) := by omega
      rw [hsub] at hndvd
      exact hndvd (Nat.dvd_sub hcd hmd)
    · have hxlt : x < p := by omega
      obtain ⟨q, hqP, hqx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
      have hqlt : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqx) hxlt
      have hqdvd : q ∣ m - 1 - d := dvd_trans hqx hdvd_x
      by_cases hqS : q ∈ S
      · exact hS_ndvd q hqS hqdvd
      · have hqM : q ∣ M := Finset.dvd_prod_of_mem _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqlt, hqP⟩, hqS⟩)
        exact hM_ndvd q hqP hqM hqdvd
  · left
    refine ⟨?_, ?_⟩
    · have : 4 * p * d ≤ 4 * p * dmax := Nat.mul_le_mul_left _ hd_le
      omega
    · omega

-- ## Module 4: Small-Prime Analytic Cases (`2, 4, 5, 7, 3, 8, 11, 13`)

/-- Case 1: `¬ 2 ∣ (c - m)` via `a = 4`, `M = 3`, `K = 1` (`d ≤ 11`). -/
theorem avoid_odd_g {c m : ℕ} (hm8 : 8 ≤ m) (hhi : c ≤ 3 * m) (hodd : (c - m) % 2 ≠ 0)
    (hlayer : (248 ≤ c ∧ 216 < 4 * m - c) ∨ (164 ≤ c ∧ 64 < 3 * m - c)) : ¬ P c m := by
  have hm0 : 1 * 4 * 3 ≤ m - 1 := by rcases hlayer with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  obtain ⟨d, hd_lt, hd_mod, hM_ndvd, _⟩ :=
    exists_sieved_d (a := 4) (M := 3) (K := 1) (r := c - 1) (m0 := m - 1) (S := ∅)
      (by omega) (by omega) (by omega) (by decide) (by simp) (by simp) hm0
  have hdvd4 : 4 ∣ c - 1 - d := Nat.dvd_of_mod_eq_zero (by omega)
  apply avoid_emptyA_of_d (a := 4) (d := d) (by omega) hhi (by omega) hdvd4 (by omega)
  · intro x hx2 hx4 hdvd_x
    have hx : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx with rfl | rfl | rfl
    · omega
    · exact hM_ndvd 3 Nat.prime_three (dvd_refl 3) hdvd_x
    · omega
  · rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega

/-- Case 2: `(c - m) % 4 = 2` via `a = 4`, rainbow `K_4` (`fA = 6`), `M = 3`, `K = 1` (`d ≤ 11`). -/
theorem avoid_g_mod4_eq2 {c m : ℕ} (hm8 : 8 ≤ m) (hhi : c ≤ 3 * m) (hmod : (c - m) % 4 = 2)
    (hlayer : (254 ≤ c ∧ 234 < 4 * m - c) ∨ (170 ≤ c ∧ 76 < 3 * m - c)) : ¬ P c m := by
  have hc170 : 170 ≤ c := by rcases hlayer with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hm50 : 50 ≤ m := by rcases hlayer with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hm0 : 1 * 4 * 3 ≤ m - 4 := by omega
  -- Avoid 3 ∣ m - 4 - d (for x = 3, where fA(3) = 3, 1 + 3 = 4) and match d ≡ c - 7 (mod 4)
  obtain ⟨d, hd_lt, hd_mod, hM_ndvd, _⟩ :=
    exists_sieved_d (a := 4) (M := 3) (K := 1) (r := c - 7) (m0 := m - 4) (S := ∅)
      (by omega) (by omega) (by omega) (by decide) (by simp) (by simp) hm0
  have hdvd4 : 4 ∣ c - 7 - d := Nat.dvd_of_mod_eq_zero (by omega)
  let b := (c - 7 - d) / 4
  have hab : 4 * b = c - 7 - d := Nat.mul_div_cancel' hdvd4
  have hb_lt : b < m - 1 - d := by rcases hlayer with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hcheck : ∀ x : ℕ, 1 ≤ x → x ≤ 4 → ∀ y : ℕ, y ≤ b → 1 + d + ModeA.rainbow.val x + x * y ≠ m := by
    intro x hx1 hx4 y hyb heq
    have hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · change 1 + d + 0 + 1 * y = m at heq; omega
    · change 1 + d + 1 + 2 * y = m at heq; omega
    · change 1 + d + 3 + 3 * y = m at heq
      have h3 : 3 ∣ m - 4 - d := ⟨y, by omega⟩
      exact hM_ndvd 3 Nat.prime_three (dvd_refl 3) h3
    · change 1 + d + 6 + 4 * y = m at heq; omega
  rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨L, e, hLpos, he15, hbe, hcop⟩ := exists_4layer (by omega : 4 ≤ b)
    apply avoid_qlayer (q := 4) (a := 4) (L := L) (e := e) (d := d) (h := 1) (mA := .rainbow)
      (by omega) hLpos (by omega) hcop (Or.inl rfl) (by simp)
    · change c = 1 + 6 + d + 4 * (4 * L + e); omega
    · omega
    · intro x hx; have : x.choose 2 ≤ 6 := by interval_cases x <;> decide
      simp only [ModeA.val]; omega
    · intro x _ hxa; have : x.choose 2 ≤ 6 := by interval_cases x <;> decide
      have hxle : x * (L + e) ≤ 4 * (L + e) := Nat.mul_le_mul_right (L + e) hxa
      simp only [ModeA.val]; omega
    · intro x hx1 hxa y _ hyb; exact hcheck x hx1 hxa y (by omega)
  · obtain ⟨L, e, hLpos, he5, hbe, hcop⟩ := exists_3layer (by omega : 3 ≤ b)
    apply avoid_qlayer (q := 3) (a := 4) (L := L) (e := e) (d := d) (h := 1) (mA := .rainbow)
      (by omega) hLpos (by omega) hcop (Or.inl rfl) (by simp)
    · change c = 1 + 6 + d + 4 * (3 * L + e); omega
    · omega
    · intro x hx; have : x.choose 2 ≤ 6 := by interval_cases x <;> decide
      simp only [ModeA.val]; omega
    · intro x _ hxa; have : x.choose 2 ≤ 6 := by interval_cases x <;> decide
      have hxle : x * (L + e) ≤ 4 * (L + e) := Nat.mul_le_mul_right (L + e) hxa
      simp only [ModeA.val]; omega
    · intro x hx1 hxa y _ hyb; exact hcheck x hx1 hxa y (by omega)

/-- Helper for prime `a ∈ {5, 7, 11, 13}` with `¬ a ∣ (c - m)` and explicit `(M, K, S)`. -/
theorem avoid_small_prime_a {c m a M K : ℕ} {S : Finset ℕ}
    (haP : a.Prime) (ha5 : 5 ≤ a) (hhi : c ≤ 3 * m) (hndvd_a : ¬ a ∣ (c - m))
    (hM : 0 < M) (hK : 0 < K) (hcop : Nat.Coprime a M)
    (hS : ∀ q ∈ S, q.Prime ∧ Nat.Coprime q a ∧ Nat.Coprime q M)
    (hpig : ∑ q ∈ S, (K + q - 1) / q < K)
    (hcover : ∀ q : ℕ, q.Prime → q < a → q ∣ M ∨ q ∈ S)
    (hlayer : (4 * a * (K * a * M - 1) + (K * a * M - 1) + 15 * a + 1 ≤ c ∧
               3 * (K * a * M - 1) + 45 * a + 3 < 4 * m - c) ∨
              (3 * a * (K * a * M - 1) + (K * a * M - 1) + 5 * a + 1 ≤ c ∧
               2 * (K * a * M - 1) + 10 * a + 2 < 3 * m - c)) :
    ¬ P c m := by
  have h1 : 1 ≤ K * a * M := Nat.mul_pos (Nat.mul_pos hK haP.pos) hM
  have hm0 : K * a * M ≤ m - 1 := by rcases hlayer with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  obtain ⟨d, hd_lt, hd_mod, hM_ndvd, hS_ndvd⟩ :=
    exists_sieved_d haP.pos hM hK hcop hS hpig hm0
  have hd_le : d ≤ K * a * M - 1 := by omega
  have hdvd_a : a ∣ c - 1 - d := (Nat.modEq_iff_dvd' (by omega : d ≤ c - 1)).mp hd_mod
  apply avoid_emptyA_of_d (a := a) (d := d) (by omega) hhi (by omega) hdvd_a (by omega)
  · intro x hx2 hxa hdvd_x
    by_cases hxeq : x = a
    · subst hxeq
      have hsub : c - m = (c - 1 - d) - (m - 1 - d) := by omega
      rw [hsub] at hndvd_a
      exact hndvd_a (Nat.dvd_sub hdvd_a hdvd_x)
    · obtain ⟨q, hqP, hqx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
      have hqlt : q < a := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqx) (by omega)
      have hqdvd : q ∣ m - 1 - d := dvd_trans hqx hdvd_x
      rcases hcover q hqP hqlt with hqM | hqS
      · exact hM_ndvd q hqP hqM hqdvd
      · exact hS_ndvd q hqS hqdvd
  · rcases hlayer with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · left; constructor
      · have := Nat.mul_le_mul_left (4 * a) hd_le; omega
      · omega
    · right; constructor
      · have := Nat.mul_le_mul_left (3 * a) hd_le; omega
      · omega

/-- Case 5a: `¬ 3 ∣ (c - m)` and `c ≤ 3 * m - 13` via `a = 3, M = 2, K = 1 (d ≤ 5)`. -/
theorem avoid_not3_a3 {c m : ℕ} (hhi : c ≤ 3 * m - 13) (hndvd3 : ¬ 3 ∣ (c - m))
    (hlayer : (111 ≤ c ∧ 153 < 4 * m - c) ∨ (66 ≤ c ∧ 42 < 3 * m - c)) : ¬ P c m := by
  have hm0 : 1 * 3 * 2 ≤ m - 1 := by rcases hlayer with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  obtain ⟨d, hd_lt, hd_mod, hM_ndvd, _⟩ :=
    exists_sieved_d (a := 3) (M := 2) (K := 1) (r := c - 1) (m0 := m - 1) (S := ∅)
      (by omega) (by omega) (by omega) (by decide) (by simp) (by simp) hm0
  have hdvd3 : 3 ∣ c - 1 - d := Nat.dvd_of_mod_eq_zero (by omega)
  let b := (c - 1 - d) / 3
  have hab : 3 * b = c - 1 - d := Nat.mul_div_cancel' hdvd3
  have hb_lt : b < m - 1 - d := by omega
  have hcheck : ∀ x : ℕ, 1 ≤ x → x ≤ 3 → ∀ y : ℕ, y ≤ b → 1 + d + x * y ≠ m := by
    intro x hx1 hx3 y hyb heq
    have hx : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx with rfl | rfl | rfl
    · omega
    · exact hM_ndvd 2 Nat.prime_two (dvd_refl 2) ⟨y, by omega⟩
    · have hsub : c - m = (c - 1 - d) - (m - 1 - d) := by omega
      rw [hsub] at hndvd3
      exact hndvd3 (Nat.dvd_sub hdvd3 ⟨y, by omega⟩)
  rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨L, e, hLpos, he15, hbe, hcop⟩ := exists_4layer (by omega : 4 ≤ b)
    apply avoid_qlayer (q := 4) (a := 3) (L := L) (e := e) (d := d) (h := 1) (mA := .empty)
      (by omega) hLpos (by omega) hcop (Or.inl rfl) (by simp)
    · simp only [ModeA.val]; omega
    · omega
    · intro x _; simp only [ModeA.val]; omega
    · intro x _ hxa
      have hxle : x * (L + e) ≤ 3 * (L + e) := Nat.mul_le_mul_right (L + e) hxa
      simp only [ModeA.val, add_zero]; omega
    · intro x hx1 hxa y _ hyb; simp only [ModeA.val, add_zero]; exact hcheck x hx1 hxa y (by omega)
  · obtain ⟨L, e, hLpos, he5, hbe, hcop⟩ := exists_3layer (by omega : 3 ≤ b)
    apply avoid_qlayer (q := 3) (a := 3) (L := L) (e := e) (d := d) (h := 1) (mA := .empty)
      (by omega) hLpos (by omega) hcop (Or.inl rfl) (by simp)
    · simp only [ModeA.val]; omega
    · omega
    · intro x _; simp only [ModeA.val]; omega
    · intro x _ hxa
      have hxle : x * (L + e) ≤ 3 * (L + e) := Nat.mul_le_mul_right (L + e) hxa
      simp only [ModeA.val, add_zero]; omega
    · intro x hx1 hxa y _ hyb; simp only [ModeA.val, add_zero]; exact hcheck x hx1 hxa y (by omega)

/-- Case 5b: `¬ 3 ∣ (c - m)` via `a = 9, M = 2, S = {5, 7}, K = 4 (d ≤ 71)`. -/
theorem avoid_not3_a9 {c m : ℕ} (hhi : c ≤ 3 * m) (hndvd3 : ¬ 3 ∣ (c - m))
    (hlayer : (2763 ≤ c ∧ 621 < 4 * m - c) ∨ (2034 ≤ c ∧ 234 < 3 * m - c)) : ¬ P c m := by
  have hm0 : 4 * 9 * 2 ≤ m - 1 := by rcases hlayer with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  obtain ⟨d, hd_lt, hd_mod, hM_ndvd, hS_ndvd⟩ :=
    exists_sieved_d (a := 9) (M := 2) (K := 4) (r := c - 1) (m0 := m - 1) (S := {5, 7})
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) hm0
  have hdvd9 : 9 ∣ c - 1 - d := Nat.dvd_of_mod_eq_zero (by omega)
  apply avoid_emptyA_of_d (a := 9) (d := d) (by omega) hhi (by omega) hdvd9 (by omega)
  · intro x hx2 hx9 hdvd_x
    have hx : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hM_ndvd 2 Nat.prime_two (dvd_refl 2) hdvd_x
    · have h3c : 3 ∣ c - 1 - d := dvd_trans (by decide : 3 ∣ 9) hdvd9
      have hsub : c - m = (c - 1 - d) - (m - 1 - d) := by omega
      rw [hsub] at hndvd3; exact hndvd3 (Nat.dvd_sub h3c hdvd_x)
    · exact hM_ndvd 2 Nat.prime_two (dvd_refl 2) (dvd_trans (by decide : 2 ∣ 4) hdvd_x)
    · exact hS_ndvd 5 (by simp) hdvd_x
    · exact hM_ndvd 2 Nat.prime_two (dvd_refl 2) (dvd_trans (by decide : 2 ∣ 6) hdvd_x)
    · exact hS_ndvd 7 (by simp) hdvd_x
    · exact hM_ndvd 2 Nat.prime_two (dvd_refl 2) (dvd_trans (by decide : 2 ∣ 8) hdvd_x)
    · have h3c : 3 ∣ c - 1 - d := dvd_trans (by decide : 3 ∣ 9) hdvd9
      have h3m : 3 ∣ m - 1 - d := dvd_trans (by decide : 3 ∣ 9) hdvd_x
      have hsub : c - m = (c - 1 - d) - (m - 1 - d) := by omega
      rw [hsub] at hndvd3; exact hndvd3 (Nat.dvd_sub h3c h3m)
  · rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega

/-- Case 6: `(c - m) % 8 = 4` via `a = 8`, rainbow `K_8` (`fA = 28`), `d ≤ 39`. -/
theorem avoid_g_mod8_eq4 {c m : ℕ} (hhi : c ≤ 3 * m) (hmod : (c - m) % 8 = 4)
    (hlayer : (1436 ≤ c ∧ 564 < 4 * m - c) ∨ (1044 ≤ c ∧ 216 < 3 * m - c)) : ¬ P c m := by
  -- Choose d = r + 8 * j with r = (c - 29) % 8, j < 5, avoiding 3 | m - 4 - d, 5 | m - 11 - d, 7 | m - 22 - d
  let r0 : ℕ := (c - 29) % 8
  let df (j : Fin 5) : ℕ := r0 + 8 * j.val
  let b3 : Finset (Fin 5) := univ.filter fun j => (m - 4 - df j) % 3 = 0
  let b5 : Finset (Fin 5) := univ.filter fun j => (m - 11 - df j) % 5 = 0
  let b7 : Finset (Fin 5) := univ.filter fun j => (m - 22 - df j) % 7 = 0
  have hm50 : 100 ≤ m := by rcases hlayer with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hb3 : b3.card ≤ 2 := by
    have hsub : b3 ⊆ univ.filter fun j : Fin 5 => ((m - 4 - r0) % 3 + j.val) % 3 = 0 := by
      intro j hj
      have h := (mem_filter.mp hj).2
      dsimp [df] at h
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact (card_le_card hsub).trans (by simpa using card_filter_mod_zero_le (K := 5) (q := 3) (by omega) _)
  have hb5 : b5.card ≤ 1 := by
    have hsub : b5 ⊆ univ.filter fun j : Fin 5 => ((3 * (m - 11 - r0)) % 5 + j.val) % 5 = 0 := by
      intro j hj
      have h := (mem_filter.mp hj).2
      dsimp [df] at h
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact (card_le_card hsub).trans (by simpa using card_filter_mod_zero_le (K := 5) (q := 5) (by omega) _)
  have hb7 : b7.card ≤ 1 := by
    have hsub : b7 ⊆ univ.filter fun j : Fin 5 => ((6 * (m - 22 - r0)) % 7 + j.val) % 7 = 0 := by
      intro j hj
      have h := (mem_filter.mp hj).2
      dsimp [df] at h
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact (card_le_card hsub).trans (by simpa using card_filter_mod_zero_le (K := 5) (q := 7) (by omega) _)
  have hlt : (b3 ∪ (b5 ∪ b7)).card < (univ : Finset (Fin 5)).card := by
    have h1 := card_union_le b3 (b5 ∪ b7)
    have h2 := card_union_le b5 b7
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨j, -, hjnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  let d := df j
  have hd39 : d ≤ 39 := by dsimp [d, df, r0]; have := j.isLt; omega
  have hnot3 : (m - 4 - d) % 3 ≠ 0 := fun h => hjnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hnot5 : (m - 11 - d) % 5 ≠ 0 := fun h => hjnot (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hnot7 : (m - 22 - d) % 7 ≠ 0 := fun h => hjnot (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hdvd8 : 8 ∣ c - 29 - d := Nat.dvd_of_mod_eq_zero (by dsimp [d, df, r0]; omega)
  let b := (c - 29 - d) / 8
  have hab : 8 * b = c - 29 - d := Nat.mul_div_cancel' hdvd8
  have hd_mod8 : d % 8 = (c - 29) % 8 := by dsimp [d, df, r0]; omega
  have hc1044 : 1044 ≤ c := by rcases hlayer with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hcheck : ∀ x : ℕ, 1 ≤ x → x ≤ 8 → ∀ y : ℕ, y ≤ b → 1 + d + ModeA.rainbow.val x + x * y ≠ m := by
    intro x hx1 hx8 y hyb heq
    have hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change 1 + d + 0 + 1 * y = m at heq; omega
    · change 1 + d + 1 + 2 * y = m at heq; omega
    · change 1 + d + 3 + 3 * y = m at heq; omega
    · change 1 + d + 6 + 4 * y = m at heq; omega
    · change 1 + d + 10 + 5 * y = m at heq; omega
    · change 1 + d + 15 + 6 * y = m at heq; omega
    · change 1 + d + 21 + 7 * y = m at heq; omega
    · change 1 + d + 28 + 8 * y = m at heq; omega
  rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨L, e, hLpos, he15, hbe, hcop⟩ := exists_4layer (by omega : 4 ≤ b)
    apply avoid_qlayer (q := 4) (a := 8) (L := L) (e := e) (d := d) (h := 1) (mA := .rainbow)
      (by omega) hLpos (by omega) hcop (Or.inl rfl) (by simp)
    · change c = 1 + 28 + d + 8 * (4 * L + e); omega
    · omega
    · intro x hx; have : x.choose 2 ≤ 28 := by interval_cases x <;> decide
      simp only [ModeA.val]; omega
    · intro x _ hxa; have : x.choose 2 ≤ 28 := by interval_cases x <;> decide
      have hxle : x * (L + e) ≤ 8 * (L + e) := Nat.mul_le_mul_right (L + e) hxa
      simp only [ModeA.val]; omega
    · intro x hx1 hxa y _ hyb; exact hcheck x hx1 hxa y (by omega)
  · obtain ⟨L, e, hLpos, he5, hbe, hcop⟩ := exists_3layer (by omega : 3 ≤ b)
    apply avoid_qlayer (q := 3) (a := 8) (L := L) (e := e) (d := d) (h := 1) (mA := .rainbow)
      (by omega) hLpos (by omega) hcop (Or.inl rfl) (by simp)
    · change c = 1 + 28 + d + 8 * (3 * L + e); omega
    · omega
    · intro x hx; have : x.choose 2 ≤ 28 := by interval_cases x <;> decide
      simp only [ModeA.val]; omega
    · intro x _ hxa; have : x.choose 2 ≤ 28 := by interval_cases x <;> decide
      have hxle : x * (L + e) ≤ 8 * (L + e) := Nat.mul_le_mul_right (L + e) hxa
      simp only [ModeA.val]; omega
    · intro x hx1 hxa y _ hyb; exact hcheck x hx1 hxa y (by omega)

lemma dvd_eight_of_mods {n : ℕ} (h2 : ¬ n % 2 ≠ 0) (h4 : n % 4 ≠ 2) (h8 : n % 8 ≠ 4) : 8 ∣ n :=
  Nat.dvd_of_mod_eq_zero (by omega)

theorem avoid_not5 {c m : ℕ} (hhi : c ≤ 3 * m) (h5 : ¬ 5 ∣ (c - m))
    (hlayer : (475 ≤ c ∧ 285 < 4 * m - c) ∨ (330 ≤ c ∧ 90 < 3 * m - c)) : ¬ P c m :=
  avoid_small_prime_a (a := 5) (M := 2) (K := 2) (S := {3})
    (by decide) (by omega) hhi h5 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by intro q hqP hq5
        have : q = 2 ∨ q = 3 := by
          have := hqP.two_le
          have h4 : q ≠ 4 := fun e => by subst e; exact absurd hqP (by decide)
          omega
        rcases this with rfl | rfl <;> simp)
    (by rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))

theorem avoid_not7 {c m : ℕ} (hhi : c ≤ 3 * m) (h7 : ¬ 7 ∣ (c - m))
    (hlayer : (1295 ≤ c ∧ 441 < 4 * m - c) ∨ (938 ≤ c ∧ 154 < 3 * m - c)) : ¬ P c m :=
  avoid_small_prime_a (a := 7) (M := 2) (K := 3) (S := {3, 5})
    (by decide) (by omega) hhi h7 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by intro q hqP hq7
        have : q = 2 ∨ q = 3 ∨ q = 5 := by
          have := hqP.two_le
          have h4 : q ≠ 4 := fun e => by subst e; exact absurd hqP (by decide)
          have h6 : q ≠ 6 := fun e => by subst e; exact absurd hqP (by decide)
          omega
        rcases this with rfl | rfl | rfl <;> simp)
    (by rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))

theorem avoid_not11 {c m : ℕ} (hhi : c ≤ 3 * m) (h11 : ¬ 11 ∣ (c - m))
    (hlayer : (5071 ≤ c ∧ 825 < 4 * m - c) ∨ (3762 ≤ c ∧ 330 < 3 * m - c)) : ¬ P c m :=
  avoid_small_prime_a (a := 11) (M := 2) (K := 5) (S := {3, 5, 7})
    (by decide) (by omega) hhi h11 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by intro q hqP hq11
        have : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
          have h2 := hqP.two_le
          interval_cases q <;> first | omega | (exfalso; exact absurd hqP (by decide))
        rcases this with rfl | rfl | rfl | rfl <;> simp)
    (by rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))

theorem avoid_not13 {c m : ℕ} (hhi : c ≤ 3 * m) (h13 : ¬ 13 ∣ (c - m))
    (hlayer : (12545 ≤ c ∧ 1287 < 4 * m - c) ∨ (9386 ≤ c ∧ 598 < 3 * m - c)) : ¬ P c m :=
  avoid_small_prime_a (a := 13) (M := 2) (K := 9) (S := {3, 5, 7, 11})
    (by decide) (by omega) hhi h13 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by intro q hqP hq13
        have : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by
          have h2 := hqP.two_le
          interval_cases q <;> first | omega | (exfalso; exact absurd hqP (by decide))
        rcases this with rfl | rfl | rfl | rfl | rfl <;> simp)
    (by rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))

/-- Combined analytic theorem: covers EVERY `(c, m)` with `8 ≤ m`, `5*m < 2*c ≤ 6*m`,
and `1711 ≤ m` (plus almost all smaller `m`). -/
theorem avoid_analytic_ge_1711 {c m : ℕ} (hm : 1711 ≤ m) (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m) :
    ¬ P c m := by
  by_cases h2 : (c - m) % 2 ≠ 0
  · exact avoid_odd_g (by omega) hhi h2 (Or.inl (by omega))
  by_cases h4 : (c - m) % 4 = 2
  · exact avoid_g_mod4_eq2 (by omega) hhi h4 (Or.inl (by omega))
  by_cases h5 : ¬ 5 ∣ (c - m)
  · exact avoid_not5 hhi h5 (Or.inl (by clear h2 h4 h5; omega))
  by_cases h7 : ¬ 7 ∣ (c - m)
  · exact avoid_not7 hhi h7 (Or.inl (by clear h2 h4 h5 h7; omega))
  by_cases h3 : ¬ 3 ∣ (c - m)
  · exact avoid_not3_a9 hhi h3 (Or.inl (by clear h2 h4 h5 h7 h3; omega))
  by_cases h8 : (c - m) % 8 = 4
  · exact avoid_g_mod8_eq4 hhi h8 (Or.inl (by clear h2 h4 h5 h7 h3 h8; omega))
  have h840 : 840 ∣ (c - m) := by
    have hd2 : 8 ∣ (c - m) := dvd_eight_of_mods h2 h4 h8
    have hd3 : 3 ∣ (c - m) := not_not.mp h3
    have hd5 : 5 ∣ (c - m) := not_not.mp h5
    have hd7 : 7 ∣ (c - m) := not_not.mp h7
    have h24 : 24 ∣ (c - m) := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd2 hd3
    have h120 : 120 ∣ (c - m) := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h24 hd5
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h120 hd7
  by_cases h11 : ¬ 11 ∣ (c - m)
  · by_cases hclose : 3 * m - c ≤ 330
    · have hcm3360 : 3360 ≤ c - m := by
        obtain ⟨q, hq⟩ := h840
        clear h2 h4 h5 h7 h3 h8 h11
        omega
      exact avoid_not11 hhi h11 (Or.inl (by clear h2 h4 h5 h7 h3 h8 h840 h11; omega))
    · exact avoid_not11 hhi h11 (Or.inr (by clear h2 h4 h5 h7 h3 h8 h840 h11; omega))
  -- Now 8 * 3 * 5 * 7 * 11 = 9240 divides c - m <= 2 * m, so m >= 4620!
  have h9240 : 9240 ∣ (c - m) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h840 (not_not.mp h11)
  have hm4620 : 4620 ≤ m := by
    have hge : 9240 ≤ c - m := Nat.le_of_dvd (by clear h2 h4 h5 h7 h3 h8 h840 h11 h9240; omega) h9240
    clear h2 h4 h5 h7 h3 h8 h840 h11 h9240
    omega
  by_cases h13 : ¬ 13 ∣ (c - m)
  · by_cases hclose : 3 * m - c ≤ 598
    · exact avoid_not13 hhi h13 (Or.inl (by clear h2 h4 h5 h7 h3 h8 h840 h11 h9240 h13; omega))
    · exact avoid_not13 hhi h13 (Or.inr (by clear h2 h4 h5 h7 h3 h8 h840 h11 h9240 h13; omega))
  -- Now 9240 * 13 = 120120 divides c - m, so the least prime p ∤ (c - m) satisfies p ≥ 17!
  have hcm_pos : 0 < c - m := by clear h2 h4 h5 h7 h3 h8 h840 h11 h9240 h13; omega
  have hex : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ (c - m) := by
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (c - m + 1)
    exact ⟨p, hp_prime, fun hd => absurd (Nat.le_of_dvd hcm_pos hd) (Nat.not_le.mpr (Nat.lt_of_succ_le hp_gt))⟩
  classical
  let p := Nat.find hex
  have hp_spec : p.Prime ∧ ¬ p ∣ (c - m) := Nat.find_spec hex
  have hp_min : ∀ q : ℕ, q.Prime → q < p → q ∣ (c - m) := by
    intro q hqP hqlt
    by_contra hqnd
    exact Nat.find_min hex hqlt ⟨hqP, hqnd⟩
  have hp17 : 17 ≤ p := by
    by_contra hlt
    have h2' : 2 ∣ (c - m) := dvd_trans (by decide : 2 ∣ 840) h840
    have h3' : 3 ∣ (c - m) := not_not.mp h3
    have h5' : 5 ∣ (c - m) := not_not.mp h5
    have h7' : 7 ∣ (c - m) := not_not.mp h7
    have h11' : 11 ∣ (c - m) := not_not.mp h11
    have h13' : 13 ∣ (c - m) := not_not.mp h13
    have hp2 := hp_spec.1.two_le
    interval_cases p
    all_goals first | exact hp_spec.2 h2' | exact hp_spec.2 h3' | exact hp_spec.2 h5' |
      exact hp_spec.2 h7' | exact hp_spec.2 h11' | exact hp_spec.2 h13' |
      exact absurd hp_spec.1 (by decide)
  exact avoid_large_least_prime (by clear h2 h4 h5 h7 h3 h8 h840 h11 h9240 h13; omega) hlo hhi
    hp_spec.1 hp17 hp_spec.2 hp_min


-- ## Module 5: Orthogonal Bipartite Avoidance, Representation Checker & Bounded Cases

inductive VMode | zero | mono | rainbow deriving DecidableEq

def VMode.val (vM : VMode) (x : ℕ) : ℕ :=
  match vM with
  | .zero => 0
  | .mono => if 1 ≤ x then 1 else 0
  | .rainbow => x

def VMode.Col (vM : VMode) (a : ℕ) : Type :=
  match vM with
  | .zero => Empty
  | .mono => Unit
  | .rainbow => Fin a

instance instFintypeVModeCol (vM : VMode) (a : ℕ) : Fintype (vM.Col a) := by
  cases vM <;> dsimp [VMode.Col] <;> infer_instance

instance instDecEqVModeCol (vM : VMode) (a : ℕ) : DecidableEq (vM.Col a) := by
  cases vM <;> dsimp [VMode.Col] <;> infer_instance

lemma VMode.card_col (vM : VMode) {a : ℕ} (ha1 : vM = .mono → 1 ≤ a) :
    Fintype.card (vM.Col a) = vM.val a := by
  cases vM with
  | zero => dsimp only [VMode.Col, VMode.val]; exact Fintype.card_empty
  | mono => simp [VMode.Col, VMode.val, ha1 rfl]
  | rainbow => simp [VMode.Col, VMode.val]

def vertMode (vM : VMode) {a : ℕ} (u : Fin a) : Option (vM.Col a) :=
  match vM with
  | .zero => none
  | .mono => some ()
  | .rainbow => some u

/-- Orthogonal bipartite avoidance on `V = Fin a ⊕ Fin b` with independent vertex-to-root
and internal-edge modes on each side. -/
theorem avoid_bipartite_ortho {c m a b : ℕ} {vA vB : VMode} {eA eB : ModeA}
    (ha1 : vA = .mono → 1 ≤ a) (ha2 : eA = .mono → 2 ≤ a)
    (hb1 : vB = .mono → 1 ≤ b) (hb2 : eB = .mono → 2 ≤ b)
    (hc : c = 1 + vA.val a + eA.val a + vB.val b + eB.val b + a * b)
    (havoid : ∀ x : ℕ, x ≤ a → ∀ y : ℕ, y ≤ b →
      1 + vA.val x + eA.val x + vB.val y + eB.val y + x * y ≠ m) :
    ¬ P c m := by
  classical
  let V := Fin a ⊕ Fin b
  let C := Unit ⊕ vA.Col a ⊕ eA.Col a ⊕ vB.Col b ⊕ eB.Col b ⊕ (Fin a × Fin b)
  have hC_card : Fintype.card C = c := by
    simp only [C, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      VMode.card_col vA ha1, ModeA.card_col eA ha2,
      VMode.card_col vB hb1, ModeA.card_col eB hb2, hc]
    ring
  let bg : C := Sum.inl ()
  let eVA (u : Fin a) : C :=
    match vertMode vA u with
    | none => bg
    | some col => Sum.inr (Sum.inl col)
  let eVB (v : Fin b) : C :=
    match vertMode vB v with
    | none => bg
    | some col => Sum.inr (Sum.inr (Sum.inr (Sum.inl col)))
  let eEA (u1 u2 : Fin a) : C :=
    if h : u1 = u2 then bg
    else match edgeAMode eA u1 u2 h with
    | none => bg
    | some col => Sum.inr (Sum.inr (Sum.inl col))
  let eEB (v1 v2 : Fin b) : C :=
    if h : v1 = v2 then bg
    else match edgeAMode eB v1 v2 h with
    | none => bg
    | some col => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl col))))
  have eEA_symm (u1 u2 : Fin a) : eEA u1 u2 = eEA u2 u1 := by
    by_cases h : u1 = u2
    · subst u2; rfl
    · simp only [eEA, dif_neg h, dif_neg (Ne.symm h), edgeAMode_symm eA u1 u2 h]
  have eEB_symm (v1 v2 : Fin b) : eEB v1 v2 = eEB v2 v1 := by
    by_cases h : v1 = v2
    · subst v2; rfl
    · simp only [eEB, dif_neg h, dif_neg (Ne.symm h), edgeAMode_symm eB v1 v2 h]
  let edge : Option V → Option V → C
    | none, none => bg
    | none, some (Sum.inl u) => eVA u
    | some (Sum.inl u), none => eVA u
    | none, some (Sum.inr v) => eVB v
    | some (Sum.inr v), none => eVB v
    | some (Sum.inl u1), some (Sum.inl u2) => eEA u1 u2
    | some (Sum.inr v1), some (Sum.inr v2) => eEB v1 v2
    | some (Sum.inl u), some (Sum.inr v) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (u, v)))))
    | some (Sum.inr v), some (Sum.inl u) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (u, v)))))
  have hsym : ∀ u v : Option V, edge u v = edge v u := by
    intro u v
    rcases u with _ | (u | u) <;> rcases v with _ | (v | v)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact eEA_symm u v
    · rfl
    · rfl
    · rfl
    · exact eEB_symm u v
  apply avoid_of_edge hC_card edge hsym
  · intro col
    rcases col with ⟨⟩ | (z | (z | (z | (z | ⟨u, v⟩))))
    · left; rfl
    · right
      cases vA with
      | zero => exact Empty.elim z
      | mono =>
        have ha1' := ha1 rfl
        refine ⟨none, some (Sum.inl ⟨0, by omega⟩), by simp, ?_⟩
        cases z; rfl
      | rainbow =>
        exact ⟨none, some (Sum.inl z), by simp, rfl⟩
    · right
      cases eA with
      | empty => exact Empty.elim z
      | rainbow =>
        obtain ⟨u, v, huv, hs⟩ := card_eq_two.mp z.2
        refine ⟨some (Sum.inl u), some (Sum.inl v), fun h => huv (Sum.inl.inj (Option.some.inj h)), ?_⟩
        change eEA u v = Sum.inr (Sum.inr (Sum.inl z))
        simp only [eEA, dif_neg huv, edgeAMode]
        congr 3; exact Subtype.ext hs.symm
      | mono =>
        have ha2' := ha2 rfl
        let u : Fin a := ⟨0, by omega⟩
        let v : Fin a := ⟨1, by omega⟩
        have huv : u ≠ v := by intro he; have := congrArg Fin.val he; norm_num [u, v] at this
        refine ⟨some (Sum.inl u), some (Sum.inl v), fun h => huv (Sum.inl.inj (Option.some.inj h)), ?_⟩
        change eEA u v = Sum.inr (Sum.inr (Sum.inl z))
        simp only [eEA, dif_neg huv, edgeAMode]
        cases z; rfl
    · right
      cases vB with
      | zero => exact Empty.elim z
      | mono =>
        have hb1' := hb1 rfl
        refine ⟨none, some (Sum.inr ⟨0, by omega⟩), by simp, ?_⟩
        cases z; rfl
      | rainbow =>
        exact ⟨none, some (Sum.inr z), by simp, rfl⟩
    · right
      cases eB with
      | empty => exact Empty.elim z
      | rainbow =>
        obtain ⟨u, v, huv, hs⟩ := card_eq_two.mp z.2
        refine ⟨some (Sum.inr u), some (Sum.inr v), fun h => huv (Sum.inr.inj (Option.some.inj h)), ?_⟩
        change eEB u v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl z))))
        simp only [eEB, dif_neg huv, edgeAMode]
        congr 5; exact Subtype.ext hs.symm
      | mono =>
        have hb2' := hb2 rfl
        let u : Fin b := ⟨0, by omega⟩
        let v : Fin b := ⟨1, by omega⟩
        have huv : u ≠ v := by intro he; have := congrArg Fin.val he; norm_num [u, v] at this
        refine ⟨some (Sum.inr u), some (Sum.inr v), fun h => huv (Sum.inr.inj (Option.some.inj h)), ?_⟩
        change eEB u v = Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl z))))
        simp only [eEB, dif_neg huv, edgeAMode]
        cases z; rfl
    · right
      exact ⟨some (Sum.inl u), some (Sum.inr v), by simp, rfl⟩
  · intro U hU
    let S : Finset (Fin a) := (univ : Finset (Fin a)).filter fun u => some (Sum.inl u) ∈ U
    let T : Finset (Fin b) := (univ : Finset (Fin b)).filter fun v => some (Sum.inr v) ∈ U
    let pal : Finset C :=
      insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
    let P0 : Finset Unit := univ.filter fun z => Sum.inl z ∈ pal
    let P1 : Finset (vA.Col a) := univ.filter fun z => Sum.inr (Sum.inl z) ∈ pal
    let P2 : Finset (eA.Col a) := univ.filter fun z => Sum.inr (Sum.inr (Sum.inl z)) ∈ pal
    let P3 : Finset (vB.Col b) := univ.filter fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) ∈ pal
    let P4 : Finset (eB.Col b) := univ.filter fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))) ∈ pal
    let P5 : Finset (Fin a × Fin b) := univ.filter fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr z)))) ∈ pal
    have hpal_card : pal.card = P0.card + P1.card + P2.card + P3.card + P4.card + P5.card := by
      have hdecomp : pal =
          P0.image Sum.inl ∪
          (P1.image (fun z => Sum.inr (Sum.inl z)) ∪
          (P2.image (fun z => Sum.inr (Sum.inr (Sum.inl z))) ∪
          (P3.image (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))) ∪
          (P4.image (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl z))))) ∪
           P5.image (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr z))))))))) := by
        ext x
        rcases x with z | (z | (z | (z | (z | z))))
        · cases z
          simp [C, P0, P1, P2, P3, P4, P5]
          exact ⟨fun h => ⟨(), h⟩, fun ⟨⟨⟩, h⟩ => h⟩
        all_goals simp [C, P0, P1, P2, P3, P4, P5]
      rw [hdecomp, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
          card_union_of_disjoint, card_union_of_disjoint]
      · dsimp only [C]
        rw [card_image_of_injective _ Sum.inl_injective,
            card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
            card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))),
            card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))),
            card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))),
            card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))))]
        ring
      all_goals
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
        repeat
          rcases mem_union.mp hx2 with hx2 | hx2
          · obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
        obtain ⟨_, _, h⟩ := mem_image.mp hx2; cases h
    have hP0 : P0.card = 1 := by
      have h : P0 = univ := by
        ext ⟨⟩
        simp only [mem_univ, iff_true, P0, mem_filter, true_and]
        dsimp only [pal]; rw [mem_palette_iff]; left; rfl
      rw [h, card_univ, Fintype.card_unit]
    have hP5 : P5 = S ×ˢ T := by
      ext ⟨u, v⟩
      simp only [P5, mem_filter, mem_univ, true_and, mem_product, S, T]
      dsimp only [pal]; rw [mem_palette_iff]
      constructor
      · rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
        · cases hbg
        · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
          · cases hed
          · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
          · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
          · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
          · rcases eq_or_ne u1 u2 with rfl | hu12
            · simp [edge, eEA, bg] at hed
            · simp only [edge, eEA, dif_neg hu12, bg] at hed; split at hed <;> cases hed
          · simp only [edge] at hed
            have hu := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed)))))
            have hv := congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed)))))
            subst hu; subst hv; exact ⟨hw1, hw2⟩
          · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
          · simp only [edge] at hed
            have hu := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed)))))
            have hv := congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed)))))
            subst hu; subst hv; exact ⟨hw2, hw1⟩
          · rcases eq_or_ne v1 v2 with rfl | hv12
            · simp [edge, eEB, bg] at hed
            · simp only [edge, eEB, dif_neg hv12, bg] at hed; split at hed <;> cases hed
      · rintro ⟨hu, hv⟩
        exact Or.inr ⟨some (Sum.inl u), hu, some (Sum.inr v), hv, by simp, rfl⟩
    have hP1 : P1.card = vA.val S.card := by
      cases vA with
      | zero =>
        have h0 : P1 = ∅ := by ext z; exact Empty.elim z
        simp [h0, VMode.val]
      | mono =>
        simp only [VMode.val]
        by_cases hS1 : 1 ≤ S.card
        · simp only [hS1, ↓reduceIte]
          obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < S.card)
          have hu_univ : P1 = univ := by
            ext z
            simp only [mem_univ, iff_true, P1, mem_filter, true_and]
            dsimp only [pal]; rw [mem_palette_iff]; right
            refine ⟨none, hU, some (Sum.inl u), (mem_filter.mp hu).2, by simp, ?_⟩
            cases z; rfl
          rw [hu_univ, card_univ, VMode.card_col .mono ha1]
          simp [VMode.val, ha1 rfl]
        · simp only [hS1, ↓reduceIte]
          have h0 : P1 = ∅ := by
            ext z
            simp only [notMem_empty, iff_false, P1, mem_filter, mem_univ, true_and]
            dsimp only [pal]; rw [mem_palette_iff]
            rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · exact hS1 (card_pos.mpr ⟨u2, mem_filter.mpr ⟨mem_univ _, hw2⟩⟩)
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · exact hS1 (card_pos.mpr ⟨u1, mem_filter.mpr ⟨mem_univ _, hw1⟩⟩)
              · rcases eq_or_ne u1 u2 with rfl | hu12
                · simp [edge, eEA, bg] at hed
                · simp only [edge, eEA, dif_neg hu12, bg] at hed; split at hed <;> cases hed
              · cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · cases hed
              · rcases eq_or_ne v1 v2 with rfl | hv12
                · simp [edge, eEB, bg] at hed
                · simp only [edge, eEB, dif_neg hv12, bg] at hed; split at hed <;> cases hed
          rw [h0, card_empty]
      | rainbow =>
        have heq : P1 = S := by
          ext u
          simp only [P1, mem_filter, mem_univ, true_and]
          dsimp only [pal]; rw [mem_palette_iff]
          constructor
          · rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · have hu := Sum.inl.inj (Sum.inr.inj hed); subst hu; exact mem_filter.mpr ⟨mem_univ _, hw2⟩
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · have hu := Sum.inl.inj (Sum.inr.inj hed); subst hu; exact mem_filter.mpr ⟨mem_univ _, hw1⟩
              · rcases eq_or_ne u1 u2 with rfl | hu12
                · simp [edge, eEA, bg] at hed
                · simp only [edge, eEA, dif_neg hu12, bg] at hed; split at hed <;> cases hed
              · cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · cases hed
              · rcases eq_or_ne v1 v2 with rfl | hv12
                · simp [edge, eEB, bg] at hed
                · simp only [edge, eEB, dif_neg hv12, bg] at hed; split at hed <;> cases hed
          · intro hu
            exact Or.inr ⟨none, hU, some (Sum.inl u), (mem_filter.mp hu).2, by simp, rfl⟩
        rw [heq]; rfl
    have hP3 : P3.card = vB.val T.card := by
      cases vB with
      | zero =>
        have h0 : P3 = ∅ := by ext z; exact Empty.elim z
        simp [h0, VMode.val]
      | mono =>
        simp only [VMode.val]
        by_cases hT1 : 1 ≤ T.card
        · simp only [hT1, ↓reduceIte]
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < T.card)
          have hv_univ : P3 = univ := by
            ext z
            simp only [mem_univ, iff_true, P3, mem_filter, true_and]
            dsimp only [pal]; rw [mem_palette_iff]; right
            refine ⟨none, hU, some (Sum.inr v), (mem_filter.mp hv).2, by simp, ?_⟩
            cases z; rfl
          rw [hv_univ, card_univ, VMode.card_col .mono hb1]
          simp [VMode.val, hb1 rfl]
        · simp only [hT1, ↓reduceIte]
          have h0 : P3 = ∅ := by
            ext z
            simp only [notMem_empty, iff_false, P3, mem_filter, mem_univ, true_and]
            dsimp only [pal]; rw [mem_palette_iff]
            rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · exact hT1 (card_pos.mpr ⟨v2, mem_filter.mpr ⟨mem_univ _, hw2⟩⟩)
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · rcases eq_or_ne u1 u2 with rfl | hu12
                · simp [edge, eEA, bg] at hed
                · simp only [edge, eEA, dif_neg hu12, bg] at hed; split at hed <;> cases hed
              · cases hed
              · exact hT1 (card_pos.mpr ⟨v1, mem_filter.mpr ⟨mem_univ _, hw1⟩⟩)
              · cases hed
              · rcases eq_or_ne v1 v2 with rfl | hv12
                · simp [edge, eEB, bg] at hed
                · simp only [edge, eEB, dif_neg hv12, bg] at hed; split at hed <;> cases hed
          rw [h0, card_empty]
      | rainbow =>
        have heq : P3 = T := by
          ext v
          simp only [P3, mem_filter, mem_univ, true_and]
          dsimp only [pal]; rw [mem_palette_iff]
          constructor
          · rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · have hv := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed))); subst hv
                exact mem_filter.mpr ⟨mem_univ _, hw2⟩
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · rcases eq_or_ne u1 u2 with rfl | hu12
                · simp [edge, eEA, bg] at hed
                · simp only [edge, eEA, dif_neg hu12, bg] at hed; split at hed <;> cases hed
              · cases hed
              · have hv := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed))); subst hv
                exact mem_filter.mpr ⟨mem_univ _, hw1⟩
              · cases hed
              · rcases eq_or_ne v1 v2 with rfl | hv12
                · simp [edge, eEB, bg] at hed
                · simp only [edge, eEB, dif_neg hv12, bg] at hed; split at hed <;> cases hed
          · intro hv
            exact Or.inr ⟨none, hU, some (Sum.inr v), (mem_filter.mp hv).2, by simp, rfl⟩
        rw [heq]; rfl
    have hP2 : P2.card = eA.val S.card := by
      cases eA with
      | empty =>
        have h0 : P2 = ∅ := by ext z; exact Empty.elim z
        simp [h0, ModeA.val]
      | rainbow =>
        have heq : P2.card = (S.powersetCard 2).card := by
          refine Finset.card_bij (fun (z : ModeA.Col .rainbow a) _ => z.val) ?_ ?_ ?_
          · intro z hz
            have hmem := (mem_filter.mp hz).2
            dsimp only [pal] at hmem; rw [mem_palette_iff] at hmem
            rcases hmem with hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · have hu12 : u1 ≠ u2 := fun he => hne (by simp [he])
                simp only [edge, eEA, dif_neg hu12, edgeAMode] at hed
                have hzeq := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hed))
                rw [← hzeq, mem_powersetCard]
                refine ⟨?_, card_pair hu12⟩
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, hw1⟩
                · exact mem_filter.mpr ⟨mem_univ _, hw2⟩
              · cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · cases hed
              · rcases eq_or_ne v1 v2 with rfl | hv12
                · simp [edge, eEB, bg] at hed
                · simp only [edge, eEB, dif_neg hv12, bg] at hed; split at hed <;> cases hed
          · intro z1 _ z2 _ hval; exact Subtype.ext hval
          · intro s hs
            obtain ⟨hsS, hscard⟩ := mem_powersetCard.mp hs
            obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hscard
            let elem : ModeA.Col .rainbow a := ⟨{u, v}, card_pair huv⟩
            refine ⟨elem, ?_, rfl⟩
            change elem ∈ (univ : Finset (ModeA.Col .rainbow a)).filter
              (fun z => Sum.inr (Sum.inr (Sum.inl z)) ∈ pal)
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            dsimp only [pal]; rw [mem_palette_iff]; right
            refine ⟨some (Sum.inl u), (mem_filter.mp (hsS (by simp))).2,
              some (Sum.inl v), (mem_filter.mp (hsS (by simp))).2,
              fun h => huv (Sum.inl.inj (Option.some.inj h)), ?_⟩
            simp [edge, eEA, dif_neg huv, edgeAMode, elem]
        rw [heq, card_powersetCard, ModeA.val]
      | mono =>
        simp only [ModeA.val]
        by_cases hS2 : 2 ≤ S.card
        · simp only [hS2, ↓reduceIte]
          obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < S.card)
          have hP2_univ : P2 = univ := by
            ext z
            simp only [mem_univ, iff_true, P2, mem_filter, true_and]
            dsimp only [pal]; rw [mem_palette_iff]; right
            refine ⟨some (Sum.inl u), (mem_filter.mp hu).2, some (Sum.inl v), (mem_filter.mp hv).2,
              fun h => huv (Sum.inl.inj (Option.some.inj h)), ?_⟩
            cases z; simp [edge, eEA, edgeAMode, huv]
          rw [hP2_univ, card_univ, ModeA.card_col .mono ha2]
          simp [ModeA.val, ha2 rfl]
        · simp only [hS2, ↓reduceIte]
          have h0 : P2 = ∅ := by
            ext z
            simp only [notMem_empty, iff_false, P2, mem_filter, mem_univ, true_and]
            dsimp only [pal]; rw [mem_palette_iff]
            rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · have hu12 : u1 ≠ u2 := fun he => hne (by simp [he])
                have h2 : 2 ≤ S.card := by
                  have hsub : ({u1, u2} : Finset (Fin a)) ⊆ S := by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact mem_filter.mpr ⟨mem_univ _, hw1⟩
                    · exact mem_filter.mpr ⟨mem_univ _, hw2⟩
                  simpa [card_pair hu12] using card_le_card hsub
                exact hS2 h2
              · cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · cases hed
              · rcases eq_or_ne v1 v2 with rfl | hv12
                · simp [edge, eEB, bg] at hed
                · simp only [edge, eEB, dif_neg hv12, bg] at hed; split at hed <;> cases hed
          rw [h0, card_empty]
    have hP4 : P4.card = eB.val T.card := by
      cases eB with
      | empty =>
        have h0 : P4 = ∅ := by ext z; exact Empty.elim z
        simp [h0, ModeA.val]
      | rainbow =>
        have heq : P4.card = (T.powersetCard 2).card := by
          refine Finset.card_bij (fun (z : ModeA.Col .rainbow b) _ => z.val) ?_ ?_ ?_
          · intro z hz
            have hmem := (mem_filter.mp hz).2
            dsimp only [pal] at hmem; rw [mem_palette_iff] at hmem
            rcases hmem with hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · rcases eq_or_ne u1 u2 with rfl | hu12
                · simp [edge, eEA, bg] at hed
                · simp only [edge, eEA, dif_neg hu12, bg] at hed; split at hed <;> cases hed
              · cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · cases hed
              · have hv12 : v1 ≠ v2 := fun he => hne (by simp [he])
                simp only [edge, eEB, dif_neg hv12, edgeAMode] at hed
                have hzeq := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hed))))
                rw [← hzeq, mem_powersetCard]
                refine ⟨?_, card_pair hv12⟩
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, hw1⟩
                · exact mem_filter.mpr ⟨mem_univ _, hw2⟩
          · intro z1 _ z2 _ hval; exact Subtype.ext hval
          · intro s hs
            obtain ⟨hsT, hscard⟩ := mem_powersetCard.mp hs
            obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hscard
            let elem : ModeA.Col .rainbow b := ⟨{u, v}, card_pair huv⟩
            refine ⟨elem, ?_, rfl⟩
            change elem ∈ (univ : Finset (ModeA.Col .rainbow b)).filter
              (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))) ∈ pal)
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            dsimp only [pal]; rw [mem_palette_iff]; right
            refine ⟨some (Sum.inr u), (mem_filter.mp (hsT (by simp))).2,
              some (Sum.inr v), (mem_filter.mp (hsT (by simp))).2,
              fun h => huv (Sum.inr.inj (Option.some.inj h)), ?_⟩
            simp [edge, eEB, dif_neg huv, edgeAMode, elem]
        rw [heq, card_powersetCard, ModeA.val]
      | mono =>
        simp only [ModeA.val]
        by_cases hT2 : 2 ≤ T.card
        · simp only [hT2, ↓reduceIte]
          obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < T.card)
          have hP4_univ : P4 = univ := by
            ext z
            simp only [mem_univ, iff_true, P4, mem_filter, true_and]
            dsimp only [pal]; rw [mem_palette_iff]; right
            refine ⟨some (Sum.inr u), (mem_filter.mp hu).2, some (Sum.inr v), (mem_filter.mp hv).2,
              fun h => huv (Sum.inr.inj (Option.some.inj h)), ?_⟩
            cases z; simp [edge, eEB, edgeAMode, huv]
          rw [hP4_univ, card_univ, ModeA.card_col .mono hb2]
          simp [ModeA.val, hb2 rfl]
        · simp only [hT2, ↓reduceIte]
          have h0 : P4 = ∅ := by
            ext z
            simp only [notMem_empty, iff_false, P4, mem_filter, mem_univ, true_and]
            dsimp only [pal]; rw [mem_palette_iff]
            rintro (hbg | ⟨w1, hw1, w2, hw2, hne, hed⟩)
            · cases hbg
            · rcases w1 with _ | (u1 | v1) <;> rcases w2 with _ | (u2 | v2)
              · cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · simp only [edge, eVA, bg] at hed; split at hed <;> cases hed
              · rcases eq_or_ne u1 u2 with rfl | hu12
                · simp [edge, eEA, bg] at hed
                · simp only [edge, eEA, dif_neg hu12, bg] at hed; split at hed <;> cases hed
              · cases hed
              · simp only [edge, eVB, bg] at hed; split at hed <;> cases hed
              · cases hed
              · have hv12 : v1 ≠ v2 := fun he => hne (by simp [he])
                have h2 : 2 ≤ T.card := by
                  have hsub : ({v1, v2} : Finset (Fin b)) ⊆ T := by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact mem_filter.mpr ⟨mem_univ _, hw1⟩
                    · exact mem_filter.mpr ⟨mem_univ _, hw2⟩
                  simpa [card_pair hv12] using card_le_card hsub
                exact hT2 h2
          rw [h0, card_empty]
    have hP5_card : P5.card = S.card * T.card := by rw [hP5, card_product]
    have hSa : S.card ≤ a := by simpa [Fintype.card_fin] using card_le_univ S
    have hTb : T.card ≤ b := by simpa [Fintype.card_fin] using card_le_univ T
    rw [hpal_card, hP0, hP1, hP2, hP3, hP4, hP5_card]
    exact havoid S.card hSa T.card hTb

def modeAVal (mA x : ℕ) : ℕ :=
  match mA with
  | 0 => 0
  | 1 => x * (x - 1) / 2
  | _ => if 2 ≤ x then 1 else 0

def natToModeA (mA : ℕ) : ModeA :=
  match mA with
  | 0 => .empty
  | 1 => .rainbow
  | _ => .mono

lemma natToModeA_val (mA x : ℕ) : (natToModeA mA).val x = modeAVal mA x := by
  match mA with
  | 0 => rfl
  | 1 => exact Nat.choose_two_right x
  | _ + 2 => rfl

def vVal (vM x : ℕ) : ℕ :=
  match vM with
  | 0 => 0
  | 1 => if 1 ≤ x then 1 else 0
  | _ => x

def natToVMode (vM : ℕ) : VMode :=
  match vM with
  | 0 => .zero
  | 1 => .mono
  | _ => .rainbow

lemma natToVMode_val (vM x : ℕ) : (natToVMode vM).val x = vVal vM x := by
  match vM with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

def coveredMod4 (c m : ℕ) : Bool :=
  let g := c - m
  let d4 := 4 * m - c
  let d3 := 3 * m - c
  (g % 2 != 0 && ((248 ≤ c && 216 < d4) || (164 ≤ c && 64 < d3))) ||
  (g % 4 == 2 && ((254 ≤ c && 234 < d4) || (170 ≤ c && 76 < d3))) ||
  (g % 5 != 0 && ((475 ≤ c && 285 < d4) || (330 ≤ c && 90 < d3))) ||
  (g % 7 != 0 && ((1295 ≤ c && 441 < d4) || (938 ≤ c && 154 < d3))) ||
  (g % 3 != 0 && c + 13 ≤ 3 * m && ((111 ≤ c && 153 < d4) || (66 ≤ c && 42 < d3))) ||
  (g % 3 != 0 && ((2763 ≤ c && 621 < d4) || (2034 ≤ c && 234 < d3))) ||
  (g % 8 == 4 && ((1436 ≤ c && 564 < d4) || (1044 ≤ c && 216 < d3))) ||
  (g % 11 != 0 && ((5071 ≤ c && 825 < d4) || (3762 ≤ c && 330 < d3)))

lemma avoid_of_coveredMod4 {c m : ℕ} (hm8 : 8 ≤ m) (hhi : c ≤ 3 * m)
    (hcov : coveredMod4 c m = true) : ¬ P c m := by
  unfold coveredMod4 at hcov
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hcov
  rcases hcov with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact avoid_odd_g hm8 hhi h.1 h.2
  · exact avoid_g_mod4_eq2 hm8 hhi h.1 h.2
  · exact avoid_not5 hhi (fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)) h.2
  · exact avoid_not7 hhi (fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)) h.2
  · exact avoid_not3_a3 (by omega) (fun hd => h.1.1 (Nat.mod_eq_zero_of_dvd hd)) h.2
  · exact avoid_not3_a9 hhi (fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)) h.2
  · exact avoid_g_mod8_eq4 hhi h.1 h.2
  · exact avoid_not11 hhi (fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)) h.2

def canRepLoopB (n diff b fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if 8 * b > diff then false
    else if (diff - 8 * b) % 3 == 0 && 4 * ((diff - 8 * b) / 3) + 6 * b ≤ n then true
    else canRepLoopB n diff (b + 1) fuel'

def canRepLoopN (k n fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let t := n * (n - 1) / 2
    if k ≤ t && 3 * t ≤ 3 * k + 4 * n then
      if canRepLoopB n (t - k) 0 (n / 6 + 1) then true
      else canRepLoopN k (n + 1) fuel'
    else canRepLoopN k (n + 1) fuel'

def canRep4a6b (k : ℕ) : Bool :=
  canRepLoopN k 0 61

lemma canRepLoopB_false {n diff b fuel : ℕ} (h : canRepLoopB n diff b fuel = false) :
    ∀ b' : ℕ, b ≤ b' → b' < b + fuel → 8 * b' ≤ diff →
      (diff - 8 * b') % 3 = 0 → 4 * ((diff - 8 * b') / 3) + 6 * b' ≤ n → False := by
  induction fuel generalizing b with
  | zero => intro b' _ hlt; omega
  | succ fuel' ih =>
    intro b' hle hlt h8 hmod h46
    unfold canRepLoopB at h
    by_cases hgt : 8 * b > diff
    · omega
    · rw [if_neg hgt] at h
      by_cases hok : ((diff - 8 * b) % 3 == 0 && 4 * ((diff - 8 * b) / 3) + 6 * b ≤ n) = true
      · rw [if_pos hok] at h; cases h
      · rw [if_neg hok] at h
        by_cases heq : b' = b
        · subst heq
          apply hok
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨hmod, h46⟩
        · exact ih h b' (by omega) (by omega) h8 hmod h46

lemma canRepLoopN_false {k n fuel : ℕ} (h : canRepLoopN k n fuel = false) :
    ∀ n' : ℕ, n ≤ n' → n' < n + fuel →
      k ≤ n' * (n' - 1) / 2 → 3 * (n' * (n' - 1) / 2) ≤ 3 * k + 4 * n' →
      canRepLoopB n' (n' * (n' - 1) / 2 - k) 0 (n' / 6 + 1) = false := by
  induction fuel generalizing n with
  | zero => intro n' _ hlt; omega
  | succ fuel' ih =>
    intro n' hle hlt hkt h3t
    unfold canRepLoopN at h
    dsimp only at h
    by_cases hcond : (k ≤ n * (n - 1) / 2 && 3 * (n * (n - 1) / 2) ≤ 3 * k + 4 * n) = true
    · rw [if_pos hcond] at h
      by_cases hB : canRepLoopB n (n * (n - 1) / 2 - k) 0 (n / 6 + 1) = true
      · rw [if_pos hB] at h; cases h
      · rw [if_neg hB] at h
        by_cases heq : n' = n
        · subst heq; exact Bool.eq_false_iff.mpr hB
        · exact ih h n' (by omega) (by omega) hkt h3t
    · rw [if_neg hcond] at h
      by_cases heq : n' = n
      · subst heq
        exfalso; apply hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hkt, h3t⟩
      · exact ih h n' (by omega) (by omega) hkt h3t

lemma not_rep_of_canRep4a6b_false {k : ℕ} (hk : k < 1711) (h : canRep4a6b k = false) :
    ¬ ∃ n a b : ℕ, 4 * a + 6 * b ≤ n ∧ k + 3 * a + 8 * b = n * (n - 1) / 2 := by
  rintro ⟨n, a, b, hle, heq⟩
  have h2dvd : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · exact ⟨(2 * r + 1) * r, by simp only [Nat.add_sub_cancel]; ring⟩
  have h2t : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' h2dvd
  have h3t : 3 * (n * (n - 1) / 2) ≤ 3 * k + 4 * n := by omega
  have h6t : 3 * (n * (n - 1)) ≤ 6 * k + 8 * n := by omega
  have hn61 : n < 61 := by
    by_contra hge
    have h60 : 60 ≤ n - 1 := by omega
    have hmul : 3 * n * 60 ≤ 3 * n * (n - 1) := Nat.mul_le_mul_left (3 * n) h60
    have hassoc : 3 * n * (n - 1) = 3 * (n * (n - 1)) := by ring
    omega
  have hBfalse := canRepLoopN_false h n (Nat.zero_le n) (by omega) (by omega) h3t
  have hdiff : n * (n - 1) / 2 - k - 8 * b = 3 * a := by omega
  have hmod : (n * (n - 1) / 2 - k - 8 * b) % 3 = 0 := by rw [hdiff]; omega
  have hdiv : (n * (n - 1) / 2 - k - 8 * b) / 3 = a := by rw [hdiff]; omega
  exact canRepLoopB_false hBfalse b (Nat.zero_le b) (by omega) (by omega) hmod (by rw [hdiv]; omega)

def checkQlayerX (m b L e d h mA x fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    let fx := modeAVal mA x
    if 1 + fx == m then false
    else if x == 0 then checkQlayerX m b L e d h mA (x + 1) fuel'
    else
      let base := h + d + fx
      let thresh := L + e
      if base + x * thresh < m then
        let rem := m - base
        if rem % x == 0 && thresh < rem / x && rem / x ≤ b then false
        else checkQlayerX m b L e d h mA (x + 1) fuel'
      else false

def checkQlayer (c m q a L e d h mA : ℕ) : Bool :=
  2 ≤ q && q ≤ 6 && 0 < L && d ≤ L &&
  (q == 2 || (q == 3 && L % 2 == 1) || ((q == 4 || q == 5) && L % 2 == 1 && L % 3 != 0) ||
    (q == 6 && L % 2 == 1 && L % 3 != 0 && L % 5 != 0)) &&
  (h == 1 || h == 2) && mA ≤ 2 && (mA != 2 || 2 ≤ a) &&
  c == h + modeAVal mA a + d + a * (q * L + e) &&
  h + d < m &&
  checkQlayerX m (q * L + e) L e d h mA 0 (a + 1)

lemma checkQlayerX_sound {m b L e d h mA x fuel : ℕ}
    (hc : checkQlayerX m b L e d h mA x fuel = true) :
    ∀ x' : ℕ, x ≤ x' → x' < x + fuel →
      1 + modeAVal mA x' ≠ m ∧
      (1 ≤ x' →
        h + d + modeAVal mA x' + x' * (L + e) < m ∧
        ∀ y : ℕ, L + e < y → y ≤ b → h + d + modeAVal mA x' + x' * y ≠ m) := by
  induction fuel generalizing x with
  | zero => intro x' _ hlt; omega
  | succ fuel' ih =>
    intro x' hle hlt
    unfold checkQlayerX at hc
    dsimp only at hc
    by_cases h1 : (1 + modeAVal mA x == m) = true
    · rw [if_pos h1] at hc; cases hc
    · rw [if_neg h1] at hc
      have h1' : 1 + modeAVal mA x ≠ m := by simpa [beq_iff_eq] using h1
      by_cases h0 : (x == 0) = true
      · rw [if_pos h0] at hc
        have h0' : x = 0 := beq_iff_eq.mp h0
        by_cases heq : x' = x
        · subst heq; exact ⟨h1', fun hx1 => by omega⟩
        · exact ih hc x' (by omega) (by omega)
      · rw [if_neg h0] at hc
        by_cases h2 : h + d + modeAVal mA x + x * (L + e) < m
        · rw [if_pos h2] at hc
          by_cases h3 : ((m - (h + d + modeAVal mA x)) % x == 0 &&
              L + e < (m - (h + d + modeAVal mA x)) / x &&
              (m - (h + d + modeAVal mA x)) / x ≤ b) = true
          · rw [if_pos h3] at hc; cases hc
          · rw [if_neg h3] at hc
            by_cases heq : x' = x
            · subst heq
              refine ⟨h1', fun hx1 => ⟨h2, fun y hy1 hy2 hmy => ?_⟩⟩
              apply h3
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              have hrem : m - (h + d + modeAVal mA x') = x' * y := by omega
              have hmod : (m - (h + d + modeAVal mA x')) % x' = 0 := by rw [hrem, Nat.mul_mod_right]
              have hdiv : (m - (h + d + modeAVal mA x')) / x' = y := by
                rw [hrem, Nat.mul_div_cancel_left y (by omega)]
              exact ⟨⟨hmod, by rw [hdiv]; exact hy1⟩, by rw [hdiv]; exact hy2⟩
            · exact ih hc x' (by omega) (by omega)
        · rw [if_neg h2] at hc; cases hc

lemma avoid_of_checkQlayer {c m q a L e d h mA : ℕ}
    (hchk : checkQlayer c m q a L e d h mA = true) : ¬ P c m := by
  unfold checkQlayer at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq2, hq6⟩, hL⟩, hdL⟩, hcopB⟩, hh⟩, hmA2⟩, ha2⟩, hc⟩, h0⟩, hX⟩ := hchk
  have hX' := checkQlayerX_sound hX
  have hcop : ∀ r : ℕ, 1 ≤ r → r < q → Nat.Coprime r L := by
    intro r hr1 hrq
    have h1 : Nat.Coprime 1 L := Nat.coprime_one_left L
    have h2 : L % 2 = 1 → Nat.Coprime 2 L := fun h =>
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have h3 : L % 3 ≠ 0 → Nat.Coprime 3 L := fun h =>
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
    have h5 : L % 5 ≠ 0 → Nat.Coprime 5 L := fun h =>
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by omega)
    rcases hcopB with ((rfl | ⟨rfl, hL2⟩) | ⟨⟨hq45, hL2⟩, hL3⟩) | ⟨⟨⟨rfl, hL2⟩, hL3⟩, hL5⟩
    · have hr : r = 1 := by omega
      subst hr
      exact h1
    · have : r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl
      · exact h1
      · exact h2 hL2
    · rcases hq45 with rfl | rfl
      · have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with rfl | rfl | rfl
        · exact h1
        · exact h2 hL2
        · exact h3 hL3
      · have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact h1
        · exact h2 hL2
        · exact h3 hL3
        · show Nat.Coprime (2 * 2) L
          exact (Nat.coprime_mul_iff_left).mpr ⟨h2 hL2, h2 hL2⟩
    · have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2 hL2
      · exact h3 hL3
      · show Nat.Coprime (2 * 2) L
        exact (Nat.coprime_mul_iff_left).mpr ⟨h2 hL2, h2 hL2⟩
      · exact h5 hL5
  apply avoid_qlayer (q := q) (a := a) (L := L) (e := e) (d := d) (h := h) (mA := natToModeA mA)
    hq2 hL hdL hcop hh
  · intro hm
    rcases ha2 with hne | hge
    · exfalso; match mA with | 0 => cases hm | 1 => cases hm | 2 => exact hne rfl | _ + 3 => omega
    · exact hge
  · rw [natToModeA_val]; exact hc
  · exact h0
  · intro x hxa; rw [natToModeA_val]; exact (hX' x (Nat.zero_le x) (by omega)).1
  · intro x hx1 hxa; rw [natToModeA_val]; exact ((hX' x (Nat.zero_le x) (by omega)).2 hx1).1
  · intro x hx1 hxa y hy1 hy2; rw [natToModeA_val]; exact ((hX' x (Nat.zero_le x) (by omega)).2 hx1).2 y hy1 hy2

def checkBipX (m b vA eA vB eB x fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    let baseA := 1 + vVal vA x + modeAVal eA x
    if baseA == m then false
    else if 1 ≤ b && baseA + vVal vB 1 + modeAVal eB 1 + x == m then false
    else if 2 ≤ b then
      let base2 := baseA + (if vB == 1 then 1 else 0) + (if eB == 2 then 1 else 0)
      let step := x + (if vB == 2 then 1 else 0)
      if step == 0 then
        if base2 == m then false else checkBipX m b vA eA vB eB (x + 1) fuel'
      else if base2 ≤ m && (m - base2) % step == 0 && 2 ≤ (m - base2) / step && (m - base2) / step ≤ b then
        false
      else checkBipX m b vA eA vB eB (x + 1) fuel'
    else checkBipX m b vA eA vB eB (x + 1) fuel'

def checkBip (c m a b vA eA vB eB : ℕ) : Bool :=
  vA ≤ 2 && eA ≤ 2 && vB ≤ 2 && (eB == 0 || eB == 2) &&
  (vA != 1 || 1 ≤ a) && (eA != 2 || 2 ≤ a) &&
  (vB != 1 || 1 ≤ b) && (eB != 2 || 2 ≤ b) &&
  c == 1 + vVal vA a + modeAVal eA a + vVal vB b + modeAVal eB b + a * b &&
  checkBipX m b vA eA vB eB 0 (a + 1)

lemma checkBipX_sound {m b vA eA vB eB x fuel : ℕ}
    (hvB : vB ≤ 2) (heB : eB = 0 ∨ eB = 2)
    (hc : checkBipX m b vA eA vB eB x fuel = true) :
    ∀ x' : ℕ, x ≤ x' → x' < x + fuel → ∀ y : ℕ, y ≤ b →
      1 + vVal vA x' + modeAVal eA x' + vVal vB y + modeAVal eB y + x' * y ≠ m := by
  induction fuel generalizing x with
  | zero => intro x' _ hlt; omega
  | succ fuel' ih =>
    intro x' hle hlt y hyb
    unfold checkBipX at hc
    dsimp only at hc
    have hv0 : vVal vB 0 = 0 := by
      have : vB = 0 ∨ vB = 1 ∨ vB = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    have he0 : modeAVal eB 0 = 0 := by rcases heB with rfl | rfl <;> rfl
    have hstep_val : ∀ y' : ℕ, 2 ≤ y' →
        vVal vB y' + modeAVal eB y' + x' * y' =
        (if vB == 1 then 1 else 0) + (if eB == 2 then 1 else 0) +
        (x' + (if vB == 2 then 1 else 0)) * y' := by
      intro y' hy2
      have hv : vB = 0 ∨ vB = 1 ∨ vB = 2 := by omega
      rcases hv with rfl | rfl | rfl <;> rcases heB with rfl | rfl <;>
        simp [vVal, modeAVal, show 1 ≤ y' by omega, hy2] <;> ring
    set baseA := 1 + vVal vA x + modeAVal eA x
    by_cases h0 : (baseA == m) = true
    · rw [if_pos h0] at hc; cases hc
    · rw [if_neg h0] at hc
      have h0' : baseA ≠ m := by simpa [beq_iff_eq] using h0
      by_cases h1 : (1 ≤ b && (baseA + vVal vB 1 + modeAVal eB 1 + x == m)) = true
      · rw [if_pos h1] at hc; cases hc
      · rw [if_neg h1] at hc
        by_cases h2 : 2 ≤ b
        · rw [if_pos h2] at hc
          set base2 := baseA + (if vB == 1 then 1 else 0) + (if eB == 2 then 1 else 0)
          set step := x + (if vB == 2 then 1 else 0)
          by_cases hst : (step == 0) = true
          · rw [if_pos hst] at hc
            have hst' : step = 0 := beq_iff_eq.mp hst
            by_cases h3 : (base2 == m) = true
            · rw [if_pos h3] at hc; cases hc
            · rw [if_neg h3] at hc
              have h3' : base2 ≠ m := by simpa [beq_iff_eq] using h3
              by_cases heq : x' = x
              · subst heq
                rcases eq_or_ne y 0 with rfl | hy0
                · omega
                · rcases eq_or_ne y 1 with rfl | hy1
                  · intro hm; apply h1
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                    exact ⟨by omega, by omega⟩
                  · have hlin := hstep_val y (by omega)
                    change vVal vB y + modeAVal eB y + x' * y =
                      (if vB == 1 then 1 else 0) + (if eB == 2 then 1 else 0) + step * y at hlin
                    rw [hst'] at hlin
                    omega
              · exact ih hc x' (by omega) (by omega) y hyb
          · rw [if_neg hst] at hc
            have hst' : step ≠ 0 := by simpa [beq_iff_eq] using hst
            by_cases h4 : (base2 ≤ m && (m - base2) % step == 0 && 2 ≤ (m - base2) / step && (m - base2) / step ≤ b) = true
            · rw [if_pos h4] at hc; cases hc
            · rw [if_neg h4] at hc
              by_cases heq : x' = x
              · subst heq
                rcases eq_or_ne y 0 with rfl | hy0
                · omega
                · rcases eq_or_ne y 1 with rfl | hy1
                  · intro hm; apply h1
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                    exact ⟨by omega, by omega⟩
                  · intro hm
                    have hy2 : 2 ≤ y := by omega
                    have hlin := hstep_val y hy2
                    change vVal vB y + modeAVal eB y + x' * y =
                      (if vB == 1 then 1 else 0) + (if eB == 2 then 1 else 0) + step * y at hlin
                    have hmeq : base2 + step * y = m := by omega
                    have hrem : m - base2 = step * y := by omega
                    have hmod : (m - base2) % step = 0 := by rw [hrem, Nat.mul_mod_right]
                    have hdiv : (m - base2) / step = y := by rw [hrem, Nat.mul_div_cancel_left y (by omega)]
                    apply h4
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                    exact ⟨⟨⟨by omega, hmod⟩, by rw [hdiv]; exact hy2⟩, by rw [hdiv]; exact hyb⟩
              · exact ih hc x' (by omega) (by omega) y hyb
        · rw [if_neg h2] at hc
          by_cases heq : x' = x
          · subst heq
            rcases eq_or_ne y 0 with rfl | hy0
            · omega
            · have hy1 : y = 1 := by omega
              subst hy1
              intro hm; apply h1
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              exact ⟨by omega, by omega⟩
          · exact ih hc x' (by omega) (by omega) y hyb

lemma avoid_of_checkBip {c m a b vA eA vB eB : ℕ}
    (hchk : checkBip c m a b vA eA vB eB = true) : ¬ P c m := by
  unfold checkBip at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hvA, heA⟩, hvB⟩, heB⟩, ha1⟩, ha2⟩, hb1⟩, hb2⟩, hc⟩, hX⟩ := hchk
  have hX' := checkBipX_sound hvB heB hX
  apply avoid_bipartite_ortho (a := a) (b := b)
    (vA := natToVMode vA) (vB := natToVMode vB) (eA := natToModeA eA) (eB := natToModeA eB)
  · intro hm; rcases ha1 with hne | hge
    · exfalso; match vA with | 0 => cases hm | 1 => exact hne rfl | _ + 2 => cases hm
    · exact hge
  · intro hm; rcases ha2 with hne | hge
    · exfalso; match eA with | 0 => cases hm | 1 => cases hm | 2 => exact hne rfl | _ + 3 => omega
    · exact hge
  · intro hm; rcases hb1 with hne | hge
    · exfalso; match vB with | 0 => cases hm | 1 => exact hne rfl | _ + 2 => cases hm
    · exact hge
  · intro hm; rcases hb2 with hne | hge
    · exfalso; match eB with | 0 => cases hm | 1 => cases hm | 2 => exact hne rfl | _ + 3 => omega
    · exact hge
  · simp only [natToVMode_val, natToModeA_val]; exact hc
  · intro x hxa y hyb
    simp only [natToVMode_val, natToModeA_val]
    exact hX' x (Nat.zero_le x) (by omega) y hyb

def checkPacked (c m w : ℕ) : Bool :=
  let v := w / 2
  if w % 2 == 0 then
    let q := v % 8 + 2; let v := v / 8
    let a := v % 32; let v := v / 32
    let L := v % 256; let v := v / 256
    let e := v % 32; let v := v / 32
    let d := v % 64; let v := v / 64
    let h := v % 2 + 1; let mA := v / 2
    checkQlayer c m q a L e d h mA
  else
    let a := v % 16; let v := v / 16
    let b := v % 64; let v := v / 64
    let vA := v % 4; let v := v / 4
    let eA := v % 4; let v := v / 4
    let vB := v % 4; let eB := v / 4
    checkBip c m a b vA eA vB eB

lemma avoid_of_checkPacked {c m w : ℕ} (h : checkPacked c m w = true) : ¬ P c m := by
  unfold checkPacked at h
  dsimp only at h
  split_ifs at h
  · exact avoid_of_checkQlayer h
  · exact avoid_of_checkBip h

def checkRangeK (m step k n : ℕ) (ws : List ℕ) : Option (List ℕ) :=
  match n with
  | 0 => some ws
  | n' + 1 =>
    let c := m + step * k
    if coveredMod4 c m then checkRangeK m step (k + 1) n' ws
    else match ws with
    | [] => none
    | w :: rest => if checkPacked c m w then checkRangeK m step (k + 1) n' rest else none

def checkBandAux (m n step : ℕ) (badMs ws : List ℕ) : Bool :=
  match n with
  | 0 => true
  | n' + 1 =>
    let runM (brest : List ℕ) : Bool :=
      let kLo := ((3 * m) / 2 + step) / step
      let kHi := (2 * m) / step
      let cnt := if kLo ≤ kHi then kHi - kLo + 1 else 0
      match checkRangeK m step kLo cnt ws with
      | none => false
      | some rest => checkBandAux (m + 1) n' step brest rest
    match badMs with
    | b :: brest =>
      if m == b then
        (!canRep4a6b (m - 1) || !canRep4a6b (m - 2)) &&
        checkBandAux (m + 1) n' step brest ws
      else runM badMs
    | [] => runM []

lemma checkRangeK_sound {m step k n : ℕ} {ws rest : List ℕ}
    (h : checkRangeK m step k n ws = some rest) :
    ∀ j : ℕ, k ≤ j → j < k + n →
      coveredMod4 (m + step * j) m = true ∨
      ∃ w : ℕ, checkPacked (m + step * j) m w = true := by
  induction n generalizing k ws with
  | zero => intro j _ hlt; omega
  | succ n' ih =>
    intro j hle hlt
    unfold checkRangeK at h
    dsimp only at h
    by_cases hcov : coveredMod4 (m + step * k) m = true
    · rw [if_pos hcov] at h
      by_cases heq : j = k
      · subst heq; exact Or.inl hcov
      · exact ih h j (by omega) (by omega)
    · rw [if_neg hcov] at h
      cases ws with
      | nil => simp at h
      | cons w ws' =>
        dsimp only at h
        by_cases hw : checkPacked (m + step * k) m w = true
        · rw [if_pos hw] at h
          by_cases heq : j = k
          · subst heq; exact Or.inr ⟨w, hw⟩
          · exact ih h j (by omega) (by omega)
        · rw [if_neg hw] at h; cases h

lemma checkBandAux_sound {m0 n step : ℕ} {badMs ws : List ℕ}
    (hstep : 0 < step) (h : checkBandAux m0 n step badMs ws = true) :
    ∀ m c : ℕ, m0 ≤ m → m < m0 + n → 5 * m < 2 * c → c ≤ 3 * m →
      step ∣ (c - m) →
      (canRep4a6b (m - 1) = false ∨ canRep4a6b (m - 2) = false) ∨
      coveredMod4 c m = true ∨
      ∃ w : ℕ, checkPacked c m w = true := by
  induction n generalizing m0 badMs ws with
  | zero => intro m _ _ hlt; omega
  | succ n' ih =>
    intro m c hlo hhi h5m h3m hdvd
    have runStep : ∀ (brest : List ℕ),
        (match checkRangeK m0 step (((3 * m0) / 2 + step) / step)
          (if ((3 * m0) / 2 + step) / step ≤ (2 * m0) / step
           then (2 * m0) / step - ((3 * m0) / 2 + step) / step + 1 else 0) ws with
        | none => false
        | some rest => checkBandAux (m0 + 1) n' step brest rest) = true →
        (canRep4a6b (m - 1) = false ∨ canRep4a6b (m - 2) = false) ∨
        coveredMod4 c m = true ∨ ∃ w : ℕ, checkPacked c m w = true := by
      intro brest hr
      cases hck : checkRangeK m0 step (((3 * m0) / 2 + step) / step)
          (if ((3 * m0) / 2 + step) / step ≤ (2 * m0) / step
           then (2 * m0) / step - ((3 * m0) / 2 + step) / step + 1 else 0) ws with
      | none => rw [hck] at hr; simp at hr
      | some rest =>
        rw [hck] at hr
        by_cases heq : m = m0
        · subst heq
          obtain ⟨j, hj⟩ := hdvd
          have hj_lo : ((3 * m) / 2 + step) / step ≤ j := by
            apply (Nat.div_le_iff_le_mul_add_pred hstep).mpr
            have : (3 * m) / 2 + 1 ≤ step * j := by omega
            have hcomm : j * step = step * j := mul_comm j step
            omega
          have hj_hi : j ≤ (2 * m) / step := by
            apply (Nat.le_div_iff_mul_le hstep).mpr
            have hcomm : j * step = step * j := mul_comm j step
            omega
          have hcm : m + step * j = c := by omega
          have hres := checkRangeK_sound hck j hj_lo (by split_ifs <;> omega)
          rw [hcm] at hres
          exact Or.inr hres
        · exact ih hr m c (by omega) (by omega) h5m h3m hdvd
    unfold checkBandAux at h
    dsimp only at h
    cases badMs with
    | nil => exact runStep [] h
    | cons b brest =>
      dsimp only at h
      by_cases hmb : (m0 == b) = true
      · rw [if_pos hmb] at h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        by_cases heq : m = m0
        · subst heq; exact Or.inl h.1
        · exact ih h.2 m c (by omega) (by omega) h5m h3m hdvd
      · rw [if_neg hmb] at h
        exact runStep (b :: brest) h


def badM1 : List ℕ := [9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47]
def ws1 : List ℕ := [596, 340041, 1077936710, 340103, 630, 1602, 1077936758, 1077936788, 346407, 676, 336043, 74309, 8390242, 1077936822, 1077936868, 330341, 313801, 74373, 1077936884, 74215, 313833, 1078067864, 12584546, 1346372278, 1346372324, 131750, 340111, 70277, 1650, 336359, 70309, 537004596, 70151, 1346372310, 12586562, 545262148, 20975170, 2658, 4196002, 545393220, 12585570, 1346503384, 545525300, 537267764, 336457, 1346372406, 1714, 336647, 1346503400, 78885, 12585556, 336679, 557976132, 133730, 70061, 8916532, 5682, 2644, 8394290, 136754, 346919, 133702, 3666, 1094715988, 1077939766, 4674, 340303, 264788, 1094847060, 3652, 346825, 541069890, 16912962, 8784468, 8523332, 8395314, 16911940, 16783922, 8526386, 541199940, 16779906, 9178678, 8785476, 541331012, 8392290, 16779862, 16910948, 1078070840, 8522326, 541199928, 8653412, 1078068024, 541067862, 8653398]
lemma chkBand1 : checkBandAux 8 40 1 badM1 ws1 = true := by decide
def badM2 : List ℕ := [48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87]
def ws2 : List ℕ := [4594226, 562171460, 12586594, 16780898, 13110852, 562302532, 4200002, 336335, 12588610, 4198994, 4331074, 12587602, 4333106, 313905, 4197972, 4593204, 12586580, 537269812, 4724276, 4329044, 29363796, 12717652, 1371541076, 12716660, 4460116, 29494868, 545264210, 545263174, 21501492, 2722, 4197026, 20975218, 1810, 134770, 20974242, 12591666, 1363151522, 20980274, 12589634, 21368404, 20978242, 4706, 13241926, 545397300, 2738, 4197042, 545528372, 3714, 21761606, 545659444, 1842, 337223, 20975204, 537532980, 2678, 264836, 16783938, 8659506, 8526402, 17048114, 16915010, 17173108, 8657474, 8394322, 17567302, 16782930, 8524386, 1094716082, 8525394, 8398386, 9440838, 16786994, 8529458, 4459140, 8394308, 9312820, 16782916, 4197058, 8396354, 4328054, 16913988, 545263204, 8656452, 553651812, 17045060, 566236740, 8787524, 8522388, 8788546, 25171538, 1052230, 33560146, 140850, 267858, 25302610, 271922, 8394308, 8660530, 7746, 21236356, 8396354, 1186356, 138818, 20974274, 8527426, 21105270, 398916, 10802, 8787524, 8399410, 141874, 549721668, 8918596, 6738, 661060, 549852740, 5730, 549456502, 2724, 20975220, 25169524, 134772, 545265234, 12850770, 37885522, 12854834, 4197058, 21243442, 12590658, 545265220, 20979266, 13769268, 12721730, 545267266, 21110338, 4198034, 12981828, 12593714, 21370436, 20982322, 12724786, 4197074, 8391378, 12589650, 13243972, 545789508, 12588642, 545656406, 12585636, 1103105652, 1371541108, 12717684, 536879668, 13373014, 1372196438, 537010740, 12589636, 1371672180, 4726338, 1371541138, 4598322, 20978258, 4332114, 29366866, 21375538, 545920580, 4203074, 4463186, 29497938, 4206130, 4334146, 29494900, 29368898, 545268290, 4465218, 4468274, 21114418, 545266244, 29363874, 21373492, 29497924, 16781954, 20976258, 21368436, 29628996, 545528388, 4725316, 4202066, 8391410, 545659460, 4204098, 21108308, 29891140, 545790532, 4987460, 71113, 21239380, 4593236, 25174594, 25434706, 270914, 549462594, 25305666, 1052246, 401986, 549593666, 25436738, 536114, 17182258, 4329122, 25434692, 17441332, 135810, 7762, 1111495298, 566234712, 9794, 16784978, 138834, 25173586, 140866, 549984836, 25175618, 16782962, 924228, 550115908, 16783970, 17176148, 530004, 25564756, 566367828, 13874, 4199058, 661076, 25695828, 566498900, 396932, 4591236, 25957958, 4197030]
lemma chkBand2 : checkBandAux 48 40 1 badM2 ws2 = true := by decide
def badM3 : List ℕ := [88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127]
def ws3 : List ℕ := [12718722, 9794, 16790066, 138834, 25173586, 140866, 8392370, 25175618, 541075010, 271938, 50339410, 25306690, 541206082, 403010, 12719730, 134834, 13874, 41949794, 8393362, 144946, 16791090, 396932, 276018, 16922162, 25826900, 10818, 17704500, 8392386, 8786, 141890, 8391442, 12585746, 542254644, 6740, 14898, 8391380, 12585684, 5762, 137812, 25172564, 25300628, 29494932, 12979830, 558114370, 1103236786, 8664626, 10818, 1111495314, 8399426, 8786, 141890, 8926770, 8530498, 16780050, 272962, 25174610, 8661570, 557853250, 404034, 270930, 25305682, 277042, 33561172, 8665650, 408114, 25303636, 136834, 6770, 16781986, 399956, 11842, 16781010, 8400450, 15922, 142914, 8404530, 146994, 557851204, 401988, 9810, 8790596, 557982276, 533060, 574888532, 8921668, 558113348, 664132, 12717732, 562040452, 4467266, 545401410, 4465234, 29633090, 545532482, 4729410, 21242450, 4596306, 21248562, 4331138, 4733490, 21379634, 4594260, 4206146, 20978290, 37753506, 4210226, 4337218, 1371541202, 29371970, 545271362, 4468290, 4204114, 21118514, 545530436, 4727364, 20981330, 4335186, 545661508, 4858436, 860101204, 4198114, 545792580, 4989508, 4211250, 30024260, 545923652, 4207170, 546188852, 30155332, 546054724, 4204100, 4986454, 30677574, 1103367844, 541338178, 8923714, 33825362, 8927794, 16914050, 17316402, 8400450, 541073988, 16789058, 8404530, 8531522, 541077058, 16920130, 74799, 8662594, 541208130, 17051202, 16787026, 8797746, 541467204, 8529490, 33564242, 16918098, 541598276, 8392418, 9312852, 16781026, 8405554, 17572420, 16794162, 8401474, 541860420, 16790082, 8532532, 8398404, 541991492, 8397410, 17569366, 8529476, 541075012, 16918084, 541471284, 8660548, 541206084, 17049156, 8525428, 545532482, 13118018, 38019666, 21108354, 21510706, 12594754, 137842, 20983362, 12598834, 12725826, 545271362, 21114434, 134866, 12856898, 545402434, 21245506, 20981330, 12992050, 545661508, 12723794, 37758546, 21112402, 545792580, 5778, 13507156, 20975330, 12599858, 21766724, 20988466, 12595778, 546054724, 20984386, 8802, 12592708, 546185796, 12591714, 396964, 12723780, 6786, 21112388, 545665588, 7794, 545400388, 21243460, 537539124, 12985924, 545531460, 8921682, 142914, 12720754, 8662594, 557854274, 405058, 8657522, 8793666, 557985346, 536130, 33564242, 671282, 271954, 25306706, 8660562, 33695314, 8405554, 12866, 26090068, 8401474, 279090, 143938, 8667698, 8532546, 558637636, 275010, 12591714, 8529476, 558768708, 139874, 12979876, 8395394, 10834, 403012, 8399442, 149042, 557983300, 534084, 930356, 8922692, 558114372, 13890, 12850804, 9053764, 558245444, 796228, 398964, 12725826, 537013826, 21245506, 21240434, 13119042, 12854866, 37889618, 21243474, 46278226, 20988466, 12595778, 38672980, 20984386, 536883778, 12726850, 21250610, 21115458, 537014850, 12857922, 25174626, 21112388, 537011780, 12722786, 4198130, 20978306, 12593746, 12985924, 20982354, 12731954, 537273924, 13116996, 13513268, 4199106, 537404996, 12596802, 25433716, 21636676, 537536068, 4200098, 546452020, 21767748, 537667140, 13510212, 538325556, 21898820, 537798212, 8656530, 668226, 541602370, 25307730, 17050194, 276034, 541210178, 25441858, 1120278132, 16914082, 8391538, 26486340, 25177682, 145986, 8395410, 25180738, 541080130, 277058, 282162, 16928306, 8392466, 12591730, 16786034, 50602580, 12590722, 16785026, 8394418, 12588722, 50733652, 11844, 21042, 541866548, 25829972, 15938, 591667796, 25177668, 541077060, 273988, 50995796]
lemma chkBand3 : checkBandAux 88 40 1 badM3 ws3 = true := by decide
def badM4 : List ℕ := [128, 132, 133, 134, 136, 137, 139, 140, 141, 142, 144, 145, 147, 148, 149, 150, 151, 152, 153, 157, 158, 159, 160, 162, 163, 165, 166]
def ws4 : List ℕ := [13251138, 537539138, 4339266, 29633106, 12858946, 537146946, 4732482, 4855412, 29496994, 20974450, 4340290, 4468306, 12859970, 20975378, 25174642, 29368946, 4334194, 25173634, 29367938, 20977330, 25171634, 4215346, 12594756, 12603954, 4210242, 536882756, 12598850, 4207186, 4468292, 537013828, 4205154, 63578708, 4599364, 537144900, 12987972, 537280052, 4730436, 537275972, 541733442, 8533570, 33827410, 17053250, 541341250, 8926786, 2930, 33691298, 6802, 8534594, 8662610, 17054274, 5810, 8528498, 29367938, 33562242, 25171634, 29365938, 8409650, 16789060, 16798258, 8404546, 541077060, 16793154, 8401490, 4834, 541208132, 8399458, 67773012, 8793668, 541339204, 17182276, 541474356, 8924740, 541470276, 17313348, 46406260, 545927746, 12727874, 38021714, 21247554, 545535554, 13121090, 4197234, 37885602, 4201106, 12728898, 12856914, 21248578, 4200114, 12722802, 29365938, 33560242, 12603954, 20983364, 20992562, 12598850, 545271364, 20987458, 12595794, 4199138, 545402436, 12593762, 71967316, 12987972, 545533508, 21376580, 545668660, 13119044, 545664580, 21507652, 537542196, 13250116, 545795652, 13118034, 4732482, 562312770, 13252162, 267938, 4340290, 4468306, 12859970, 29634130, 4733506, 138882, 270962, 136882, 4341314, 562048580, 12726866, 4335188, 13119044, 4216370, 4861508, 12604978, 4347442, 562441796, 12589730, 5127732, 13381188, 5826, 4211266, 12985940, 9842, 562703940, 4207172, 29763156, 12595780, 562835012, 541603394, 25835074, 12850850, 277058, 541211202, 25442882, 536146, 670274, 270962, 12853874, 12719794, 278082, 541212226, 25309778, 16918100, 798276, 541732420, 25964100, 9842, 148034, 25568852, 12592754, 541994564, 143940, 13906, 25178692, 541078084, 8834, 17442388, 25309764, 541209156, 406084, 75900500, 12856914, 545536578, 13122114, 21507666, 21641794, 21242482, 12729922, 33691314, 21249602, 545537602, 46281298, 37889620, 4200130, 137890, 12730946, 140914, 21115460, 545403460, 12988996, 545534532, 12594786, 13510228, 13120068, 545665604, 21508676, 33822356, 13251140, 545796676, 21639748, 47064660, 13382212, 545927748, 558119490, 34090578, 147010, 33825394, 8666690, 46274226, 540226, 558120514, 58864210, 8791636, 148034, 12720802, 8667714, 12723826, 8533586, 557986372, 8925764, 26093140, 149058, 8412722, 155186, 558379588, 930372, 59647572, 9318980, 558510660, 1061444, 33563222, 9450052, 558641732, 1192516, 545530468, 541343298, 541203060, 541736514, 8536642, 42346068, 17056322, 541344322, 8929858, 8664658, 42088018, 29500034, 8537666, 17966676, 17057346, 541995588, 9581124, 29757156, 18100804, 542388804, 8538676, 9974340, 542519876, 8401506, 541203076, 541346356, 1078348340, 553785988, 541477428, 8398436, 46668420, 16787044, 541334148, 545537602, 545397364, 545930818, 12730946, 46540372, 21250626, 545538626, 13124162, 12858962, 46282322, 33694338, 12731970, 22160980, 21251650, 546189892, 13775428, 1103498980, 22295108, 546583108, 14168644, 546714180, 12595810, 545397380, 545540660, 537283124, 557980292, 545671732, 537414196, 50862724, 20981348, 537545268, 12594772, 34216580, 549591668, 550125122, 50734676, 25444930, 549732930, 672322, 17053266, 50476626, 37888642, 280130, 26355284, 25445954, 550384196, 1323588, 1371934436, 26489412, 550777412, 1716804, 549591684, 543284, 541477428, 562174596, 26162, 541608500, 55057028, 805428, 541739572, 14916, 38410884, 25177684, 1363151732, 8657570, 537412162, 38024786, 12731970, 537019970, 21251650, 47326804, 13125186, 8526514, 12719826, 12859986, 12732994, 537020994, 22688324, 4203154, 4200162, 9181828, 4201154, 8395458, 12602946, 8787620, 21117508, 537016900, 12859972, 46280276, 21248580, 537147972, 12991044, 538331700, 21379652, 537279044, 276050, 549995074, 8926802, 549602882, 59909716, 9061954, 277074, 150082, 25442898, 8669762, 549603906, 138914, 16786066, 16783074, 21764740, 151106, 405076, 8796740, 8415794, 158258, 549730884, 8927812, 11890, 670276, 549861956, 13922, 9055828, 801348, 549993028, 9189956, 25833044, 12858962, 21509714, 545539650, 8526514, 12859986, 12732994, 38025810, 21252674, 545540674, 12721826, 29368978, 29365986, 545274436, 12734018, 12987988, 21379652, 545667652, 13253188, 545798724, 12596834, 21638740, 13384260, 545929796, 21772868, 38415956, 7858, 546060868, 21903940, 13512276, 12598852, 546191940]
lemma chkBand4 : checkBandAux 128 40 1 badM4 ws4 = true := by decide
def badM5 : List ℕ := [168, 169, 170, 171, 172, 173, 174, 178, 179, 181, 182, 184, 185, 186, 187, 190, 191, 193, 194, 198, 199, 201, 202, 204, 205, 206, 207]
def ws5 : List ℕ := [55064146, 21248594, 29899346, 545802818, 62923410, 545410626, 29642306, 4861524, 4995652, 545929796, 21114482, 55193172, 4477506, 545275460, 29507140, 21115476, 545537604, 4914, 4223538, 8393522, 545668676, 4216386, 54669908, 29900356, 545799748, 4996676, 29766228, 30031428, 545930820, 25442898, 34093650, 549997122, 67117714, 549604930, 9055828, 9189956, 550124100, 152130, 59387476, 8671810, 549469764, 409156, 25309780, 4199218, 8417842, 22082, 549862980, 8410690, 58864212, 802372, 549994052, 9190980, 33960532, 933444, 550125124, 9322052, 9056852, 29637202, 38287954, 71312018, 537153090, 13250132, 13384260, 537672260, 4346434, 63581780, 12866114, 537017924, 4603460, 29504084, 8393522, 537411140, 12604994, 63058516, 4996676, 537542212, 13385284, 38154836, 5127748, 537673284, 13516356, 13251156, 5258820, 537804356, 539218, 50870866, 8659602, 549736002, 4337266, 274034, 76164692, 25449026, 8395474, 141954, 8398482, 20976434, 549994052, 933444, 50737748, 1064516, 550256196, 26099268, 30258, 1195588, 550387268, 26230340, 930388, 1326660, 550518340, 26361412, 140916, 13122130, 63453778, 21242514, 16920178, 12856946, 4473426, 20978386, 12724866, 20981394, 4347458, 562576964, 13516356, 63320660, 5389892, 562970180, 5520964, 13513300, 13909572, 563101252, 4217410, 12723828, 14040644, 563232324, 5783108, 5386836, 14171716, 563363396, 278098, 549463682, 37891698, 25444946, 16787090, 41952914, 549606978, 280146, 9715268, 550649412, 154178, 33695348, 16784098, 8419890, 162354, 551042628, 10239556, 19026, 1982020, 551173700, 15970, 59912788, 17988, 26620500, 8406596, 549594740, 4472402, 553657986, 42086002, 29639250, 46147218, 537155138, 4474450, 13909572, 538197572, 4348482, 37889652, 20978402, 538590788, 14433860, 4213330, 6176324, 538721860, 4210274, 64107092, 5906, 30814804, 12600900, 538859060, 4343364, 536888900, 566240898, 54668914, 541266, 58730130, 549738050, 17057362, 550780484, 50472564, 33561314, 551173700, 150098, 76690004, 24130, 1716820, 25183812, 32306, 280132, 549471812, 9890, 541220404, 411204, 549602884, 25445956, 599926388, 545400450, 4473426, 13124178, 71313042, 29640274, 563363396, 4597364, 142978, 12733010, 5911124, 4349506, 562054724, 12592802, 4611636, 12994116, 562185796, 4736580, 612509300, 13125188, 562316868, 4867652, 537550388, 13256260, 562447940, 549594754, 8667730, 17318482, 75507346, 33834578, 567557700, 8791668, 4337282, 10105428, 8543810, 566249028, 8805940, 17188420, 566380100, 8930884, 616703604, 17319492, 566511172, 9061956, 541744692, 17450564, 566642244, 9193028, 8534612, 553789058, 12862034, 21512786, 79701650, 38028882, 12985972, 8531586, 14299732, 12738114, 537151044, 21382724, 537282116, 13125188, 33560276, 21513796, 537413188, 13256260, 545938996, 21644868, 537544260, 13387332, 12728916, 21775940, 537675332, 34095698, 280146, 8930898, 25568884, 281170, 26882644, 549733956, 9315956, 9193028, 8408658, 25154, 550127172, 8413762, 25311828, 19012, 550258244, 16994, 408148, 150084, 550389316, 8538692, 545926756, 46678610, 12863058, 21513810, 4203186, 145010, 140962, 4202194, 546063940, 12601924, 546195012, 12599906, 12991060, 12732996, 12930, 21121604, 545677876, 12864068, 545409604, 21252676, 46545492, 12995140, 545540676]
lemma chkBand5 : checkBandAux 168 40 1 badM5 ws5 = true := by decide
def badM6 : List ℕ := [208, 209, 210, 214, 215, 219, 220, 222, 223, 225, 226, 228, 229, 231, 232, 233, 234]
def ws6 : List ℕ := [55068242, 37757618, 4470386, 37756626, 4864596, 545671748, 55196244, 545933892, 4229682, 546064964, 4341332, 30296644, 546196036, 5392964, 546444936, 30427716, 546327108, 41951922, 8664690, 282194, 9058900, 549866052, 59390548, 8423986, 550259268, 9906, 550390340, 550639240, 1329732, 550521412, 9718340, 409172, 139954, 12858994, 4476498, 13253204, 63584852, 537807428, 4204210, 7906, 554833544, 538069572, 13912644, 4603476, 5655108, 538200644, 4339314, 25441906, 17059410, 25836116, 8400530, 8398514, 567416456, 550652484, 36402, 550783556, 75644500, 550914628, 50740820, 8533618, 29636210, 21253714, 30030420, 12594834, 571610760, 554846788, 4230706, 554977860, 79838804, 555108932, 54935124, 555240004, 12727922, 33830514, 25448018, 34224724, 283218, 575805064, 8425010, 559172164, 22098, 559303236, 59129428, 559434308, 34225748, 25310834, 38030930, 46807636, 12866130, 4596372, 8402562, 71712340, 538724932, 46808660, 538856004, 537815604, 536891972, 8664690, 59390548, 25449042, 17179284, 933460, 8426034, 551438916, 8914, 549474884, 9584212, 549605956, 26361428, 21247602, 71973460, 38031954, 29762196, 147058, 22167124, 38944340, 545673796, 14040660, 545804868, 33830514, 8933970, 42345108, 12729970, 34750036, 8411730, 26623572, 1719892, 558518852, 13381236]
lemma chkBand6 : checkBandAux 208 27 1 badM6 ws6 = true := by decide
def badM7 : List ℕ := [236, 237, 241, 242, 244, 245, 247, 248, 249, 250, 256, 257, 264, 265, 267, 268, 270, 271, 272, 273, 274, 275, 276, 278, 279, 280, 281]
def ws7 : List ℕ := [54802034, 545531524, 4472434, 55721556, 22691412, 4233778, 56245844, 67907188, 67384946, 558114436, 17055346, 68304468, 10930, 68828756, 80490100, 16926292, 33703508, 71579250, 562308740, 21249650, 72498772, 4205234, 84684404, 21120596, 37897812, 566503044, 76693076, 8399538, 143988, 40498, 411220, 50475636, 579085956, 4479570, 20982450, 12726900, 12994132, 4600436, 4867668, 591668868, 33565362, 25309812, 17183348, 41522, 75908692, 51005012, 545793668, 12869202, 4208274, 4204242, 47072852, 537557556, 549987972, 8402578, 8398546, 42546, 541751860, 412244, 554182276, 12596882, 12592850, 4236850, 545946164, 4606548, 558376580, 16791186, 16787154, 8431154, 948788, 8800852, 25578068, 562570884, 20985490, 20981458, 5143092, 12995156, 29772372, 541079170, 33568402, 33564370, 25578068, 26194, 17451604, 75909716, 545273474, 37762706, 37758674, 29772372, 4220498, 21645908, 80104020, 549467778, 41957010, 33966676, 8414802, 25840212, 936532, 9843316, 553662082, 46151314, 38160980, 30034516, 5130836, 538868276, 557856386, 50345618, 42355284, 34228820, 9325140, 543062580, 42879572, 562050690, 149106, 46549588, 13519444, 547256884, 47073876, 541210242, 12732018, 26102356, 8433202, 59656788, 34753108, 9849428, 553793154, 25314930, 47336020, 22432340, 39209556, 553924226, 29640306, 554446468, 81414740, 56511060, 50611826, 575417988, 542541364, 676436, 54806130, 579612292, 546735668, 4870740, 542322, 583806596, 1738292, 25842260, 4736626, 588000900, 5932596]
lemma chkBand7 : checkBandAux 235 51 4 badM7 ws7 = true := by decide
def badM8 : List ℕ := [288, 289, 291, 292, 297, 298, 300, 301, 305, 306, 313, 314, 316, 317, 319, 320, 321, 322, 324, 325, 331, 332, 339, 340, 342, 343, 345, 346, 348, 349, 350, 351, 353, 354, 366, 367, 369, 370, 374, 375]
def ws8 : List ℕ := [8930930, 592195204, 10126900, 13125234, 151154, 25708146, 12734066, 34486900, 38291058, 25316978, 545951284, 42485362, 282226, 49714, 46679666, 4476530, 4244018, 50873970, 8670834, 8438322, 63456882, 21253746, 76039794, 33836658, 50740852, 80234098, 38030962, 54935156, 84428402, 42225266, 59129460, 97011314, 54808178, 71712372, 101205618, 544370, 75906676, 105399922, 4738674, 80100980, 109594226, 8932978, 84295284, 109723252, 113788530, 13127282, 88489588, 537041460, 281202, 17321586, 92683892, 541235764, 12864114, 675442, 105266804, 4626996, 25447026, 13258354, 284274, 34229874, 21255794, 545693236, 46812786, 33838706, 8443442, 51007090, 38033010, 55201394, 42227314, 59395698, 46421618, 63590002, 50615922, 541604484, 76172914, 4740722, 554187396, 80367218, 8935026, 558381700, 84561522, 13129330, 280180, 88755826, 17323634, 4474484, 92950130, 21517938, 8668788, 97144434, 25712242, 12863092, 109727346, 9066098, 4213394, 537830964, 122310258, 21649010, 16796306, 174644, 134893170, 34231922, 29379218, 8934002, 55203442, 50350738, 542288436, 21516914, 67786354, 62933650, 4254258, 25711218, 71980658, 67127954, 8448562, 29905522, 76174962, 71322258, 34099826, 80369266, 75516562, 38294130, 84563570, 79710866, 285298, 83905170, 4999796, 4479602, 88099474, 9194100, 8673906, 92293778, 13388404, 12868210, 96488082, 17582708, 17062514, 100682386, 21777012, 21256818, 104876690, 25971316, 33839730, 117459602, 38554228, 46422642, 130042514, 51137140, 537572916, 50616946, 134236818, 55331444, 541767220, 54811250, 138431122, 59525748, 545961524]
lemma chkBand8 : checkBandAux 286 90 20 badM8 ws8 = true := by decide
def badM9 : List ℕ := [378, 379, 381, 382, 394, 395, 397, 398, 400, 401, 402, 403, 405, 406, 423, 424, 429, 430, 432, 433, 435, 436, 437, 438, 453, 454, 456, 457, 461, 462]
def ws9 : List ℕ := [8936050, 151014034, 72108660, 8415858, 13130354, 155208338, 76302964, 72107636, 1198708, 22825588, 84690548, 141106, 547272244, 287346, 4335410, 65074, 4481650, 8529714, 4259378, 8675954, 12724018, 8453682, 12870258, 16918322, 17064562, 21112626, 21258866, 25306930, 25453170, 29501234, 414324, 29647474, 33695538, 4608628, 33841778, 279218, 8802932, 38036082, 4473522, 12997236, 50618994, 17056434, 8400658, 4743794, 29639346, 20983570, 25715314, 50610866, 41955090, 1753652, 38298226, 63193778, 54538002, 289394, 58732306, 4483698, 62926610, 8678002, 67120914, 46421620, 12872306, 71315218, 537578036, 17066610, 75509522, 541772340, 21260914, 79703826, 545966644, 25455218, 83898130, 70194, 29649522, 88092434, 4264498, 33843826, 92286738, 8458802, 38038130, 96481042, 42232434, 1170222866, 46426738, 4205362, 50621042, 8399666, 1145709332, 54815346, 12593970, 1414144788, 551538, 16788274, 667348, 13134450, 536896130, 13250260, 17328754, 541090434, 17444564, 21523058, 545284738, 21638868, 25717362, 549479042, 25833172, 38300274, 562061954, 4218514, 537056820, 50883186, 8680050, 16801426, 448052, 29651570, 37772946, 33845874, 41967250, 73160308, 38040178, 46161554, 42234482, 50355858, 46428786, 54550162, 50623090, 58744466, 54817394, 62938770, 59011698, 67133074, 63206002, 71327378, 67400306, 286354, 71594610, 4480658, 75788914, 8674962, 79983218, 12869266, 84177522, 17063570, 96760434, 29646482, 109343346, 42229394, 113537650, 46423698, 117731954, 50618002, 130314866, 63200914, 134509170, 67395218, 138703474, 71589522]
lemma chkBand9 : checkBandAux 376 90 20 badM9 ws9 = true := by decide
def badM10 : List ℕ := [468, 469, 484, 485, 487, 488, 490, 491, 492, 493, 494, 495, 496, 500, 501, 516, 517, 525, 526, 528, 529, 549, 550, 552, 553, 555]
def ws10 : List ℕ := [142897778, 75783826, 161394, 79978130, 92561042, 96755346, 100949650, 105143954, 109338258, 113532562, 117726866, 121921170, 126115474, 130309778, 134504082, 138698386, 142892690, 147086994, 159669906, 172252818, 21515954, 25710258, 29904562, 287378, 4481682, 8675986, 12870290, 17064594, 21258898, 25453202, 29647506, 33841810, 38036114, 42230418, 46424722, 50619026, 54813330, 67396242, 71590546, 549522, 4743826, 8938130, 13132434, 17326738, 29909650, 42492562, 46686866, 50881170, 55075474, 59269778, 63464082, 67658386, 71852690, 26258, 4220562, 8414866, 12609170, 16803474, 20997778, 25192082, 29386386, 33580690, 37774994, 41969298, 54552210, 67135122]
lemma chkBand10 : checkBandAux 466 90 20 badM10 ws10 = true := by decide
def badM11 : List ℕ := [556, 557, 558]
def ws11 : List ℕ := [88106642, 546473572, 537335348, 541529652, 545723956, 95794, 4290098, 8484402]
lemma chkBand11 : checkBandAux 556 19 20 badM11 ws11 = true := by decide
def badM12 : List ℕ := [586, 587, 589, 590, 592, 593, 594, 595, 618, 619, 621, 622, 630, 631, 654, 655, 657, 658, 660, 661, 662, 663]
def ws12 : List ℕ := []
lemma chkBand12 : checkBandAux 575 100 280 badM12 ws12 = true := by decide
def badM13 : List ℕ := [691, 692, 697, 698, 700, 701, 705, 706, 729, 730, 732, 733, 768, 769, 771, 772, 774]
def ws13 : List ℕ := [542071348, 546265652, 220724]
lemma chkBand13 : checkBandAux 675 100 280 badM13 ws13 = true := by decide
def badM14 : List ℕ := [775, 776, 777, 779, 780, 808, 809, 817, 818, 849, 850, 852, 853, 857, 858]
def ws14 : List ℕ := [1207988, 5402292, 9596596, 13790900, 17985204, 22179508, 26373812, 30568116, 34762420, 5932692, 18515604, 22709908, 26904212, 39487124, 43681428, 47875732, 52070036, 56264340, 60458644, 64652948, 68847252, 73041556, 2000532, 6194836, 10389140, 14583444, 18777748, 22972052, 27166356]
lemma chkBand14 : checkBandAux 775 100 280 badM14 ws14 = true := by decide
def badM15 : List ℕ := [894, 895, 897, 898, 902, 903, 934, 935, 946, 947]
def ws15 : List ℕ := [31360660, 35554964, 39749268, 43943572, 48137876, 52332180, 56526484, 295634, 4489938, 301746, 4496050, 8690354, 12884658, 17078962, 21273266, 25467570, 29661874, 33856178, 38050482, 50633394, 63216306, 67410610, 71604914, 84187826, 88382130, 92576434, 96770738, 100965042, 105159346, 109353650, 113547954, 117742258, 121936562, 126130866, 130325170, 134519474, 138713778, 142908082, 147102386, 151296690, 155490994, 573074, 4767378, 8961682, 13155986, 17350290, 21544594, 25738898, 29933202, 34127506, 38321810, 42516114, 46710418, 59293330, 63487634, 67681938, 71876242, 49810, 4244114, 8438418, 12632722, 16827026, 21021330, 33604242, 37798546, 41992850, 46187154, 50381458, 54575762, 58770066, 62964370, 67158674, 71352978, 311954, 4506258, 8700562, 12894866, 17089170, 21283474, 25477778, 29672082, 33866386, 38060690, 42254994, 46449298, 50643602, 54837906, 59032210, 63226514, 67420818]
lemma chkBand15 : checkBandAux 875 100 280 badM15 ws15 = true := by decide
def badM16 : List ℕ := [978, 979, 981, 982, 986, 987, 1029, 1030, 1032, 1033, 1069, 1070]
def ws16 : List ℕ := [71615122, 75809426, 80003730, 92586642, 105169554, 109363858, 113558162, 126141074, 130335378, 134529682, 138723986, 142918290, 147112594, 50834, 4245138, 8439442, 12633746, 16828050, 21022354, 25216658, 29410962, 33605266, 37799570, 41993874, 46188178, 50382482, 54576786, 58771090, 62965394, 67159698, 71354002, 312978, 4507282, 8701586, 12895890, 17090194, 21284498, 25478802, 29673106, 33867410, 38061714, 42256018, 46450322, 50644626, 54838930, 59033234, 63227538, 67421842, 80004754, 92587666, 96781970, 100976274, 105170578, 109364882, 113559186, 117753490, 121947794, 126142098, 130336402, 134530706, 138725010, 142919314, 147113618, 51858, 4246162, 8440466, 12634770, 16829074, 21023378, 25217682, 29411986, 33606290, 37800594, 41994898, 46189202, 50383506, 54577810, 58772114, 62966418, 67160722, 71355026, 75549330, 79743634, 83937938, 96520850, 100715154, 104909458, 109103762]
lemma chkBand16 : checkBandAux 975 100 280 badM16 ws16 = true := by decide
def badM17 : List ℕ := []
def ws17 : List ℕ := [113298066, 117492370, 121686674, 125880978, 130075282, 134269586, 138463890, 142658194, 146852498, 576146, 4770450, 8964754, 13159058, 17353362, 21547666, 25741970, 29936274, 34130578, 38324882, 42519186, 46713490, 50907794, 55102098, 59296402, 63490706, 67685010, 71879314, 52882, 4247186, 8441490, 12635794]
lemma chkBand17 : checkBandAux 1075 31 280 badM17 ws17 = true := by decide
def badM18 : List ℕ := [1116, 1117, 1119, 1120, 1122, 1123, 1124, 1125, 1173, 1174]
def ws18 : List ℕ := [16830098, 21024402, 25218706, 29413010, 33607314, 37801618, 41995922, 46190226, 50384530, 54578834, 67161746]
lemma chkBand18 : checkBandAux 1106 100 840 badM18 ws18 = true := by decide
def badM19 : List ℕ := [1213, 1214, 1216, 1217, 1266, 1267, 1269, 1270]
def ws19 : List ℕ := [117615284, 121809588, 126003892, 130198196, 49874, 4244178, 16827090, 29410002, 33604306, 37798610, 41992914, 46187218, 50381522, 54575826, 58770130, 62964434, 67158738, 71353042, 75547346, 79741650, 83935954, 88130258, 92324562, 190130, 4384434, 8578738, 12773042, 16967346, 21161650, 25355954, 29550258, 33744562, 37938866, 42133170, 321202, 4515506, 8709810, 12904114, 17098418, 21292722, 25487026, 29681330]
lemma chkBand19 : checkBandAux 1206 100 840 badM19 ws19 = true := by decide
def badM20 : List ℕ := [1314, 1315, 1366, 1367, 1369, 1370]
def ws20 : List ℕ := [33875634, 38069938, 42264242, 46458546, 50652850, 54847154, 59041458, 63235762, 75818674, 80012978, 84207282, 88401586, 583346, 4777650, 8971954, 13166258, 17360562, 21554866, 25749170, 29943474, 34137778, 38332082, 42526386, 46720690, 50914994, 55109298, 59303602, 63497906, 67692210, 71886514, 76080818, 80275122, 84469426, 88663730, 92858034, 97052338, 101246642, 105440946, 109635250, 113829554, 118023858, 122218162, 126412466, 130606770, 134801074, 138995378, 143189682, 147383986, 151578290, 155772594, 159966898, 164161202, 168355506, 172549810, 176744114, 180938418, 322226, 4516530, 17099442, 29682354, 33876658, 38070962, 42265266, 46459570, 50653874, 54848178, 59042482, 63236786, 67431090, 71625394, 75819698, 80014002, 84208306, 88402610, 92596914, 96791218, 100985522, 105179826, 109374130, 113568434, 117762738, 121957042, 126151346, 130345650, 134539954, 138734258, 142928562, 147122866, 151317170, 155511474, 159705778, 163900082, 168094386, 172288690]
lemma chkBand20 : checkBandAux 1306 100 840 badM20 ws20 = true := by decide
def badM21 : List ℕ := [1425, 1426, 1473, 1474]
def ws21 : List ℕ := [176482994, 180677298, 184871602, 189065906, 193260210, 197454514, 201648818, 205843122, 210037426, 214231730, 218426034, 222620338, 226814642, 192178, 4386482, 8580786, 12775090, 16969394, 21163698]
lemma chkBand21 : checkBandAux 1406 100 840 badM21 ws21 = true := by decide
def badM22 : List ℕ := [1528, 1529, 1531, 1532, 1536, 1537]
def ws22 : List ℕ := []
lemma chkBand22 : checkBandAux 1506 100 840 badM22 ws22 = true := by decide
def badM23 : List ℕ := [1641, 1642, 1702, 1703]
def ws23 : List ℕ := [5038772, 9233076, 13427380, 17621684, 21815988, 26010292, 30204596, 34398900, 38593204, 42787508, 95890, 4290194, 8484498, 12678802, 16873106, 21067410, 25261714, 29456018, 33650322, 37844626, 42038930, 46233234, 58816146, 63010450]
lemma chkBand23 : checkBandAux 1606 100 840 badM23 ws23 = true := by decide
def badM24 : List ℕ := []
def ws24 : List ℕ := [67204754, 71399058, 358034, 4552338, 8746642]
lemma chkBand24 : checkBandAux 1706 5 840 badM24 ws24 = true := by decide

lemma finishBand {c m m0 n step : ℕ} {badMs ws : List ℕ}
    (hstep : 0 < step) (hm8 : 8 ≤ m) (hm_lt : m < 1711)
    (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hbad : ¬ (∃ k : ℕ, (m = k + 1 ∨ m = k + 2) ∧
      ¬ ∃ n a b : ℕ, 4 * a + 6 * b ≤ n ∧ k + 3 * a + 8 * b = n * (n - 1) / 2))
    (hcov : coveredMod4 c m = false)
    (hm_lo : m0 ≤ m) (hm_hi : m < m0 + n) (hdvd : step ∣ (c - m))
    (hband : checkBandAux m0 n step badMs ws = true) : ¬ P c m := by
  rcases checkBandAux_sound hstep hband m c hm_lo hm_hi hlo hhi hdvd with
    (hb1 | hb2) | hcovT | ⟨w, hw⟩
  · exfalso; exact hbad ⟨m - 1, Or.inl (by omega), not_rep_of_canRep4a6b_false (by omega) hb1⟩
  · exfalso; exact hbad ⟨m - 2, Or.inr (by omega), not_rep_of_canRep4a6b_false (by omega) hb2⟩
  · rw [hcov] at hcovT; cases hcovT
  · exact avoid_of_checkPacked hw

lemma not_covered_dvd2 {c m : ℕ} (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hcov : coveredMod4 c m = false) (hm : 217 ≤ m) : (c - m) % 2 = 0 := by
  by_contra hne
  have ht : coveredMod4 c m = true := by
    unfold coveredMod4
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    left; left; left; left; left; left; left
    exact ⟨hne, Or.inl (by omega)⟩
  rw [hcov] at ht; cases ht

lemma not_covered_not_mod4_2 {c m : ℕ} (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hcov : coveredMod4 c m = false) (hm : 235 ≤ m) : (c - m) % 4 ≠ 2 := by
  intro heq
  have ht : coveredMod4 c m = true := by
    unfold coveredMod4
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    left; left; left; left; left; left; right
    exact ⟨heq, Or.inl (by omega)⟩
  rw [hcov] at ht; cases ht

lemma not_covered_dvd5 {c m : ℕ} (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hcov : coveredMod4 c m = false) (hm : 286 ≤ m) : 5 ∣ (c - m) := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have ht : coveredMod4 c m = true := by
    unfold coveredMod4
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    left; left; left; left; left; right
    exact ⟨hne, Or.inl (by omega)⟩
  rw [hcov] at ht; cases ht

lemma not_covered_dvd7 {c m : ℕ} (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hcov : coveredMod4 c m = false) (hm : 518 ≤ m) : 7 ∣ (c - m) := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have ht : coveredMod4 c m = true := by
    unfold coveredMod4
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    left; left; left; left; right
    exact ⟨hne, Or.inl (by omega)⟩
  rw [hcov] at ht; cases ht

lemma not_covered_dvd3 {c m : ℕ} (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hcov : coveredMod4 c m = false) (hm : 1106 ≤ m) : 3 ∣ (c - m) := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra hne
  have ht : coveredMod4 c m = true := by
    unfold coveredMod4
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    left; left; right
    exact ⟨hne, Or.inl (by omega)⟩
  rw [hcov] at ht; cases ht

lemma not_covered_not_mod8_4 {c m : ℕ} (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hcov : coveredMod4 c m = false) (hm : 575 ≤ m) : (c - m) % 8 ≠ 4 := by
  intro heq
  have ht : coveredMod4 c m = true := by
    unfold coveredMod4
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    left; right
    exact ⟨heq, Or.inl (by omega)⟩
  rw [hcov] at ht; cases ht

theorem avoid_lt_1711 {c m : ℕ} (hm8 : 8 ≤ m) (hm_lt : m < 1711)
    (hlo : 5 * m < 2 * c) (hhi : c ≤ 3 * m)
    (hbad : ¬ (∃ k : ℕ, (m = k + 1 ∨ m = k + 2) ∧
      ¬ ∃ n a b : ℕ, 4 * a + 6 * b ≤ n ∧ k + 3 * a + 8 * b = n * (n - 1) / 2)) :
    ¬ P c m := by
  by_cases hcovT : coveredMod4 c m = true
  · exact avoid_of_coveredMod4 hm8 hhi hcovT
  have hcov : coveredMod4 c m = false := Bool.eq_false_iff.mpr hcovT
  have hdvd4 : 235 ≤ m → 4 ∣ (c - m) := fun hm => by
    have h2 := not_covered_dvd2 hlo hhi hcov (by omega)
    have h4 := not_covered_not_mod4_2 hlo hhi hcov hm
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hdvd20 : 286 ≤ m → 20 ∣ (c - m) := fun hm =>
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (hdvd4 (by omega)) (not_covered_dvd5 hlo hhi hcov hm)
  have hdvd280 : 575 ≤ m → 280 ∣ (c - m) := fun hm => by
    have h2 := not_covered_dvd2 hlo hhi hcov (by omega)
    have h4 := not_covered_not_mod4_2 hlo hhi hcov (by omega)
    have h8 := not_covered_not_mod8_4 hlo hhi hcov hm
    have hd8 : 8 ∣ (c - m) := Nat.dvd_of_mod_eq_zero (by omega)
    have hd5 := not_covered_dvd5 hlo hhi hcov (by omega)
    have hd7 := not_covered_dvd7 hlo hhi hcov (by omega)
    have hd40 : 40 ∣ (c - m) := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd8 hd5
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd40 hd7
  have hdvd840 : 1106 ≤ m → 840 ∣ (c - m) := fun hm =>
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (hdvd280 (by omega)) (not_covered_dvd3 hlo hhi hcov hm)
  if h1 : m < 48 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h1 (one_dvd _) chkBand1
  else if h2 : m < 88 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h2 (one_dvd _) chkBand2
  else if h3 : m < 128 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h3 (one_dvd _) chkBand3
  else if h4 : m < 168 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h4 (one_dvd _) chkBand4
  else if h5 : m < 208 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h5 (one_dvd _) chkBand5
  else if h6 : m < 235 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h6 (one_dvd _) chkBand6
  else if h7 : m < 286 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h7 (hdvd4 (by omega)) chkBand7
  else if h8 : m < 376 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h8 (hdvd20 (by omega)) chkBand8
  else if h9 : m < 466 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h9 (hdvd20 (by omega)) chkBand9
  else if h10 : m < 556 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h10 (hdvd20 (by omega)) chkBand10
  else if h11 : m < 575 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h11 (hdvd20 (by omega)) chkBand11
  else if h12 : m < 675 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h12 (hdvd280 (by omega)) chkBand12
  else if h13 : m < 775 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h13 (hdvd280 (by omega)) chkBand13
  else if h14 : m < 875 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h14 (hdvd280 (by omega)) chkBand14
  else if h15 : m < 975 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h15 (hdvd280 (by omega)) chkBand15
  else if h16 : m < 1075 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h16 (hdvd280 (by omega)) chkBand16
  else if h17 : m < 1106 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h17 (hdvd280 (by omega)) chkBand17
  else if h18 : m < 1206 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h18 (hdvd840 (by omega)) chkBand18
  else if h19 : m < 1306 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h19 (hdvd840 (by omega)) chkBand19
  else if h20 : m < 1406 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h20 (hdvd840 (by omega)) chkBand20
  else if h21 : m < 1506 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h21 (hdvd840 (by omega)) chkBand21
  else if h22 : m < 1606 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h22 (hdvd840 (by omega)) chkBand22
  else if h23 : m < 1706 then
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) h23 (hdvd840 (by omega)) chkBand23
  else
    exact finishBand (by omega) hm8 hm_lt hlo hhi hbad hcov (by omega) (by omega) (hdvd840 (by omega)) chkBand24

end EricksonStripH1

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1_H3_R2.H1 := by
  intro c m hm8 hlo hhi hbad
  by_cases hm : 1711 ≤ m
  · exact EricksonStripH1.avoid_analytic_ge_1711 hm hlo hhi
  · exact EricksonStripH1.avoid_lt_1711 hm8 (by omega) hlo hhi hbad
