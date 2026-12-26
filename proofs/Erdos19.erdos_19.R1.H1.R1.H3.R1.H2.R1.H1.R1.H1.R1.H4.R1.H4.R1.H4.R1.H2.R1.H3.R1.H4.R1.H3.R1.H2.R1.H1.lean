import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1` (W66 idx=3, load s5 = 4)

Proves the sorted `W66` (`w = [6, 6, 4, 3, 3, 3]`, `n_3 = 7`) obstruction `H1` using the
7-tier capped optimal schedule moves (`move1_E1_n7`, `move1_w3_to_cbo_Ew3_n7`, `swap_w3_cbo_E7_n7`,
`swap_w3_cbo_E78_n7`, etc.).
-/

namespace E19H42TwoFoursW66Leaf

open Finset
open scoped Classical

structure H4Ctx where
  bstar : Finset (Fin 13)
  U : Fin 6 → Finset (Fin 13)
  s0 : Fin 13
  S : Fin 13 → Finset (Fin 6)
  hbstar4 : bstar.card = 4
  hbother4 : (U 2).card = 4
  hbstar_sm_le1 : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (bstar ∩ U i).card ≤ 1
  hs0_mem : s0 ∈ bstar
  hdeg : ∀ v : Fin 13, (univ.filter fun c : Fin 6 => v ∈ U c).card + (if v ∈ bstar then 1 else 0) ≤ 3
  hs0_max : ∀ v ∈ bstar,
    let d3x := fun x => (univ.filter fun c : Fin 6 => x ∈ U c).card + (if x ∈ bstar then 1 else 0)
    let d2x := fun x => 12 - 2 * d3x x - (if x ∈ bstar then 1 else 0) - (if x ∈ U 2 then 1 else 0)
    d2x v - 5 ≤ d2x s0 - 5
  hw0 : (U 0).card = 6
  hw1 : (U 1).card = 6
  hw3_3 : (U 3).card = 3
  hw3_4 : (U 4).card = 3
  hw3_5 : (U 5).card = 3
  hsm_lin : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∀ j ∈ ({2, 3, 4, 5} : Finset (Fin 6)), i ≠ j → (U i ∩ U j).card ≤ 1
  hsm_bg_lin : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∀ j ∈ ({0, 1} : Finset (Fin 6)), (U i ∩ U j).card ≤ 2
  hsum_load_eq : (∑ c : Fin 6, (univ.filter fun v : Fin 13 => c ∈ S v).card) +
      ((U 2).filter fun v => (univ.filter fun c : Fin 6 => v ∈ U c).card + (if v ∈ bstar then 1 else 0) ≤ 2).card =
      19 + if (univ.filter fun c : Fin 6 => s0 ∈ U c).card + (if s0 ∈ bstar then 1 else 0) = 3 then 1 else 0
  hld_10 : (univ.filter fun v : Fin 13 => (1 : Fin 6) ∈ S v).card ≤ (univ.filter fun v : Fin 13 => (0 : Fin 6) ∈ S v).card
  hld_43 : (univ.filter fun v : Fin 13 => (4 : Fin 6) ∈ S v).card ≤ (univ.filter fun v : Fin 13 => (3 : Fin 6) ∈ S v).card
  hld_54 : (univ.filter fun v : Fin 13 => (5 : Fin 6) ∈ S v).card ≤ (univ.filter fun v : Fin 13 => (4 : Fin 6) ∈ S v).card

namespace H4Ctx

noncomputable section

def bother (ctx : H4Ctx) : Finset (Fin 13) := ctx.U 2
def c_bo (_ctx : H4Ctx) : Fin 6 := 2
def ord (_ctx : H4Ctx) : Fin 6 ≃ Fin 6 := Equiv.refl _
def n3 (_ctx : H4Ctx) : ℕ := 7
def w (ctx : H4Ctx) (c : Fin 6) : ℕ := (ctx.U c).card
def A (ctx : H4Ctx) (c : Fin 6) : Finset (Fin 13) := univ.filter fun v : Fin 13 => c ∈ ctx.S v
def load (ctx : H4Ctx) (c : Fin 6) : ℕ := (univ.filter fun v : Fin 13 => c ∈ ctx.S v).card
def bstarNoS0 (ctx : H4Ctx) : Finset (Fin 13) := ctx.bstar.erase ctx.s0
def uCnt (ctx : H4Ctx) (v : Fin 13) : ℕ := (univ.filter fun c : Fin 6 => v ∈ ctx.U c).card
def d3 (ctx : H4Ctx) (v : Fin 13) : ℕ := ctx.uCnt v + if v ∈ ctx.bstar then 1 else 0
def d2 (ctx : H4Ctx) (v : Fin 13) : ℕ := 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0)
def base (ctx : H4Ctx) (v : Fin 13) : ℕ := if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6
def need (ctx : H4Ctx) (v : Fin 13) : ℕ := ctx.d2 v - ctx.base v
def small (ctx : H4Ctx) : Finset (Fin 6) := univ.filter fun c : Fin 6 => ctx.w c ≤ 4
def big (ctx : H4Ctx) : Finset (Fin 6) := univ.filter fun c : Fin 6 => 6 ≤ ctx.w c
def w3 (ctx : H4Ctx) : Finset (Fin 6) := univ.filter fun c : Fin 6 => ctx.w c = 3
def forbid0 (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) := univ.filter fun c : Fin 6 => v ∈ ctx.U c
def forbid1 (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) :=
  if ctx.need v ≤ 2 ∧ ctx.w 0 = 7 then insert 0 (ctx.forbid0 v) else ctx.forbid0 v
def smFree (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) := ctx.small \ ctx.forbid1 v
def forbid (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) :=
  if ctx.need v = 0 then univ
  else if v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ (ctx.smFree v).card then ctx.forbid1 v ∪ ctx.big
  else ctx.forbid1 v
def forced (_ctx : H4Ctx) (_v : Fin 13) : Finset (Fin 6) := ∅
def k_bo (ctx : H4Ctx) : ℕ := (ctx.bother.filter fun v => ctx.d3 v ≤ 2).card
def Lval (ctx : H4Ctx) (c : Fin 6) : ℕ := ctx.load c + ctx.w c
def smLowCnt (ctx : H4Ctx) (c : Fin 6) : ℕ :=
  (univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ (v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)).card
def w3LowCnt (ctx : H4Ctx) (c : Fin 6) : ℕ :=
  (univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ (v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1)).card
def fut (ctx : H4Ctx) (idx : Fin 6) (v : Fin 13) : ℕ :=
  (univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v).card
def score (ctx : H4Ctx) (idx : Fin 6) (v : Fin 13) : ℕ :=
  ctx.base v + 1 + ctx.fut idx v - ctx.w (ctx.ord idx)
def ValidCapN7 (ctx : H4Ctx) (S' : Fin 13 → Finset (Fin 6)) : Prop :=
  (∀ v, (S' v).card = ctx.need v) ∧
  (∀ v, ctx.forced v ⊆ S' v) ∧
  (∀ v, Disjoint (S' v) (ctx.forbid v)) ∧
  (∀ c : Fin 6, (univ.filter fun v : Fin 13 => c ∈ S' v).card + ctx.w c ≤ if ctx.w c = 7 then 10 else if ctx.w c = 6 then 9 else 8) ∧
  (∃ c : Fin 6, ctx.w c = 3 ∧ (univ.filter fun v : Fin 13 => c ∈ S' v).card ≤ 4)
def Ew3val (ctx : H4Ctx) (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
  ∑ c ∈ ctx.w3, (univ.filter fun x : Fin 13 => c ∈ S' x).card
def E8val (ctx : H4Ctx) (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
  ∑ c1 ∈ ctx.w3, ∑ c2 ∈ ctx.w3.erase c1,
    (univ.filter fun v : Fin 13 => c1 ∈ S' v ∧ c2 ∈ S' v ∧ v ∉ ctx.bstarNoS0).card ^ 2

structure H4OptN7 (ctx : H4Ctx) : Prop where
  hS_card : ∀ v : Fin 13, (ctx.S v).card = ctx.need v
  hS_forced : ∀ v : Fin 13, ctx.forced v ⊆ ctx.S v
  hS_disj : ∀ v : Fin 13, Disjoint (ctx.S v) (ctx.forbid v)
  hcap : ∀ c : Fin 6, ctx.Lval c ≤ if ctx.w c = 7 then 10 else if ctx.w c = 6 then 9 else 8
  hlast4 : ∃ c : Fin 6, ctx.w c = 3 ∧ ctx.load c ≤ 4
  hminE1 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    ∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2 ≤
    ∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2
  hminE6 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∀ v, S' v ∩ ctx.big = ctx.S v ∩ ctx.big) →
    (∀ v, (S' v ∩ ctx.small).card = (ctx.S v ∩ ctx.small).card) →
    ∑ c ∈ ctx.small, (univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 ≤
    ∑ c ∈ ctx.small, (univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2
  hminEw3 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∀ v, S' v ∩ ctx.big = ctx.S v ∩ ctx.big) →
    (∀ v, (S' v ∩ ctx.small).card = (ctx.S v ∩ ctx.small).card) →
    (∑ c ∈ ctx.small, (univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.small, (univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2) →
    ctx.Ew3val ctx.S ≤ ctx.Ew3val S'
  hminE7 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∀ v, S' v ∩ ctx.big = ctx.S v ∩ ctx.big) →
    (∀ v, (S' v ∩ ctx.small).card = (ctx.S v ∩ ctx.small).card) →
    (∑ c ∈ ctx.small, (univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.small, (univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2) →
    ctx.Ew3val S' = ctx.Ew3val ctx.S →
    ∑ c ∈ ctx.w3, (univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)).card ^ 2 ≤
    ∑ c ∈ ctx.w3, (univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)).card ^ 2
  hminE8 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∀ v, S' v ∩ ctx.big = ctx.S v ∩ ctx.big) →
    (∀ v, (S' v ∩ ctx.small).card = (ctx.S v ∩ ctx.small).card) →
    (∑ c ∈ ctx.small, (univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.small, (univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2) →
    ctx.Ew3val S' = ctx.Ew3val ctx.S →
    (∑ c ∈ ctx.w3, (univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.w3, (univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)).card ^ 2) →
    ctx.E8val ctx.S ≤ ctx.E8val S'

lemma hbo_eq_U (ctx : H4Ctx) (_hw66 : ctx.w ctx.c_bo = 4) : ctx.U ctx.c_bo = ctx.bother := rfl
lemma hd3_eq_uCnt (ctx : H4Ctx) (v : Fin 13) : ctx.d3 v = ctx.uCnt v + if v ∈ ctx.bstar then 1 else 0 := rfl
lemma hforbid1_eq (ctx : H4Ctx) (v : Fin 13) : ctx.forbid1 v = ctx.forbid0 v := by
  dsimp only [forbid1]; rw [if_neg (fun h => by have := ctx.hw0; change ctx.w 0 = 6 at this; omega)]
private lemma hw_val (ctx : H4Ctx) (c : Fin 6) :
    ctx.w c = if c = 0 ∨ c = 1 then 6 else if c = 2 then 4 else 3 := by
  fin_cases c
  · exact ctx.hw0
  · exact ctx.hw1
  · exact ctx.hbother4
  · exact ctx.hw3_3
  · exact ctx.hw3_4
  · exact ctx.hw3_5
lemma hsmall_eq_set (ctx : H4Ctx) : ctx.small = {2, 3, 4, 5} := by
  ext c; simp only [small, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ctx.hw_val c]
  fin_cases c <;> decide
lemma hbig_eq_set (ctx : H4Ctx) : ctx.big = {0, 1} := by
  ext c; simp only [big, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ctx.hw_val c]
  fin_cases c <;> decide
lemma hw3_eq_set (ctx : H4Ctx) : ctx.w3 = {3, 4, 5} := by
  ext c; simp only [w3, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ctx.hw_val c]
  fin_cases c <;> decide
lemma hsmall_card (ctx : H4Ctx) : ctx.small.card = 4 := by rw [ctx.hsmall_eq_set]; decide
lemma hbig_card (ctx : H4Ctx) : ctx.big.card = 2 := by rw [ctx.hbig_eq_set]; decide
lemma hdisj_sm_big (ctx : H4Ctx) : Disjoint ctx.small ctx.big := by rw [ctx.hsmall_eq_set, ctx.hbig_eq_set]; decide
lemma hsmall_or_big (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.small ∨ c ∈ ctx.big := by
  rw [ctx.hsmall_eq_set, ctx.hbig_eq_set]; fin_cases c <;> decide
lemma hsmall_iff (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.small ↔ ctx.w c ≤ 4 := by
  simp [small]
lemma hbig_iff (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.big ↔ 6 ≤ ctx.w c := by
  simp [big]
lemma hw_cases (ctx : H4Ctx) (c : Fin 6) : ctx.w c = 3 ∨ ctx.w c = 4 ∨ ctx.w c = 6 ∨ ctx.w c = 7 := by
  fin_cases c <;> simp [w, ctx.hw0, ctx.hw1, ctx.hbother4, ctx.hw3_3, ctx.hw3_4, ctx.hw3_5]
lemma hw_other (ctx : H4Ctx) (c : Fin 6) (h : c ≠ ctx.c_bo) : ctx.w c = 3 ∨ ctx.w c = 6 := by
  fin_cases c <;> simp [c_bo, w, ctx.hw0, ctx.hw1, ctx.hw3_3, ctx.hw3_4, ctx.hw3_5] at h ⊢
lemma hw3_eq_small_erase_w66 (ctx : H4Ctx) (_hw66 : ctx.w ctx.c_bo = 4) : ctx.w3 = ctx.small.erase ctx.c_bo := by
  rw [ctx.hw3_eq_set, ctx.hsmall_eq_set]; dsimp only [c_bo]; decide
lemma hw66_ord_profile (ctx : H4Ctx) (_hn7 : ctx.n3 = 7) (_hw66 : ctx.w ctx.c_bo = 4) :
    ctx.w (ctx.ord 0) = 6 ∧ ctx.w (ctx.ord 1) = 6 ∧ ctx.ord 2 = ctx.c_bo ∧
    ctx.w (ctx.ord 2) = 4 ∧ (∀ j : Fin 6, 3 ≤ j.1 → ctx.w (ctx.ord j) = 3) ∧
    ctx.big = {ctx.ord 0, ctx.ord 1} ∧
    ctx.w3 = {ctx.ord 3, ctx.ord 4, ctx.ord 5} ∧
    ctx.small = {ctx.c_bo, ctx.ord 3, ctx.ord 4, ctx.ord 5} := by
  refine ⟨ctx.hw0, ctx.hw1, rfl, ctx.hbother4, fun j hj => ?_, ctx.hbig_eq_set, ctx.hw3_eq_set, ctx.hsmall_eq_set⟩
  fin_cases j <;> simp [ord, w, ctx.hw3_3, ctx.hw3_4, ctx.hw3_5] at hj ⊢
lemma hord_load_anti (ctx : H4Ctx) {i j : Fin 6} (hij : i ≤ j) (hw : ctx.w (ctx.ord i) = ctx.w (ctx.ord j)) :
    ctx.load (ctx.ord j) ≤ ctx.load (ctx.ord i) := by
  have h10 : ctx.load 1 ≤ ctx.load 0 := ctx.hld_10
  have h43 : ctx.load 4 ≤ ctx.load 3 := ctx.hld_43
  have h54 : ctx.load 5 ≤ ctx.load 4 := ctx.hld_54
  fin_cases i <;> fin_cases j <;> simp [ord, w, ctx.hw0, ctx.hw1, ctx.hbother4, ctx.hw3_3, ctx.hw3_4, ctx.hw3_5] at hij hw ⊢ <;> omega
lemma hbstar_bother_le1 (ctx : H4Ctx) : (ctx.bstar ∩ ctx.bother).card ≤ 1 := ctx.hbstar_sm_le1 2 (by decide)
lemma hU_w3_inter_bstar_le1 (ctx : H4Ctx) {c : Fin 6} (hwc : ctx.w c = 3) :
    (ctx.U c ∩ ctx.bstar).card ≤ 1 := by
  rw [inter_comm]; exact ctx.hbstar_sm_le1 c (ctx.hsmall_eq_set ▸ (ctx.hsmall_iff c).mpr (by omega))
lemma hU_w3_inter_w3_le1 (ctx : H4Ctx) {c1 c2 : Fin 6} (hw1 : ctx.w c1 = 3) (hw2 : ctx.w c2 = 3) (hne : c1 ≠ c2) :
    (ctx.U c1 ∩ ctx.U c2).card ≤ 1 :=
  ctx.hsm_lin c1 (ctx.hsmall_eq_set ▸ (ctx.hsmall_iff c1).mpr (by omega))
    c2 (ctx.hsmall_eq_set ▸ (ctx.hsmall_iff c2).mpr (by omega)) hne
lemma hU_w3_inter_bother_le1 (ctx : H4Ctx) {c : Fin 6} (hwc : ctx.w c = 3) :
    (ctx.U c ∩ ctx.bother).card ≤ 1 :=
  ctx.hsm_lin c (ctx.hsmall_eq_set ▸ (ctx.hsmall_iff c).mpr (by omega)) 2 (by decide)
    (fun h => by rw [h] at hwc; have := ctx.hbother4; change ctx.w 2 = 4 at this; omega)
lemma hU_inter_w3_w6_le2 (ctx : H4Ctx) {c b : Fin 6} (hwc : ctx.w c = 3) (hwb : ctx.w b = 6) :
    (ctx.U c ∩ ctx.U b).card ≤ 2 :=
  ctx.hsm_bg_lin c (ctx.hsmall_eq_set ▸ (ctx.hsmall_iff c).mpr (by omega))
    b (ctx.hbig_eq_set ▸ (ctx.hbig_iff b).mpr (by omega))
lemma hU_w6_inter_bother_le2 (ctx : H4Ctx) {b : Fin 6} (hwb : ctx.w b = 6) :
    (ctx.U b ∩ ctx.bother).card ≤ 2 := by
  rw [inter_comm]; exact ctx.hsm_bg_lin 2 (by decide) b (ctx.hbig_eq_set ▸ (ctx.hbig_iff b).mpr (by omega))
lemma hsum_load_optN7 (ctx : H4Ctx) (_opt : H4OptN7 ctx) (_hn7 : ctx.n3 = 7) :
    (∑ c : Fin 6, ctx.load c) + ctx.k_bo = 19 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) ∧
    (∑ c : Fin 6, ctx.load c ≤ 20) ∧
    (ctx.d3 ctx.s0 ≤ 2 → ∑ c : Fin 6, ctx.load c ≤ 19) := by
  have h1 := ctx.hsum_load_eq
  change (∑ c : Fin 6, ctx.load c) + ctx.k_bo = 19 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) at h1
  refine ⟨h1, ?_, ?_⟩
  · split_ifs at h1 <;> omega
  · intro h2; rw [if_neg (by omega)] at h1; omega
lemma hneed_pos_of_mem_S_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) {v : Fin 13} {c : Fin 6}
    (hc : c ∈ ctx.S v) : 1 ≤ ctx.need v := by
  rw [← opt.hS_card v]; exact card_pos.mpr ⟨c, hc⟩
lemma hload_u3_le5_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (c : Fin 6) (hw : ctx.w c = 3) : ctx.load c ≤ 5 := by
  have h := opt.hcap c; rw [if_neg (by omega), if_neg (by omega)] at h; dsimp only [Lval] at h; omega
lemma hload_u4_le4_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (c : Fin 6) (hw : ctx.w c = 4) : ctx.load c ≤ 4 := by
  have h := opt.hcap c; rw [if_neg (by omega), if_neg (by omega)] at h; dsimp only [Lval] at h; omega
lemma hbig_sub_forbid_n7 (ctx : H4Ctx) (_hn7 : ctx.n3 = 7) :
    (∀ v ∈ ctx.bstarNoS0, 1 ≤ ctx.need v → ctx.need v ≤ (ctx.smFree v).card ∧ ctx.big ⊆ ctx.forbid v) ∧
    (∀ v : Fin 13, ctx.forced v = ∅) ∧
    (∀ v : Fin 13, (ctx.small \ ctx.forbid1 v).card + (ctx.big \ ctx.forbid1 v).card ≥ ctx.need v) := by
  have h1 : ∀ v ∈ ctx.bstarNoS0, 1 ≤ ctx.need v → ctx.need v ≤ (ctx.smFree v).card := fun v hv hpos => by
    have hvb : v ∈ ctx.bstar := (mem_erase.mp hv).2
    have hne : v ≠ ctx.s0 := (mem_erase.mp hv).1
    have hd3_le := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd3_le
    have hu : ctx.d3 v = ctx.uCnt v + 1 := by rw [ctx.hd3_eq_uCnt, if_pos hvb]
    have hsmf : (ctx.smFree v).card ≥ 4 - ctx.uCnt v := by
      have hsp := card_sdiff_add_card_inter ctx.small (ctx.forbid1 v)
      have hle : (ctx.small ∩ ctx.forbid1 v).card ≤ ctx.uCnt v := by
        rw [ctx.hforbid1_eq v]; exact card_le_card inter_subset_right
      rw [ctx.hsmall_card] at hsp; change (ctx.smFree v).card + _ = 4 at hsp; omega
    have hbase : ctx.base v = 5 := by dsimp only [base]; rw [if_pos ⟨hvb, hne⟩]
    dsimp only [need, d2] at hpos ⊢
    rw [hbase, if_pos hvb] at hpos ⊢
    by_cases hbo : v ∈ ctx.bother
    · rw [if_pos hbo] at hpos ⊢; omega
    · rw [if_neg hbo] at hpos ⊢; omega
  refine ⟨fun v hv hpos => ⟨h1 v hv hpos, ?_⟩, fun _ => rfl, fun v => ?_⟩
  · dsimp only [forbid]; rw [if_neg (by omega), if_pos ⟨hv, h1 v hv hpos⟩]; exact subset_union_right
  · have hsp := card_sdiff_add_card_inter (univ : Finset (Fin 6)) (ctx.forbid1 v)
    have hU : (univ : Finset (Fin 6)) = ctx.small ∪ ctx.big := by
      rw [ctx.hsmall_eq_set, ctx.hbig_eq_set]; decide
    have hcard6 : ((univ : Finset (Fin 6)) \ ctx.forbid1 v).card = (ctx.small \ ctx.forbid1 v).card + (ctx.big \ ctx.forbid1 v).card := by
      rw [hU, union_sdiff_distrib, card_union_of_disjoint (ctx.hdisj_sm_big.mono sdiff_subset sdiff_subset)]
    have hi : (univ ∩ ctx.forbid1 v).card = ctx.uCnt v := by rw [univ_inter, ctx.hforbid1_eq v]; rfl
    have h6 : (univ : Finset (Fin 6)).card = 6 := by decide
    have hd3 := ctx.hd3_eq_uCnt v; have hdeg := ctx.hdeg v; change ctx.d3 v ≤ 3 at hdeg
    dsimp only [need, d2, base]
    by_cases hvb : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> by_cases hne : v = ctx.s0 <;>
      simp [hvb, hbo, hne] at * <;> omega
lemma hbig_not_b0_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (b : Fin 6) (hb : b ∈ ctx.big) (v : Fin 13) (hv : v ∈ ctx.A b) : v ∉ ctx.bstarNoS0 := fun hvb0 =>
  disjoint_left.mp (opt.hS_disj v) (mem_filter.mp hv).2
    (((ctx.hbig_sub_forbid_n7 hn7).1 v hvb0 (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv).2)).2 hb)
lemma hforbid0_sub_forbid_n7 (ctx : H4Ctx) (v : Fin 13) : ctx.forbid0 v ⊆ ctx.forbid v := by
  intro c hc; dsimp only [forbid]; rw [ctx.hforbid1_eq v]; split_ifs
  · exact mem_univ c
  · exact mem_union_left _ hc
  · exact hc
lemma hdisj_A_U_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (c : Fin 6) : Disjoint (ctx.A c) (ctx.U c) :=
  disjoint_left.mpr fun v hvA hvU =>
    disjoint_left.mp (opt.hS_disj v) (mem_filter.mp hvA).2
      (ctx.hforbid0_sub_forbid_n7 v (mem_filter.mpr ⟨mem_univ c, hvU⟩))
lemma hforbid_of_not_bstarNoS0 (ctx : H4Ctx) {v : Fin 13} (hv : v ∉ ctx.bstarNoS0) (hpos : 1 ≤ ctx.need v) :
    ctx.forbid v = ctx.forbid1 v := by
  dsimp only [forbid]; rw [if_neg (by omega), if_neg (fun h => hv h.1)]
lemma hnot_forbid_of_small_n7 (ctx : H4Ctx) {v : Fin 13} {c : Fin 6}
    (hc_sm : c ∈ ctx.small) (hnd : 1 ≤ ctx.need v) (hv_notUc : v ∉ ctx.U c) :
    c ∉ ctx.forbid v := by
  dsimp only [forbid]; rw [if_neg (by omega), ctx.hforbid1_eq v]
  split_ifs
  · intro h; rcases mem_union.mp h with hf | hb
    · exact hv_notUc (mem_filter.mp hf).2
    · exact disjoint_left.mp ctx.hdisj_sm_big hc_sm hb
  · intro hf; exact hv_notUc (mem_filter.mp hf).2
lemma hnot_forbid_of_big_w6_n7 (ctx : H4Ctx) {v : Fin 13} {b : Fin 6}
    (_hwb : ctx.w b = 6) (hvnb0 : v ∉ ctx.bstarNoS0) (hnd : 1 ≤ ctx.need v) (hv_notUb : v ∉ ctx.U b) :
    b ∉ ctx.forbid v := by
  rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 hnd, ctx.hforbid1_eq v]
  intro hf; exact hv_notUb (mem_filter.mp hf).2
lemma hd3_le2_of_need_pos (ctx : H4Ctx) {v : Fin 13} (h : 1 ≤ ctx.need v) : ctx.d3 v ≤ 2 := by
  dsimp only [need, d2, base] at h
  by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v ∈ ctx.bother <;> by_cases h3 : v = ctx.s0 <;>
    simp [h1, h2, h3] at * <;> omega
lemma hd3_le1_of_need_ge3 (ctx : H4Ctx) {v : Fin 13} (h : 3 ≤ ctx.need v) : ctx.d3 v ≤ 1 := by
  dsimp only [need, d2, base] at h
  by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v ∈ ctx.bother <;> by_cases h3 : v = ctx.s0 <;>
    simp [h1, h2, h3] at * <;> omega
lemma hneed_parity_not_bother (ctx : H4Ctx) {v : Fin 13} (hbo : v ∉ ctx.bother) :
    (v ∈ ctx.bstarNoS0 → ctx.need v % 2 = 0) ∧ (v ≠ ctx.s0 → ctx.need v % 2 = 0) := by
  have hd3 := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd3
  constructor
  · intro hb0; have h1 := (mem_erase.mp hb0).1; have h2 := (mem_erase.mp hb0).2
    dsimp only [need, d2, base]; rw [if_pos h2, if_neg hbo, if_pos ⟨h2, h1⟩]; omega
  · intro hne; dsimp only [need, d2, base]; rw [if_neg hbo]
    by_cases hb : v ∈ ctx.bstar
    · rw [if_pos hb, if_pos ⟨hb, hne⟩]; omega
    · rw [if_neg hb, if_neg (fun h => hb h.1)]; omega
lemma hneed0_of_d3s0_3 (ctx : H4Ctx) (hd3 : ctx.d3 ctx.s0 = 3) :
    ∀ v ∈ ctx.bstar, ctx.need v = 0 := fun v hv => by
  have hmax := ctx.hs0_max v hv
  change ctx.d2 v - 5 ≤ ctx.d2 ctx.s0 - 5 at hmax
  have hs0 : ctx.d2 ctx.s0 - 5 = 0 := by dsimp only [d2]; rw [if_pos ctx.hs0_mem]; split_ifs <;> omega
  dsimp only [need, base]; split_ifs <;> omega
lemma hkbo_ge1_of_U_disj_bother_w66 (ctx : H4Ctx) (hn7 : ctx.n3 = 7) (_hw66 : ctx.w ctx.c_bo = 4)
    {s : Fin 6} (hws : ctx.w s = 3) (hdj : Disjoint (ctx.U s) ctx.bother) : 1 ≤ ctx.k_bo := by
  by_contra h0; push Not at h0
  have hall3 : ∀ v ∈ ctx.bother, ctx.d3 v = 3 := fun v hv => by
    have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
    by_contra hne3; have : 1 ≤ ctx.k_bo := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩; omega
  have hsum8 : ∑ v ∈ ctx.bother, (ctx.d3 v - 1) = 8 := by
    have hbo4 : ctx.bother.card = 4 := ctx.hbother4
    calc ∑ v ∈ ctx.bother, (ctx.d3 v - 1) = ∑ _v ∈ ctx.bother, 2 := sum_congr rfl fun v hv => by rw [hall3 v hv]
      _ = 8 := by rw [sum_const, hbo4, smul_eq_mul]
  have hstep : ∑ v ∈ ctx.bother, (ctx.d3 v - 1) =
      (ctx.bstar ∩ ctx.bother).card + ∑ c ∈ (univ : Finset (Fin 6)).erase 2, (ctx.U c ∩ ctx.bother).card := by
    have hpt : ∀ v ∈ ctx.bother, ctx.d3 v - 1 =
        (if v ∈ ctx.bstar then 1 else 0) + ∑ c ∈ (univ : Finset (Fin 6)).erase 2, if v ∈ ctx.U c then 1 else 0 := fun v hv => by
      have hv2 : v ∈ ctx.U 2 := hv
      have hu : ctx.uCnt v = 1 + ∑ c ∈ (univ : Finset (Fin 6)).erase 2, if v ∈ ctx.U c then 1 else 0 := by
        dsimp only [uCnt]; rw [card_filter, ← add_sum_erase _ _ (mem_univ (2 : Fin 6)), if_pos hv2]
      rw [ctx.hd3_eq_uCnt v, hu]; omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_comm]
    congr 1
    · rw [← card_filter]; congr 1; ext v; simp [mem_filter, mem_inter, and_comm]
    · refine sum_congr rfl fun c _ => ?_; rw [← card_filter]; congr 1; ext v; simp [mem_filter, mem_inter, and_comm]
  have hs_ne2 : s ≠ 2 := fun h => by rw [h] at hws; have := ctx.hbother4; change ctx.w 2 = 4 at this; omega
  have hcap_le : ∑ c ∈ (univ : Finset (Fin 6)).erase 2, (ctx.U c ∩ ctx.bother).card ≤ 6 := by
    have h0' : (ctx.U 0 ∩ ctx.bother).card ≤ 2 := ctx.hU_w6_inter_bother_le2 ctx.hw0
    have h1' : (ctx.U 1 ∩ ctx.bother).card ≤ 2 := ctx.hU_w6_inter_bother_le2 ctx.hw1
    have h3' : (ctx.U 3 ∩ ctx.bother).card ≤ 1 := ctx.hU_w3_inter_bother_le1 ctx.hw3_3
    have h4' : (ctx.U 4 ∩ ctx.bother).card ≤ 1 := ctx.hU_w3_inter_bother_le1 ctx.hw3_4
    have h5' : (ctx.U 5 ∩ ctx.bother).card ≤ 1 := ctx.hU_w3_inter_bother_le1 ctx.hw3_5
    have hs0 : (ctx.U s ∩ ctx.bother).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hdj)
    have hsum_er : ∑ c ∈ (univ : Finset (Fin 6)).erase 2, (ctx.U c ∩ ctx.bother).card =
        (ctx.U 0 ∩ ctx.bother).card + (ctx.U 1 ∩ ctx.bother).card + (ctx.U 3 ∩ ctx.bother).card +
        (ctx.U 4 ∩ ctx.bother).card + (ctx.U 5 ∩ ctx.bother).card := by
      have heq : (univ : Finset (Fin 6)).erase 2 = {0, 1, 3, 4, 5} := by decide
      rw [heq, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]; omega
    rw [hsum_er]
    fin_cases s
    · change ctx.w 0 = 3 at hws; have := ctx.hw0; change ctx.w 0 = 6 at this; omega
    · change ctx.w 1 = 3 at hws; have := ctx.hw1; change ctx.w 1 = 6 at this; omega
    · exact absurd rfl hs_ne2
    · change (ctx.U 3 ∩ ctx.bother).card = 0 at hs0; omega
    · change (ctx.U 4 ∩ ctx.bother).card = 0 at hs0; omega
    · change (ctx.U 5 ∩ ctx.bother).card = 0 at hs0; omega
  have hbb := ctx.hbstar_bother_le1
  omega

private lemma sq_shift_lt {a b : ℕ} (h : b + 2 ≤ a) : (a - 1) ^ 2 + (b + 1) ^ 2 < a ^ 2 + b ^ 2 := by
  have ha : 1 ≤ a := by omega
  zify [ha]; nlinarith
private lemma sum_split2 {s : Finset (Fin 6)} {c1 c2 : Fin 6} (h1 : c1 ∈ s) (h2 : c2 ∈ s) (hne : c1 ≠ c2)
    (f : Fin 6 → ℕ) : ∑ x ∈ (s.erase c1).erase c2, f x + (f c1 + f c2) = ∑ x ∈ s, f x := by
  have h2' : c2 ∈ s.erase c1 := mem_erase.mpr ⟨hne.symm, h2⟩
  rw [← add_sum_erase s f h1, ← add_sum_erase (s.erase c1) f h2']; omega
/-- Consequence of `∀ v ∈ A (ord idx), score idx v ≤ 4` for `w (ord idx) = 3`:
    - for every `j > idx`, `A (ord idx) ∩ A (ord j) ⊆ bstarNoS0`;
    - for distinct `j1, j2 > idx`, `A (ord idx) ∩ A (ord j1) ∩ A (ord j2) = ∅`. -/
lemma hscore4_w3_props (ctx : H4Ctx) (idx : Fin 6) (hw3 : ctx.w (ctx.ord idx) = 3)
    (hall : ∀ v ∈ ctx.A (ctx.ord idx), ctx.score idx v ≤ 4) :
    (∀ j : Fin 6, idx < j → ctx.A (ctx.ord idx) ∩ ctx.A (ctx.ord j) ⊆ ctx.bstarNoS0) ∧
    (∀ j1 j2 : Fin 6, idx < j1 → idx < j2 → j1 ≠ j2 →
      Disjoint (ctx.A (ctx.ord idx) ∩ ctx.A (ctx.ord j1)) (ctx.A (ctx.ord j2))) := by
  refine ⟨fun j hj v hv => ?_, fun j1 j2 hj1 hj2 h12 => disjoint_left.mpr fun v h1 h2 => ?_⟩
  · have hvA := (mem_inter.mp hv).1; have hvj := (mem_filter.mp (mem_inter.mp hv).2).2
    have hle := hall v hvA; dsimp only [score, base] at hle; rw [hw3] at hle
    have hfut1 : 1 ≤ ctx.fut idx v := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj, hvj⟩⟩
    by_contra hnb0; rw [if_neg (by intro h; exact hnb0 (mem_erase.mpr ⟨h.2, h.1⟩))] at hle; omega
  · have hvA := (mem_inter.mp h1).1; have hv1 := (mem_filter.mp (mem_inter.mp h1).2).2
    have hv2 := (mem_filter.mp h2).2
    have hle := hall v hvA; dsimp only [score, base] at hle; rw [hw3] at hle
    have hfut2 : 2 ≤ ctx.fut idx v := by
      have hsub : ({j1, j2} : Finset (Fin 6)) ⊆ Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hj1, hv1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hj2, hv2⟩))
      have hc := card_le_card hsub; rw [card_pair h12] at hc; exact hc
    split_ifs at hle <;> omega


set_option maxHeartbeats 800000 in
/-- 1-move lemma for `H4OptN7` between small colors (`c_bo → s`, `w c_bo = 4, load c_bo = 4`, `w s = 3, load s = 4`):
    keeps `E1, E4, E5` equal and strictly drops `E6` when `smLowCnt s ≤ 2` and `smLowCnt c_bo = 4`
    (provided another `w = 3` color `s' ≠ s` has `load s' ≤ 4`). -/
lemma move1_small_E6_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    {c s : Fin 6} (hc_sm : c ∈ ctx.small) (hs_sm : s ∈ ctx.small) (hcs : c ≠ s)
    (hLc8 : ctx.Lval c = 8) (hLs7 : ctx.Lval s = 7)
    (hkeep4 : ctx.w s = 4 ∨ ctx.load s ≤ 3 ∨ ∃ s' : Fin 6, s' ≠ s ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4)
    {v : Fin 13} (hvAc : v ∈ ctx.A c) (hvs_notS : s ∉ ctx.S v) (hv_notUs : v ∉ ctx.U s)
    (hv_low : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)
    (hdrop : ctx.smLowCnt s + 2 ≤ ctx.smLowCnt c) : False := by
  have hvSc := (mem_filter.mp hvAc).2
  have hvs_notF : s ∉ ctx.forbid v := by
    have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt hvSc
    dsimp only [forbid]; rw [if_neg (by omega)]
    split_ifs with hb0
    · intro h; rcases mem_union.mp h with hf1 | hbg
      · dsimp only [forbid1] at hf1; split_ifs at hf1 with h0
        · rcases mem_insert.mp hf1 with rfl | hf0
          · rw [hsmall_iff] at hs_sm; omega
          · exact hv_notUs (mem_filter.mp hf0).2
        · exact hv_notUs (mem_filter.mp hf1).2
      · exact disjoint_left.mp ctx.hdisj_sm_big hs_sm hbg
    · dsimp only [forbid1]; split_ifs with h0
      · intro h; rcases mem_insert.mp h with rfl | hf0
        · rw [hsmall_iff] at hs_sm; omega
        · exact hv_notUs (mem_filter.mp hf0).2
      · intro h; exact hv_notUs (mem_filter.mp h).2
  let S' : Fin 13 → Finset (Fin 6) := fun x => if x = v then insert s ((ctx.S v).erase c) else ctx.S x
  have hS'_v : S' v = insert s ((ctx.S v).erase c) := by simp [S']
  have hS'_other : ∀ x, x ≠ v → S' x = ctx.S x := fun x h => by simp [S', h]
  have hlc_pos : 1 ≤ ctx.load c := card_pos.mpr ⟨v, hvAc⟩
  have hload_c : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card = ctx.load c - 1 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x) = (ctx.A c).erase v := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, A]
      by_cases h1 : x = v
      · subst h1; simp [hS'_v, hcs]
      · simp [hS'_other x h1, h1]
    rw [heq, card_erase_of_mem hvAc]; rfl
  have hload_s : (Finset.univ.filter fun x : Fin 13 => s ∈ S' x).card = ctx.load s + 1 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s ∈ S' x) = insert v (ctx.A s) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, A]
      by_cases h1 : x = v
      · subst h1; simp [hS'_v]
      · simp [hS'_other x h1, h1]
    have hv_notAs : v ∉ ctx.A s := fun h => hvs_notS (mem_filter.mp h).2
    rw [heq, card_insert_of_notMem hv_notAs]; rfl
  have hload_other : ∀ y : Fin 6, y ≠ c → y ≠ s →
      (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y hyc hys => by
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    by_cases h1 : x = v
    · rw [h1]; simp [hS'_v, hyc, hys]
    · simp [hS'_other x h1]
  have hValid : (∀ x, (S' x).card = ctx.need x) ∧ (∀ x, ctx.forced x ⊆ S' x) ∧ (∀ x, Disjoint (S' x) (ctx.forbid x)) := by
    refine ⟨fun x => ?_, fun x => by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _, fun x => ?_⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hvs_notS (mem_erase.mp h).2),
          card_erase_of_mem hvSc, opt.hS_card v]; have := ctx.hneed_pos_of_mem_S_optN7 opt hvSc; omega
      · rw [hS'_other x h1, opt.hS_card x]
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hvs_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj v)⟩
      · rw [hS'_other x h1]; exact opt.hS_disj x
  have hVC : ctx.ValidCapN7 S' := by
    refine ⟨hValid.1, hValid.2.1, hValid.2.2, fun y => ?_, ?_⟩
    · by_cases hyc : y = c
      · rw [hyc, hload_c]; have hsm' := hc_sm; rw [hsmall_iff] at hsm'
        rw [if_neg (by omega), if_neg (by omega)]; dsimp only [Lval] at hLc8; omega
      · by_cases hys : y = s
        · rw [hys, hload_s]; have hsm' := hs_sm; rw [hsmall_iff] at hsm'
          rw [if_neg (by omega), if_neg (by omega)]; dsimp only [Lval] at hLs7; omega
        · rw [hload_other y hyc hys]; exact opt.hcap y
    · rcases hkeep4 with h4 | hle3 | ⟨s', hs'ne, hs'w3, hs'le4⟩
      · obtain ⟨s', hs'w3, hs'le4⟩ := opt.hlast4
        have hs's : s' ≠ s := fun e => by rw [e] at hs'w3; omega
        by_cases hs'c : s' = c
        · rw [hs'c] at hs'w3 hs'le4; exact ⟨c, hs'w3, by rw [hload_c]; omega⟩
        · exact ⟨s', hs'w3, by rw [hload_other s' hs'c hs's]; exact hs'le4⟩
      · by_cases h4 : ctx.w s = 4
        · obtain ⟨s', hs'w3, hs'le4⟩ := opt.hlast4
          have hs's : s' ≠ s := fun e => by rw [e] at hs'w3; omega
          by_cases hs'c : s' = c
          · rw [hs'c] at hs'w3 hs'le4; exact ⟨c, hs'w3, by rw [hload_c]; omega⟩
          · exact ⟨s', hs'w3, by rw [hload_other s' hs'c hs's]; exact hs'le4⟩
        · have hsw3 : ctx.w s = 3 := by
            have hsm' := hs_sm; rw [hsmall_iff] at hsm'
            rcases ctx.hw_cases s with h | h | h | h <;> omega
          exact ⟨s, hsw3, by rw [hload_s]; omega⟩
      · by_cases hs'c : s' = c
        · rw [hs'c] at hs'w3 hs'le4; exact ⟨c, hs'w3, by rw [hload_c]; omega⟩
        · exact ⟨s', hs'w3, by rw [hload_other s' hs'c hs'ne]; exact hs'le4⟩
  have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 := by
    have hsp1 := sum_sdiff (subset_univ ({c, s} : Finset (Fin 6)))
      (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2)
    have hsp2 := sum_sdiff (subset_univ ({c, s} : Finset (Fin 6)))
      (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2)
    have hrest : ∑ y ∈ Finset.univ \ ({c, s} : Finset (Fin 6)),
        ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
        ∑ y ∈ Finset.univ \ ({c, s} : Finset (Fin 6)),
        ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        rw [hload_other y (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))]; rfl
    rw [sum_pair hcs, hload_c, hload_s] at hsp1; rw [sum_pair hcs] at hsp2
    have h1 : ctx.load c - 1 + ctx.w c = 7 := by dsimp only [Lval] at hLc8; omega
    have h2 : ctx.load s + 1 + ctx.w s = 8 := by dsimp only [Lval] at hLs7; omega
    rw [h1, h2] at hsp1
    change _ + (ctx.Lval c ^ 2 + ctx.Lval s ^ 2) = _ at hsp2
    rw [hLc8, hLs7] at hsp2; omega
  have hsm_card_eq : ∀ x, (S' x ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
    by_cases h1 : x = v
    · rw [h1]
      have heq : S' v ∩ ctx.small = insert s ((ctx.S v ∩ ctx.small).erase c) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase, hS'_v]
        constructor
        · rintro ⟨rfl | ⟨hyc, hyS⟩, hysm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyc, hyS, hysm⟩
        · rintro (rfl | ⟨hyc, hyS, hysm⟩)
          · exact ⟨Or.inl rfl, hs_sm⟩
          · exact ⟨Or.inr ⟨hyc, hyS⟩, hysm⟩
      rw [heq, card_insert_of_notMem (fun h => hvs_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hvSc, hc_sm⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.small).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hvSc, hc_sm⟩⟩; omega
    · rw [hS'_other x h1]
  have hbig_mem_eq : ∀ b ∈ ctx.big, ∀ x, (b ∈ S' x ↔ b ∈ ctx.S x) := fun b hb x => by
    have hbc : b ≠ c := fun e => disjoint_left.mp ctx.hdisj_sm_big hc_sm (e ▸ hb)
    have hbs : b ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big hs_sm (e ▸ hb)
    by_cases h1 : x = v
    · subst h1; simp [hS'_v, hbc, hbs]
    · simp [hS'_other x h1]
  have hE4_eq : ∑ b ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => b ∈ S' x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
      ∑ b ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => b ∈ ctx.S x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 :=
    sum_congr rfl fun b hb => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem_eq b hb x]
      have hdj : Disjoint (S' x) ctx.small ↔ Disjoint (ctx.S x) ctx.small := by
        rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← card_eq_zero, ← card_eq_zero, hsm_card_eq x]
      rw [hdj]
  have hE5_eq : ∑ b ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => b ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
      ∑ b ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => b ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 :=
    sum_congr rfl fun b hb => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem_eq b hb x, hsm_card_eq x]
  have hE6_le := opt.hminE6 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq
  let L0 (y : Fin 6) : Finset (Fin 13) :=
    Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)
  let L1 (y : Fin 6) : Finset (Fin 13) :=
    Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)
  have hL_other : ∀ y ∈ ctx.small, y ≠ c → y ≠ s → L1 y = L0 y := fun y _ hyc hys => by
    ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, hsm_card_eq x]
    by_cases h1 : x = v
    · subst h1; simp [hS'_v, hyc, hys]
    · simp [hS'_other x h1]
  have hL_c : (L1 c).card = ctx.smLowCnt c - 1 := by
    have heq : L1 c = (L0 c).erase v := by
      ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_erase, hsm_card_eq x]
      by_cases h1 : x = v
      · subst h1; simp [hS'_v, hcs]
      · simp [hS'_other x h1, h1]
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hvSc, hv_low⟩)]; rfl
  have hL_s : (L1 s).card = ctx.smLowCnt s + 1 := by
    have heq : L1 s = insert v (L0 s) := by
      ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_insert, hsm_card_eq x]
      by_cases h1 : x = v
      · subst h1; simp [hS'_v, hv_low]
      · simp [hS'_other x h1, h1]
    rw [heq, card_insert_of_notMem (fun h => hvs_notS (mem_filter.mp h).2.1)]; rfl
  have hsub2 : ({c, s} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hc_sm (singleton_subset_iff.mpr hs_sm)
  have hsp1 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L1 y).card ^ 2)
  have hsp2 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L0 y).card ^ 2)
  have hrest : ∑ y ∈ ctx.small \ ({c, s} : Finset (Fin 6)), (L1 y).card ^ 2 =
      ∑ y ∈ ctx.small \ ({c, s} : Finset (Fin 6)), (L0 y).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hyn := (mem_sdiff.mp hy).2
      rw [hL_other y (mem_sdiff.mp hy).1 (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))]
  rw [sum_pair hcs, hL_c, hL_s] at hsp1; rw [sum_pair hcs] at hsp2
  have hstrict : (ctx.smLowCnt c - 1) ^ 2 + (ctx.smLowCnt s + 1) ^ 2 < ctx.smLowCnt c ^ 2 + ctx.smLowCnt s ^ 2 := by
    have hpos : 1 ≤ ctx.smLowCnt c := by omega
    zify [hpos]; nlinarith
  change ∑ y ∈ ctx.small, (L0 y).card ^ 2 ≤ ∑ y ∈ ctx.small, (L1 y).card ^ 2 at hE6_le
  change _ + (ctx.smLowCnt c ^ 2 + ctx.smLowCnt s ^ 2) = _ at hsp2
  omega


set_option maxHeartbeats 800000 in
/-- 2-swap lemma for `H4OptN7` between small colors `(v: c → s, u: s → c)`: preserves ALL loads,
    `ValidCapN7, E1, E4, E5`, and strictly drops `E6` when `isSmLow v`, `¬ isSmLow u`, and `smLowCnt s + 2 ≤ smLowCnt c`. -/
lemma swap_small_E6_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    {c s : Fin 6} (hc_sm : c ∈ ctx.small) (hs_sm : s ∈ ctx.small) (hcs : c ≠ s)
    {v u : Fin 13} (hvAc : v ∈ ctx.A c) (hvs_notS : s ∉ ctx.S v) (hv_notUs : v ∉ ctx.U s)
    (hv_low : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)
    (huAs : u ∈ ctx.A s) (huc_notS : c ∉ ctx.S u) (hu_notUc : u ∉ ctx.U c)
    (hu_not_low : u ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S u ∩ ctx.small).card)
    (hdrop : ctx.smLowCnt s + 2 ≤ ctx.smLowCnt c) : False := by
  have hvSc := (mem_filter.mp hvAc).2
  have huSs := (mem_filter.mp huAs).2
  have hvu : v ≠ u := fun e => hvs_notS (e ▸ huSs)
  have hvs_notF : s ∉ ctx.forbid v := by
    have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt hvSc
    dsimp only [forbid]; rw [if_neg (by omega)]
    split_ifs with hb0
    · intro h; rcases mem_union.mp h with hf1 | hbg
      · dsimp only [forbid1] at hf1; split_ifs at hf1 with h0
        · rcases mem_insert.mp hf1 with rfl | hf0
          · rw [hsmall_iff] at hs_sm; omega
          · exact hv_notUs (mem_filter.mp hf0).2
        · exact hv_notUs (mem_filter.mp hf1).2
      · exact disjoint_left.mp ctx.hdisj_sm_big hs_sm hbg
    · dsimp only [forbid1]; split_ifs with h0
      · intro h; rcases mem_insert.mp h with rfl | hf0
        · rw [hsmall_iff] at hs_sm; omega
        · exact hv_notUs (mem_filter.mp hf0).2
      · intro h; exact hv_notUs (mem_filter.mp h).2
  have huc_notF : c ∉ ctx.forbid u := by
    rw [ctx.hforbid_of_not_bstarNoS0 hu_not_low.1 (ctx.hneed_pos_of_mem_S_optN7 opt huSs)]
    dsimp only [forbid1]; split_ifs with h0
    · intro h; rcases mem_insert.mp h with rfl | hf0
      · rw [hsmall_iff] at hc_sm; omega
      · exact hu_notUc (mem_filter.mp hf0).2
    · intro h; exact hu_notUc (mem_filter.mp h).2
  let S' : Fin 13 → Finset (Fin 6) := fun x =>
    if x = v then insert s ((ctx.S v).erase c)
    else if x = u then insert c ((ctx.S u).erase s)
    else ctx.S x
  have hS'_v : S' v = insert s ((ctx.S v).erase c) := by simp [S']
  have hS'_u : S' u = insert c ((ctx.S u).erase s) := by simp [S', hvu.symm]
  have hS'_other : ∀ x, x ≠ v → x ≠ u → S' x = ctx.S x := fun x h1 h2 => by simp [S', h1, h2]
  have hload_eq : ∀ y : Fin 6, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y => by
    by_cases hyc : y = c
    · rw [hyc]
      have heq : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x) = insert u ((ctx.A c).erase v) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, A]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hcs, hvu]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u]
          · simp [hS'_other x h1 h2, h1, h2]
      have hu_not_er : u ∉ (ctx.A c).erase v := fun h => huc_notS (mem_filter.mp (mem_erase.mp h).2).2
      rw [heq, card_insert_of_notMem hu_not_er, card_erase_of_mem hvAc]
      have hpos : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨v, hvAc⟩; change (ctx.A c).card - 1 + 1 = (ctx.A c).card; omega
    · by_cases hys : y = s
      · rw [hys]
        have heq : (Finset.univ.filter fun x : Fin 13 => s ∈ S' x) = insert v ((ctx.A s).erase u) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, A]
          by_cases h1 : x = v
          · rw [h1]; simp [hS'_v]
          · by_cases h2 : x = u
            · rw [h2]; simp [hS'_u, hcs.symm, hvu.symm]
            · simp [hS'_other x h1 h2, h1, h2]
        have hv_not_er : v ∉ (ctx.A s).erase u := fun h => hvs_notS (mem_filter.mp (mem_erase.mp h).2).2
        rw [heq, card_insert_of_notMem hv_not_er, card_erase_of_mem huAs]
        have hpos : 1 ≤ (ctx.A s).card := card_pos.mpr ⟨u, huAs⟩; change (ctx.A s).card - 1 + 1 = (ctx.A s).card; omega
      · congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hyc, hys]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u, hyc, hys]
          · simp [hS'_other x h1 h2]
  have hVC : ctx.ValidCapN7 S' := by
    refine ⟨fun x => ?_, fun x => by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _, fun x => ?_,
      fun y => by rw [hload_eq y]; exact opt.hcap y, ?_⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hvs_notS (mem_erase.mp h).2),
          card_erase_of_mem hvSc, opt.hS_card v]; have := ctx.hneed_pos_of_mem_S_optN7 opt hvSc; omega
      · by_cases h2 : x = u
        · rw [h2, hS'_u, card_insert_of_notMem (fun h => huc_notS (mem_erase.mp h).2),
            card_erase_of_mem huSs, opt.hS_card u]; have := ctx.hneed_pos_of_mem_S_optN7 opt huSs; omega
        · rw [hS'_other x h1 h2, opt.hS_card x]
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hvs_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj v)⟩
      · by_cases h2 : x = u
        · rw [h2, hS'_u]; exact disjoint_insert_left.mpr ⟨huc_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj u)⟩
        · rw [hS'_other x h1 h2]; exact opt.hS_disj x
    · obtain ⟨c', hc'w3, hc'le4⟩ := opt.hlast4; exact ⟨c', hc'w3, by rw [hload_eq c']; exact hc'le4⟩
  have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
    sum_congr rfl fun y _ => by rw [hload_eq y]; rfl
  have hsm_card_eq : ∀ x, (S' x ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
    by_cases h1 : x = v
    · rw [h1]
      have heq : S' v ∩ ctx.small = insert s ((ctx.S v ∩ ctx.small).erase c) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase, hS'_v]
        constructor
        · rintro ⟨rfl | ⟨hyc, hyS⟩, hysm⟩; exact Or.inl rfl; exact Or.inr ⟨hyc, hyS, hysm⟩
        · rintro (rfl | ⟨hyc, hyS, hysm⟩); exact ⟨Or.inl rfl, hs_sm⟩; exact ⟨Or.inr ⟨hyc, hyS⟩, hysm⟩
      rw [heq, card_insert_of_notMem (fun h => hvs_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hvSc, hc_sm⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.small).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hvSc, hc_sm⟩⟩; omega
    · by_cases h2 : x = u
      · rw [h2]
        have heq : S' u ∩ ctx.small = insert c ((ctx.S u ∩ ctx.small).erase s) := by
          ext y; simp only [mem_inter, mem_insert, mem_erase, hS'_u]
          constructor
          · rintro ⟨rfl | ⟨hys, hyS⟩, hysm⟩; exact Or.inl rfl; exact Or.inr ⟨hys, hyS, hysm⟩
          · rintro (rfl | ⟨hys, hyS, hysm⟩); exact ⟨Or.inl rfl, hc_sm⟩; exact ⟨Or.inr ⟨hys, hyS⟩, hysm⟩
        rw [heq, card_insert_of_notMem (fun h => huc_notS (mem_inter.mp (mem_erase.mp h).2).1),
            card_erase_of_mem (mem_inter.mpr ⟨huSs, hs_sm⟩)]
        have hpos : 1 ≤ (ctx.S u ∩ ctx.small).card := card_pos.mpr ⟨s, mem_inter.mpr ⟨huSs, hs_sm⟩⟩; omega
      · rw [hS'_other x h1 h2]
  have hbig_mem_eq : ∀ b ∈ ctx.big, ∀ x, (b ∈ S' x ↔ b ∈ ctx.S x) := fun b hb x => by
    have hbc : b ≠ c := fun e => disjoint_left.mp ctx.hdisj_sm_big hc_sm (e ▸ hb)
    have hbs : b ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big hs_sm (e ▸ hb)
    by_cases h1 : x = v
    · subst h1; simp [hS'_v, hbc, hbs]
    · by_cases h2 : x = u
      · subst h2; simp [hS'_u, hbc, hbs]
      · simp [hS'_other x h1 h2]
  have hE4_eq : ∑ b ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => b ∈ S' x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
      ∑ b ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => b ∈ ctx.S x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 :=
    sum_congr rfl fun b hb => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem_eq b hb x]
      have hdj : Disjoint (S' x) ctx.small ↔ Disjoint (ctx.S x) ctx.small := by
        rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← card_eq_zero, ← card_eq_zero, hsm_card_eq x]
      rw [hdj]
  have hE5_eq : ∑ b ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => b ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
      ∑ b ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => b ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 :=
    sum_congr rfl fun b hb => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem_eq b hb x, hsm_card_eq x]
  have hE6_le := opt.hminE6 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq
  let L0 (y : Fin 6) : Finset (Fin 13) :=
    Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)
  let L1 (y : Fin 6) : Finset (Fin 13) :=
    Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)
  have hu_not_L : ∀ y, u ∉ L0 y ∧ u ∉ L1 y := fun y =>
    ⟨fun h => by rcases (mem_filter.mp h).2.2 with h1 | h2; exact hu_not_low.1 h1; omega,
     fun h => by rcases (mem_filter.mp h).2.2 with h1 | h2; exact hu_not_low.1 h1; rw [hsm_card_eq u] at h2; omega⟩
  have hL_other : ∀ y ∈ ctx.small, y ≠ c → y ≠ s → L1 y = L0 y := fun y _ hyc hys => by
    ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, hsm_card_eq x]
    by_cases h1 : x = v
    · subst h1; simp [hS'_v, hyc, hys]
    · by_cases h2 : x = u
      · subst h2; simp [hS'_u, hyc, hys]
      · simp [hS'_other x h1 h2]
  have hL_c : (L1 c).card = ctx.smLowCnt c - 1 := by
    have heq : L1 c = (L0 c).erase v := by
      ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_erase, hsm_card_eq x]
      by_cases h1 : x = v
      · subst h1; simp [hS'_v, hcs]
      · by_cases h2 : x = u
        · subst h2; simp [hu_not_low.1]; omega
        · simp [hS'_other x h1 h2, h1]
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hvSc, hv_low⟩)]; rfl
  have hL_s : (L1 s).card = ctx.smLowCnt s + 1 := by
    have heq : L1 s = insert v (L0 s) := by
      ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_insert, hsm_card_eq x]
      by_cases h1 : x = v
      · subst h1; simp [hS'_v, hv_low]
      · by_cases h2 : x = u
        · subst h2; simp [hu_not_low.1, hvu.symm]; omega
        · simp [hS'_other x h1 h2, h1]
    rw [heq, card_insert_of_notMem (fun h => hvs_notS (mem_filter.mp h).2.1)]; rfl
  have hsub2 : ({c, s} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hc_sm (singleton_subset_iff.mpr hs_sm)
  have hsp1 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L1 y).card ^ 2)
  have hsp2 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L0 y).card ^ 2)
  have hrest : ∑ y ∈ ctx.small \ ({c, s} : Finset (Fin 6)), (L1 y).card ^ 2 =
      ∑ y ∈ ctx.small \ ({c, s} : Finset (Fin 6)), (L0 y).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hyn := (mem_sdiff.mp hy).2
      rw [hL_other y (mem_sdiff.mp hy).1 (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))]
  rw [sum_pair hcs, hL_c, hL_s] at hsp1; rw [sum_pair hcs] at hsp2
  have hstrict : (ctx.smLowCnt c - 1) ^ 2 + (ctx.smLowCnt s + 1) ^ 2 < ctx.smLowCnt c ^ 2 + ctx.smLowCnt s ^ 2 := by
    have hpos : 1 ≤ ctx.smLowCnt c := by omega
    zify [hpos]; nlinarith
  change ∑ y ∈ ctx.small, (L0 y).card ^ 2 ≤ ∑ y ∈ ctx.small, (L1 y).card ^ 2 at hE6_le
  change _ + (ctx.smLowCnt c ^ 2 + ctx.smLowCnt s ^ 2) = _ at hsp2
  omega


/-- Direct global `E1` 1-move lemma: `v ∈ A c` cannot move to `s` if `Lval s + 2 ≤ Lval c`. -/
lemma move1_E1_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    {c s : Fin 6} (hcs : c ≠ s) {v : Fin 13}
    (hvAc : v ∈ ctx.A c) (hvs_notS : s ∉ ctx.S v) (hvs_notF : s ∉ ctx.forbid v)
    (hgap : ctx.Lval s + 2 ≤ ctx.Lval c) : False := by
  have hvSc := (mem_filter.mp hvAc).2
  let S' : Fin 13 → Finset (Fin 6) := fun x => if x = v then insert s ((ctx.S v).erase c) else ctx.S x
  have hS'_v : S' v = insert s ((ctx.S v).erase c) := if_pos rfl
  have hS'_other : ∀ x, x ≠ v → S' x = ctx.S x := fun x hx => if_neg hx
  have hValid : (∀ x, (S' x).card = ctx.need x) ∧ (∀ x, ctx.forced x ⊆ S' x) ∧ (∀ x, Disjoint (S' x) (ctx.forbid x)) := by
    refine ⟨fun x => ?_, fun x => by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _, fun x => ?_⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hvs_notS (mem_erase.mp h).2),
          card_erase_of_mem hvSc, opt.hS_card v]; have := ctx.hneed_pos_of_mem_S_optN7 opt hvSc; omega
      · rw [hS'_other x h1, opt.hS_card x]
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hvs_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj v)⟩
      · rw [hS'_other x h1]; exact opt.hS_disj x
  have hload_c : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card = ctx.load c - 1 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x) = (ctx.A c).erase v := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, A]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hcs]
      · simp [hS'_other x h1, h1]
    rw [heq, card_erase_of_mem hvAc]; rfl
  have hload_s : (Finset.univ.filter fun x : Fin 13 => s ∈ S' x).card = ctx.load s + 1 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s ∈ S' x) = insert v (ctx.A s) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, A]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v]
      · simp [hS'_other x h1, h1]
    have hnot : v ∉ ctx.A s := fun h => hvs_notS (mem_filter.mp h).2
    rw [heq, card_insert_of_notMem hnot]; rfl
  have hload_other : ∀ y : Fin 6, y ≠ c → y ≠ s →
      (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y hyc hys => by
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    by_cases h1 : x = v
    · rw [h1]; simp [hS'_v, hyc, hys]
    · simp [hS'_other x h1]
  have hsp1 := sum_sdiff (subset_univ ({c, s} : Finset (Fin 6)))
    (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2)
  have hsp2 := sum_sdiff (subset_univ ({c, s} : Finset (Fin 6)))
    (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2)
  have hrest : ∑ y ∈ Finset.univ \ ({c, s} : Finset (Fin 6)),
      ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y ∈ Finset.univ \ ({c, s} : Finset (Fin 6)),
      ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
    sum_congr rfl fun y hy => by
      have hyn := (mem_sdiff.mp hy).2
      rw [hload_other y (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))]; rfl
  rw [sum_pair hcs, hload_c, hload_s] at hsp1; rw [sum_pair hcs] at hsp2
  have hpos : 1 ≤ ctx.load c := card_pos.mpr ⟨v, hvAc⟩
  have h1 : ctx.load c - 1 + ctx.w c = ctx.Lval c - 1 := by dsimp only [Lval]; omega
  have h2 : ctx.load s + 1 + ctx.w s = ctx.Lval s + 1 := by dsimp only [Lval]; omega
  rw [h1, h2] at hsp1
  have hstrict : (ctx.Lval c - 1) ^ 2 + (ctx.Lval s + 1) ^ 2 < ctx.Lval c ^ 2 + ctx.Lval s ^ 2 := by
    have hposL : 1 ≤ ctx.Lval c := by dsimp only [Lval]; omega
    zify [hposL]; nlinarith
  have hE1_le := opt.hminE1 S' hValid
  change _ + (ctx.Lval c ^ 2 + ctx.Lval s ^ 2) = _ at hsp2
  omega


/-- Formula (★) for `W66`: `∑_{u ∉ b0} [|(S u ∩ w3)| = 1] ≤ 20 - ∑_{w3} load - |A c_bo ∩ b0|`,
    and exact pointwise inequality whose equality forces tightness on every vertex `u ∉ b0`. -/
lemma hsum_w3_deg1_le_w66_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4) :
    (Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1).card +
      (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 20 ∧
    ((Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1).card +
      (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 20 →
      ∀ u : Fin 13, u ∉ ctx.bstarNoS0 →
        (if (ctx.S u ∩ ctx.w3).card = 1 then 1 else 0) =
          (ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
          (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) := by
  have hpt : ∀ u : Fin 13, u ∉ ctx.bstarNoS0 →
      (if (ctx.S u ∩ ctx.w3).card = 1 then 1 else 0) ≤
        (ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
        (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) := fun u hunb0 => by
    by_cases ha1 : (ctx.S u ∩ ctx.w3).card = 1
    · rw [if_pos ha1]
      obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (ctx.S u ∩ ctx.w3).card)
      have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_inter.mp hs).1
      by_cases hubo : u ∈ ctx.bother
      · have hb : u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 := ⟨hubo, ctx.hd3_le2_of_need_pos hnd_pos⟩
        simp only [hb, and_self, ↓reduceIte]; omega
      · by_cases hus0 : u = ctx.s0
        · have hs0' : u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 := ⟨hus0, by rw [← hus0]; exact ctx.hd3_le2_of_need_pos hnd_pos⟩
          simp only [hs0', and_self, ↓reduceIte]; omega
        · have heven := (ctx.hneed_parity_not_bother hubo).2 hus0
          have hw3_eq := ctx.hw3_eq_small_erase_w66 hw66
          have hsp : (ctx.S u ∩ ctx.w3).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) + (ctx.S u ∩ ctx.big).card = ctx.need u := by
            have hsm_sp : (ctx.S u ∩ ctx.w3).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) = (ctx.S u ∩ ctx.small).card := by
              have hcbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
              by_cases hcb : ctx.c_bo ∈ ctx.S u
              · rw [if_pos hcb]
                have heq : ctx.S u ∩ ctx.small = insert ctx.c_bo (ctx.S u ∩ ctx.w3) := by
                  ext x; simp only [mem_inter, mem_insert, hw3_eq, mem_erase]
                  constructor
                  · rintro ⟨hxS, hxsm⟩; by_cases h : x = ctx.c_bo <;> simp_all
                  · rintro (rfl | ⟨hxS, _, hxsm⟩); exact ⟨hcb, hcbo_sm⟩; exact ⟨hxS, hxsm⟩
                have hnot : ctx.c_bo ∉ ctx.S u ∩ ctx.w3 := fun h => (mem_erase.mp (hw3_eq ▸ (mem_inter.mp h).2)).1 rfl
                rw [heq, card_insert_of_notMem hnot]
              · rw [if_neg hcb, add_zero]; congr 1; ext x; simp only [mem_inter, hw3_eq, mem_erase]
                exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun e => hcb (e ▸ h1), h2⟩⟩
            have htot : (ctx.S u ∩ ctx.small).card + (ctx.S u ∩ ctx.big).card = ctx.need u := by
              rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
              have heq : (ctx.S u ∩ ctx.small) ∪ (ctx.S u ∩ ctx.big) = ctx.S u := by
                ext x; simp only [mem_union, mem_inter]
                exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
                  fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
              rw [heq, opt.hS_card u]
            omega
          omega
    · rw [if_neg ha1]; omega
  let nb0 : Finset (Fin 13) := Finset.univ \ ctx.bstarNoS0
  have hsum_le : ∑ u ∈ nb0, (if (ctx.S u ∩ ctx.w3).card = 1 then 1 else 0) ≤
      ∑ u ∈ nb0, ((ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
        (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) :=
    sum_le_sum fun u hu => hpt u (mem_sdiff.mp hu).2
  have hlhs_eq : ∑ u ∈ nb0, (if (ctx.S u ∩ ctx.w3).card = 1 then 1 else 0) =
      (Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1).card := by
    rw [← card_filter]; congr 1; ext u; simp [nb0, mem_filter, mem_sdiff]
  have hrhs_le : ∑ u ∈ nb0, ((ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
        (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) ≤
      (∑ b ∈ ctx.big, ctx.load b) + (ctx.load ctx.c_bo - (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card) +
      ctx.k_bo + (if ctx.d3 ctx.s0 ≤ 2 then 1 else 0) := by
    simp only [sum_add_distrib]
    have hbig : ∑ u ∈ nb0, (ctx.S u ∩ ctx.big).card = ∑ b ∈ ctx.big, ctx.load b := by
      have h0 : ∑ u ∈ ctx.bstarNoS0, (ctx.S u ∩ ctx.big).card = 0 :=
        sum_eq_zero fun u hu => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun b hb =>
          ctx.hbig_not_b0_optN7 opt hn7 b (mem_inter.mp hb).2 u (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hb).1⟩) hu)
      have hsp := sum_sdiff (subset_univ ctx.bstarNoS0) (f := fun u : Fin 13 => (ctx.S u ∩ ctx.big).card)
      change ∑ u ∈ nb0, _ + _ = _ at hsp; rw [h0, add_zero] at hsp; rw [hsp]
      calc ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card
          = ∑ u : Fin 13, ∑ b ∈ ctx.big, if b ∈ ctx.S u then 1 else 0 :=
            sum_congr rfl fun u _ => by rw [← card_filter]; congr 1; ext b; simp [mem_filter, mem_inter, and_comm]
        _ = ∑ b ∈ ctx.big, ∑ u : Fin 13, if b ∈ ctx.S u then 1 else 0 := sum_comm
        _ = ∑ b ∈ ctx.big, ctx.load b := sum_congr rfl fun b _ => by rw [load, card_filter]
    have hcbo : ∑ u ∈ nb0, (if ctx.c_bo ∈ ctx.S u then 1 else 0) = ctx.load ctx.c_bo - (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card := by
      rw [← card_filter]
      have heq : nb0.filter (fun u => ctx.c_bo ∈ ctx.S u) = ctx.A ctx.c_bo \ ctx.bstarNoS0 := by
        ext u; simp [nb0, A, mem_filter, mem_sdiff, and_comm]
      rw [heq]; have := card_sdiff_add_card_inter (ctx.A ctx.c_bo) ctx.bstarNoS0; change _ + _ = ctx.load ctx.c_bo at this; omega
    have hkbo : ∑ u ∈ nb0, (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) ≤ ctx.k_bo := by
      rw [← card_filter]; dsimp only [k_bo]
      exact card_le_card fun u hu => by obtain ⟨_, h1, h2⟩ := mem_filter.mp hu; exact mem_filter.mpr ⟨h1, h2⟩
    have hs0 : ∑ u ∈ nb0, (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) = if ctx.d3 ctx.s0 ≤ 2 then 1 else 0 := by
      have hs0_nb0 : ctx.s0 ∈ nb0 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_erase.mp h).1 rfl⟩
      by_cases h2 : ctx.d3 ctx.s0 ≤ 2
      · rw [if_pos h2]; simp [h2, hs0_nb0]
      · rw [if_neg h2]; simp [h2]
    omega
  have hsum_all : (∑ b ∈ ctx.big, ctx.load b) + ctx.load ctx.c_bo + (∑ c ∈ ctx.w3, ctx.load c) = ∑ c : Fin 6, ctx.load c := by
    have hsm_big : (∑ c ∈ ctx.small, ctx.load c) + (∑ b ∈ ctx.big, ctx.load b) = ∑ c : Fin 6, ctx.load c := by
      rw [← sum_union ctx.hdisj_sm_big]
      have heq : ctx.small ∪ ctx.big = Finset.univ := by ext c; simp only [mem_union, mem_univ, iff_true]; exact ctx.hsmall_or_big c
      rw [heq]
    have hcbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
    rw [ctx.hw3_eq_small_erase_w66 hw66]
    have h1 := add_sum_erase ctx.small ctx.load hcbo_sm
    omega
  have htot := (ctx.hsum_load_optN7 opt hn7).1
  have hle_cbo : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ ctx.load ctx.c_bo := card_le_card inter_subset_left
  have hd3_cases : (if ctx.d3 ctx.s0 = 3 then 1 else 0) + (if ctx.d3 ctx.s0 ≤ 2 then 1 else 0) = 1 := by
    have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; split_ifs <;> omega
  refine ⟨by omega, fun heq u hunb0 => ?_⟩
  have hsum_eq : ∑ x ∈ nb0, (if (ctx.S x ∩ ctx.w3).card = 1 then 1 else 0) =
      ∑ x ∈ nb0, ((ctx.S x ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S x then 1 else 0) +
        (if x ∈ ctx.bother ∧ ctx.d3 x ≤ 2 then 1 else 0) + (if x = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) := by omega
  have hu_mem : u ∈ nb0 := mem_sdiff.mpr ⟨mem_univ _, hunb0⟩
  by_contra hne
  have hlt : (if (ctx.S u ∩ ctx.w3).card = 1 then 1 else 0) <
      (ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
      (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) :=
    lt_of_le_of_ne (hpt u hunb0) hne
  have hstrict : ∑ x ∈ nb0, (if (ctx.S x ∩ ctx.w3).card = 1 then 1 else 0) <
      ∑ x ∈ nb0, ((ctx.S x ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S x then 1 else 0) +
        (if x ∈ ctx.bother ∧ ctx.d3 x ≤ 2 then 1 else 0) + (if x = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) :=
    sum_lt_sum (fun x hx => hpt x (mem_sdiff.mp hx).2) ⟨u, hu_mem, hlt⟩
  omega


set_option maxHeartbeats 800000 in
/-- 1-move lemma `s → c_bo` (`s ∈ w3, load s = 5, load c_bo = 3`, `W66`):
    preserves `ValidCapN7, E1, E4, E5`; drops `E6` (if `isSmLow v ∧ smLowCnt c_bo + 2 ≤ smLowCnt s`),
    or preserves `E6` and strictly drops `Ew3` (if `¬isSmLow v` OR `smLowCnt c_bo + 1 = smLowCnt s`)! -/
lemma move1_w3_to_cbo_Ew3_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4) (hlcbo3 : ctx.load ctx.c_bo = 3)
    {s : Fin 6} (hsw3 : s ∈ ctx.w3) (hls5 : ctx.load s = 5)
    {v : Fin 13} (hvAs : v ∈ ctx.A s) (hvc_notS : ctx.c_bo ∉ ctx.S v) (hv_notUc : v ∉ ctx.U ctx.c_bo)
    (hcond : (v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card) ∨ ctx.smLowCnt ctx.c_bo + 1 ≤ ctx.smLowCnt s) : False := by
  have hvSs := (mem_filter.mp hvAs).2
  have hws3 : ctx.w s = 3 := (mem_filter.mp hsw3).2
  have hsc : s ≠ ctx.c_bo := fun e => by rw [e] at hws3; omega
  have hs_sm : s ∈ ctx.small := by rw [hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  have hvc_notF := ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt hvSs) hv_notUc
  let S' : Fin 13 → Finset (Fin 6) := fun x => if x = v then insert ctx.c_bo ((ctx.S v).erase s) else ctx.S x
  have hS'_v : S' v = insert ctx.c_bo ((ctx.S v).erase s) := if_pos rfl
  have hS'_other : ∀ x, x ≠ v → S' x = ctx.S x := fun x hx => if_neg hx
  have hload_s : (Finset.univ.filter fun x : Fin 13 => s ∈ S' x).card = 4 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s ∈ S' x) = (ctx.A s).erase v := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, A]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hsc]
      · simp [hS'_other x h1, h1]
    rw [heq, card_erase_of_mem hvAs]; change ctx.load s - 1 = 4; omega
  have hload_c : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ S' x).card = 4 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ S' x) = insert v (ctx.A ctx.c_bo) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, A]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v]
      · simp [hS'_other x h1, h1]
    have hnot : v ∉ ctx.A ctx.c_bo := fun h => hvc_notS (mem_filter.mp h).2
    rw [heq, card_insert_of_notMem hnot]; change ctx.load ctx.c_bo + 1 = 4; omega
  have hload_other : ∀ y : Fin 6, y ≠ s → y ≠ ctx.c_bo →
      (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y hys hyc => by
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    by_cases h1 : x = v
    · rw [h1]; simp [hS'_v, hys, hyc]
    · simp [hS'_other x h1]
  have hVC : ctx.ValidCapN7 S' := by
    refine ⟨fun x => ?_, fun x => by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _, fun x => ?_, fun y => ?_,
      ⟨s, hws3, by rw [hload_s]⟩⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hvc_notS (mem_erase.mp h).2),
          card_erase_of_mem hvSs, opt.hS_card v]; have := ctx.hneed_pos_of_mem_S_optN7 opt hvSs; omega
      · rw [hS'_other x h1, opt.hS_card x]
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hvc_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj v)⟩
      · rw [hS'_other x h1]; exact opt.hS_disj x
    · by_cases hys : y = s
      · rw [hys, hload_s, hws3]; decide
      · by_cases hyc : y = ctx.c_bo
        · rw [hyc, hload_c, hw66]; decide
        · rw [hload_other y hys hyc]; exact opt.hcap y
  have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 := by
    have hsp1 := sum_sdiff (subset_univ ({s, ctx.c_bo} : Finset (Fin 6)))
      (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2)
    have hsp2 := sum_sdiff (subset_univ ({s, ctx.c_bo} : Finset (Fin 6)))
      (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2)
    have hrest : ∑ y ∈ Finset.univ \ ({s, ctx.c_bo} : Finset (Fin 6)),
        ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
        ∑ y ∈ Finset.univ \ ({s, ctx.c_bo} : Finset (Fin 6)),
        ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        rw [hload_other y (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))]; rfl
    rw [sum_pair hsc, hload_s, hload_c, hws3, hw66] at hsp1
    rw [sum_pair hsc] at hsp2
    change _ + ((ctx.load s + ctx.w s) ^ 2 + (ctx.load ctx.c_bo + ctx.w ctx.c_bo) ^ 2) = _ at hsp2
    rw [hls5, hws3, hlcbo3, hw66] at hsp2; omega
  have hsm_card_eq : ∀ x : Fin 13, (S' x ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
    by_cases h1 : x = v
    · rw [h1, hS'_v]
      have heq : insert ctx.c_bo ((ctx.S v).erase s) ∩ ctx.small = insert ctx.c_bo ((ctx.S v ∩ ctx.small).erase s) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hsm⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, hsm⟩
        · rintro (rfl | ⟨h1, h2, hsm⟩); exact ⟨Or.inl rfl, hc_sm⟩; exact ⟨Or.inr ⟨h1, h2⟩, hsm⟩
      rw [heq, card_insert_of_notMem (fun h => hvc_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hvSs, hs_sm⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.small).card := card_pos.mpr ⟨s, mem_inter.mpr ⟨hvSs, hs_sm⟩⟩; omega
    · rw [hS'_other x h1]
  have hbig_mem_eq : ∀ y ∈ ctx.big, ∀ x : Fin 13, y ∈ S' x ↔ y ∈ ctx.S x := fun y hy x => by
    have hys : y ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs_sm) hy
    have hyc : y ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hc_sm) hy
    by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hys, hyc]
  have hE4_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hys : y ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs_sm) hy
      have hyc : y ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hc_sm) hy
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
      have hdj_iff : Disjoint (S' x) ctx.small ↔ Disjoint (ctx.S x) ctx.small := by
        rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← card_eq_zero, ← card_eq_zero, hsm_card_eq x]
      rw [hdj_iff]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hys, hyc]
      · simp [hS'_other x h1]
  have hE5_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hys : y ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs_sm) hy
      have hyc : y ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hc_sm) hy
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hys, hyc]
      · simp [hS'_other x h1]
  have hEw3_lt : ctx.Ew3val S' < ctx.Ew3val ctx.S := by
    dsimp only [Ew3val]
    rw [← add_sum_erase ctx.w3 _ hsw3, ← add_sum_erase ctx.w3 _ hsw3, hload_s]
    have hrest : ∑ y ∈ ctx.w3.erase s, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card =
        ∑ y ∈ ctx.w3.erase s, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card :=
      sum_congr rfl fun y hy => by
        have hyc : y ≠ ctx.c_bo := fun e => by have := (mem_filter.mp (mem_erase.mp hy).2).2; rw [e] at this; omega
        exact hload_other y (mem_erase.mp hy).1 hyc
    rw [hrest]; change 4 + _ < ctx.load s + _; omega
  rcases hcond with ⟨hvnb0, hvsm2⟩ | hdrop
  · have hE6_eq : ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
        ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 :=
      sum_congr rfl fun y _ => by
        congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
        by_cases h1 : x = v
        · rw [h1]; simp [hvnb0, show ¬((ctx.S v ∩ ctx.small).card ≤ 1) by omega]
        · simp [hS'_other x h1]
    have := opt.hminEw3 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq; omega
  · by_cases hv_low : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1
    · by_cases h2 : ctx.smLowCnt ctx.c_bo + 2 ≤ ctx.smLowCnt s
      · exact ctx.move1_small_E6_n7 opt hn7 hs_sm hc_sm hsc (by dsimp only [Lval]; omega) (by dsimp only [Lval]; omega)
          (Or.inl hw66) hvAs hvc_notS hv_notUc hv_low h2
      · have heq_sm : ctx.smLowCnt s = ctx.smLowCnt ctx.c_bo + 1 := by omega
        let L0 (y : Fin 6) : Finset (Fin 13) :=
          Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)
        let L1 (y : Fin 6) : Finset (Fin 13) :=
          Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)
        have hL_s : (L1 s).card = ctx.smLowCnt s - 1 := by
          have heq : L1 s = (L0 s).erase v := by
            ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_erase, hsm_card_eq x]
            by_cases h1 : x = v
            · rw [h1]; simp [hS'_v, hsc]
            · simp [hS'_other x h1, h1]
          rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hvSs, hv_low⟩)]; rfl
        have hL_c : (L1 ctx.c_bo).card = ctx.smLowCnt ctx.c_bo + 1 := by
          have heq : L1 ctx.c_bo = insert v (L0 ctx.c_bo) := by
            ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_insert, hsm_card_eq x]
            by_cases h1 : x = v
            · rw [h1]; simp [hS'_v, hv_low]
            · simp [hS'_other x h1, h1]
          rw [heq, card_insert_of_notMem (fun h => hvc_notS (mem_filter.mp h).2.1)]; rfl
        have hsub2 : ({s, ctx.c_bo} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hs_sm (singleton_subset_iff.mpr hc_sm)
        have hsp1 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L1 y).card ^ 2)
        have hsp2 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L0 y).card ^ 2)
        have hrest : ∑ y ∈ ctx.small \ ({s, ctx.c_bo} : Finset (Fin 6)), (L1 y).card ^ 2 =
            ∑ y ∈ ctx.small \ ({s, ctx.c_bo} : Finset (Fin 6)), (L0 y).card ^ 2 :=
          sum_congr rfl fun y hy => by
            have hyn := (mem_sdiff.mp hy).2
            have hys : y ≠ s := fun e => hyn (e ▸ mem_insert_self _ _)
            have hyc : y ≠ ctx.c_bo := fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _))
            congr 2; ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, hsm_card_eq x]
            by_cases h1 : x = v
            · rw [h1]; simp [hS'_v, hys, hyc]
            · simp [hS'_other x h1]
        rw [sum_pair hsc, hL_s, hL_c] at hsp1; rw [sum_pair hsc] at hsp2
        have hE6_eq : ∑ y ∈ ctx.small, (L1 y).card ^ 2 = ∑ y ∈ ctx.small, (L0 y).card ^ 2 := by
          change _ + (ctx.smLowCnt s ^ 2 + ctx.smLowCnt ctx.c_bo ^ 2) = _ at hsp2
          rw [heq_sm] at hsp1 hsp2; simp only [Nat.add_sub_cancel] at hsp1; omega
        have := opt.hminEw3 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq; omega
    · push Not at hv_low
      have hE6_eq : ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
          ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 :=
        sum_congr rfl fun y _ => by
          congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
          by_cases h1 : x = v
          · rw [h1]; simp [hv_low.1, show ¬((ctx.S v ∩ ctx.small).card ≤ 1) by omega]
          · simp [hS'_other x h1]
      have := opt.hminEw3 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq; omega


set_option maxHeartbeats 800000 in
/-- 1-move lemma `s1 → s2` between `w3` colors (`load s1 = 5, load s2 = 4`):
    preserves `ValidCapN7, E1, E4, E5, Ew3`; drops `E6` or preserves `E6` and strictly drops `E7`
    when `isW3Low v` and `w3LowCnt s2 + 2 ≤ w3LowCnt s1`. -/
lemma move1_w3_E7_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    {s1 s2 : Fin 6} (hs1 : s1 ∈ ctx.w3) (hs2 : s2 ∈ ctx.w3) (hne : s1 ≠ s2)
    (hl1 : ctx.load s1 = 5) (hl2 : ctx.load s2 = 4)
    {v : Fin 13} (hv1 : v ∈ ctx.A s1) (hv2_notS : s2 ∉ ctx.S v) (hv_notU2 : v ∉ ctx.U s2)
    (hv_w3low : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1)
    (hsm_ok : (v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card) ∨ ctx.smLowCnt s2 + 1 ≤ ctx.smLowCnt s1)
    (hdrop7 : ctx.w3LowCnt s2 + 2 ≤ ctx.w3LowCnt s1) : False := by
  have hvS1 := (mem_filter.mp hv1).2
  have hw1 : ctx.w s1 = 3 := (mem_filter.mp hs1).2
  have hw2 : ctx.w s2 = 3 := (mem_filter.mp hs2).2
  have hs1_sm : s1 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hs2_sm : s2 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hv2_notF := ctx.hnot_forbid_of_small_n7 hs2_sm (ctx.hneed_pos_of_mem_S_optN7 opt hvS1) hv_notU2
  let S' : Fin 13 → Finset (Fin 6) := fun x => if x = v then insert s2 ((ctx.S v).erase s1) else ctx.S x
  have hS'_v : S' v = insert s2 ((ctx.S v).erase s1) := if_pos rfl
  have hS'_other : ∀ x, x ≠ v → S' x = ctx.S x := fun x hx => if_neg hx
  have hload_1 : (Finset.univ.filter fun x : Fin 13 => s1 ∈ S' x).card = 4 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s1 ∈ S' x) = (ctx.A s1).erase v := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, A]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hne]
      · simp [hS'_other x h1, h1]
    rw [heq, card_erase_of_mem hv1]; change ctx.load s1 - 1 = 4; omega
  have hload_2 : (Finset.univ.filter fun x : Fin 13 => s2 ∈ S' x).card = 5 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s2 ∈ S' x) = insert v (ctx.A s2) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, A]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v]
      · simp [hS'_other x h1, h1]
    have hnot : v ∉ ctx.A s2 := fun h => hv2_notS (mem_filter.mp h).2
    rw [heq, card_insert_of_notMem hnot]; change ctx.load s2 + 1 = 5; omega
  have hload_other : ∀ y : Fin 6, y ≠ s1 → y ≠ s2 →
      (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y h1 h2 => by
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    by_cases hx : x = v
    · rw [hx]; simp [hS'_v, h1, h2]
    · simp [hS'_other x hx]
  have hVC : ctx.ValidCapN7 S' := by
    refine ⟨fun x => ?_, fun x => by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _, fun x => ?_, fun y => ?_,
      ⟨s1, hw1, by rw [hload_1]⟩⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hv2_notS (mem_erase.mp h).2),
          card_erase_of_mem hvS1, opt.hS_card v]; have := ctx.hneed_pos_of_mem_S_optN7 opt hvS1; omega
      · rw [hS'_other x h1, opt.hS_card x]
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hv2_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj v)⟩
      · rw [hS'_other x h1]; exact opt.hS_disj x
    · by_cases hy1 : y = s1
      · rw [hy1, hload_1, hw1]; decide
      · by_cases hy2 : y = s2
        · rw [hy2, hload_2, hw2]; decide
        · rw [hload_other y hy1 hy2]; exact opt.hcap y
  have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 := by
    have hsp1 := sum_sdiff (subset_univ ({s1, s2} : Finset (Fin 6)))
      (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2)
    have hsp2 := sum_sdiff (subset_univ ({s1, s2} : Finset (Fin 6)))
      (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2)
    have hrest : ∑ y ∈ Finset.univ \ ({s1, s2} : Finset (Fin 6)),
        ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
        ∑ y ∈ Finset.univ \ ({s1, s2} : Finset (Fin 6)),
        ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        rw [hload_other y (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))]; rfl
    rw [sum_pair hne, hload_1, hload_2, hw1, hw2] at hsp1
    rw [sum_pair hne] at hsp2
    change _ + ((ctx.load s1 + ctx.w s1) ^ 2 + (ctx.load s2 + ctx.w s2) ^ 2) = _ at hsp2
    rw [hl1, hw1, hl2, hw2] at hsp2; omega
  have hsm_card_eq : ∀ x : Fin 13, (S' x ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
    by_cases h1 : x = v
    · rw [h1, hS'_v]
      have heq : insert s2 ((ctx.S v).erase s1) ∩ ctx.small = insert s2 ((ctx.S v ∩ ctx.small).erase s1) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hsm⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, hsm⟩
        · rintro (rfl | ⟨h1, h2, hsm⟩); exact ⟨Or.inl rfl, hs2_sm⟩; exact ⟨Or.inr ⟨h1, h2⟩, hsm⟩
      rw [heq, card_insert_of_notMem (fun h => hv2_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hvS1, hs1_sm⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.small).card := card_pos.mpr ⟨s1, mem_inter.mpr ⟨hvS1, hs1_sm⟩⟩; omega
    · rw [hS'_other x h1]
  have hw3_card_eq : ∀ x : Fin 13, (S' x ∩ ctx.w3).card = (ctx.S x ∩ ctx.w3).card := fun x => by
    by_cases h1 : x = v
    · rw [h1, hS'_v]
      have heq : insert s2 ((ctx.S v).erase s1) ∩ ctx.w3 = insert s2 ((ctx.S v ∩ ctx.w3).erase s1) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hsm⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, hsm⟩
        · rintro (rfl | ⟨h1, h2, hsm⟩); exact ⟨Or.inl rfl, hs2⟩; exact ⟨Or.inr ⟨h1, h2⟩, hsm⟩
      rw [heq, card_insert_of_notMem (fun h => hv2_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hvS1, hs1⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.w3).card := card_pos.mpr ⟨s1, mem_inter.mpr ⟨hvS1, hs1⟩⟩; omega
    · rw [hS'_other x h1]
  have hbig_mem_eq : ∀ y ∈ ctx.big, ∀ x : Fin 13, y ∈ S' x ↔ y ∈ ctx.S x := fun y hy x => by
    have hy1 : y ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs1_sm) hy
    have hy2 : y ≠ s2 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs2_sm) hy
    by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hy1, hy2]
  have hE4_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hy1 : y ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs1_sm) hy
      have hy2 : y ≠ s2 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs2_sm) hy
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
      have hdj_iff : Disjoint (S' x) ctx.small ↔ Disjoint (ctx.S x) ctx.small := by
        rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← card_eq_zero, ← card_eq_zero, hsm_card_eq x]
      rw [hdj_iff]; by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hy1, hy2]
  have hE5_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hy1 : y ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs1_sm) hy
      have hy2 : y ≠ s2 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs2_sm) hy
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
      by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hy1, hy2]
  have hEw3_eq : ctx.Ew3val S' = ctx.Ew3val ctx.S := by
    dsimp only [Ew3val]
    have hsub : ({s1, s2} : Finset (Fin 6)) ⊆ ctx.w3 := insert_subset hs1 (singleton_subset_iff.mpr hs2)
    have hsp1 := sum_sdiff hsub (f := fun y : Fin 6 => (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card)
    have hsp2 := sum_sdiff hsub (f := fun y : Fin 6 => (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card)
    have hrest : ∑ y ∈ ctx.w3 \ ({s1, s2} : Finset (Fin 6)), (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card =
        ∑ y ∈ ctx.w3 \ ({s1, s2} : Finset (Fin 6)), (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        exact hload_other y (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))
    rw [sum_pair hne, hload_1, hload_2] at hsp1; rw [sum_pair hne] at hsp2
    change _ + (ctx.load s1 + ctx.load s2) = _ at hsp2; omega
  have hE6_eq : ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
      ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 := by
    by_cases hv_smlow : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1
    · have hdrop6 : ctx.smLowCnt s2 + 1 ≤ ctx.smLowCnt s1 := by
        rcases hsm_ok with ⟨hnb, h2⟩ | hd
        · rcases hv_smlow with hb | h1 <;> [exact absurd hb hnb; omega]
        · exact hd
      let L0 (y : Fin 6) : Finset (Fin 13) :=
        Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)
      let L1 (y : Fin 6) : Finset (Fin 13) :=
        Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)
      have hL1 : (L1 s1).card = ctx.smLowCnt s1 - 1 := by
        have heq : L1 s1 = (L0 s1).erase v := by
          ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_erase, hsm_card_eq x]
          by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hne]
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hvS1, hv_smlow⟩)]; rfl
      have hL2 : (L1 s2).card = ctx.smLowCnt s2 + 1 := by
        have heq : L1 s2 = insert v (L0 s2) := by
          ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_insert, hsm_card_eq x]
          by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hv_smlow]
        rw [heq, card_insert_of_notMem (fun h => hv2_notS (mem_filter.mp h).2.1)]; rfl
      have hsub2 : ({s1, s2} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hs1_sm (singleton_subset_iff.mpr hs2_sm)
      have hsp1 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L1 y).card ^ 2)
      have hsp2 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L0 y).card ^ 2)
      have hrest : ∑ y ∈ ctx.small \ ({s1, s2} : Finset (Fin 6)), (L1 y).card ^ 2 =
          ∑ y ∈ ctx.small \ ({s1, s2} : Finset (Fin 6)), (L0 y).card ^ 2 :=
        sum_congr rfl fun y hy => by
          have hyn := (mem_sdiff.mp hy).2
          have hy1 : y ≠ s1 := fun e => hyn (e ▸ mem_insert_self _ _)
          have hy2 : y ≠ s2 := fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _))
          congr 2; ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, hsm_card_eq x]
          by_cases h1 : x = v
          · rw [h1]; simp [hS'_v, hy1, hy2]
          · simp [hS'_other x h1]
      rw [sum_pair hne, hL1, hL2] at hsp1; rw [sum_pair hne] at hsp2
      change _ + (ctx.smLowCnt s1 ^ 2 + ctx.smLowCnt s2 ^ 2) = _ at hsp2
      by_cases h2 : ctx.smLowCnt s2 + 2 ≤ ctx.smLowCnt s1
      · exfalso; have hE6_le := opt.hminE6 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq
        have hpos : 1 ≤ ctx.smLowCnt s1 := by omega
        have hstrict : (ctx.smLowCnt s1 - 1) ^ 2 + (ctx.smLowCnt s2 + 1) ^ 2 < ctx.smLowCnt s1 ^ 2 + ctx.smLowCnt s2 ^ 2 := by
          zify [hpos]; nlinarith
        change ∑ y ∈ ctx.small, (L0 y).card ^ 2 ≤ ∑ y ∈ ctx.small, (L1 y).card ^ 2 at hE6_le; omega
      · have heq_sm : ctx.smLowCnt s1 = ctx.smLowCnt s2 + 1 := by omega
        change ∑ y ∈ ctx.small, (L1 y).card ^ 2 = ∑ y ∈ ctx.small, (L0 y).card ^ 2
        rw [heq_sm] at hsp1 hsp2; simp only [Nat.add_sub_cancel] at hsp1; omega
    · push Not at hv_smlow
      exact sum_congr rfl fun y _ => by
        congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
        by_cases h1 : x = v
        · rw [h1]; simp [hv_smlow.1, show ¬((ctx.S v ∩ ctx.small).card ≤ 1) by omega]
        · simp [hS'_other x h1]
  have hE7_le := opt.hminE7 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq hEw3_eq
  let W0 (y : Fin 6) : Finset (Fin 13) :=
    Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)
  let W1 (y : Fin 6) : Finset (Fin 13) :=
    Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)
  have hW1 : (W1 s1).card = ctx.w3LowCnt s1 - 1 := by
    have heq : W1 s1 = (W0 s1).erase v := by
      ext x; simp only [W1, W0, mem_filter, mem_univ, true_and, mem_erase, hw3_card_eq x]
      by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hne]
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hvS1, hv_w3low⟩)]; rfl
  have hW2 : (W1 s2).card = ctx.w3LowCnt s2 + 1 := by
    have heq : W1 s2 = insert v (W0 s2) := by
      ext x; simp only [W1, W0, mem_filter, mem_univ, true_and, mem_insert, hw3_card_eq x]
      by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hv_w3low]
    rw [heq, card_insert_of_notMem (fun h => hv2_notS (mem_filter.mp h).2.1)]; rfl
  have hsub2 : ({s1, s2} : Finset (Fin 6)) ⊆ ctx.w3 := insert_subset hs1 (singleton_subset_iff.mpr hs2)
  have hsp1 := sum_sdiff hsub2 (f := fun y : Fin 6 => (W1 y).card ^ 2)
  have hsp2 := sum_sdiff hsub2 (f := fun y : Fin 6 => (W0 y).card ^ 2)
  have hrest : ∑ y ∈ ctx.w3 \ ({s1, s2} : Finset (Fin 6)), (W1 y).card ^ 2 =
      ∑ y ∈ ctx.w3 \ ({s1, s2} : Finset (Fin 6)), (W0 y).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hyn := (mem_sdiff.mp hy).2
      have hy1 : y ≠ s1 := fun e => hyn (e ▸ mem_insert_self _ _)
      have hy2 : y ≠ s2 := fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _))
      congr 2; ext x; simp only [W1, W0, mem_filter, mem_univ, true_and, hw3_card_eq x]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hy1, hy2]
      · simp [hS'_other x h1]
  rw [sum_pair hne, hW1, hW2] at hsp1; rw [sum_pair hne] at hsp2
  have hstrict : (ctx.w3LowCnt s1 - 1) ^ 2 + (ctx.w3LowCnt s2 + 1) ^ 2 < ctx.w3LowCnt s1 ^ 2 + ctx.w3LowCnt s2 ^ 2 := by
    have hpos : 1 ≤ ctx.w3LowCnt s1 := by omega
    zify [hpos]; nlinarith
  change ∑ y ∈ ctx.w3, (W0 y).card ^ 2 ≤ ∑ y ∈ ctx.w3, (W1 y).card ^ 2 at hE7_le
  change _ + (ctx.w3LowCnt s1 ^ 2 + ctx.w3LowCnt s2 ^ 2) = _ at hsp2; omega


set_option maxHeartbeats 800000 in
/-- 2-swap lemma `(v: s → c_bo, u: c_bo → s)` in `W66` when `isSmLow v ∧ isW3Low v`, `u ∈ (A c_bo \ b0) \ A s`
    with `(S u ∩ w3).card = 1`, and `smLowCnt c_bo + 1 ≤ smLowCnt s`: preserves all loads, `E1, E4, E5, Ew3`;
    drops `E6` (if `+2 ≤`) or preserves `E6` and strictly drops `E7` (`v` leaves `s` AND `u` stops being `w3Low`!). -/
lemma swap_w3_cbo_E7_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    {s : Fin 6} (hsw3 : s ∈ ctx.w3)
    {v u : Fin 13} (hvAs : v ∈ ctx.A s) (hvc_notS : ctx.c_bo ∉ ctx.S v) (hv_notUc : v ∉ ctx.U ctx.c_bo)
    (hv_smlow : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)
    (hv_w3low : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1)
    (huAc : u ∈ ctx.A ctx.c_bo) (hus_notS : s ∉ ctx.S u) (hu_notUs : u ∉ ctx.U s)
    (hunb0 : u ∉ ctx.bstarNoS0) (hu_w3_1 : (ctx.S u ∩ ctx.w3).card = 1)
    (hdrop6 : ctx.smLowCnt ctx.c_bo + 1 ≤ ctx.smLowCnt s) : False := by
  have hvSs := (mem_filter.mp hvAs).2; have huSc := (mem_filter.mp huAc).2
  have hvu : v ≠ u := fun e => hvc_notS (e ▸ huSc)
  have hws3 : ctx.w s = 3 := (mem_filter.mp hsw3).2
  have hsc : s ≠ ctx.c_bo := fun e => by rw [e] at hws3; omega
  have hs_sm : s ∈ ctx.small := by rw [hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  obtain ⟨s', hs'⟩ := card_pos.mp (by omega : 0 < (ctx.S u ∩ ctx.w3).card)
  have huSs' := (mem_inter.mp hs').1; have hs'w3 := (mem_inter.mp hs').2
  have hs'ne : s' ≠ s := fun e => hus_notS (e ▸ huSs')
  have hu_sm2 : 2 ≤ (ctx.S u ∩ ctx.small).card := by
    have hsub : ({ctx.c_bo, s'} : Finset (Fin 6)) ⊆ ctx.S u ∩ ctx.small :=
      insert_subset (mem_inter.mpr ⟨huSc, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huSs', by rw [hsmall_iff]; have := (mem_filter.mp hs'w3).2; omega⟩))
    have hc := card_le_card hsub; rw [card_pair (fun e => by have := (mem_filter.mp hs'w3).2; rw [← e] at this; omega)] at hc; exact hc
  by_cases h2 : ctx.smLowCnt ctx.c_bo + 2 ≤ ctx.smLowCnt s
  · exact ctx.swap_small_E6_n7 opt hn7 hs_sm hc_sm hsc hvAs hvc_notS hv_notUc hv_smlow huAc hus_notS hu_notUs ⟨hunb0, hu_sm2⟩ h2
  have heq_sm : ctx.smLowCnt s = ctx.smLowCnt ctx.c_bo + 1 := by omega
  have hvc_notF := ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt hvSs) hv_notUc
  have hus_notF := ctx.hnot_forbid_of_small_n7 hs_sm (ctx.hneed_pos_of_mem_S_optN7 opt huSc) hu_notUs
  let S' : Fin 13 → Finset (Fin 6) := fun x =>
    if x = v then insert ctx.c_bo ((ctx.S v).erase s) else if x = u then insert s ((ctx.S u).erase ctx.c_bo) else ctx.S x
  have hS'_v : S' v = insert ctx.c_bo ((ctx.S v).erase s) := if_pos rfl
  have hS'_u : S' u = insert s ((ctx.S u).erase ctx.c_bo) := by dsimp only [S']; rw [if_neg hvu.symm, if_pos rfl]
  have hS'_other : ∀ x, x ≠ v → x ≠ u → S' x = ctx.S x := fun x h1 h2 => by dsimp only [S']; rw [if_neg h1, if_neg h2]
  have hload_eq : ∀ y : Fin 6, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y => by
    by_cases hys : y = s
    · rw [hys]
      have heq : (Finset.univ.filter fun x : Fin 13 => s ∈ S' x) = insert u ((ctx.A s).erase v) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, A]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hsc, hvu]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u]
          · simp [hS'_other x h1 h2, h1, h2]
      have hnot : u ∉ (ctx.A s).erase v := fun h => hus_notS (mem_filter.mp (mem_erase.mp h).2).2
      rw [heq, card_insert_of_notMem hnot, card_erase_of_mem hvAs]
      have hpos : 1 ≤ (ctx.A s).card := card_pos.mpr ⟨v, hvAs⟩; change (ctx.A s).card - 1 + 1 = (ctx.A s).card; omega
    · by_cases hyc : y = ctx.c_bo
      · rw [hyc]
        have heq : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ S' x) = insert v ((ctx.A ctx.c_bo).erase u) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, A]
          by_cases h1 : x = v
          · rw [h1]; simp [hS'_v]
          · by_cases h2 : x = u
            · rw [h2]; simp [hS'_u, hsc.symm, hvu.symm]
            · simp [hS'_other x h1 h2, h1, h2]
        have hnot : v ∉ (ctx.A ctx.c_bo).erase u := fun h => hvc_notS (mem_filter.mp (mem_erase.mp h).2).2
        rw [heq, card_insert_of_notMem hnot, card_erase_of_mem huAc]
        have hpos : 1 ≤ (ctx.A ctx.c_bo).card := card_pos.mpr ⟨u, huAc⟩; change (ctx.A ctx.c_bo).card - 1 + 1 = (ctx.A ctx.c_bo).card; omega
      · congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hys, hyc]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u, hys, hyc]
          · simp [hS'_other x h1 h2]
  have hVC : ctx.ValidCapN7 S' := by
    refine ⟨fun x => ?_, fun x => by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _, fun x => ?_,
      fun y => by rw [hload_eq y]; exact opt.hcap y, ?_⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hvc_notS (mem_erase.mp h).2),
          card_erase_of_mem hvSs, opt.hS_card v]; have := ctx.hneed_pos_of_mem_S_optN7 opt hvSs; omega
      · by_cases h2 : x = u
        · rw [h2, hS'_u, card_insert_of_notMem (fun h => hus_notS (mem_erase.mp h).2),
            card_erase_of_mem huSc, opt.hS_card u]; have := ctx.hneed_pos_of_mem_S_optN7 opt huSc; omega
        · rw [hS'_other x h1 h2, opt.hS_card x]
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hvc_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj v)⟩
      · by_cases h2 : x = u
        · rw [h2, hS'_u]; exact disjoint_insert_left.mpr ⟨hus_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj u)⟩
        · rw [hS'_other x h1 h2]; exact opt.hS_disj x
    · obtain ⟨c', hwc', hlc'⟩ := opt.hlast4; exact ⟨c', hwc', by rw [hload_eq c']; exact hlc'⟩
  have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
    sum_congr rfl fun y _ => by rw [hload_eq y]; rfl
  have hEw3_eq : ctx.Ew3val S' = ctx.Ew3val ctx.S := sum_congr rfl fun y _ => hload_eq y
  have hsm_card_eq : ∀ x : Fin 13, (S' x ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
    by_cases h1 : x = v
    · rw [h1, hS'_v]
      have heq : insert ctx.c_bo ((ctx.S v).erase s) ∩ ctx.small = insert ctx.c_bo ((ctx.S v ∩ ctx.small).erase s) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨a, b⟩, hsm⟩; exact Or.inl rfl; exact Or.inr ⟨a, b, hsm⟩
        · rintro (rfl | ⟨a, b, hsm⟩); exact ⟨Or.inl rfl, hc_sm⟩; exact ⟨Or.inr ⟨a, b⟩, hsm⟩
      rw [heq, card_insert_of_notMem (fun h => hvc_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hvSs, hs_sm⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.small).card := card_pos.mpr ⟨s, mem_inter.mpr ⟨hvSs, hs_sm⟩⟩; omega
    · by_cases h2 : x = u
      · rw [h2, hS'_u]
        have heq : insert s ((ctx.S u).erase ctx.c_bo) ∩ ctx.small = insert s ((ctx.S u ∩ ctx.small).erase ctx.c_bo) := by
          ext y; simp only [mem_inter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨a, b⟩, hsm⟩; exact Or.inl rfl; exact Or.inr ⟨a, b, hsm⟩
          · rintro (rfl | ⟨a, b, hsm⟩); exact ⟨Or.inl rfl, hs_sm⟩; exact ⟨Or.inr ⟨a, b⟩, hsm⟩
        rw [heq, card_insert_of_notMem (fun h => hus_notS (mem_inter.mp (mem_erase.mp h).2).1),
            card_erase_of_mem (mem_inter.mpr ⟨huSc, hc_sm⟩)]
        have hpos : 1 ≤ (ctx.S u ∩ ctx.small).card := card_pos.mpr ⟨ctx.c_bo, mem_inter.mpr ⟨huSc, hc_sm⟩⟩; omega
      · rw [hS'_other x h1 h2]
  have hbig_mem_eq : ∀ y ∈ ctx.big, ∀ x : Fin 13, y ∈ S' x ↔ y ∈ ctx.S x := fun y hy x => by
    have hys : y ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs_sm) hy
    have hyc : y ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hc_sm) hy
    by_cases h1 : x = v
    · rw [h1]; simp [hS'_v, hys, hyc]
    · by_cases h2 : x = u
      · rw [h2]; simp [hS'_u, hys, hyc]
      · simp [hS'_other x h1 h2]
  have hE4_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hys : y ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs_sm) hy
      have hyc : y ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hc_sm) hy
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
      have hdj_iff : Disjoint (S' x) ctx.small ↔ Disjoint (ctx.S x) ctx.small := by
        rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← card_eq_zero, ← card_eq_zero, hsm_card_eq x]
      rw [hdj_iff]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hys, hyc]
      · by_cases h2 : x = u
        · rw [h2]; simp [hS'_u, hys, hyc]
        · simp [hS'_other x h1 h2]
  have hE5_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hys : y ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs_sm) hy
      have hyc : y ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hc_sm) hy
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hys, hyc]
      · by_cases h2 : x = u
        · rw [h2]; simp [hS'_u, hys, hyc]
        · simp [hS'_other x h1 h2]
  have hE6_eq : ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
      ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 := by
    let L0 (y : Fin 6) : Finset (Fin 13) :=
      Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)
    let L1 (y : Fin 6) : Finset (Fin 13) :=
      Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)
    have hLs : (L1 s).card = ctx.smLowCnt s - 1 := by
      have heq : L1 s = (L0 s).erase v := by
        ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_erase, hsm_card_eq x]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hsc]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u, hunb0, show ¬((ctx.S u ∩ ctx.small).card ≤ 1) by omega]
          · simp [hS'_other x h1 h2, h1]
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hvSs, hv_smlow⟩)]; rfl
    have hLc : (L1 ctx.c_bo).card = ctx.smLowCnt ctx.c_bo + 1 := by
      have heq : L1 ctx.c_bo = insert v (L0 ctx.c_bo) := by
        ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_insert, hsm_card_eq x]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hv_smlow]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u, hvu.symm, hunb0, show ¬((ctx.S u ∩ ctx.small).card ≤ 1) by omega]
          · simp [hS'_other x h1 h2, h1]
      rw [heq, card_insert_of_notMem (fun h => hvc_notS (mem_filter.mp h).2.1)]; rfl
    have hsub2 : ({s, ctx.c_bo} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hs_sm (singleton_subset_iff.mpr hc_sm)
    have hsp1 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L1 y).card ^ 2)
    have hsp2 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L0 y).card ^ 2)
    have hrest : ∑ y ∈ ctx.small \ ({s, ctx.c_bo} : Finset (Fin 6)), (L1 y).card ^ 2 =
        ∑ y ∈ ctx.small \ ({s, ctx.c_bo} : Finset (Fin 6)), (L0 y).card ^ 2 :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        have hys : y ≠ s := fun e => hyn (e ▸ mem_insert_self _ _)
        have hyc : y ≠ ctx.c_bo := fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _))
        congr 2; ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, hsm_card_eq x]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hys, hyc]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u, hys, hyc]
          · simp [hS'_other x h1 h2]
    rw [sum_pair hsc, hLs, hLc] at hsp1; rw [sum_pair hsc] at hsp2
    change ∑ y ∈ ctx.small, (L1 y).card ^ 2 = ∑ y ∈ ctx.small, (L0 y).card ^ 2
    change _ + (ctx.smLowCnt s ^ 2 + ctx.smLowCnt ctx.c_bo ^ 2) = _ at hsp2
    rw [heq_sm] at hsp1 hsp2; simp only [Nat.add_sub_cancel] at hsp1; omega
  -- Now compare E7: W1 y ⊆ W0 y for ALL y ∈ w3, and W1 s ⊆ (W0 s).erase v (strict drop!)
  have hu_w3'_ge2 : 2 ≤ (S' u ∩ ctx.w3).card := by
    have hsub : ({s, s'} : Finset (Fin 6)) ⊆ S' u ∩ ctx.w3 :=
      insert_subset (mem_inter.mpr ⟨hS'_u.symm ▸ mem_insert_self s _, hsw3⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hS'_u.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨fun e => by have := (mem_filter.mp hs'w3).2; rw [e] at this; omega, huSs'⟩), hs'w3⟩))
    have hc := card_le_card hsub; rw [card_pair hs'ne.symm] at hc; exact hc
  let W0 (y : Fin 6) : Finset (Fin 13) :=
    Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)
  let W1 (y : Fin 6) : Finset (Fin 13) :=
    Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)
  have hsub_all : ∀ y ∈ ctx.w3, W1 y ⊆ W0 y := fun y hyw3 x hx => by
    have hyc : y ≠ ctx.c_bo := fun e => by have := (mem_filter.mp hyw3).2; rw [e] at this; omega
    obtain ⟨_, hyS', hlow'⟩ := mem_filter.mp hx
    by_cases h1 : x = v
    · rw [h1] at hyS' hlow' ⊢
      have hys : y ≠ s := fun e => by rw [e, hS'_v] at hyS'; simp [hsc] at hyS'
      have hySv : y ∈ ctx.S v := by rw [hS'_v] at hyS'; rcases mem_insert.mp hyS' with e | h; exact absurd e hyc; exact (mem_erase.mp h).2
      exact mem_filter.mpr ⟨mem_univ _, hySv, hv_w3low⟩
    · by_cases h2 : x = u
      · rw [h2] at hlow'; rcases hlow' with hb | h1'; exact absurd hb hunb0; omega
      · rw [hS'_other x h1 h2] at hyS' hlow'; exact mem_filter.mpr ⟨mem_univ _, hyS', hlow'⟩
  have hsub_s : W1 s ⊆ (W0 s).erase v := fun x hx =>
    mem_erase.mpr ⟨fun e => by
      have hm := (mem_filter.mp (e ▸ hx)).2.1; rw [hS'_v] at hm; simp [hsc] at hm, hsub_all s hsw3 hx⟩
  have hv_in : v ∈ W0 s := mem_filter.mpr ⟨mem_univ _, hvSs, hv_w3low⟩
  have hlt_s : (W1 s).card ^ 2 < (W0 s).card ^ 2 := by
    have h1 := (card_le_card hsub_s).trans_eq (card_erase_of_mem hv_in)
    have hpos : 1 ≤ (W0 s).card := card_pos.mpr ⟨v, hv_in⟩
    have hlt : (W1 s).card < (W0 s).card := by omega
    nlinarith
  have hlt_sum : ∑ y ∈ ctx.w3, (W1 y).card ^ 2 < ∑ y ∈ ctx.w3, (W0 y).card ^ 2 :=
    sum_lt_sum (fun y hy => Nat.pow_le_pow_left (card_le_card (hsub_all y hy)) 2) ⟨s, hsw3, hlt_s⟩
  have hE7_le := opt.hminE7 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq hEw3_eq
  change ∑ y ∈ ctx.w3, (W0 y).card ^ 2 ≤ ∑ y ∈ ctx.w3, (W1 y).card ^ 2 at hE7_le; omega


set_option maxHeartbeats 800000 in
/-- 2-swap `(v: s1 → c_bo, u: c_bo → s1)` in `W66` where `v ∉ b0` has `s1, s2 ∈ S v` (`c_bo ∉ S v`),
    `u ∉ b0` has `c_bo, s5 ∈ S u` (`s1, s2 ∉ S u`, `(S u ∩ w3).card = 1`), and `s1, s2, s5` are distinct in `w3`.
    Preserves ALL loads, `E1, E4, E5, E6, Ew3`; drops `E7` if `w3LowCnt s2 + 2 ≤ w3LowCnt s5`, or keeps `E7`
    equal and drops `E8` if `w3LowCnt s2 + 1 = w3LowCnt s5`, `2 ≤ |(A s1 ∩ A s2) \ b0|`, and `(A s1 ∩ A s5) \ b0 = ∅`. -/
lemma swap_w3_cbo_E78_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    {s1 s2 s5 : Fin 6} (hs1 : s1 ∈ ctx.w3) (hs2 : s2 ∈ ctx.w3) (hs5 : s5 ∈ ctx.w3)
    (h12 : s1 ≠ s2) (h15 : s1 ≠ s5) (h25 : s2 ≠ s5)
    {v u : Fin 13} (hvnb0 : v ∉ ctx.bstarNoS0)
    (hv1 : s1 ∈ ctx.S v) (hv2 : s2 ∈ ctx.S v) (hvc_notS : ctx.c_bo ∉ ctx.S v) (hv_notUc : v ∉ ctx.U ctx.c_bo)
    (hv5_notS : s5 ∉ ctx.S v)
    (hunb0 : u ∉ ctx.bstarNoS0)
    (huc : ctx.c_bo ∈ ctx.S u) (hu5 : s5 ∈ ctx.S u) (hu1_notS : s1 ∉ ctx.S u) (hu2_notS : s2 ∉ ctx.S u)
    (hu_notU1 : u ∉ ctx.U s1)
    (hdrop : ctx.w3LowCnt s2 + 2 ≤ ctx.w3LowCnt s5 ∨
      (ctx.w3LowCnt s2 + 1 = ctx.w3LowCnt s5 ∧
       2 ≤ (Finset.univ.filter fun x : Fin 13 => s1 ∈ ctx.S x ∧ s2 ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0).card ∧
       (Finset.univ.filter fun x : Fin 13 => s1 ∈ ctx.S x ∧ s5 ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0) = ∅)) : False := by
  have hvu : v ≠ u := fun e => hvc_notS (e ▸ huc)
  have hw1 : ctx.w s1 = 3 := (mem_filter.mp hs1).2
  have hw2 : ctx.w s2 = 3 := (mem_filter.mp hs2).2
  have hw5 : ctx.w s5 = 3 := (mem_filter.mp hs5).2
  have hs1c : s1 ≠ ctx.c_bo := fun e => by rw [e] at hw1; omega
  have hs2c : s2 ≠ ctx.c_bo := fun e => by rw [e] at hw2; omega
  have hs5c : s5 ≠ ctx.c_bo := fun e => by rw [e] at hw5; omega
  have hs1_sm : s1 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hs2_sm : s2 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  have hw3_eq3 : ctx.w3 = {s1, s2, s5} := by
    have hsm4 : ctx.small.card = 4 := by exact ctx.hsmall_card
    have hw3_3 : ctx.w3.card = 3 := by rw [ctx.hw3_eq_small_erase_w66 hw66, card_erase_of_mem hc_sm, hsm4]
    have hsub : ({s1, s2, s5} : Finset (Fin 6)) ⊆ ctx.w3 := insert_subset hs1 (insert_subset hs2 (singleton_subset_iff.mpr hs5))
    have hc3 : ({s1, s2, s5} : Finset (Fin 6)).card = 3 := by rw [card_insert_of_notMem (by simp [h12, h15]), card_pair h25]
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hv_w3_eq : ctx.S v ∩ ctx.w3 = {s1, s2} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]; rw [hw3_eq3]; simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxS, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd hxS hv5_notS
    · rintro (rfl | rfl); exact ⟨hv1, Or.inl rfl⟩; exact ⟨hv2, Or.inr (Or.inl rfl)⟩
  have hu_w3_eq : ctx.S u ∩ ctx.w3 = {s5} := by
    ext x; simp only [mem_inter, mem_singleton]; rw [hw3_eq3]; simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxS, rfl | rfl | rfl⟩; exact absurd hxS hu1_notS; exact absurd hxS hu2_notS; rfl
    · rintro rfl; exact ⟨hu5, Or.inr (Or.inr rfl)⟩
  have hvc_notF := ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt hv1) hv_notUc
  have hu1_notF := ctx.hnot_forbid_of_small_n7 hs1_sm (ctx.hneed_pos_of_mem_S_optN7 opt huc) hu_notU1
  let S' : Fin 13 → Finset (Fin 6) := fun x =>
    if x = v then insert ctx.c_bo ((ctx.S v).erase s1) else if x = u then insert s1 ((ctx.S u).erase ctx.c_bo) else ctx.S x
  have hS'_v : S' v = insert ctx.c_bo ((ctx.S v).erase s1) := if_pos rfl
  have hS'_u : S' u = insert s1 ((ctx.S u).erase ctx.c_bo) := by dsimp only [S']; rw [if_neg hvu.symm, if_pos rfl]
  have hS'_other : ∀ x, x ≠ v → x ≠ u → S' x = ctx.S x := fun x h1 h2 => by dsimp only [S']; rw [if_neg h1, if_neg h2]
  have hload_eq : ∀ y : Fin 6, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y => by
    by_cases hy1 : y = s1
    · rw [hy1]
      have heq : (Finset.univ.filter fun x : Fin 13 => s1 ∈ S' x) = insert u ((ctx.A s1).erase v) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, A]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hs1c, hvu]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u]
          · simp [hS'_other x h1 h2, h1, h2]
      have hnot : u ∉ (ctx.A s1).erase v := fun h => hu1_notS (mem_filter.mp (mem_erase.mp h).2).2
      rw [heq, card_insert_of_notMem hnot, card_erase_of_mem (show _ ∈ ctx.A _ from mem_filter.mpr ⟨mem_univ _, hv1⟩)]
      have hpos : 1 ≤ (ctx.A s1).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv1⟩⟩; change (ctx.A s1).card - 1 + 1 = (ctx.A s1).card; omega
    · by_cases hyc : y = ctx.c_bo
      · rw [hyc]
        have heq : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ S' x) = insert v ((ctx.A ctx.c_bo).erase u) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, A]
          by_cases h1 : x = v
          · rw [h1]; simp [hS'_v]
          · by_cases h2 : x = u
            · rw [h2]; simp [hS'_u, hs1c.symm, hvu.symm]
            · simp [hS'_other x h1 h2, h1, h2]
        have hnot : v ∉ (ctx.A ctx.c_bo).erase u := fun h => hvc_notS (mem_filter.mp (mem_erase.mp h).2).2
        rw [heq, card_insert_of_notMem hnot, card_erase_of_mem (show _ ∈ ctx.A _ from mem_filter.mpr ⟨mem_univ _, huc⟩)]
        have hpos : 1 ≤ (ctx.A ctx.c_bo).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, huc⟩⟩; change (ctx.A ctx.c_bo).card - 1 + 1 = (ctx.A ctx.c_bo).card; omega
      · congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
        by_cases h1 : x = v
        · rw [h1]; simp [hS'_v, hy1, hyc]
        · by_cases h2 : x = u
          · rw [h2]; simp [hS'_u, hy1, hyc]
          · simp [hS'_other x h1 h2]
  have hVC : ctx.ValidCapN7 S' := by
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun y => ?_, ?_⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hvc_notS (mem_of_mem_erase h)), card_erase_of_mem hv1, opt.hS_card v]
        have hpos := ctx.hneed_pos_of_mem_S_optN7 opt hv1; omega
      · by_cases h2 : x = u
        · rw [h2, hS'_u, card_insert_of_notMem (fun h => hu1_notS (mem_of_mem_erase h)), card_erase_of_mem huc, opt.hS_card u]
          have hpos := ctx.hneed_pos_of_mem_S_optN7 opt huc; omega
        · rw [hS'_other x h1 h2]; exact opt.hS_card x
    · rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hvc_notF, (opt.hS_disj v).mono_left (erase_subset _ _)⟩
      · by_cases h2 : x = u
        · rw [h2, hS'_u]; exact disjoint_insert_left.mpr ⟨hu1_notF, (opt.hS_disj u).mono_left (erase_subset _ _)⟩
        · rw [hS'_other x h1 h2]; exact opt.hS_disj x
    · rw [hload_eq y]; exact opt.hcap y
    · obtain ⟨s0, hs0w, hs0l⟩ := opt.hlast4; exact ⟨s0, hs0w, by rw [hload_eq s0]; exact hs0l⟩
  have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
    sum_congr rfl fun y _ => by rw [hload_eq y]; rfl
  have hsm_card_eq : ∀ x : Fin 13, (S' x ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
    by_cases h1 : x = v
    · rw [h1, hS'_v]
      have heq : insert ctx.c_bo ((ctx.S v).erase s1) ∩ ctx.small = insert ctx.c_bo ((ctx.S v ∩ ctx.small).erase s1) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hyS⟩, hysm⟩; exact Or.inl rfl; exact Or.inr ⟨hne, hyS, hysm⟩
        · rintro (rfl | ⟨hne, hyS, hysm⟩); exact ⟨Or.inl rfl, hc_sm⟩; exact ⟨Or.inr ⟨hne, hyS⟩, hysm⟩
      rw [heq, card_insert_of_notMem (fun h => hvc_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hv1, hs1_sm⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.small).card := card_pos.mpr ⟨s1, mem_inter.mpr ⟨hv1, hs1_sm⟩⟩; omega
    · by_cases h2 : x = u
      · rw [h2, hS'_u]
        have heq : insert s1 ((ctx.S u).erase ctx.c_bo) ∩ ctx.small = insert s1 ((ctx.S u ∩ ctx.small).erase ctx.c_bo) := by
          ext y; simp only [mem_inter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne, hyS⟩, hysm⟩; exact Or.inl rfl; exact Or.inr ⟨hne, hyS, hysm⟩
          · rintro (rfl | ⟨hne, hyS, hysm⟩); exact ⟨Or.inl rfl, hs1_sm⟩; exact ⟨Or.inr ⟨hne, hyS⟩, hysm⟩
        rw [heq, card_insert_of_notMem (fun h => hu1_notS (mem_inter.mp (mem_erase.mp h).2).1),
            card_erase_of_mem (mem_inter.mpr ⟨huc, hc_sm⟩)]
        have hpos : 1 ≤ (ctx.S u ∩ ctx.small).card := card_pos.mpr ⟨ctx.c_bo, mem_inter.mpr ⟨huc, hc_sm⟩⟩; omega
      · rw [hS'_other x h1 h2]
  have hbig_mem_eq : ∀ y ∈ ctx.big, ∀ x : Fin 13, y ∈ S' x ↔ y ∈ ctx.S x := fun y hy x => by
    have hy1 : y ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big hs1_sm (e ▸ hy)
    have hyc : y ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big hc_sm (e ▸ hy)
    by_cases h1 : x = v
    · rw [h1, hS'_v]; simp [hy1, hyc]
    · by_cases h2 : x = u
      · rw [h2, hS'_u]; simp [hy1, hyc]
      · rw [hS'_other x h1 h2]
  have hE4_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 :=
    sum_congr rfl fun y hy => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem_eq y hy x,
        disjoint_iff_inter_eq_empty, ← card_eq_zero, hsm_card_eq x]
  have hE5_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 :=
    sum_congr rfl fun y hy => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem_eq y hy x, hsm_card_eq x]
  have hv_sm2 : 2 ≤ (ctx.S v ∩ ctx.small).card := by
    have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hv1, hs1_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv2, hs2_sm⟩)))
    rw [card_pair h12] at hc; exact hc
  have hu_sm2 : 2 ≤ (ctx.S u ∩ ctx.small).card := by
    have hc := card_le_card (insert_subset (mem_inter.mpr ⟨huc, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu5, hs5_sm⟩)))
    rw [card_pair hs5c.symm] at hc; exact hc
  have hE6_eq : ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
      ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 :=
    sum_congr rfl fun y _ => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
      by_cases h1 : x = v
      · rw [h1]; simp [hvnb0, show ¬((ctx.S v ∩ ctx.small).card ≤ 1) by omega]
      · by_cases h2 : x = u
        · rw [h2]; simp [hunb0, show ¬((ctx.S u ∩ ctx.small).card ≤ 1) by omega]
        · simp [hS'_other x h1 h2]
  have hEw3_eq : ctx.Ew3val S' = ctx.Ew3val ctx.S := sum_congr rfl fun y _ => hload_eq y
  -- Compute S' x ∩ w3 for v and u!
  have hS'_v_w3 : S' v ∩ ctx.w3 = {s2} := by
    ext x; simp only [hS'_v, mem_inter, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨hne1, hxS⟩, hxw3⟩
      · exact absurd hxw3 (by rw [hw3_eq3]; simp [hs1c.symm, hs2c.symm, hs5c.symm])
      · have hm : x ∈ ({s1, s2} : Finset (Fin 6)) := hv_w3_eq ▸ mem_inter.mpr ⟨hxS, hxw3⟩
        rcases mem_insert.mp hm with rfl | h2; exact absurd rfl hne1; exact mem_singleton.mp h2
    · rintro rfl; exact ⟨Or.inr ⟨h12.symm, hv2⟩, hs2⟩
  have hS'_u_w3 : S' u ∩ ctx.w3 = {s1, s5} := by
    ext x; simp only [hS'_u, mem_inter, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hxS⟩, hxw3⟩
      · exact Or.inl rfl
      · have hm : x ∈ ({s5} : Finset (Fin 6)) := hu_w3_eq ▸ mem_inter.mpr ⟨hxS, hxw3⟩
        exact Or.inr (mem_singleton.mp hm)
    · rintro (rfl | rfl); exact ⟨Or.inl rfl, hs1⟩; exact ⟨Or.inr ⟨hs5c, hu5⟩, hs5⟩
  have hE7_le := opt.hminE7 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq hEw3_eq
  let W0 (y : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)
  let W1 (y : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)
  have hW1_s1 : W1 s1 = W0 s1 := by
    ext x; simp only [W1, W0, mem_filter, mem_univ, true_and]
    by_cases h1 : x = v
    · rw [h1]; rw [hS'_v_w3, hS'_v, hv_w3_eq, card_pair h12]; simp [hvnb0, hs1c]
    · by_cases h2 : x = u
      · rw [h2]; rw [hS'_u_w3, hS'_u, card_pair h15]; simp [hunb0, hu1_notS]
      · rw [hS'_other x h1 h2]
  have hW1_s2 : (W1 s2).card = ctx.w3LowCnt s2 + 1 := by
    have heq : W1 s2 = insert v (W0 s2) := by
      ext x; simp only [W1, W0, mem_filter, mem_univ, true_and, mem_insert]
      by_cases h1 : x = v
      · rw [h1]; rw [hS'_v_w3, hS'_v, hv_w3_eq, card_pair h12, card_singleton]; simp [hvnb0, h12.symm, hv2]
      · by_cases h2 : x = u
        · rw [h2, hS'_u]; simp [h12.symm, hu2_notS, hvu.symm]
        · rw [hS'_other x h1 h2]; simp [h1]
    have hnot : v ∉ W0 s2 := fun h => by
      have := (mem_filter.mp h).2.2; rw [hv_w3_eq, card_pair h12] at this; rcases this with hb | hle; exact hvnb0 hb; omega
    rw [heq, card_insert_of_notMem hnot]; rfl
  have hW1_s5 : (W1 s5).card = ctx.w3LowCnt s5 - 1 := by
    have heq : W1 s5 = (W0 s5).erase u := by
      ext x; simp only [W1, W0, mem_filter, mem_univ, true_and, mem_erase]
      by_cases h1 : x = v
      · rw [h1, hS'_v]; simp [h15.symm, hs5c, hv5_notS]
      · by_cases h2 : x = u
        · rw [h2]; rw [hS'_u_w3, hS'_u, card_pair h15]; simp [hunb0]
        · rw [hS'_other x h1 h2]; simp [h2]
    have hmem : u ∈ W0 s5 := mem_filter.mpr ⟨mem_univ _, hu5, Or.inr (by rw [hu_w3_eq, card_singleton])⟩
    rw [heq, card_erase_of_mem hmem]; rfl
  have hW5_pos : 1 ≤ ctx.w3LowCnt s5 := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu5, Or.inr (by rw [hu_w3_eq, card_singleton])⟩⟩
  have hE7_val1 : ∑ y ∈ ctx.w3, (W1 y).card ^ 2 = ctx.w3LowCnt s1 ^ 2 + (ctx.w3LowCnt s2 + 1) ^ 2 + (ctx.w3LowCnt s5 - 1) ^ 2 := by
    rw [hw3_eq3, sum_insert (by simp [h12, h15]), sum_pair h25, hW1_s1, hW1_s2, hW1_s5]; change ctx.w3LowCnt s1 ^ 2 + ((ctx.w3LowCnt s2 + 1) ^ 2 + (ctx.w3LowCnt s5 - 1) ^ 2) = _; omega
  have hE7_val0 : ∑ y ∈ ctx.w3, (W0 y).card ^ 2 = ctx.w3LowCnt s1 ^ 2 + ctx.w3LowCnt s2 ^ 2 + ctx.w3LowCnt s5 ^ 2 := by
    rw [hw3_eq3, sum_insert (by simp [h12, h15]), sum_pair h25]; change ctx.w3LowCnt s1 ^ 2 + (ctx.w3LowCnt s2 ^ 2 + ctx.w3LowCnt s5 ^ 2) = _; omega
  rcases hdrop with h7drop | ⟨h7eq, hov12_ge2, hov15_emp⟩
  · change ∑ y ∈ ctx.w3, (W0 y).card ^ 2 ≤ ∑ y ∈ ctx.w3, (W1 y).card ^ 2 at hE7_le
    rw [hE7_val0, hE7_val1] at hE7_le
    have haux : ∀ a b : ℕ, 1 ≤ b → a + 2 ≤ b → (a + 1) ^ 2 + (b - 1) ^ 2 < a ^ 2 + b ^ 2 := fun a b hb hab => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hsub1 : a + 2 + k - 1 = a + 1 + k := by omega
      rw [hsub1]; ring_nf; omega
    have := haux (ctx.w3LowCnt s2) (ctx.w3LowCnt s5) hW5_pos h7drop; omega
  · have hE7_eq : ∑ y ∈ ctx.w3, (W1 y).card ^ 2 = ∑ y ∈ ctx.w3, (W0 y).card ^ 2 := by
      rw [hE7_val1, hE7_val0, ← h7eq, Nat.add_sub_cancel]; omega
    have hE8_le := opt.hminE8 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq hEw3_eq hE7_eq
    let ov0 (a b : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x : Fin 13 => a ∈ ctx.S x ∧ b ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0
    let ov1 (a b : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x : Fin 13 => a ∈ S' x ∧ b ∈ S' x ∧ x ∉ ctx.bstarNoS0
    have hov_sym : ∀ a b : Fin 6, ov0 a b = ov0 b a ∧ ov1 a b = ov1 b a := fun a b =>
      ⟨by ext x; simp only [ov0, mem_filter]; exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h2, h1, h3⟩, fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h2, h1, h3⟩⟩, by ext x; simp only [ov1, mem_filter]; exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h2, h1, h3⟩, fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h2, h1, h3⟩⟩⟩
    have hov12 : (ov1 s1 s2).card = (ov0 s1 s2).card - 1 := by
      have heq : ov1 s1 s2 = (ov0 s1 s2).erase v := by
        ext x; simp only [ov1, ov0, mem_filter, mem_univ, true_and, mem_erase]
        by_cases h1 : x = v
        · rw [h1, hS'_v]; simp [hs1c]
        · by_cases h2 : x = u
          · rw [h2, hS'_u]; simp [hu2_notS, h12.symm]
          · rw [hS'_other x h1 h2]; simp [h1]
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hv1, hv2, hvnb0⟩)]
    have hov15_1 : (ov1 s1 s5).card = 1 := by
      have heq : ov1 s1 s5 = {u} := by
        ext x; simp only [ov1, mem_filter, mem_univ, true_and, mem_singleton]
        by_cases h1 : x = v
        · rw [h1, hS'_v]; simp [hs1c, hvu]
        · by_cases h2 : x = u
          · rw [h2, hS'_u]; simp [hs5c, hu5, hunb0]
          · rw [hS'_other x h1 h2]
            refine ⟨fun h => absurd (hov15_emp ▸ (show x ∈ ov0 s1 s5 from mem_filter.mpr ⟨mem_univ _, h⟩)) (notMem_empty x), fun h => absurd h h2⟩
      rw [heq, card_singleton]
    have hov15_0 : (ov0 s1 s5).card = 0 := by dsimp only [ov0]; rw [hov15_emp, card_empty]
    have hov25 : ov1 s2 s5 = ov0 s2 s5 := by
      ext x; simp only [ov1, ov0, mem_filter, mem_univ, true_and]
      by_cases h1 : x = v
      · rw [h1, hS'_v]; simp [hs5c, hv5_notS]
      · by_cases h2 : x = u
        · rw [h2, hS'_u]; simp [h12.symm, hu2_notS]
        · rw [hS'_other x h1 h2]
    have hE8_0 : ctx.E8val ctx.S = 2 * ((ov0 s1 s2).card ^ 2 + (ov0 s1 s5).card ^ 2 + (ov0 s2 s5).card ^ 2) := by
      dsimp only [E8val]
      rw [hw3_eq3, sum_insert (by simp [h12, h15]), sum_pair h25]
      have he1 : ({s1, s2, s5} : Finset (Fin 6)).erase s1 = {s2, s5} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hn, h⟩ => h.resolve_left hn, fun h => ⟨by rcases h with rfl | rfl <;> [exact h12.symm; exact h15.symm], Or.inr h⟩⟩
      have he2 : ({s1, s2, s5} : Finset (Fin 6)).erase s2 = {s1, s5} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hn, h⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hn; exact Or.inr rfl,
          fun h => ⟨by rcases h with rfl | rfl <;> [exact h12; exact h25.symm], by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩⟩
      have he5 : ({s1, s2, s5} : Finset (Fin 6)).erase s5 = {s1, s2} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hn, h⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hn,
          fun h => ⟨by rcases h with rfl | rfl <;> [exact h15; exact h25], by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩⟩
      rw [he1, he2, he5, sum_pair h25, sum_pair h15, sum_pair h12]
      change ((ov0 s1 s2).card ^ 2 + (ov0 s1 s5).card ^ 2) + (((ov0 s2 s1).card ^ 2 + (ov0 s2 s5).card ^ 2) + ((ov0 s5 s1).card ^ 2 + (ov0 s5 s2).card ^ 2)) = _
      rw [(hov_sym s2 s1).1, (hov_sym s5 s1).1, (hov_sym s5 s2).1]; omega
    have hE8_1 : ctx.E8val S' = 2 * ((ov1 s1 s2).card ^ 2 + (ov1 s1 s5).card ^ 2 + (ov1 s2 s5).card ^ 2) := by
      dsimp only [E8val]
      rw [hw3_eq3, sum_insert (by simp [h12, h15]), sum_pair h25]
      have he1 : ({s1, s2, s5} : Finset (Fin 6)).erase s1 = {s2, s5} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hn, h⟩ => h.resolve_left hn, fun h => ⟨by rcases h with rfl | rfl <;> [exact h12.symm; exact h15.symm], Or.inr h⟩⟩
      have he2 : ({s1, s2, s5} : Finset (Fin 6)).erase s2 = {s1, s5} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hn, h⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hn; exact Or.inr rfl,
          fun h => ⟨by rcases h with rfl | rfl <;> [exact h12; exact h25.symm], by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩⟩
      have he5 : ({s1, s2, s5} : Finset (Fin 6)).erase s5 = {s1, s2} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hn, h⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hn,
          fun h => ⟨by rcases h with rfl | rfl <;> [exact h15; exact h25], by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩⟩
      rw [he1, he2, he5, sum_pair h25, sum_pair h15, sum_pair h12]
      change ((ov1 s1 s2).card ^ 2 + (ov1 s1 s5).card ^ 2) + (((ov1 s2 s1).card ^ 2 + (ov1 s2 s5).card ^ 2) + ((ov1 s5 s1).card ^ 2 + (ov1 s5 s2).card ^ 2)) = _
      rw [(hov_sym s2 s1).2, (hov_sym s5 s1).2, (hov_sym s5 s2).2]; omega
    rw [hE8_0, hE8_1, hov12, hov15_1, hov15_0, hov25] at hE8_le
    have haux : ∀ a : ℕ, 2 ≤ a → (a - 1) ^ 2 + 1 ^ 2 < a ^ 2 + 0 ^ 2 := fun a ha => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
      have hsub1 : 2 + k - 1 = k + 1 := by omega
      rw [hsub1]; ring_nf; omega
    have := haux (ov0 s1 s2).card hov12_ge2; omega


set_option maxHeartbeats 800000 in
/-- 2-step path `(v: s1 → c_bo, w: c_bo → s5)` in `W66`: `load s1 = 5, load c_bo = 4, load s5 = 4`,
    `v` is `smLow ∧ w3Low`, `w ∈ (A c_bo \ b0) \ A s5` has `w ∉ U s5` and `(S w ∩ w3).card = 1`,
    and `smLowCnt c_bo + 1 ≤ smLowCnt s1`. Preserves `E1, E4, E5, Ew3`; drops `E6` or `E7`! -/
lemma path2_w3_cbo_E7_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    {s1 s5 : Fin 6} (hs1 : s1 ∈ ctx.w3) (hs5 : s5 ∈ ctx.w3) (h15 : s1 ≠ s5)
    (hl1 : ctx.load s1 = 5) (hl5 : ctx.load s5 = 4)
    {v w : Fin 13} (hv1 : s1 ∈ ctx.S v) (hvc_notS : ctx.c_bo ∉ ctx.S v) (hv_notUc : v ∉ ctx.U ctx.c_bo)
    (hv_smlow : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)
    (hv_w3low : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1)
    (hwnb0 : w ∉ ctx.bstarNoS0) (hwc : ctx.c_bo ∈ ctx.S w) (hw5_notS : s5 ∉ ctx.S w) (hw_notU5 : w ∉ ctx.U s5)
    (hw_w3_1 : (ctx.S w ∩ ctx.w3).card = 1)
    (hdrop6 : ctx.smLowCnt ctx.c_bo + 1 ≤ ctx.smLowCnt s1) : False := by
  have hvw : v ≠ w := fun e => hvc_notS (e ▸ hwc)
  have hw1 : ctx.w s1 = 3 := (mem_filter.mp hs1).2
  have hw5 : ctx.w s5 = 3 := (mem_filter.mp hs5).2
  have hs1c : s1 ≠ ctx.c_bo := fun e => by rw [e] at hw1; omega
  have hs5c : s5 ≠ ctx.c_bo := fun e => by rw [e] at hw5; omega
  have hs1_sm : s1 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  obtain ⟨s', hs'⟩ := card_pos.mp (by omega : 0 < (ctx.S w ∩ ctx.w3).card)
  have hws' := (mem_inter.mp hs').1; have hs'w3 := (mem_inter.mp hs').2
  have hs'c : s' ≠ ctx.c_bo := fun e => by have := (mem_filter.mp hs'w3).2; rw [e] at this; omega
  have hs'5 : s' ≠ s5 := fun e => hw5_notS (e ▸ hws')
  have hw_sm2 : 2 ≤ (ctx.S w ∩ ctx.small).card := by
    have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hwc, hc_sm⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hws', by rw [hsmall_iff]; have := (mem_filter.mp hs'w3).2; omega⟩)))
    rw [card_pair hs'c.symm] at hc; exact hc
  have hvc_notF := ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt hv1) hv_notUc
  have hw5_notF := ctx.hnot_forbid_of_small_n7 hs5_sm (ctx.hneed_pos_of_mem_S_optN7 opt hwc) hw_notU5
  let S' : Fin 13 → Finset (Fin 6) := fun x =>
    if x = v then insert ctx.c_bo ((ctx.S v).erase s1) else if x = w then insert s5 ((ctx.S w).erase ctx.c_bo) else ctx.S x
  have hS'_v : S' v = insert ctx.c_bo ((ctx.S v).erase s1) := if_pos rfl
  have hS'_w : S' w = insert s5 ((ctx.S w).erase ctx.c_bo) := by dsimp only [S']; rw [if_neg hvw.symm, if_pos rfl]
  have hS'_other : ∀ x, x ≠ v → x ≠ w → S' x = ctx.S x := fun x h1 h2 => by dsimp only [S']; rw [if_neg h1, if_neg h2]
  have hload_s1 : (Finset.univ.filter fun x : Fin 13 => s1 ∈ S' x).card = 4 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s1 ∈ S' x) = (ctx.A s1).erase v := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, A]
      by_cases h1 : x = v
      · rw [h1, hS'_v]; simp [hs1c]
      · by_cases h2 : x = w
        · rw [h2, hS'_w]; simp [h15, hs1c, hvw.symm]
        · rw [hS'_other x h1 h2]; simp [h1]
    rw [heq, card_erase_of_mem (show _ ∈ ctx.A _ from mem_filter.mpr ⟨mem_univ _, hv1⟩)]; change ctx.load s1 - 1 = 4; omega
  have hload_s5 : (Finset.univ.filter fun x : Fin 13 => s5 ∈ S' x).card = 5 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s5 ∈ S' x) = insert w (ctx.A s5) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, A]
      by_cases h1 : x = v
      · rw [h1, hS'_v]; simp [hs5c, h15.symm, hvw]
      · by_cases h2 : x = w
        · rw [h2, hS'_w]; simp
        · rw [hS'_other x h1 h2]; simp [h2]
    rw [heq, card_insert_of_notMem (show w ∉ ctx.A s5 from fun h => hw5_notS (mem_filter.mp h).2)]; change ctx.load s5 + 1 = 5; omega
  have hload_c : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ S' x).card = ctx.load ctx.c_bo := by
    have heq : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ S' x) = insert v ((ctx.A ctx.c_bo).erase w) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, A]
      by_cases h1 : x = v
      · rw [h1, hS'_v]; simp
      · by_cases h2 : x = w
        · rw [h2, hS'_w]; simp [hs5c.symm, hvw.symm]
        · rw [hS'_other x h1 h2]; simp [h1, h2]
    have hnot : v ∉ (ctx.A ctx.c_bo).erase w := fun h => hvc_notS (mem_filter.mp (mem_erase.mp h).2).2
    rw [heq, card_insert_of_notMem hnot, card_erase_of_mem (show _ ∈ ctx.A _ from mem_filter.mpr ⟨mem_univ _, hwc⟩)]
    have hpos : 1 ≤ (ctx.A ctx.c_bo).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hwc⟩⟩; change (ctx.A ctx.c_bo).card - 1 + 1 = (ctx.A ctx.c_bo).card; omega
  have hload_other : ∀ y : Fin 6, y ≠ s1 → y ≠ s5 → y ≠ ctx.c_bo →
      (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y h1 h5 hc => by
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    by_cases hvx : x = v
    · rw [hvx, hS'_v]; simp [h1, hc]
    · by_cases hwx : x = w
      · rw [hwx, hS'_w]; simp [h5, hc]
      · rw [hS'_other x hvx hwx]
  have hVC : ctx.ValidCapN7 S' := by
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun y => ?_, ?_⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hvc_notS (mem_of_mem_erase h)), card_erase_of_mem hv1, opt.hS_card v]
        have hpos := ctx.hneed_pos_of_mem_S_optN7 opt hv1; omega
      · by_cases h2 : x = w
        · rw [h2, hS'_w, card_insert_of_notMem (fun h => hw5_notS (mem_of_mem_erase h)), card_erase_of_mem hwc, opt.hS_card w]
          have hpos := ctx.hneed_pos_of_mem_S_optN7 opt hwc; omega
        · rw [hS'_other x h1 h2]; exact opt.hS_card x
    · rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hvc_notF, (opt.hS_disj v).mono_left (erase_subset _ _)⟩
      · by_cases h2 : x = w
        · rw [h2, hS'_w]; exact disjoint_insert_left.mpr ⟨hw5_notF, (opt.hS_disj w).mono_left (erase_subset _ _)⟩
        · rw [hS'_other x h1 h2]; exact opt.hS_disj x
    · by_cases hy1 : y = s1
      · rw [hy1, hload_s1, if_neg (by omega), if_neg (by omega)]; omega
      · by_cases hy5 : y = s5
        · rw [hy5, hload_s5, if_neg (by omega), if_neg (by omega)]; omega
        · by_cases hyc : y = ctx.c_bo
          · rw [hyc, hload_c]; exact opt.hcap ctx.c_bo
          · rw [hload_other y hy1 hy5 hyc]; exact opt.hcap y
    · exact ⟨s1, hw1, by rw [hload_s1]⟩
  have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 := by
    have hsp1 := sum_sdiff (subset_univ ({s1, s5} : Finset (Fin 6))) (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2)
    have hsp0 := sum_sdiff (subset_univ ({s1, s5} : Finset (Fin 6))) (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2)
    have hrest : ∑ y ∈ Finset.univ \ ({s1, s5} : Finset (Fin 6)), ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
        ∑ y ∈ Finset.univ \ ({s1, s5} : Finset (Fin 6)), ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        have hy1 : y ≠ s1 := fun e => hyn (e ▸ mem_insert_self _ _)
        have hy5 : y ≠ s5 := fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hyc : y = ctx.c_bo
        · rw [hyc, hload_c]; rfl
        · rw [hload_other y hy1 hy5 hyc]; rfl
    rw [sum_pair h15, hload_s1, hload_s5, hw1, hw5] at hsp1
    rw [sum_pair h15] at hsp0
    change _ + ((ctx.load s1 + ctx.w s1) ^ 2 + (ctx.load s5 + ctx.w s5) ^ 2) = _ at hsp0
    rw [hl1, hl5, hw1, hw5] at hsp0; omega
  have hsm_card_eq : ∀ x : Fin 13, (S' x ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
    by_cases h1 : x = v
    · rw [h1, hS'_v]
      have heq : insert ctx.c_bo ((ctx.S v).erase s1) ∩ ctx.small = insert ctx.c_bo ((ctx.S v ∩ ctx.small).erase s1) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hyS⟩, hysm⟩; exact Or.inl rfl; exact Or.inr ⟨hne, hyS, hysm⟩
        · rintro (rfl | ⟨hne, hyS, hysm⟩); exact ⟨Or.inl rfl, hc_sm⟩; exact ⟨Or.inr ⟨hne, hyS⟩, hysm⟩
      rw [heq, card_insert_of_notMem (fun h => hvc_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hv1, hs1_sm⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.small).card := card_pos.mpr ⟨s1, mem_inter.mpr ⟨hv1, hs1_sm⟩⟩; omega
    · by_cases h2 : x = w
      · rw [h2, hS'_w]
        have heq : insert s5 ((ctx.S w).erase ctx.c_bo) ∩ ctx.small = insert s5 ((ctx.S w ∩ ctx.small).erase ctx.c_bo) := by
          ext y; simp only [mem_inter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne, hyS⟩, hysm⟩; exact Or.inl rfl; exact Or.inr ⟨hne, hyS, hysm⟩
          · rintro (rfl | ⟨hne, hyS, hysm⟩); exact ⟨Or.inl rfl, hs5_sm⟩; exact ⟨Or.inr ⟨hne, hyS⟩, hysm⟩
        rw [heq, card_insert_of_notMem (fun h => hw5_notS (mem_inter.mp (mem_erase.mp h).2).1),
            card_erase_of_mem (mem_inter.mpr ⟨hwc, hc_sm⟩)]
        have hpos : 1 ≤ (ctx.S w ∩ ctx.small).card := card_pos.mpr ⟨ctx.c_bo, mem_inter.mpr ⟨hwc, hc_sm⟩⟩; omega
      · rw [hS'_other x h1 h2]
  have hbig_mem_eq : ∀ y ∈ ctx.big, ∀ x : Fin 13, y ∈ S' x ↔ y ∈ ctx.S x := fun y hy x => by
    have hy1 : y ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big hs1_sm (e ▸ hy)
    have hy5 : y ≠ s5 := fun e => disjoint_left.mp ctx.hdisj_sm_big hs5_sm (e ▸ hy)
    have hyc : y ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big hc_sm (e ▸ hy)
    by_cases h1 : x = v
    · rw [h1, hS'_v]; simp [hy1, hyc]
    · by_cases h2 : x = w
      · rw [h2, hS'_w]; simp [hy5, hyc]
      · rw [hS'_other x h1 h2]
  have hE4_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 :=
    sum_congr rfl fun y hy => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem_eq y hy x,
        disjoint_iff_inter_eq_empty, ← card_eq_zero, hsm_card_eq x]
  have hE5_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 :=
    sum_congr rfl fun y hy => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem_eq y hy x, hsm_card_eq x]
  have hE6_le := opt.hminE6 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq
  let L0 (y : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)
  let L1 (y : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)
  have hL1_s1 : (L1 s1).card = ctx.smLowCnt s1 - 1 := by
    have heq : L1 s1 = (L0 s1).erase v := by
      ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_erase, hsm_card_eq x]
      by_cases h1 : x = v
      · rw [h1, hS'_v]; simp [hs1c]
      · by_cases h2 : x = w
        · rw [h2]; simp [hwnb0, show ¬((ctx.S w ∩ ctx.small).card ≤ 1) by omega]
        · rw [hS'_other x h1 h2]; simp [h1]
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hv1, hv_smlow⟩)]; rfl
  have hL1_c : (L1 ctx.c_bo).card = ctx.smLowCnt ctx.c_bo + 1 := by
    have heq : L1 ctx.c_bo = insert v (L0 ctx.c_bo) := by
      ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, mem_insert, hsm_card_eq x]
      by_cases h1 : x = v
      · rw [h1, hS'_v]; simp [hv_smlow]
      · by_cases h2 : x = w
        · rw [h2]; simp [hwnb0, show ¬((ctx.S w ∩ ctx.small).card ≤ 1) by omega, hvw.symm]
        · rw [hS'_other x h1 h2]; simp [h1]
    rw [heq, card_insert_of_notMem (show v ∉ L0 ctx.c_bo from fun h => hvc_notS (mem_filter.mp h).2.1)]; rfl
  have hsub2 : ({s1, ctx.c_bo} : Finset (Fin 6)) ⊆ ctx.small := insert_subset hs1_sm (singleton_subset_iff.mpr hc_sm)
  have hsp1 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L1 y).card ^ 2)
  have hsp0 := sum_sdiff hsub2 (f := fun y : Fin 6 => (L0 y).card ^ 2)
  have hrest : ∑ y ∈ ctx.small \ ({s1, ctx.c_bo} : Finset (Fin 6)), (L1 y).card ^ 2 =
      ∑ y ∈ ctx.small \ ({s1, ctx.c_bo} : Finset (Fin 6)), (L0 y).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hyn := (mem_sdiff.mp hy).2
      have hy1 : y ≠ s1 := fun e => hyn (e ▸ mem_insert_self _ _)
      have hyc : y ≠ ctx.c_bo := fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _))
      congr 2; ext x; simp only [L1, L0, mem_filter, mem_univ, true_and, hsm_card_eq x]
      by_cases h1 : x = v
      · rw [h1, hS'_v]; simp [hy1, hyc]
      · by_cases h2 : x = w
        · rw [h2]; simp [hwnb0, show ¬((ctx.S w ∩ ctx.small).card ≤ 1) by omega]
        · rw [hS'_other x h1 h2]
  rw [sum_pair hs1c, hL1_s1, hL1_c] at hsp1; rw [sum_pair hs1c] at hsp0
  change _ + (ctx.smLowCnt s1 ^ 2 + ctx.smLowCnt ctx.c_bo ^ 2) = _ at hsp0
  by_cases h2 : ctx.smLowCnt ctx.c_bo + 2 ≤ ctx.smLowCnt s1
  · change ∑ y ∈ ctx.small, (L0 y).card ^ 2 ≤ ∑ y ∈ ctx.small, (L1 y).card ^ 2 at hE6_le
    have haux : ∀ a b : ℕ, a + 2 ≤ b → (b - 1) ^ 2 + (a + 1) ^ 2 < b ^ 2 + a ^ 2 := fun a b hab => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hsub1 : a + 2 + k - 1 = a + 1 + k := by omega
      rw [hsub1]; ring_nf; omega
    have := haux (ctx.smLowCnt ctx.c_bo) (ctx.smLowCnt s1) h2; omega
  have heq_sm : ctx.smLowCnt s1 = ctx.smLowCnt ctx.c_bo + 1 := by omega
  have hE6_eq : ∑ y ∈ ctx.small, (L1 y).card ^ 2 = ∑ y ∈ ctx.small, (L0 y).card ^ 2 := by
    rw [heq_sm] at hsp1 hsp0; simp only [Nat.add_sub_cancel] at hsp1; omega
  have hEw3_eq : ctx.Ew3val S' = ctx.Ew3val ctx.S := by
    dsimp only [Ew3val]
    have hsub : ({s1, s5} : Finset (Fin 6)) ⊆ ctx.w3 := insert_subset hs1 (singleton_subset_iff.mpr hs5)
    have hp1 := sum_sdiff hsub (f := fun y : Fin 6 => (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card)
    have hp0 := sum_sdiff hsub (f := fun y : Fin 6 => (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card)
    have hrt : ∑ y ∈ ctx.w3 \ ({s1, s5} : Finset (Fin 6)), (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card =
        ∑ y ∈ ctx.w3 \ ({s1, s5} : Finset (Fin 6)), (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        have hy1 : y ≠ s1 := fun e => hyn (e ▸ mem_insert_self _ _)
        have hy5 : y ≠ s5 := fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _))
        have hyc : y ≠ ctx.c_bo := fun e => by have := (mem_filter.mp (mem_sdiff.mp hy).1).2; rw [e] at this; omega
        exact hload_other y hy1 hy5 hyc
    rw [sum_pair h15, hload_s1, hload_s5] at hp1; rw [sum_pair h15] at hp0
    change _ + (ctx.load s1 + ctx.load s5) = _ at hp0; omega
  have hE7_le := opt.hminE7 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq hEw3_eq
  let W0 (y : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)
  let W1 (y : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)
  have hS'_w_w3_ge2 : 2 ≤ (S' w ∩ ctx.w3).card := by
    have hsub : ({s5, s'} : Finset (Fin 6)) ⊆ S' w ∩ ctx.w3 :=
      insert_subset (mem_inter.mpr ⟨by rw [hS'_w]; exact mem_insert_self _ _, hs5⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hS'_w]; exact mem_insert_of_mem (mem_erase.mpr ⟨hs'c, hws'⟩), hs'w3⟩))
    have hc := card_le_card hsub; rw [card_pair hs'5.symm] at hc; exact hc
  -- Every y ∈ w3 has (W1 y).card ≤ (W0 y).card, and STRICT for y = s1 (v leaves!)!
  have hW_le : ∀ y ∈ ctx.w3, (W1 y).card ≤ (W0 y).card := fun y hy => by
    have hyc : y ≠ ctx.c_bo := fun e => by have := (mem_filter.mp hy).2; rw [e] at this; omega
    refine card_le_card fun x hx => ?_
    simp only [W1, W0, mem_filter, mem_univ, true_and] at hx ⊢
    by_cases h1 : x = v
    · subst x; rw [hS'_v] at hx
      have hvSy : y ∈ ctx.S v := (mem_erase.mp ((mem_insert.mp hx.1).resolve_left hyc)).2
      exact ⟨hvSy, hv_w3low⟩
    · by_cases h2 : x = w
      · rw [h2] at hx; rcases hx.2 with hb0 | hle; exact absurd hb0 hwnb0; omega
      · rw [hS'_other x h1 h2] at hx; exact hx
  have hW_s1_lt : (W1 s1).card < (W0 s1).card := by
    have hsub : W1 s1 ⊆ (W0 s1).erase v := fun x hx => by
      simp only [W1, W0, mem_filter, mem_univ, true_and, mem_erase] at hx ⊢
      by_cases h1 : x = v
      · rw [h1, hS'_v] at hx; simp [hs1c] at hx
      · by_cases h2 : x = w
        · rw [h2] at hx; rcases hx.2 with hb0 | hle; exact absurd hb0 hwnb0; omega
        · rw [hS'_other x h1 h2] at hx; exact ⟨h1, hx⟩
    have hmem : v ∈ W0 s1 := mem_filter.mpr ⟨mem_univ _, hv1, hv_w3low⟩
    have hc := card_le_card hsub; rw [card_erase_of_mem hmem] at hc
    have hpos := card_pos.mpr ⟨v, hmem⟩; omega
  have hlt_sum : ∑ y ∈ ctx.w3, (W1 y).card ^ 2 < ∑ y ∈ ctx.w3, (W0 y).card ^ 2 :=
    sum_lt_sum (fun y hy => Nat.pow_le_pow_left (hW_le y hy) 2)
      ⟨s1, hs1, Nat.pow_lt_pow_left hW_s1_lt (by decide)⟩
  change ∑ y ∈ ctx.w3, (W0 y).card ^ 2 ≤ ∑ y ∈ ctx.w3, (W1 y).card ^ 2 at hE7_le; omega


private lemma hd3_s0_le2_of_b0_need_pos (ctx : H4Ctx)
    {v : Fin 13} (hvb0 : v ∈ ctx.bstarNoS0) (hpos : 1 ≤ ctx.need v) :
    ctx.d3 ctx.s0 ≤ 2 := by
  by_contra h; push Not at h
  have h3 : ctx.d3 ctx.s0 = 3 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
  have := ctx.hneed0_of_d3s0_3 h3 v (mem_erase.mp hvb0).2; omega


private lemma hsum_load_w66_eq (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4) :
    ctx.load (ctx.ord 0) + ctx.load (ctx.ord 1) + ctx.load ctx.c_bo +
      ctx.load (ctx.ord 3) + ctx.load (ctx.ord 4) + ctx.load (ctx.ord 5) + ctx.k_bo =
      19 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) := by
  obtain ⟨_, _, hord2_eq, _, _, hbg_eq, _, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  have htot := (ctx.hsum_load_optN7 opt hn7).1
  have h1 := sum_union ctx.hdisj_sm_big (f := ctx.load)
  have hu : ctx.small ∪ ctx.big = Finset.univ := by
    ext x; simp only [mem_union, mem_univ, iff_true]; exact ctx.hsmall_or_big x
  rw [hu, hbg_eq, hsm_eq, sum_pair (ctx.ord.injective.ne (by decide)),
      sum_insert (by rw [← hord2_eq]; simp [ctx.ord.injective.eq_iff]),
      sum_insert (by simp [ctx.ord.injective.eq_iff]),
      sum_pair (ctx.ord.injective.ne (by decide))] at h1
  omega


/-- Exact incidence count for `D1_w3` when `A s3 ∩ A s4 ⊆ b0` and `A s3 ∩ A s5 ⊆ b0`. -/
private lemma hD1_w3_eq_idx3 (ctx : H4Ctx) (hn7 : ctx.n3 = 7) (hw66 : ctx.w ctx.c_bo = 4)
    (h34 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 4) ⊆ ctx.bstarNoS0)
    (h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0) :
    let s3 := ctx.ord 3; let s4 := ctx.ord 4; let s5 := ctx.ord 5
    let D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
    let M45 := (ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0
    D1.card + 2 * M45.card +
      (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
      ctx.load s3 + ctx.load s4 + ctx.load s5 := by
  intro s3 s4 s5 D1 M45
  obtain ⟨_, _, _, _, _, _, hw3_eq, _⟩ := ctx.hw66_ord_profile hn7 hw66
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  let nb0 : Finset (Fin 13) := Finset.univ \ ctx.bstarNoS0
  have hs3_w3 : s3 ∈ ctx.w3 := by rw [hw3_eq]; simp [s3]
  have hs4_w3 : s4 ∈ ctx.w3 := by rw [hw3_eq]; simp [s4]
  have hs5_w3 : s5 ∈ ctx.w3 := by rw [hw3_eq]; simp [s5]
  have hsum_nb0 : ∑ u ∈ nb0, (ctx.S u ∩ ctx.w3).card =
      (ctx.A s3 \ ctx.bstarNoS0).card + (ctx.A s4 \ ctx.bstarNoS0).card + (ctx.A s5 \ ctx.bstarNoS0).card := by
    calc ∑ u ∈ nb0, (ctx.S u ∩ ctx.w3).card
        = ∑ u ∈ nb0, ∑ c ∈ ctx.w3, if c ∈ ctx.S u then 1 else 0 := sum_congr rfl fun u _ => by
            rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
      _ = ∑ c ∈ ctx.w3, ∑ u ∈ nb0, if c ∈ ctx.S u then 1 else 0 := sum_comm
      _ = ∑ c ∈ ctx.w3, (ctx.A c \ ctx.bstarNoS0).card := sum_congr rfl fun c _ => by
            rw [← card_filter]; congr 1; ext u; simp [nb0, A, mem_filter, mem_sdiff, and_comm]
      _ = _ := by
            rw [hw3_eq, sum_insert (by simp [ctx.ord.injective.eq_iff]), sum_pair (ctx.ord.injective.ne (by decide))]; ring
  have hpt : ∀ u ∈ nb0, (ctx.S u ∩ ctx.w3).card =
      (if u ∈ D1 then 1 else 0) + 2 * (if u ∈ M45 then 1 else 0) := fun u hu => by
    have hunb0 : u ∉ ctx.bstarNoS0 := (mem_sdiff.mp hu).2
    have hcard_le2 : (ctx.S u ∩ ctx.w3).card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hsub : ctx.S u ∩ ctx.w3 ⊆ ctx.w3 := inter_subset_right
      have hw3c : ctx.w3.card = 3 := by rw [hw3_eq, card_insert_of_notMem (by simp [ctx.ord.injective.eq_iff]), card_pair (ctx.ord.injective.ne (by decide))]
      have heq : ctx.S u ∩ ctx.w3 = ctx.w3 := eq_of_subset_of_card_le hsub (by omega)
      have h3 : s3 ∈ ctx.S u := (mem_inter.mp (heq.symm ▸ hs3_w3)).1
      have h4 : s4 ∈ ctx.S u := (mem_inter.mp (heq.symm ▸ hs4_w3)).1
      exact hunb0 (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, mem_filter.mpr ⟨mem_univ _, h4⟩⟩))
    have hM_iff : u ∈ M45 ↔ (ctx.S u ∩ ctx.w3).card = 2 := by
      constructor
      · intro hM
        have h4 : s4 ∈ ctx.S u := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hM).1).1).2
        have h5 : s5 ∈ ctx.S u := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hM).1).2).2
        have hge2 : 2 ≤ (ctx.S u ∩ ctx.w3).card := by
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h4, hs4_w3⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h5, hs5_w3⟩)))
          rw [card_pair hs45] at hc; exact hc
        omega
      · intro h2
        have hnot3 : s3 ∉ ctx.S u := fun h3 => by
          have hsub : ctx.S u ∩ ctx.w3 ⊆ {s3} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
            rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
            rcases hcw with rfl | rfl | rfl
            · rfl
            · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hunb0
            · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hunb0
          have hc : (ctx.S u ∩ ctx.w3).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton])
          omega
        have hsub : ctx.S u ∩ ctx.w3 ⊆ {s4, s5} := fun c hc => by
          have hcw := (mem_inter.mp hc).2; rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · exact absurd (mem_inter.mp hc).1 hnot3
          · exact Or.inl rfl
          · exact Or.inr rfl
        have heq : ctx.S u ∩ ctx.w3 = {s4, s5} := eq_of_subset_of_card_le hsub (by rw [card_pair hs45]; omega)
        have h4 : s4 ∈ ctx.S u := (mem_inter.mp (heq.symm ▸ (by simp : s4 ∈ ({s4, s5} : Finset (Fin 6))))).1
        have h5 : s5 ∈ ctx.S u := (mem_inter.mp (heq.symm ▸ (by simp : s5 ∈ ({s4, s5} : Finset (Fin 6))))).1
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h4⟩, mem_filter.mpr ⟨mem_univ _, h5⟩⟩, hunb0⟩
    have hD_iff : u ∈ D1 ↔ (ctx.S u ∩ ctx.w3).card = 1 := by simp [D1, hunb0]
    by_cases h1 : (ctx.S u ∩ ctx.w3).card = 1
    · rw [if_pos (hD_iff.mpr h1), if_neg (fun h => by have := hM_iff.mp h; omega)]; omega
    · by_cases h2 : (ctx.S u ∩ ctx.w3).card = 2
      · rw [if_neg (fun h => h1 (hD_iff.mp h)), if_pos (hM_iff.mpr h2)]; omega
      · rw [if_neg (fun h => h1 (hD_iff.mp h)), if_neg (fun h => h2 (hM_iff.mp h))]; omega
  have hsum2 : ∑ u ∈ nb0, (ctx.S u ∩ ctx.w3).card = D1.card + 2 * M45.card := by
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum]
    have hD_eq : ∑ u ∈ nb0, (if u ∈ D1 then 1 else 0) = D1.card := by
      rw [← card_filter]; congr 1; ext u; simp [nb0, D1, mem_filter, mem_sdiff]
    have hM_eq : ∑ u ∈ nb0, (if u ∈ M45 then 1 else 0) = M45.card := by
      rw [← card_filter]; congr 1; ext u; simp [nb0, M45, mem_filter, mem_sdiff]
    rw [hD_eq, hM_eq]
  have hsp3 := card_sdiff_add_card_inter (ctx.A s3) ctx.bstarNoS0
  have hsp4 := card_sdiff_add_card_inter (ctx.A s4) ctx.bstarNoS0
  have hsp5 := card_sdiff_add_card_inter (ctx.A s5) ctx.bstarNoS0
  change _ + _ = ctx.load s3 at hsp3
  change _ + _ = ctx.load s4 at hsp4
  change _ + _ = ctx.load s5 at hsp5
  omega


/-- Tight-`hsum_w3_deg1_le_w66_n7` consequences when `b0` has `b0_w3_sum = 6`. -/
private lemma htight_w66_props (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (htight : (Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1).card +
      (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 20)
    (hb0_pos : ∀ v ∈ ctx.bstarNoS0, 1 ≤ ctx.need v)
    (hAc_b0_0 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 0) :
    Disjoint (ctx.A ctx.c_bo) ctx.bstarNoS0 ∧
    Disjoint (ctx.U ctx.c_bo) ctx.bstarNoS0 ∧
    ctx.smLowCnt ctx.c_bo = 0 ∧
    (∀ u ∈ ctx.A ctx.c_bo, (ctx.S u ∩ ctx.w3).card = 1) := by
  have hbo_eq_U := ctx.hbo_eq_U hw66
  have hdj_Ac : Disjoint (ctx.A ctx.c_bo) ctx.bstarNoS0 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hAc_b0_0)
  have hEq := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).2 htight
  have hu_w3 : ∀ u ∈ ctx.A ctx.c_bo, (ctx.S u ∩ ctx.w3).card = 1 := fun u hu => by
    have hunb0 : u ∉ ctx.bstarNoS0 := disjoint_left.mp hdj_Ac hu
    have h1 := hEq u hunb0
    have huc : ctx.c_bo ∈ ctx.S u := (mem_filter.mp hu).2
    rw [if_pos huc] at h1
    by_contra hne; rw [if_neg hne] at h1; omega
  have hsm_c0 : ctx.smLowCnt ctx.c_bo = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => ?_)
    have huc := (mem_filter.mp hu).2.1
    have huA : u ∈ ctx.A ctx.c_bo := mem_filter.mpr ⟨mem_univ _, huc⟩
    have hunb0 : u ∉ ctx.bstarNoS0 := disjoint_left.mp hdj_Ac huA
    rcases (mem_filter.mp hu).2.2 with hb | hle1
    · exact hunb0 hb
    · obtain ⟨s, hs⟩ := card_pos.mp (by rw [hu_w3 u huA]; decide : 0 < (ctx.S u ∩ ctx.w3).card)
      have hsS := (mem_inter.mp hs).1; have hsw := (mem_inter.mp hs).2
      have hws3 : ctx.w s = 3 := (mem_filter.mp hsw).2
      have hne : ctx.c_bo ≠ s := fun e => by rw [← e] at hws3; omega
      have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
      have hs_sm : s ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
      have h2 := card_le_card (insert_subset (mem_inter.mpr ⟨huc, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hsS, hs_sm⟩)))
      rw [card_pair hne] at h2; omega
  -- Also bother ∩ b0 = ∅: sum over nb0 of RHS = 20 - W3_sum = load b0 + load b1 + load c_bo + k_bo + ind[d3 s0 ≤ 2]
  have hdj_Uc : Disjoint (ctx.U ctx.c_bo) ctx.bstarNoS0 := by
    rw [hbo_eq_U]
    refine disjoint_left.mpr fun v hvbo hvb0 => ?_
    have hv_d3 : ctx.d3 v ≤ 2 := ctx.hd3_le2_of_need_pos (hb0_pos v hvb0)
    -- Sum hEq over nb0!
    let nb0 : Finset (Fin 13) := Finset.univ \ ctx.bstarNoS0
    have hD1_eq : (Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1).card =
        ∑ u ∈ nb0, if (ctx.S u ∩ ctx.w3).card = 1 then 1 else 0 := by
      rw [← card_filter]; congr 1; ext u; simp [nb0, mem_filter, mem_sdiff]
    have hsum_rhs : ∑ u ∈ nb0, ((ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
        (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) =
        (Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1).card := by
      rw [hD1_eq]; exact (sum_congr rfl fun u hu => hEq u (mem_sdiff.mp hu).2).symm
    have hbg_le : ∑ u ∈ nb0, (ctx.S u ∩ ctx.big).card ≤ ∑ c ∈ ctx.big, ctx.load c := by
      calc ∑ u ∈ nb0, (ctx.S u ∩ ctx.big).card
          ≤ ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        _ = ∑ u : Fin 13, ∑ c ∈ ctx.big, if c ∈ ctx.S u then 1 else 0 := sum_congr rfl fun u _ => by
              rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
        _ = ∑ c ∈ ctx.big, ∑ u : Fin 13, if c ∈ ctx.S u then 1 else 0 := sum_comm
        _ = ∑ c ∈ ctx.big, ctx.load c := sum_congr rfl fun c _ => by dsimp only [load]; rw [card_filter]
    have hc_le : ∑ u ∈ nb0, (if ctx.c_bo ∈ ctx.S u then 1 else 0) ≤ ctx.load ctx.c_bo := by
      rw [← card_filter]; exact card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    have hbo_lt : ∑ u ∈ nb0, (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) ≤ ctx.k_bo - 1 := by
      rw [← card_filter]
      have hsub : nb0.filter (fun u => u ∈ ctx.bother ∧ ctx.d3 u ≤ 2) ⊆ (ctx.bother.filter fun u => ctx.d3 u ≤ 2).erase v :=
        fun u hu => mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_filter.mp hu).1).2 (e ▸ hvb0),
          mem_filter.mpr (mem_filter.mp hu).2⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mpr ⟨hvbo, hv_d3⟩)] at hc; exact hc
    have hk_pos : 1 ≤ ctx.k_bo := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvbo, hv_d3⟩⟩
    have hs0_le : ∑ u ∈ nb0, (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) ≤ if ctx.d3 ctx.s0 ≤ 2 then 1 else 0 := by
      rw [← card_filter]
      by_cases hd : ctx.d3 ctx.s0 ≤ 2
      · rw [if_pos hd]
        exact (card_le_card (show nb0.filter (fun u => u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2) ⊆ {ctx.s0} from
          fun u hu => mem_singleton.mpr (mem_filter.mp hu).2.1)).trans (by simp)
      · rw [if_neg hd]
        exact le_of_eq (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => hd (mem_filter.mp hu).2.2))
    have hsum_all := (ctx.hsum_load_optN7 opt hn7).1
    have hsplit : (∑ c ∈ ctx.big, ctx.load c) + ctx.load ctx.c_bo + (∑ c ∈ ctx.w3, ctx.load c) = ∑ c : Fin 6, ctx.load c := by
      obtain ⟨_, _, hord2_eq, _, _, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
      have hu : ctx.small ∪ ctx.big = Finset.univ := by ext x; simp only [mem_union, mem_univ, iff_true]; exact ctx.hsmall_or_big x
      have h1 := sum_union ctx.hdisj_sm_big (f := ctx.load); rw [hu] at h1
      have h2 : ∑ c ∈ ctx.small, ctx.load c = ctx.load ctx.c_bo + ∑ c ∈ ctx.w3, ctx.load c := by
        rw [hsm_eq, hw3_eq, sum_insert (by rw [← hord2_eq]; simp [ctx.ord.injective.eq_iff])]
      omega
    have hd3_le3 : ctx.d3 ctx.s0 ≤ 3 := ctx.hdeg ctx.s0
    simp only [sum_add_distrib] at hsum_rhs
    split_ifs at hsum_all hs0_le <;> omega
  exact ⟨hdj_Ac, hdj_Uc, hsm_c0, hu_w3⟩


private lemma hidx3_base_facts (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (hall : ∀ v ∈ ctx.A (ctx.ord 3), ctx.score 3 v ≤ 4) :
    let s3 := ctx.ord 3; let s4 := ctx.ord 4; let s5 := ctx.ord 5
    let M45 := (ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0
    let Q3 := (ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo
    (ctx.A s3 ∩ ctx.A s4 ⊆ ctx.bstarNoS0) ∧
    (ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0) ∧
    (∀ v : Fin 13, ¬(s3 ∈ ctx.S v ∧ s4 ∈ ctx.S v ∧ s5 ∈ ctx.S v)) ∧
    ((ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 6) ∧
    (ctx.w3LowCnt s3 = 5) ∧
    (ctx.w3LowCnt s4 = ctx.load s4 - M45.card) ∧
    (ctx.w3LowCnt s5 = 4 - M45.card) ∧
    (ctx.smLowCnt s3 = 5 - Q3.card) ∧
    (∀ c : Fin 6, ctx.smLowCnt c ≤ ctx.w3LowCnt c) ∧
    (ctx.smLowCnt ctx.c_bo + Q3.card ≤ ctx.load ctx.c_bo) ∧
    (∀ v ∈ ctx.A s3, v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1) ∧
    (∀ v ∈ Q3, v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card) := by
  intro s3 s4 s5 M45 Q3
  obtain ⟨_, _, hord2_eq, _, hwj3, _, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  change ctx.load s3 = 5 at hl3; change ctx.load s5 = 4 at hl5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hsc3 : s3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc4 : s4 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc5 : s5 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hprops := ctx.hscore4_w3_props 3 hw3 hall
  have h34 : ctx.A s3 ∩ ctx.A s4 ⊆ ctx.bstarNoS0 := hprops.1 4 (by decide)
  have h35 : ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 := hprops.1 5 (by decide)
  have hno3 : ∀ v : Fin 13, ¬(s3 ∈ ctx.S v ∧ s4 ∈ ctx.S v ∧ s5 ∈ ctx.S v) := fun v ⟨h3, h4, h5⟩ =>
    disjoint_left.mp (hprops.2 4 5 (by decide) (by decide) (by decide))
      (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, mem_filter.mpr ⟨mem_univ _, h4⟩⟩)
      (mem_filter.mpr ⟨mem_univ _, h5⟩)
  have hl4_ge : 4 ≤ ctx.load s4 := by
    have h := ctx.hord_load_anti (show (4 : Fin 6) ≤ 5 by decide) (by rw [hwj3 4 (by decide), hwj3 5 (by decide)])
    change ctx.load s5 ≤ ctx.load s4 at h; omega
  have hl4_le : ctx.load s4 ≤ 5 := ctx.hload_u3_le5_optN7 opt s4 hw4
  have hb0_card3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  have hb0_sum_le6 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
      (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 6 := by
    have h1 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
        (ctx.A s5 ∩ ctx.bstarNoS0).card =
        ∑ v ∈ ctx.bstarNoS0, ((if s3 ∈ ctx.S v then 1 else 0) + (if s4 ∈ ctx.S v then 1 else 0) +
          (if s5 ∈ ctx.S v then 1 else 0)) := by
      simp only [sum_add_distrib]
      have hf : ∀ c : Fin 6, (ctx.A c ∩ ctx.bstarNoS0).card = ∑ v ∈ ctx.bstarNoS0, if c ∈ ctx.S v then 1 else 0 := fun c => by
        rw [← card_filter]; congr 1; ext v; simp [A, mem_filter, mem_inter, and_comm]
      rw [hf s3, hf s4, hf s5]
    rw [h1]
    calc ∑ v ∈ ctx.bstarNoS0, ((if s3 ∈ ctx.S v then 1 else 0) + (if s4 ∈ ctx.S v then 1 else 0) +
            (if s5 ∈ ctx.S v then 1 else 0))
        ≤ ∑ _v ∈ ctx.bstarNoS0, 2 := sum_le_sum fun v _ => by
            have := hno3 v; split_ifs <;> tauto <;> omega
      _ = 6 := by rw [sum_const, smul_eq_mul, hb0_card3]
  set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
  have hD1_eq := ctx.hD1_w3_eq_idx3 hn7 hw66 h34 h35
  dsimp only at hD1_eq
  have hW3_sum : ∑ c ∈ ctx.w3, ctx.load c = 5 + ctx.load s4 + 4 := by
    rw [hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; change ctx.load s3 + (ctx.load s4 + ctx.load s5) = _; omega
  have hstar := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).1
  -- Exact w3LowCnt and smLowCnt formulas
  have hw3Low_s3 : ctx.w3LowCnt s3 = 5 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)) = ctx.A s3 := by
      ext x; simp only [A, mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      intro hx3
      by_cases hb : x ∈ ctx.bstarNoS0
      · exact Or.inl hb
      · refine Or.inr ?_
        have hsub : ctx.S x ∩ ctx.w3 ⊆ {s3} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
          rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · rfl
          · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx3⟩, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hb
          · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx3⟩, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hb
        exact (card_le_card hsub).trans (by simp)
    change (Finset.univ.filter _).card = 5; rw [heq]; exact hl3
  have hw3Low_s4 : ctx.w3LowCnt s4 = ctx.load s4 - M45.card := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s4 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)) = ctx.A s4 \ M45 := by
      ext x; simp only [A, M45, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
      constructor
      · rintro ⟨hx4, hb | hle1⟩
        · exact ⟨hx4, fun h => h.2 hb⟩
        · refine ⟨hx4, fun ⟨⟨_, hx5⟩, _⟩ => ?_⟩
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hx4, hs4_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx5, hs5_w3⟩)))
          rw [card_pair hs45] at hc; omega
      · rintro ⟨hx4, hnot⟩
        refine ⟨hx4, ?_⟩
        by_cases hb : x ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hsub : ctx.S x ∩ ctx.w3 ⊆ {s4} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
            rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
            rcases hcw with rfl | rfl | rfl
            · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, mem_filter.mpr ⟨mem_univ _, hx4⟩⟩)) hb
            · rfl
            · exact absurd ⟨⟨hx4, hcS⟩, hb⟩ hnot
          exact (card_le_card hsub).trans (by simp)
    change (Finset.univ.filter _).card = _; rw [heq]
    have hsub : M45 ⊆ ctx.A s4 := sdiff_subset.trans inter_subset_left
    have h := card_sdiff_add_card_eq_card hsub; change _ + _ = ctx.load s4 at h; omega
  have hw3Low_s5 : ctx.w3LowCnt s5 = 4 - M45.card := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s5 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)) = ctx.A s5 \ M45 := by
      ext x; simp only [A, M45, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
      constructor
      · rintro ⟨hx5, hb | hle1⟩
        · exact ⟨hx5, fun h => h.2 hb⟩
        · refine ⟨hx5, fun ⟨⟨hx4, _⟩, _⟩ => ?_⟩
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hx4, hs4_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx5, hs5_w3⟩)))
          rw [card_pair hs45] at hc; omega
      · rintro ⟨hx5, hnot⟩
        refine ⟨hx5, ?_⟩
        by_cases hb : x ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hsub : ctx.S x ∩ ctx.w3 ⊆ {s5} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
            rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
            rcases hcw with rfl | rfl | rfl
            · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, mem_filter.mpr ⟨mem_univ _, hx5⟩⟩)) hb
            · exact absurd ⟨⟨hcS, hx5⟩, hb⟩ hnot
            · rfl
          exact (card_le_card hsub).trans (by simp)
    change (Finset.univ.filter _).card = _; rw [heq]
    have hsub : M45 ⊆ ctx.A s5 := sdiff_subset.trans inter_subset_right
    have h := card_sdiff_add_card_eq_card hsub; change _ + _ = ctx.load s5 at h; omega
  have hsmLow_s3 : ctx.smLowCnt s3 = 5 - Q3.card := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) = ctx.A s3 \ Q3 := by
      ext x; simp only [A, Q3, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
      constructor
      · rintro ⟨hx3, hb | hle1⟩
        · exact ⟨hx3, fun h => h.1.2 hb⟩
        · refine ⟨hx3, fun ⟨_, hxc⟩ => ?_⟩
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hx3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxc, hc_sm⟩)))
          rw [card_pair hsc3] at hc; omega
      · rintro ⟨hx3, hnot⟩
        refine ⟨hx3, ?_⟩
        by_cases hb : x ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hsub : ctx.S x ∩ ctx.small ⊆ {s3} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcsm := (mem_inter.mp hc).2
            rw [hsm_eq] at hcsm; simp only [mem_insert, mem_singleton] at hcsm ⊢
            rcases hcsm with rfl | rfl | rfl | rfl
            · exact absurd ⟨⟨hx3, hb⟩, hcS⟩ hnot
            · rfl
            · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx3⟩, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hb
            · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx3⟩, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hb
          exact (card_le_card hsub).trans (by simp)
    change (Finset.univ.filter _).card = _; rw [heq]
    have hsub : Q3 ⊆ ctx.A s3 := inter_subset_left.trans sdiff_subset
    have h := card_sdiff_add_card_eq_card hsub; change _ + _ = ctx.load s3 at h; omega
  have hsmLow_le_w3Low : ∀ c : Fin 6, ctx.smLowCnt c ≤ ctx.w3LowCnt c := fun c =>
    card_le_card fun x hx => by
      refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1, ?_⟩
      rcases (mem_filter.mp hx).2.2 with hb | hle1
      · exact Or.inl hb
      · refine Or.inr ((card_le_card fun y hy => mem_inter.mpr ⟨(mem_inter.mp hy).1, ?_⟩).trans hle1)
        have hwy : ctx.w y = 3 := (mem_filter.mp (mem_inter.mp hy).2).2
        rw [ctx.hsmall_iff]; omega
  have hsmLow_c_le : ctx.smLowCnt ctx.c_bo + Q3.card ≤ ctx.load ctx.c_bo := by
    have hdj : Disjoint (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) Q3 :=
      disjoint_left.mpr fun x h1 h2 => by
        have hx3 := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp h2).1).1).2
        have hxnb0 := (mem_sdiff.mp (mem_inter.mp h2).1).2
        have hxc := (mem_filter.mp (mem_inter.mp h2).2).2
        have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hx3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxc, hc_sm⟩)))
          rw [card_pair hsc3] at hc; exact hc
        rcases (mem_filter.mp h1).2.2 with hb | hle; exact hxnb0 hb; omega
    have hsub : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) ∪ Q3 ⊆ ctx.A ctx.c_bo :=
      union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩) inter_subset_right
    have hc := card_le_card hsub; rw [card_union_of_disjoint hdj] at hc; exact hc
  -- Helper: every v ∈ A s3 has w3Low!
  have hv_w3low_s3 : ∀ v ∈ ctx.A s3, v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 := fun v hv => by
    by_cases hb : v ∈ ctx.bstarNoS0
    · exact Or.inl hb
    · refine Or.inr ?_
      have hsub : ctx.S v ∩ ctx.w3 ⊆ {s3} := fun c hc => by
        have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
        rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
        rcases hcw with rfl | rfl | rfl
        · rfl
        · exact absurd (h34 (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hb
        · exact absurd (h35 (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hb
      exact (card_le_card hsub).trans (by simp)
  -- Helper: v ∈ Q3 implies ¬isSmLow v!
  have hQ3_not_smLow : ∀ v ∈ Q3, v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card := fun v hv => by
    have hv3 := (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hv).1).1).2
    have hvc := (mem_filter.mp (mem_inter.mp hv).2).2
    refine ⟨(mem_sdiff.mp (mem_inter.mp hv).1).2, ?_⟩
    have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hv3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvc, hc_sm⟩)))
    rw [card_pair hsc3] at hc; exact hc
  exact ⟨h34, h35, hno3, hb0_sum_le6, hw3Low_s3, hw3Low_s4, hw3Low_s5, hsmLow_s3,
    hsmLow_le_w3Low, hsmLow_c_le, hv_w3low_s3, hQ3_not_smLow⟩


set_option maxHeartbeats 600000 in
private lemma hidx3_l4_4 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl4_4 : ctx.load (ctx.ord 4) = 4) (hl5 : ctx.load (ctx.ord 5) = 4)
    (hall : ∀ v ∈ ctx.A (ctx.ord 3), ctx.score 3 v ≤ 4) : False := by
  obtain ⟨hw0, hw1, hord2_eq, hw2, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  set b0 := ctx.ord 0; set b1 := ctx.ord 1
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hsc3 : s3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc4 : s4 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc5 : s5 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  obtain ⟨h34, h35, hno3, hb0_sum_le6, hw3Low_s3, hw3Low_s4, hw3Low_s5, hsmLow_s3,
    hsmLow_le_w3Low, hsmLow_c_le, hv_w3low_s3, hQ3_not_smLow⟩ := ctx.hidx3_base_facts opt hn7 hw66 hl3 hl5 hall
  have hb0_card3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
  set M45 := (ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0
  set Q3 := (ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo
  change ctx.load s3 = 5 at hl3; change ctx.load s5 = 4 at hl5
  change ctx.A s3 ∩ ctx.A s4 ⊆ ctx.bstarNoS0 at h34
  change ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h35
  change ∀ v : Fin 13, ¬(s3 ∈ ctx.S v ∧ s4 ∈ ctx.S v ∧ s5 ∈ ctx.S v) at hno3
  change (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 6 at hb0_sum_le6
  change ctx.w3LowCnt s3 = 5 at hw3Low_s3
  change ctx.w3LowCnt s4 = ctx.load s4 - M45.card at hw3Low_s4
  change ctx.w3LowCnt s5 = 4 - M45.card at hw3Low_s5
  change ctx.smLowCnt s3 = 5 - Q3.card at hsmLow_s3
  change ctx.smLowCnt ctx.c_bo + Q3.card ≤ ctx.load ctx.c_bo at hsmLow_c_le
  change ∀ v ∈ ctx.A s3, v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 at hv_w3low_s3
  change ∀ v ∈ Q3, v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card at hQ3_not_smLow
  have hD1_eq := ctx.hD1_w3_eq_idx3 hn7 hw66 h34 h35
  change D1.card + 2 * M45.card + (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
    ctx.load s3 + ctx.load s4 + ctx.load s5 at hD1_eq
  have hW3_sum : ∑ c ∈ ctx.w3, ctx.load c = 5 + ctx.load s4 + 4 := by
    rw [hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; change ctx.load s3 + (ctx.load s4 + ctx.load s5) = _; omega
  have hstar := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).1
  change D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 20 at hstar
  have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
  have hbo_eq_U := ctx.hbo_eq_U hw66
  change ctx.load s4 = 4 at hl4_4
  by_cases hov_pos : 1 ≤ M45.card
  · -- 7a: load s4 = 4, ov45 ≥ 1!
    have hQ3_sub : Q3 ⊆ ctx.U s4 ∩ ctx.U s5 := fun v hv => by
      have hv3 := (mem_sdiff.mp (mem_inter.mp hv).1).1
      have hnb0 := (mem_sdiff.mp (mem_inter.mp hv).1).2
      have hns4 : s4 ∉ ctx.S v := fun h => hnb0 (h34 (mem_inter.mpr ⟨hv3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
      have hns5 : s5 ∉ ctx.S v := fun h => hnb0 (h35 (mem_inter.mpr ⟨hv3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
      refine mem_inter.mpr ⟨?_, ?_⟩
      · by_contra hU4
        exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs4_w3 hs34 hl3 hl4_4 hv3 hns4 hU4 (hv_w3low_s3 v hv3)
          (Or.inl (hQ3_not_smLow v hv)) (by omega)
      · by_contra hU5
        exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv3 hns5 hU5 (hv_w3low_s3 v hv3)
          (Or.inl (hQ3_not_smLow v hv)) (by omega)
    have hQ3_le1 : Q3.card ≤ 1 := (card_le_card hQ3_sub).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45)
    have hsm4_le3 : ctx.smLowCnt s4 ≤ 3 := (hsmLow_le_w3Low s4).trans (by omega)
    have hsm5_le3 : ctx.smLowCnt s5 ≤ 3 := (hsmLow_le_w3Low s5).trans (by omega)
    have hnb0_sub : ctx.A s3 \ ctx.bstarNoS0 ⊆ ctx.U s4 ∩ ctx.U s5 := fun v hv => by
      have hv3 := (mem_sdiff.mp hv).1; have hnb0 := (mem_sdiff.mp hv).2
      have hns4 : s4 ∉ ctx.S v := fun h => hnb0 (h34 (mem_inter.mpr ⟨hv3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
      have hns5 : s5 ∉ ctx.S v := fun h => hnb0 (h35 (mem_inter.mpr ⟨hv3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
      refine mem_inter.mpr ⟨?_, ?_⟩
      · by_contra hU4
        exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs4_w3 hs34 hl3 hl4_4 hv3 hns4 hU4 (hv_w3low_s3 v hv3)
          (Or.inr (by omega)) (by omega)
      · by_contra hU5
        exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv3 hns5 hU5 (hv_w3low_s3 v hv3)
          (Or.inr (by omega)) (by omega)
    have hle1 : (ctx.A s3 \ ctx.bstarNoS0).card ≤ 1 := (card_le_card hnb0_sub).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45)
    have hsp := card_sdiff_add_card_inter (ctx.A s3) ctx.bstarNoS0; change _ + _ = ctx.load s3 at hsp
    have hb0_le3 : (ctx.A s3 ∩ ctx.bstarNoS0).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hb0_card3)
    omega
  · -- 7b: load s4 = 4, ov45 = 0! Everything is tight!
    have hov0 : M45.card = 0 := by omega
    have htight : D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 20 := by omega
    have hb0_sum6 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
        (ctx.A s5 ∩ ctx.bstarNoS0).card = 6 := by omega
    have hAc_b0_0 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 0 := by omega
    -- Every v ∈ b0 lies in exactly 2 of s3, s4, s5 => need v ≥ 2 => d3 s0 ≤ 2!
    have hb0_need_pos : ∀ v ∈ ctx.bstarNoS0, 1 ≤ ctx.need v := fun v hvb0 => by
      by_contra h0; push Not at h0
      have hv_not : ∀ c : Fin 6, c ∈ ({s3, s4, s5} : Finset (Fin 6)) → v ∉ ctx.A c := fun c _ hc => by
        have := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hc).2; omega
      have hle2 : ∀ c : Fin 6, c ∈ ({s3, s4, s5} : Finset (Fin 6)) → (ctx.A c ∩ ctx.bstarNoS0).card ≤ 2 := fun c hc => by
        have hsub : ctx.A c ∩ ctx.bstarNoS0 ⊆ ctx.bstarNoS0.erase v := fun x hx =>
          mem_erase.mpr ⟨fun e => hv_not c hc (e ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
        have hc2 := card_le_card hsub; rw [card_erase_of_mem hvb0, hb0_card3] at hc2; exact hc2
      have h3 := hle2 s3 (by simp); have h4 := hle2 s4 (by simp); have h5 := hle2 s5 (by simp)
      -- Actually if v ∉ A s3, A s4, A s5, sum on b0 \ {v} (card 2) is ≤ 4!
      have hsum4 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
          (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 4 := by
        have h1 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
            (ctx.A s5 ∩ ctx.bstarNoS0).card =
            ∑ x ∈ ctx.bstarNoS0.erase v, ((if s3 ∈ ctx.S x then 1 else 0) + (if s4 ∈ ctx.S x then 1 else 0) +
              (if s5 ∈ ctx.S x then 1 else 0)) := by
          simp only [sum_add_distrib]
          have hf : ∀ c : Fin 6, c ∈ ({s3, s4, s5} : Finset (Fin 6)) →
              (ctx.A c ∩ ctx.bstarNoS0).card = ∑ x ∈ ctx.bstarNoS0.erase v, if c ∈ ctx.S x then 1 else 0 := fun c hc => by
            rw [← card_filter]; congr 1; ext x; simp only [A, mem_filter, mem_inter, mem_erase, mem_univ, true_and]
            constructor
            · rintro ⟨hxc, hxb⟩; exact ⟨⟨fun e => hv_not c hc (e ▸ mem_filter.mpr ⟨mem_univ _, hxc⟩), hxb⟩, hxc⟩
            · rintro ⟨⟨_, hxb⟩, hxc⟩; exact ⟨hxc, hxb⟩
          rw [hf s3 (by simp), hf s4 (by simp), hf s5 (by simp)]
        rw [h1]
        calc _ ≤ ∑ _x ∈ ctx.bstarNoS0.erase v, 2 := sum_le_sum fun x _ => by have := hno3 x; split_ifs <;> tauto <;> omega
          _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvb0, hb0_card3]
      omega
    obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < ctx.bstarNoS0.card)
    have hd3_s0 : ctx.d3 ctx.s0 ≤ 2 := ctx.hd3_s0_le2_of_b0_need_pos hv0 (hb0_need_pos v0 hv0)
    have hsum6 : ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.k_bo = 6 := by
      have h := ctx.hsum_load_w66_eq opt hn7 hw66; change ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.load s3 + ctx.load s4 + ctx.load s5 + ctx.k_bo = _ at h; rw [if_neg (by omega)] at h; omega
    obtain ⟨hdj_Ac, hdj_Uc, hsm_c0, hu_w3⟩ := ctx.htight_w66_props opt hn7 hw66 htight hb0_need_pos hAc_b0_0
    -- Case load c_bo ≤ 2: move1_E1_n7 forces A s3 ⊆ A c_bo ∪ U c_bo => k_bo ≥ 3 => load b1 ≤ 1? Actually load b0+b1 ≤ 1 => load b1 = 0 => A s3 ⊆ U b1 => 5 ≤ 2 + 2!
    by_cases hlc2 : ctx.load ctx.c_bo ≤ 2
    · have hA3_sub : ctx.A s3 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun v hv => by
        by_contra hnot; rw [mem_union, not_or] at hnot
        exact ctx.move1_E1_n7 opt hn7 hsc3 hv (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩))
          (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv).2) hnot.2)
          (by dsimp only [Lval]; omega)
      have hA3_dj_b0 : Disjoint (ctx.A s3) ctx.bstarNoS0 :=
        (disjoint_union_left.mpr ⟨hdj_Ac, hdj_Uc⟩).mono_left hA3_sub
      have hkbo_ge : 5 - ctx.load ctx.c_bo ≤ ctx.k_bo := by
        have hsub : ctx.A s3 \ ctx.A ctx.c_bo ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 := fun v hv =>
          mem_filter.mpr ⟨hbo_eq_U ▸ (mem_union.mp (hA3_sub (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2,
            ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp hv).1).2)⟩
        have hc := card_le_card hsub
        have hsp := card_sdiff_add_card_inter (ctx.A s3) (ctx.A ctx.c_bo); change _ + _ = ctx.load s3 at hsp
        have hle : (ctx.A s3 ∩ ctx.A ctx.c_bo).card ≤ ctx.load ctx.c_bo := card_le_card inter_subset_right
        change _ ≤ ctx.k_bo at hc; omega
      have hlb1_0 : ctx.load b1 = 0 := by
        have hanti := ctx.hord_load_anti (show (0 : Fin 6) ≤ 1 by decide) (by rw [hw0, hw1])
        change ctx.load b1 ≤ ctx.load b0 at hanti; omega
      have hA3_sub_Ub1 : ctx.A s3 ⊆ ctx.U b1 := fun v hv => by
        by_contra hnot
        have hvnb0 : v ∉ ctx.bstarNoS0 := disjoint_left.mp hA3_dj_b0 hv
        have hnot_b1 : b1 ∉ ctx.S v := fun h => by
          have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
        have hnotF : b1 ∉ ctx.forbid v :=
          ctx.hnot_forbid_of_big_w6_n7 hw1 hvnb0 (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv).2) hnot
        exact ctx.move1_E1_n7 opt hn7 (ctx.ord.injective.ne (by decide)) hv hnot_b1 hnotF
          (by dsimp only [Lval]; change ctx.load b1 + ctx.w b1 + 2 ≤ ctx.load s3 + ctx.w s3; omega)
      have hA3_le4 : ctx.load s3 ≤ ctx.load ctx.c_bo + 2 := by
        have hsub : ctx.A s3 ⊆ ctx.A ctx.c_bo ∪ (ctx.U b1 ∩ ctx.U ctx.c_bo) := fun v hv => by
          rcases mem_union.mp (hA3_sub hv) with hc | hU
          · exact mem_union_left _ hc
          · exact mem_union_right _ (mem_inter.mpr ⟨hA3_sub_Ub1 hv, hU⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 : (ctx.U b1 ∩ ctx.U ctx.c_bo).card ≤ 2 := by
          rw [hbo_eq_U]; exact ctx.hU_w6_inter_bother_le2 hw1
        change ctx.load s3 ≤ ctx.load ctx.c_bo + (ctx.U b1 ∩ ctx.U ctx.c_bo).card at h1; omega
      omega
    -- Case load c_bo = 3: move1_w3_to_cbo_Ew3_n7 forces A s3 ⊆ A c_bo ∪ U c_bo => A s3 ∩ b0 = ∅ => A s4, s5 cover b0 => Q3 ⊆ U s4 ∩ U s5 => |Q3| ≤ 1 => k_bo ≥ 4 => 3+4 > 6!
    by_cases hlc3 : ctx.load ctx.c_bo = 3
    · have hsm3_pos : 1 ≤ ctx.smLowCnt s3 := by omega
      have hA3_sub : ctx.A s3 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun v hv => by
        by_contra hnot; rw [mem_union, not_or] at hnot
        exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 hl3 hv
          (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inr (by omega))
      have hA3_dj_b0 : Disjoint (ctx.A s3) ctx.bstarNoS0 :=
        (disjoint_union_left.mpr ⟨hdj_Ac, hdj_Uc⟩).mono_left hA3_sub
      have hA3b0_0 : (ctx.A s3 ∩ ctx.bstarNoS0).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hA3_dj_b0)
      have hA4b0_3 : (ctx.A s4 ∩ ctx.bstarNoS0).card = 3 := by
        have h4 := (card_le_card (inter_subset_right (s₁ := ctx.A s4) (s₂ := ctx.bstarNoS0))).trans (le_of_eq hb0_card3)
        have h5 := (card_le_card (inter_subset_right (s₁ := ctx.A s5) (s₂ := ctx.bstarNoS0))).trans (le_of_eq hb0_card3)
        omega
      have hA5b0_3 : (ctx.A s5 ∩ ctx.bstarNoS0).card = 3 := by omega
      have hsm4_pos : 1 ≤ ctx.smLowCnt s4 := by
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (ctx.A s4 ∩ ctx.bstarNoS0).card)
        exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inl (mem_inter.mp hv).2⟩⟩
      have hsm5_pos : 1 ≤ ctx.smLowCnt s5 := by
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (ctx.A s5 ∩ ctx.bstarNoS0).card)
        exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inl (mem_inter.mp hv).2⟩⟩
      obtain ⟨v4, hv4⟩ := card_pos.mp (by omega : 0 < (ctx.A s4 ∩ ctx.bstarNoS0).card)
      obtain ⟨v5, hv5⟩ := card_pos.mp (by omega : 0 < (ctx.A s5 ∩ ctx.bstarNoS0).card)
      have hQ3_sub : Q3 ⊆ ctx.U s4 ∩ ctx.U s5 := fun u hu => by
        have hu3 := (mem_sdiff.mp (mem_inter.mp hu).1).1
        have hunb0 := (mem_sdiff.mp (mem_inter.mp hu).1).2
        have huc := (mem_inter.mp hu).2
        have hns4 : s4 ∉ ctx.S u := fun h => hunb0 (h34 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
        have hns5 : s5 ∉ ctx.S u := fun h => hunb0 (h35 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
        refine mem_inter.mpr ⟨?_, ?_⟩
        · by_contra hU4
          exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs4_w3 (mem_inter.mp hv4).1
            (fun h => disjoint_left.mp hdj_Ac (mem_filter.mpr ⟨mem_univ _, h⟩) (mem_inter.mp hv4).2)
            (fun h => disjoint_left.mp hdj_Uc h (mem_inter.mp hv4).2)
            (Or.inl (mem_inter.mp hv4).2) (Or.inl (mem_inter.mp hv4).2)
            huc hns4 hU4 hunb0 (hu_w3 u huc) (by omega)
        · by_contra hU5
          exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs5_w3 (mem_inter.mp hv5).1
            (fun h => disjoint_left.mp hdj_Ac (mem_filter.mpr ⟨mem_univ _, h⟩) (mem_inter.mp hv5).2)
            (fun h => disjoint_left.mp hdj_Uc h (mem_inter.mp hv5).2)
            (Or.inl (mem_inter.mp hv5).2) (Or.inl (mem_inter.mp hv5).2)
            huc hns5 hU5 hunb0 (hu_w3 u huc) (by omega)
      have hQ3_le1 : Q3.card ≤ 1 := (card_le_card hQ3_sub).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45)
      have hkbo_ge4 : 4 ≤ ctx.k_bo := by
        have hsub : ctx.A s3 \ Q3 ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 := fun v hv => by
          have hv3 := (mem_sdiff.mp hv).1; have hvnb0 : v ∉ ctx.bstarNoS0 := disjoint_left.mp hA3_dj_b0 hv3
          have hnotc : v ∉ ctx.A ctx.c_bo := fun h => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv3, hvnb0⟩, h⟩)
          exact mem_filter.mpr ⟨hbo_eq_U ▸ (mem_union.mp (hA3_sub hv3)).resolve_left hnotc,
            ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv3).2)⟩
        have hc := card_le_card hsub
        have hsp := card_sdiff_add_card_eq_card (show Q3 ⊆ ctx.A s3 from inter_subset_left.trans sdiff_subset)
        change _ + _ = ctx.load s3 at hsp; change _ ≤ ctx.k_bo at hc; omega
      omega
    -- Case load c_bo = 4: k_bo ≤ 2!
    have hlc4 : ctx.load ctx.c_bo = 4 := by omega
    have hkbo_le2 : ctx.k_bo ≤ 2 := by omega
    -- Partition A c_bo into C3, C4, C5 (since ∀ u ∈ A c_bo, w3Cnt u = 1 and u ∉ b0)!
    have hAc_part : (ctx.A ctx.c_bo ∩ ctx.A s3).card + (ctx.A ctx.c_bo ∩ ctx.A s4).card +
        (ctx.A ctx.c_bo ∩ ctx.A s5).card = 4 := by
      have h1 : ∀ u ∈ ctx.A ctx.c_bo, (if s3 ∈ ctx.S u then 1 else 0) + (if s4 ∈ ctx.S u then 1 else 0) +
          (if s5 ∈ ctx.S u then 1 else 0) = 1 := fun u hu => by
        have hw1 := hu_w3 u hu
        have hsum : (ctx.S u ∩ ctx.w3).card = (if s3 ∈ ctx.S u then 1 else 0) + (if s4 ∈ ctx.S u then 1 else 0) +
            (if s5 ∈ ctx.S u then 1 else 0) := by
          have : (ctx.S u ∩ {s3, s4, s5}).card = ∑ c ∈ ({s3, s4, s5} : Finset (Fin 6)), if c ∈ ctx.S u then 1 else 0 := by
            rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
          rw [hw3_eq, this, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; ring
        omega
      have htot : ∑ u ∈ ctx.A ctx.c_bo, ((if s3 ∈ ctx.S u then 1 else 0) + (if s4 ∈ ctx.S u then 1 else 0) +
          (if s5 ∈ ctx.S u then 1 else 0)) = 4 := by
        rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]; exact hlc4
      simp only [sum_add_distrib] at htot
      have hf : ∀ c : Fin 6, ∑ u ∈ ctx.A ctx.c_bo, (if c ∈ ctx.S u then 1 else 0) = (ctx.A ctx.c_bo ∩ ctx.A c).card := fun c => by
        rw [← card_filter]; congr 1; ext u; simp [A, mem_filter, mem_inter]
      rw [hf s3, hf s4, hf s5] at htot; exact htot
    -- Helper: if s ∈ w3 has ∃ v ∈ A s \ (A c_bo ∪ U c_bo) with isSmLow v & isW3Low v, then A c_bo \ A s ⊆ U s!
    have hAc_sub_Us : ∀ s : Fin 6, s ∈ ctx.w3 →
        (∃ v ∈ ctx.A s, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo) →
        ctx.A ctx.c_bo \ ctx.A s ⊆ ctx.U s := fun s hs ⟨v, hvAs, hvnc, hvnUc⟩ u hu => by
      have huc := (mem_sdiff.mp hu).1; have huns := (mem_sdiff.mp hu).2
      have hunb0 : u ∉ ctx.bstarNoS0 := disjoint_left.mp hdj_Ac huc
      have hv_w3 : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 := by
        by_cases hb : v ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hM0 : (ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0 = ∅ := card_eq_zero.mp hov0
          have hsub : ctx.S v ∩ ctx.w3 ⊆ {s} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
            rw [hw3_eq] at hcw hs; simp only [mem_insert, mem_singleton] at hcw hs ⊢
            rcases hs with rfl | rfl | rfl <;> rcases hcw with rfl | rfl | rfl
            · rfl
            · exact absurd (h34 (mem_inter.mpr ⟨hvAs, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hb
            · exact absurd (h35 (mem_inter.mpr ⟨hvAs, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩)) hb
            · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, hvAs⟩)) hb
            · rfl
            · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvAs, (show v ∈ ctx.A s5 from mem_filter.mpr ⟨mem_univ v, hcS⟩)⟩, hb⟩) (by rw [hM0]; exact notMem_empty v)
            · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hcS⟩, hvAs⟩)) hb
            · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(show v ∈ ctx.A s4 from mem_filter.mpr ⟨mem_univ v, hcS⟩), hvAs⟩, hb⟩) (by rw [hM0]; exact notMem_empty v)
            · rfl
          exact (card_le_card hsub).trans (by simp)
      have hv_sm : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1 := by
        rcases hv_w3 with hb | hw1
        · exact Or.inl hb
        · refine Or.inr ?_
          have heq : ctx.S v ∩ ctx.small = ctx.S v ∩ ctx.w3 := by
            ext c; simp only [mem_inter, hsm_eq, hw3_eq, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hcS, rfl | h⟩; exact absurd (mem_filter.mpr ⟨mem_univ v, hcS⟩) hvnc; exact ⟨hcS, h⟩
            · rintro ⟨hcS, h⟩; exact ⟨hcS, Or.inr h⟩
          rw [heq]; exact hw1
      have hsm_pos : 1 ≤ ctx.smLowCnt s := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hvAs).2, hv_sm⟩⟩
      by_contra hnotU
      exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs hvAs (fun h => hvnc (mem_filter.mpr ⟨mem_univ _, h⟩)) hvnUc
        hv_sm hv_w3 huc (fun h => huns (mem_filter.mpr ⟨mem_univ _, h⟩)) hnotU hunb0 (hu_w3 u huc) (by omega)
    -- Every s ∈ {s3, s4, s5} has ∃ v ∈ A s \ (A c_bo ∪ U c_bo) if EITHER A s ∩ b0 ≠ ∅ OR |A c_bo ∩ A s| ≤ 1 (since load s ≥ 4, k_bo ≤ 2)!
    have hfree_of_b0 : ∀ s : Fin 6, 1 ≤ (ctx.A s ∩ ctx.bstarNoS0).card →
        ∃ v ∈ ctx.A s, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := fun s hpos => by
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact ⟨v, (mem_inter.mp hv).1, fun h => disjoint_left.mp hdj_Ac h (mem_inter.mp hv).2,
        fun h => disjoint_left.mp hdj_Uc h (mem_inter.mp hv).2⟩
    have hfree_of_cap1 : ∀ s : Fin 6, 4 ≤ ctx.load s → (ctx.A ctx.c_bo ∩ ctx.A s).card ≤ 1 →
        ∃ v ∈ ctx.A s, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := fun s hl hcap => by
      have hpos : 0 < ((ctx.A s \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).card := by
        have h1 := card_sdiff_add_card_inter (ctx.A s) (ctx.A ctx.c_bo); change _ + _ = ctx.load s at h1
        rw [inter_comm] at h1
        have h2 := card_sdiff_add_card_inter (ctx.A s \ ctx.A ctx.c_bo) (ctx.U ctx.c_bo)
        have h3 : ((ctx.A s \ ctx.A ctx.c_bo) ∩ ctx.U ctx.c_bo).card ≤ ctx.k_bo :=
          card_le_card fun x hx => mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hx).2,
            ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).2)⟩
        omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact ⟨v, (mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
    -- Every s ∈ {s3, s4, s5} satisfies A c_bo \ A s ⊆ U s!
    have hall_sub : (ctx.A ctx.c_bo \ ctx.A s3 ⊆ ctx.U s3) ∧
        (ctx.A ctx.c_bo \ ctx.A s4 ⊆ ctx.U s4) ∧ (ctx.A ctx.c_bo \ ctx.A s5 ⊆ ctx.U s5) := by
      have hle3 : ∀ s : Fin 6, (ctx.A s ∩ ctx.bstarNoS0).card ≤ 3 := fun s => (card_le_card inter_subset_right).trans (le_of_eq hb0_card3)
      by_cases h3p : 1 ≤ (ctx.A s3 ∩ ctx.bstarNoS0).card
      · by_cases h4p : 1 ≤ (ctx.A s4 ∩ ctx.bstarNoS0).card
        · by_cases h5p : 1 ≤ (ctx.A s5 ∩ ctx.bstarNoS0).card
          · exact ⟨hAc_sub_Us s3 hs3_w3 (hfree_of_b0 s3 h3p), hAc_sub_Us s4 hs4_w3 (hfree_of_b0 s4 h4p), hAc_sub_Us s5 hs5_w3 (hfree_of_b0 s5 h5p)⟩
          · have hsub3 := hAc_sub_Us s3 hs3_w3 (hfree_of_b0 s3 h3p)
            have hsub4 := hAc_sub_Us s4 hs4_w3 (hfree_of_b0 s4 h4p)
            have hc5_le1 : (ctx.A ctx.c_bo ∩ ctx.A s5).card ≤ 1 := by
              have hsub : ctx.A ctx.c_bo ∩ ctx.A s5 ⊆ ctx.U s3 ∩ ctx.U s4 := fun u hu => by
                have huc := (mem_inter.mp hu).1; have hu5 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
                exact mem_inter.mpr ⟨hsub3 (mem_sdiff.mpr ⟨huc, fun h3 => hunb0 (h35 (mem_inter.mpr ⟨h3, hu5⟩))⟩),
                  hsub4 (mem_sdiff.mpr ⟨huc, fun h4 => (by rw [card_eq_zero.mp hov0] : M45 = ∅) ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h4, hu5⟩, hunb0⟩ |> notMem_empty u⟩)⟩
              exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw4 hs34)
            exact ⟨hsub3, hsub4, hAc_sub_Us s5 hs5_w3 (hfree_of_cap1 s5 (by omega) hc5_le1)⟩
        · have h5p : 1 ≤ (ctx.A s5 ∩ ctx.bstarNoS0).card := by have := hle3 s3; have := hle3 s5; omega
          have hsub3 := hAc_sub_Us s3 hs3_w3 (hfree_of_b0 s3 h3p)
          have hsub5 := hAc_sub_Us s5 hs5_w3 (hfree_of_b0 s5 h5p)
          have hc4_le1 : (ctx.A ctx.c_bo ∩ ctx.A s4).card ≤ 1 := by
            have hsub : ctx.A ctx.c_bo ∩ ctx.A s4 ⊆ ctx.U s3 ∩ ctx.U s5 := fun u hu => by
              have huc := (mem_inter.mp hu).1; have hu4 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
              exact mem_inter.mpr ⟨hsub3 (mem_sdiff.mpr ⟨huc, fun h3 => hunb0 (h34 (mem_inter.mpr ⟨h3, hu4⟩))⟩),
                hsub5 (mem_sdiff.mpr ⟨huc, fun h5 => (by rw [card_eq_zero.mp hov0] : M45 = ∅) ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu4, h5⟩, hunb0⟩ |> notMem_empty u⟩)⟩
            exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw5 hs35)
          exact ⟨hsub3, hAc_sub_Us s4 hs4_w3 (hfree_of_cap1 s4 (by omega) hc4_le1), hsub5⟩
      · have h4p : 1 ≤ (ctx.A s4 ∩ ctx.bstarNoS0).card := by have := hle3 s4; have := hle3 s5; omega
        have h5p : 1 ≤ (ctx.A s5 ∩ ctx.bstarNoS0).card := by have := hle3 s4; have := hle3 s5; omega
        have hsub4 := hAc_sub_Us s4 hs4_w3 (hfree_of_b0 s4 h4p)
        have hsub5 := hAc_sub_Us s5 hs5_w3 (hfree_of_b0 s5 h5p)
        have hc3_le1 : (ctx.A ctx.c_bo ∩ ctx.A s3).card ≤ 1 := by
          have hsub : ctx.A ctx.c_bo ∩ ctx.A s3 ⊆ ctx.U s4 ∩ ctx.U s5 := fun u hu => by
            have huc := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
            exact mem_inter.mpr ⟨hsub4 (mem_sdiff.mpr ⟨huc, fun h4 => hunb0 (h34 (mem_inter.mpr ⟨hu3, h4⟩))⟩),
              hsub5 (mem_sdiff.mpr ⟨huc, fun h5 => hunb0 (h35 (mem_inter.mpr ⟨hu3, h5⟩))⟩)⟩
          exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45)
        exact ⟨hAc_sub_Us s3 hs3_w3 (hfree_of_cap1 s3 (by omega) hc3_le1), hsub4, hsub5⟩
    -- Now each of C3, C4, C5 sits in U of the other two => each ≤ 1 => 4 ≤ 3!
    have hc3_le1 : (ctx.A ctx.c_bo ∩ ctx.A s3).card ≤ 1 := by
      have hsub : ctx.A ctx.c_bo ∩ ctx.A s3 ⊆ ctx.U s4 ∩ ctx.U s5 := fun u hu => by
        have huc := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
        exact mem_inter.mpr ⟨hall_sub.2.1 (mem_sdiff.mpr ⟨huc, fun h4 => hunb0 (h34 (mem_inter.mpr ⟨hu3, h4⟩))⟩),
          hall_sub.2.2 (mem_sdiff.mpr ⟨huc, fun h5 => hunb0 (h35 (mem_inter.mpr ⟨hu3, h5⟩))⟩)⟩
      exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45)
    have hc4_le1 : (ctx.A ctx.c_bo ∩ ctx.A s4).card ≤ 1 := by
      have hsub : ctx.A ctx.c_bo ∩ ctx.A s4 ⊆ ctx.U s3 ∩ ctx.U s5 := fun u hu => by
        have huc := (mem_inter.mp hu).1; have hu4 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
        exact mem_inter.mpr ⟨hall_sub.1 (mem_sdiff.mpr ⟨huc, fun h3 => hunb0 (h34 (mem_inter.mpr ⟨h3, hu4⟩))⟩),
          hall_sub.2.2 (mem_sdiff.mpr ⟨huc, fun h5 => (by rw [card_eq_zero.mp hov0] : M45 = ∅) ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu4, h5⟩, hunb0⟩ |> notMem_empty u⟩)⟩
      exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw5 hs35)
    have hc5_le1 : (ctx.A ctx.c_bo ∩ ctx.A s5).card ≤ 1 := by
      have hsub : ctx.A ctx.c_bo ∩ ctx.A s5 ⊆ ctx.U s3 ∩ ctx.U s4 := fun u hu => by
        have huc := (mem_inter.mp hu).1; have hu5 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
        exact mem_inter.mpr ⟨hall_sub.1 (mem_sdiff.mpr ⟨huc, fun h3 => hunb0 (h35 (mem_inter.mpr ⟨h3, hu5⟩))⟩),
          hall_sub.2.1 (mem_sdiff.mpr ⟨huc, fun h4 => (by rw [card_eq_zero.mp hov0] : M45 = ∅) ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨h4, hu5⟩, hunb0⟩ |> notMem_empty u⟩)⟩
      exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw4 hs34)
    omega


set_option maxHeartbeats 600000 in
private lemma hidx3_l4_5_ov1 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl4_5 : ctx.load (ctx.ord 4) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (hall : ∀ v ∈ ctx.A (ctx.ord 3), ctx.score 3 v ≤ 4)
    (hov1 : ((ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5)) \ ctx.bstarNoS0).card = 1) : False := by
  obtain ⟨hw0, hw1, hord2_eq, hw2, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  set b0 := ctx.ord 0; set b1 := ctx.ord 1
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hsc3 : s3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc4 : s4 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc5 : s5 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  obtain ⟨h34, h35, hno3, hb0_sum_le6, hw3Low_s3, hw3Low_s4, hw3Low_s5, hsmLow_s3,
    hsmLow_le_w3Low, hsmLow_c_le, hv_w3low_s3, hQ3_not_smLow⟩ := ctx.hidx3_base_facts opt hn7 hw66 hl3 hl5 hall
  have hb0_card3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
  set M45 := (ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0
  set Q3 := (ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo
  change ctx.load s3 = 5 at hl3; change ctx.load s5 = 4 at hl5
  change ctx.A s3 ∩ ctx.A s4 ⊆ ctx.bstarNoS0 at h34
  change ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h35
  change ∀ v : Fin 13, ¬(s3 ∈ ctx.S v ∧ s4 ∈ ctx.S v ∧ s5 ∈ ctx.S v) at hno3
  change (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 6 at hb0_sum_le6
  change ctx.w3LowCnt s3 = 5 at hw3Low_s3
  change ctx.w3LowCnt s4 = ctx.load s4 - M45.card at hw3Low_s4
  change ctx.w3LowCnt s5 = 4 - M45.card at hw3Low_s5
  change ctx.smLowCnt s3 = 5 - Q3.card at hsmLow_s3
  change ctx.smLowCnt ctx.c_bo + Q3.card ≤ ctx.load ctx.c_bo at hsmLow_c_le
  change ∀ v ∈ ctx.A s3, v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 at hv_w3low_s3
  change ∀ v ∈ Q3, v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card at hQ3_not_smLow
  have hD1_eq := ctx.hD1_w3_eq_idx3 hn7 hw66 h34 h35
  change D1.card + 2 * M45.card + (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
    ctx.load s3 + ctx.load s4 + ctx.load s5 at hD1_eq
  have hW3_sum : ∑ c ∈ ctx.w3, ctx.load c = 5 + ctx.load s4 + 4 := by
    rw [hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; change ctx.load s3 + (ctx.load s4 + ctx.load s5) = _; omega
  have hstar := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).1
  change D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 20 at hstar
  have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
  have hbo_eq_U := ctx.hbo_eq_U hw66
  change ctx.load s4 = 5 at hl4_5
  change M45.card = 1 at hov1
  have hQ3_sub_U5 : Q3 ⊆ ctx.U s5 := fun v hv => by
    have hv3 := (mem_sdiff.mp (mem_inter.mp hv).1).1
    have hnb0 := (mem_sdiff.mp (mem_inter.mp hv).1).2
    have hns5 : s5 ∉ ctx.S v := fun h => hnb0 (h35 (mem_inter.mpr ⟨hv3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
    by_contra hU5
    exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv3 hns5 hU5 (hv_w3low_s3 v hv3)
      (Or.inl (hQ3_not_smLow v hv)) (by omega)
  have hQ3_le3 : Q3.card ≤ 3 := (card_le_card hQ3_sub_U5).trans (by change ctx.w s5 ≤ 3; omega)
  have htight : D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 20 := by omega
  have hb0_sum6 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
      (ctx.A s5 ∩ ctx.bstarNoS0).card = 6 := by omega
  have hAc_b0_0 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 0 := by omega
  have hb0_need_pos : ∀ v ∈ ctx.bstarNoS0, 1 ≤ ctx.need v := fun v hvb0 => by
    by_contra h0; push Not at h0
    have hv_not : ∀ c : Fin 6, c ∈ ({s3, s4, s5} : Finset (Fin 6)) → v ∉ ctx.A c := fun c _ hc => by
      have := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hc).2; omega
    have hsum4 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
        (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 4 := by
      have h1 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
          (ctx.A s5 ∩ ctx.bstarNoS0).card =
          ∑ x ∈ ctx.bstarNoS0.erase v, ((if s3 ∈ ctx.S x then 1 else 0) + (if s4 ∈ ctx.S x then 1 else 0) +
            (if s5 ∈ ctx.S x then 1 else 0)) := by
        simp only [sum_add_distrib]
        have hf : ∀ c : Fin 6, c ∈ ({s3, s4, s5} : Finset (Fin 6)) →
            (ctx.A c ∩ ctx.bstarNoS0).card = ∑ x ∈ ctx.bstarNoS0.erase v, if c ∈ ctx.S x then 1 else 0 := fun c hc => by
          rw [← card_filter]; congr 1; ext x; simp only [A, mem_filter, mem_inter, mem_erase, mem_univ, true_and]
          constructor
          · rintro ⟨hxc, hxb⟩; exact ⟨⟨fun e => hv_not c hc (e ▸ mem_filter.mpr ⟨mem_univ _, hxc⟩), hxb⟩, hxc⟩
          · rintro ⟨⟨_, hxb⟩, hxc⟩; exact ⟨hxc, hxb⟩
        rw [hf s3 (by simp), hf s4 (by simp), hf s5 (by simp)]
      rw [h1]
      calc _ ≤ ∑ _x ∈ ctx.bstarNoS0.erase v, 2 := sum_le_sum fun x _ => by have := hno3 x; split_ifs <;> tauto <;> omega
        _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvb0, hb0_card3]
    omega
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < ctx.bstarNoS0.card)
  have hd3_s0 : ctx.d3 ctx.s0 ≤ 2 := ctx.hd3_s0_le2_of_b0_need_pos hv0 (hb0_need_pos v0 hv0)
  have hsum5 : ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.k_bo = 5 := by
    have h := ctx.hsum_load_w66_eq opt hn7 hw66; change ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.load s3 + ctx.load s4 + ctx.load s5 + ctx.k_bo = _ at h; rw [if_neg (by omega)] at h; omega
  obtain ⟨hdj_Ac, hdj_Uc, hsm_c0, hu_w3⟩ := ctx.htight_w66_props opt hn7 hw66 htight hb0_need_pos hAc_b0_0
  have hAc_dj_M45 : Disjoint (ctx.A ctx.c_bo) M45 := disjoint_left.mpr fun u huc huM => by
    have hw1 := hu_w3 u huc
    have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp huM).1).1).2
    have h5 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp huM).1).2).2
    have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h4, hs4_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h5, hs5_w3⟩)))
    rw [card_pair hs45] at hc; omega
  -- Split Case (a): smLowCnt s5 + 1 ≤ smLowCnt s3 vs Case (b): smLowCnt s3 ≤ smLowCnt s5
  by_cases hca : ctx.smLowCnt s5 + 1 ≤ ctx.smLowCnt s3
  · have hA3_sub : ctx.A s3 ⊆ ctx.A s5 ∪ ctx.U s5 := fun v hv => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv
        (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (hv_w3low_s3 v hv) (Or.inr hca) (by omega)
    have h35_ge2 : 2 ≤ (ctx.A s3 ∩ ctx.A s5).card := by
      have h1 : ctx.A s3 \ ctx.A s5 ⊆ ctx.U s5 := fun v hv => (mem_union.mp (hA3_sub (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
      have h2 := card_le_card h1; change _ ≤ ctx.w s5 at h2
      have h3 := card_sdiff_add_card_inter (ctx.A s3) (ctx.A s5); change _ + _ = ctx.load s3 at h3; omega
    have hA3b0_ge2 : 2 ≤ (ctx.A s3 ∩ ctx.bstarNoS0).card :=
      h35_ge2.trans (card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, h35 hv⟩)
    have hA5b0_ge2 : 2 ≤ (ctx.A s5 ∩ ctx.bstarNoS0).card :=
      h35_ge2.trans (card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).2, h35 hv⟩)
    have hsm3_ge2 : 2 ≤ ctx.smLowCnt s3 :=
      hA3b0_ge2.trans (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inl (mem_inter.mp hv).2⟩)
    have hsm5_ge2 : 2 ≤ ctx.smLowCnt s5 :=
      hA5b0_ge2.trans (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hv).1).2, Or.inl (mem_inter.mp hv).2⟩)
    -- Pick v3 ∈ A s3 ∩ b0: v3 ∉ A c_bo ∪ U c_bo!
    obtain ⟨v3, hv3⟩ := card_pos.mp (by omega : 0 < (ctx.A s3 ∩ ctx.bstarNoS0).card)
    obtain ⟨v5, hv5⟩ := card_pos.mp (by omega : 0 < (ctx.A s5 ∩ ctx.bstarNoS0).card)
    by_cases hlc2 : ctx.load ctx.c_bo ≤ 2
    · exact ctx.move1_E1_n7 opt hn7 hsc3 (mem_inter.mp hv3).1
        (fun h => disjoint_left.mp hdj_Ac (mem_filter.mpr ⟨mem_univ _, h⟩) (mem_inter.mp hv3).2)
        (ctx.hnot_forbid_of_small_n7 hc_sm (hb0_need_pos v3 (mem_inter.mp hv3).2) (fun h => disjoint_left.mp hdj_Uc h (mem_inter.mp hv3).2))
        (by dsimp only [Lval]; omega)
    by_cases hlc3 : ctx.load ctx.c_bo = 3
    · exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 hl3 (mem_inter.mp hv3).1
        (fun h => disjoint_left.mp hdj_Ac (mem_filter.mpr ⟨mem_univ _, h⟩) (mem_inter.mp hv3).2)
        (fun h => disjoint_left.mp hdj_Uc h (mem_inter.mp hv3).2) (Or.inr (by omega))
    have hlc4 : ctx.load ctx.c_bo = 4 := by omega
    -- Both s3 and s5 hit b0 => A c_bo \ A s3 ⊆ U s3 and A c_bo \ A s5 ⊆ U s5!
    have hAc_sub3 : ctx.A ctx.c_bo \ ctx.A s3 ⊆ ctx.U s3 := fun u hu => by
      by_contra hU3
      exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs3_w3 (mem_inter.mp hv3).1
        (fun h => disjoint_left.mp hdj_Ac (mem_filter.mpr ⟨mem_univ _, h⟩) (mem_inter.mp hv3).2)
        (fun h => disjoint_left.mp hdj_Uc h (mem_inter.mp hv3).2) (Or.inl (mem_inter.mp hv3).2) (Or.inl (mem_inter.mp hv3).2)
        (mem_sdiff.mp hu).1 (fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _, h⟩)) hU3
        (disjoint_left.mp hdj_Ac (mem_sdiff.mp hu).1) (hu_w3 u (mem_sdiff.mp hu).1) (by omega)
    have hAc_sub5 : ctx.A ctx.c_bo \ ctx.A s5 ⊆ ctx.U s5 := fun u hu => by
      by_contra hU5
      exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs5_w3 (mem_inter.mp hv5).1
        (fun h => disjoint_left.mp hdj_Ac (mem_filter.mpr ⟨mem_univ _, h⟩) (mem_inter.mp hv5).2)
        (fun h => disjoint_left.mp hdj_Uc h (mem_inter.mp hv5).2) (Or.inl (mem_inter.mp hv5).2) (Or.inl (mem_inter.mp hv5).2)
        (mem_sdiff.mp hu).1 (fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _, h⟩)) hU5
        (disjoint_left.mp hdj_Ac (mem_sdiff.mp hu).1) (hu_w3 u (mem_sdiff.mp hu).1) (by omega)
    have hc4_le1 : (ctx.A ctx.c_bo ∩ ctx.A s4).card ≤ 1 := by
      have hsub : ctx.A ctx.c_bo ∩ ctx.A s4 ⊆ ctx.U s3 ∩ ctx.U s5 := fun u hu => by
        have huc := (mem_inter.mp hu).1; have hu4 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
        exact mem_inter.mpr ⟨hAc_sub3 (mem_sdiff.mpr ⟨huc, fun h3 => hunb0 (h34 (mem_inter.mpr ⟨h3, hu4⟩))⟩),
          hAc_sub5 (mem_sdiff.mpr ⟨huc, fun h5 => disjoint_left.mp hAc_dj_M45 huc (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu4, h5⟩, hunb0⟩)⟩)⟩
      exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw5 hs35)
    -- Partition A c_bo into C3, C4, C5!
    have hAc_part : (ctx.A ctx.c_bo ∩ ctx.A s3).card + (ctx.A ctx.c_bo ∩ ctx.A s4).card +
        (ctx.A ctx.c_bo ∩ ctx.A s5).card = 4 := by
      have h1 : ∀ u ∈ ctx.A ctx.c_bo, (if s3 ∈ ctx.S u then 1 else 0) + (if s4 ∈ ctx.S u then 1 else 0) +
          (if s5 ∈ ctx.S u then 1 else 0) = 1 := fun u hu => by
        have hw1 := hu_w3 u hu
        have hsum : (ctx.S u ∩ ctx.w3).card = (if s3 ∈ ctx.S u then 1 else 0) + (if s4 ∈ ctx.S u then 1 else 0) +
            (if s5 ∈ ctx.S u then 1 else 0) := by
          have : (ctx.S u ∩ ctx.w3).card = ∑ c ∈ ctx.w3, if c ∈ ctx.S u then 1 else 0 := by
            rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
          rw [this, hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; ring
        omega
      have htot : ∑ u ∈ ctx.A ctx.c_bo, ((if s3 ∈ ctx.S u then 1 else 0) + (if s4 ∈ ctx.S u then 1 else 0) +
          (if s5 ∈ ctx.S u then 1 else 0)) = 4 := by
        rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]; exact hlc4
      simp only [sum_add_distrib] at htot
      have hf : ∀ c : Fin 6, ∑ u ∈ ctx.A ctx.c_bo, (if c ∈ ctx.S u then 1 else 0) = (ctx.A ctx.c_bo ∩ ctx.A c).card := fun c => by
        rw [← card_filter]; congr 1; ext u; simp [A, mem_filter, mem_inter]
      rw [hf s3, hf s4, hf s5] at htot; exact htot
    -- Also |A c_bo ∩ A s5| ≤ |A s5 \ (b0 ∪ M45)| = 4 - |A s5 ∩ b0| - 1 ≤ 1!
    have hc5_le1 : (ctx.A ctx.c_bo ∩ ctx.A s5).card ≤ 1 := by
      have hsub : ctx.A ctx.c_bo ∩ ctx.A s5 ⊆ (ctx.A s5 \ ctx.bstarNoS0) \ M45 := fun u hu =>
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hu).2, disjoint_left.mp hdj_Ac (mem_inter.mp hu).1⟩,
          disjoint_left.mp hAc_dj_M45 (mem_inter.mp hu).1⟩
      have hc := card_le_card hsub
      have hsp1 := card_sdiff_add_card_inter (ctx.A s5) ctx.bstarNoS0; change _ + _ = ctx.load s5 at hsp1
      have hsubM : M45 ⊆ ctx.A s5 \ ctx.bstarNoS0 := fun u hu => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hu).1).2, (mem_sdiff.mp hu).2⟩
      have hsp2 := card_sdiff_add_card_eq_card hsubM; omega
    have hc3_ge2 : 2 ≤ (ctx.A ctx.c_bo ∩ ctx.A s3).card := by omega
    -- Now s4 MUST have a free vertex v4 ∈ A s4 \ (M45 ∪ A c_bo ∪ U c_bo) (since k_bo ≤ 1, |A s4 \ M45| = 4, |C4| ≤ 1)!
    have hfree4 : ∃ v ∈ ctx.A s4 \ M45, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := by
      have hpos : 0 < (((ctx.A s4 \ M45) \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).card := by
        have hsubM : M45 ⊆ ctx.A s4 := sdiff_subset.trans inter_subset_left
        have h1 := card_sdiff_add_card_eq_card hsubM; change _ + _ = ctx.load s4 at h1
        have h2 := card_sdiff_add_card_inter (ctx.A s4 \ M45) (ctx.A ctx.c_bo)
        have h2b : ((ctx.A s4 \ M45) ∩ ctx.A ctx.c_bo).card ≤ (ctx.A ctx.c_bo ∩ ctx.A s4).card :=
          card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).1⟩
        have h3 := card_sdiff_add_card_inter ((ctx.A s4 \ M45) \ ctx.A ctx.c_bo) (ctx.U ctx.c_bo)
        have h3b : (((ctx.A s4 \ M45) \ ctx.A ctx.c_bo) ∩ ctx.U ctx.c_bo).card ≤ ctx.k_bo :=
          card_le_card fun x hx => mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hx).2,
            ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1).2)⟩
        omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact ⟨v, (mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
    obtain ⟨v4, hv4_m, hv4_nc, hv4_nUc⟩ := hfree4
    have hv4_A4 := (mem_sdiff.mp hv4_m).1
    have hv4_w3 : v4 ∈ ctx.bstarNoS0 ∨ (ctx.S v4 ∩ ctx.w3).card ≤ 1 := by
      by_cases hb : v4 ∈ ctx.bstarNoS0
      · exact Or.inl hb
      · refine Or.inr ?_
        have hsub : ctx.S v4 ∩ ctx.w3 ⊆ {s4} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
          rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, hv4_A4⟩)) hb
          · rfl
          · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv4_A4, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩, hb⟩) (mem_sdiff.mp hv4_m).2
        exact (card_le_card hsub).trans (by simp)
    have hv4_sm : v4 ∈ ctx.bstarNoS0 ∨ (ctx.S v4 ∩ ctx.small).card ≤ 1 := by
      rcases hv4_w3 with hb | hw1
      · exact Or.inl hb
      · refine Or.inr ?_
        have heq : ctx.S v4 ∩ ctx.small = ctx.S v4 ∩ ctx.w3 := by
          ext c; simp only [mem_inter, hsm_eq, hw3_eq, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hcS, rfl | h⟩; exact absurd (mem_filter.mpr ⟨mem_univ v4, hcS⟩) hv4_nc; exact ⟨hcS, h⟩
          · rintro ⟨hcS, h⟩; exact ⟨hcS, Or.inr h⟩
        rw [heq]; exact hw1
    have hsm4_pos : 1 ≤ ctx.smLowCnt s4 := card_pos.mpr ⟨v4, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv4_A4).2, hv4_sm⟩⟩
    have hC3_sub : ctx.A ctx.c_bo ∩ ctx.A s3 ⊆ ctx.U s4 ∩ ctx.U s5 := fun u hu => by
      have huc := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
      refine mem_inter.mpr ⟨?_, hAc_sub5 (mem_sdiff.mpr ⟨huc, fun h5 => hunb0 (h35 (mem_inter.mpr ⟨hu3, h5⟩))⟩)⟩
      by_contra hU4
      exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs4_w3 hv4_A4 (fun h => hv4_nc (mem_filter.mpr ⟨mem_univ _, h⟩)) hv4_nUc
        hv4_sm hv4_w3 huc (fun h => hunb0 (h34 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))) hU4 hunb0
        (hu_w3 u huc) (by omega)
    have hc := (card_le_card hC3_sub).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45); omega
  · -- 7c1 Case (b): smLowCnt s3 ≤ smLowCnt s5 ≤ 3 => Q3.card ≥ 2!
    have hsm5_le3 : ctx.smLowCnt s5 ≤ 3 := (hsmLow_le_w3Low s5).trans (by omega)
    have hQ3_ge2 : 2 ≤ Q3.card := by omega
    -- Find a free v4 ∈ (A s4 \ M45) \ (A c_bo ∪ U c_bo)!
    -- Note: |(A s4 \ M45) ∩ A c_bo| ≤ load c_bo - Q3.card (since Q3 ⊆ A c_bo ∩ A s3 disjoint from A s4 \ b0!),
    -- AND k_bo ≤ 5 - load c_bo => |(A s4 \ M45) ∩ (A c_bo ∪ U c_bo)| ≤ 5 - Q3.card ≤ 3 < 4 = |A s4 \ M45|!
    have hfree4 : ∃ v ∈ ctx.A s4 \ M45, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := by
      have hpos : 0 < (((ctx.A s4 \ M45) \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).card := by
        have hsubM : M45 ⊆ ctx.A s4 := sdiff_subset.trans inter_subset_left
        have h1 := card_sdiff_add_card_eq_card hsubM; change _ + _ = ctx.load s4 at h1
        have h2 := card_sdiff_add_card_inter (ctx.A s4 \ M45) (ctx.A ctx.c_bo)
        have hdjQ : Disjoint ((ctx.A s4 \ M45) ∩ ctx.A ctx.c_bo) Q3 := disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h2).1).2 (h34 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h2).1).1, (mem_sdiff.mp (mem_inter.mp h1).1).1⟩))
        have hsubc : ((ctx.A s4 \ M45) ∩ ctx.A ctx.c_bo) ∪ Q3 ⊆ ctx.A ctx.c_bo :=
          union_subset inter_subset_right inter_subset_right
        have h2b := card_le_card hsubc; rw [card_union_of_disjoint hdjQ] at h2b
        have h3 := card_sdiff_add_card_inter ((ctx.A s4 \ M45) \ ctx.A ctx.c_bo) (ctx.U ctx.c_bo)
        have h3b : (((ctx.A s4 \ M45) \ ctx.A ctx.c_bo) ∩ ctx.U ctx.c_bo).card ≤ ctx.k_bo :=
          card_le_card fun x hx => mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hx).2,
            ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1).2)⟩
        change _ + _ ≤ ctx.load ctx.c_bo at h2b; omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact ⟨v, (mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
    obtain ⟨v4, hv4_m, hv4_nc, hv4_nUc⟩ := hfree4
    have hv4_A4 := (mem_sdiff.mp hv4_m).1
    have hv4_w3 : v4 ∈ ctx.bstarNoS0 ∨ (ctx.S v4 ∩ ctx.w3).card ≤ 1 := by
      by_cases hb : v4 ∈ ctx.bstarNoS0
      · exact Or.inl hb
      · refine Or.inr ?_
        have hsub : ctx.S v4 ∩ ctx.w3 ⊆ {s4} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
          rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, hv4_A4⟩)) hb
          · rfl
          · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv4_A4, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩, hb⟩) (mem_sdiff.mp hv4_m).2
        exact (card_le_card hsub).trans (by simp)
    have hv4_sm : v4 ∈ ctx.bstarNoS0 ∨ (ctx.S v4 ∩ ctx.small).card ≤ 1 := by
      rcases hv4_w3 with hb | hw1
      · exact Or.inl hb
      · refine Or.inr ?_
        have heq : ctx.S v4 ∩ ctx.small = ctx.S v4 ∩ ctx.w3 := by
          ext c; simp only [mem_inter, hsm_eq, hw3_eq, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hcS, rfl | h⟩; exact absurd (mem_filter.mpr ⟨mem_univ v4, hcS⟩) hv4_nc; exact ⟨hcS, h⟩
          · rintro ⟨hcS, h⟩; exact ⟨hcS, Or.inr h⟩
        rw [heq]; exact hw1
    have hsm4_pos : 1 ≤ ctx.smLowCnt s4 := card_pos.mpr ⟨v4, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv4_A4).2, hv4_sm⟩⟩
    have hQ3_sub45 : Q3 ⊆ ctx.U s4 ∩ ctx.U s5 := fun u hu => by
      have hu3 := (mem_sdiff.mp (mem_inter.mp hu).1).1
      have hunb0 := (mem_sdiff.mp (mem_inter.mp hu).1).2
      have huc := (mem_inter.mp hu).2
      refine mem_inter.mpr ⟨?_, hQ3_sub_U5 hu⟩
      by_contra hU4
      exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs4_w3 hv4_A4 (fun h => hv4_nc (mem_filter.mpr ⟨mem_univ _, h⟩)) hv4_nUc
        hv4_sm hv4_w3 huc (fun h => hunb0 (h34 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))) hU4 hunb0
        (hu_w3 u huc) (by omega)
    have hc := (card_le_card hQ3_sub45).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45); omega


set_option maxHeartbeats 600000 in
private lemma hidx3_l4_5_ov2_b (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl4_5 : ctx.load (ctx.ord 4) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (hall : ∀ v ∈ ctx.A (ctx.ord 3), ctx.score 3 v ≤ 4)
    (hov2 : ((ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5)) \ ctx.bstarNoS0).card = 2)
    (hcb : ctx.smLowCnt (ctx.ord 3) ≤ ctx.smLowCnt (ctx.ord 5)) : False := by
  obtain ⟨hw0, hw1, hord2_eq, hw2, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  set b0 := ctx.ord 0; set b1 := ctx.ord 1
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hsc3 : s3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc4 : s4 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc5 : s5 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  obtain ⟨h34, h35, hno3, hb0_sum_le6, hw3Low_s3, hw3Low_s4, hw3Low_s5, hsmLow_s3,
    hsmLow_le_w3Low, hsmLow_c_le, hv_w3low_s3, hQ3_not_smLow⟩ := ctx.hidx3_base_facts opt hn7 hw66 hl3 hl5 hall
  have hb0_card3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
  set M45 := (ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0
  set Q3 := (ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo
  change ctx.load s3 = 5 at hl3; change ctx.load s5 = 4 at hl5
  change ctx.A s3 ∩ ctx.A s4 ⊆ ctx.bstarNoS0 at h34
  change ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h35
  change ∀ v : Fin 13, ¬(s3 ∈ ctx.S v ∧ s4 ∈ ctx.S v ∧ s5 ∈ ctx.S v) at hno3
  change (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 6 at hb0_sum_le6
  change ctx.w3LowCnt s3 = 5 at hw3Low_s3
  change ctx.w3LowCnt s4 = ctx.load s4 - M45.card at hw3Low_s4
  change ctx.w3LowCnt s5 = 4 - M45.card at hw3Low_s5
  change ctx.smLowCnt s3 = 5 - Q3.card at hsmLow_s3
  change ctx.smLowCnt ctx.c_bo + Q3.card ≤ ctx.load ctx.c_bo at hsmLow_c_le
  change ∀ v ∈ ctx.A s3, v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 at hv_w3low_s3
  change ∀ v ∈ Q3, v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card at hQ3_not_smLow
  have hD1_eq := ctx.hD1_w3_eq_idx3 hn7 hw66 h34 h35
  change D1.card + 2 * M45.card + (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
    ctx.load s3 + ctx.load s4 + ctx.load s5 at hD1_eq
  have hW3_sum : ∑ c ∈ ctx.w3, ctx.load c = 5 + ctx.load s4 + 4 := by
    rw [hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; change ctx.load s3 + (ctx.load s4 + ctx.load s5) = _; omega
  have hstar := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).1
  change D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 20 at hstar
  have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
  have hbo_eq_U := ctx.hbo_eq_U hw66
  change ctx.load s4 = 5 at hl4_5
  change M45.card = 2 at hov2
  have hsm5_le2 : ctx.smLowCnt s5 ≤ 2 := (hsmLow_le_w3Low s5).trans (by omega)
  have hQ3_sub_U5 : Q3 ⊆ ctx.U s5 := fun v hv => by
    have hv3 := (mem_sdiff.mp (mem_inter.mp hv).1).1
    have hnb0 := (mem_sdiff.mp (mem_inter.mp hv).1).2
    have hns5 : s5 ∉ ctx.S v := fun h => hnb0 (h35 (mem_inter.mpr ⟨hv3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
    by_contra hU5
    exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv3 hns5 hU5 (hv_w3low_s3 v hv3)
      (Or.inl (hQ3_not_smLow v hv)) (by omega)
  have hQ3_le3 : Q3.card ≤ 3 := (card_le_card hQ3_sub_U5).trans (by change ctx.w s5 ≤ 3; omega)
  change ctx.smLowCnt s3 ≤ ctx.smLowCnt s5 at hcb
  have hQ3_3 : Q3.card = 3 := by omega
  have hQ3_eq_U5 : Q3 = ctx.U s5 := eq_of_subset_of_card_le hQ3_sub_U5 (by change ctx.w s5 ≤ _; omega)
  have hsm_c_le : ctx.smLowCnt ctx.c_bo ≤ ctx.load ctx.c_bo - 3 := by omega
  have hlc_ge3 : 3 ≤ ctx.load ctx.c_bo := by omega
  -- Q3 ⊆ A c_bo is disjoint from A s4 (since Q3 ⊆ A s3 \ b0 and A s3 ∩ A s4 ⊆ b0)!
  have hQ3_dj_A4 : Disjoint Q3 (ctx.A s4) := disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp (mem_inter.mp h1).1).2 (h34 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h1).1).1, h2⟩))
  have hQ3_w3_1 : ∀ u ∈ Q3, (ctx.S u ∩ ctx.w3).card = 1 := fun u hu => by
    have hu3 := (mem_sdiff.mp (mem_inter.mp hu).1).1
    have hnb0 := (mem_sdiff.mp (mem_inter.mp hu).1).2
    have hle1 : (ctx.S u ∩ ctx.w3).card ≤ 1 := (hv_w3low_s3 u hu3).resolve_left hnb0
    have hge1 : 1 ≤ (ctx.S u ∩ ctx.w3).card := card_pos.mpr ⟨s3, mem_inter.mpr ⟨(mem_filter.mp hu3).2, hs3_w3⟩⟩
    omega
  -- Case load c_bo = 3: A c_bo = Q3 => smLowCnt c_bo = 0, A s4 ∩ A c_bo = ∅, smLowCnt s4 = 3 => move1_w3_to_cbo_Ew3_n7!
  by_cases hlc3 : ctx.load ctx.c_bo = 3
  · have hAc_eq_Q3 : ctx.A ctx.c_bo = Q3 := (eq_of_subset_of_card_le inter_subset_right (by change ctx.load ctx.c_bo ≤ Q3.card; omega)).symm
    have hsm4_ge3 : 3 ≤ ctx.smLowCnt s4 := by
      have hsub : ctx.A s4 \ M45 ⊆ Finset.univ.filter fun x : Fin 13 => s4 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1) :=
        fun x hx => by
          have hx4 := (mem_sdiff.mp hx).1
          refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx4).2, ?_⟩
          by_cases hb : x ∈ ctx.bstarNoS0
          · exact Or.inl hb
          · refine Or.inr ?_
            have hsub1 : ctx.S x ∩ ctx.small ⊆ {s4} := fun c hc => by
              have hcS := (mem_inter.mp hc).1; have hcsm := (mem_inter.mp hc).2
              rw [hsm_eq] at hcsm; simp only [mem_insert, mem_singleton] at hcsm ⊢
              rcases hcsm with rfl | rfl | rfl | rfl
              · exact absurd hx4 (disjoint_left.mp hQ3_dj_A4 (hAc_eq_Q3 ▸ mem_filter.mpr ⟨mem_univ _, hcS⟩))
              · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, hx4⟩)) hb
              · rfl
              · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx4, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩, hb⟩) (mem_sdiff.mp hx).2
            exact (card_le_card hsub1).trans (by simp)
      have hc : (ctx.A s4 \ M45).card ≤ ctx.smLowCnt s4 := card_le_card hsub
      have h1 := card_sdiff_add_card_eq_card (show M45 ⊆ ctx.A s4 from sdiff_subset.trans inter_subset_left)
      change _ + _ = ctx.load s4 at h1; omega
    have hex : (ctx.A s4 \ ctx.U ctx.c_bo).Nonempty := by
      refine card_pos.mp ?_
      have h1 := card_sdiff_add_card_inter (ctx.A s4) (ctx.U ctx.c_bo); change _ + _ = ctx.load s4 at h1
      have h2 : (ctx.A s4 ∩ ctx.U ctx.c_bo).card ≤ 4 := (card_le_card inter_subset_right).trans (by change ctx.w ctx.c_bo ≤ 4; omega)
      omega
    obtain ⟨v, hv⟩ := hex
    exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs4_w3 hl4_5 (mem_sdiff.mp hv).1
      (fun h => disjoint_left.mp hQ3_dj_A4 (hAc_eq_Q3 ▸ mem_filter.mpr ⟨mem_univ _, h⟩) (mem_sdiff.mp hv).1)
      (mem_sdiff.mp hv).2 (Or.inr (by omega))
  -- Case load c_bo = 4: |A c_bo \ Q3| = 1, k_bo ≤ 2, smLowCnt c_bo ≤ 1, smLowCnt s4 ≥ 2!
  have hlc4 : ctx.load ctx.c_bo = 4 := by omega
  have hkbo_le2 : ctx.k_bo ≤ 2 := by
    have h := ctx.hsum_load_w66_eq opt hn7 hw66; change ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.load s3 + ctx.load s4 + ctx.load s5 + ctx.k_bo = _ at h; split_ifs at h <;> omega
  have hA4_cap_c_le1 : (ctx.A s4 ∩ ctx.A ctx.c_bo).card ≤ 1 := by
    have hsub : ctx.A s4 ∩ ctx.A ctx.c_bo ⊆ ctx.A ctx.c_bo \ Q3 := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hQ => disjoint_left.mp hQ3_dj_A4 hQ (mem_inter.mp hx).1⟩
    have hc := card_le_card hsub
    have h1 := card_sdiff_add_card_eq_card (show Q3 ⊆ ctx.A ctx.c_bo from inter_subset_right)
    change _ + _ = ctx.load ctx.c_bo at h1; omega
  have hsm4_ge2 : 2 ≤ ctx.smLowCnt s4 := by
    have hsub : (ctx.A s4 \ M45) \ ctx.A ctx.c_bo ⊆
        Finset.univ.filter fun x : Fin 13 => s4 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1) :=
      fun x hx => by
        have hx4 := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
        have hxnm := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
        have hxnc := (mem_sdiff.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx4).2, ?_⟩
        by_cases hb : x ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hsub1 : ctx.S x ∩ ctx.small ⊆ {s4} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcsm := (mem_inter.mp hc).2
            rw [hsm_eq] at hcsm; simp only [mem_insert, mem_singleton] at hcsm ⊢
            rcases hcsm with rfl | rfl | rfl | rfl
            · exact absurd (mem_filter.mpr ⟨mem_univ x, hcS⟩) hxnc
            · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, hx4⟩)) hb
            · rfl
            · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx4, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩, hb⟩) hxnm
          exact (card_le_card hsub1).trans (by simp)
    have hc : ((ctx.A s4 \ M45) \ ctx.A ctx.c_bo).card ≤ ctx.smLowCnt s4 := card_le_card hsub
    have h1 := card_sdiff_add_card_eq_card (show M45 ⊆ ctx.A s4 from sdiff_subset.trans inter_subset_left)
    change _ + _ = ctx.load s4 at h1
    have h2 := card_sdiff_add_card_inter (ctx.A s4 \ M45) (ctx.A ctx.c_bo)
    have h2b : ((ctx.A s4 \ M45) ∩ ctx.A ctx.c_bo).card ≤ (ctx.A s4 ∩ ctx.A ctx.c_bo).card :=
      card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
    omega
  -- Find v ∈ A s4 \ (A c_bo ∪ U c_bo) (card ≥ 5 - 1 - 2 = 2)!
  have hex_v : ((ctx.A s4 \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).Nonempty := by
    refine card_pos.mp ?_
    have h1 := card_sdiff_add_card_inter (ctx.A s4) (ctx.A ctx.c_bo); change _ + _ = ctx.load s4 at h1
    have h2 := card_sdiff_add_card_inter (ctx.A s4 \ ctx.A ctx.c_bo) (ctx.U ctx.c_bo)
    have h3 : ((ctx.A s4 \ ctx.A ctx.c_bo) ∩ ctx.U ctx.c_bo).card ≤ ctx.k_bo :=
      card_le_card fun x hx => mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hx).2,
        ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).2)⟩
    omega
  obtain ⟨v, hv⟩ := hex_v
  have hv4 := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
  have hvnc := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
  have hvnUc := (mem_sdiff.mp hv).2
  -- Every u ∈ Q3 must be in U s4 (via swap_w3_cbo_E7_n7 if v ∉ M45, or swap_w3_cbo_E78_n7 if v ∈ M45) => Q3 ⊆ U s4 ∩ U s5 (3 ≤ 1)!
  have hQ3_sub_U4 : Q3 ⊆ ctx.U s4 := fun u hu => by
    have hu3 := (mem_sdiff.mp (mem_inter.mp hu).1).1
    have hunb0 := (mem_sdiff.mp (mem_inter.mp hu).1).2
    have huc := (mem_inter.mp hu).2
    have huns4 : s4 ∉ ctx.S u := fun h => hunb0 (h34 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
    have huns5 : s5 ∉ ctx.S u := fun h => hunb0 (h35 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
    by_contra hnotU4
    by_cases hvM : v ∈ M45
    · have hvnb0 := (mem_sdiff.mp hvM).2
      have hv5 := (mem_inter.mp (mem_sdiff.mp hvM).1).2
      have hvns3 : s3 ∉ ctx.S v := fun h => hvnb0 (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hv4⟩))
      exact ctx.swap_w3_cbo_E78_n7 opt hn7 hw66 hs4_w3 hs5_w3 hs3_w3 hs45 hs34.symm hs35.symm
        hvnb0 (mem_filter.mp hv4).2 (mem_filter.mp hv5).2 (fun h => hvnc (mem_filter.mpr ⟨mem_univ _, h⟩)) hvnUc hvns3
        hunb0 (mem_filter.mp huc).2 (mem_filter.mp hu3).2 huns4 huns5 hnotU4 (Or.inl (by omega))
    · have hv_w3 : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 := by
        by_cases hb : v ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hsub1 : ctx.S v ∩ ctx.w3 ⊆ {s4} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
            rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
            rcases hcw with rfl | rfl | rfl
            · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, hv4⟩)) hb
            · rfl
            · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv4, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩, hb⟩) hvM
          exact (card_le_card hsub1).trans (by simp)
      have hv_sm : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1 := by
        rcases hv_w3 with hb | hw1
        · exact Or.inl hb
        · refine Or.inr ?_
          have heq : ctx.S v ∩ ctx.small = ctx.S v ∩ ctx.w3 := by
            ext c; simp only [mem_inter, hsm_eq, hw3_eq, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hcS, rfl | h⟩; exact absurd (mem_filter.mpr ⟨mem_univ v, hcS⟩) hvnc; exact ⟨hcS, h⟩
            · rintro ⟨hcS, h⟩; exact ⟨hcS, Or.inr h⟩
          rw [heq]; exact hw1
      exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs4_w3 hv4 (fun h => hvnc (mem_filter.mpr ⟨mem_univ _, h⟩)) hvnUc
        hv_sm hv_w3 huc huns4 hnotU4 hunb0 (hQ3_w3_1 u hu) (by omega)
  have hc := (card_le_card (subset_inter hQ3_sub_U4 hQ3_sub_U5)).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45); omega


set_option maxHeartbeats 600000 in
private lemma hidx3_l4_5_ov2_a (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl4_5 : ctx.load (ctx.ord 4) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (hall : ∀ v ∈ ctx.A (ctx.ord 3), ctx.score 3 v ≤ 4)
    (hov2 : ((ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5)) \ ctx.bstarNoS0).card = 2)
    (hcb : ¬ctx.smLowCnt (ctx.ord 3) ≤ ctx.smLowCnt (ctx.ord 5)) : False := by
  obtain ⟨hw0, hw1, hord2_eq, hw2, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  set b0 := ctx.ord 0; set b1 := ctx.ord 1
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hsc3 : s3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc4 : s4 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc5 : s5 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  obtain ⟨h34, h35, hno3, hb0_sum_le6, hw3Low_s3, hw3Low_s4, hw3Low_s5, hsmLow_s3,
    hsmLow_le_w3Low, hsmLow_c_le, hv_w3low_s3, hQ3_not_smLow⟩ := ctx.hidx3_base_facts opt hn7 hw66 hl3 hl5 hall
  have hb0_card3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
  set M45 := (ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0
  set Q3 := (ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo
  change ctx.load s3 = 5 at hl3; change ctx.load s5 = 4 at hl5
  change ctx.A s3 ∩ ctx.A s4 ⊆ ctx.bstarNoS0 at h34
  change ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h35
  change ∀ v : Fin 13, ¬(s3 ∈ ctx.S v ∧ s4 ∈ ctx.S v ∧ s5 ∈ ctx.S v) at hno3
  change (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 6 at hb0_sum_le6
  change ctx.w3LowCnt s3 = 5 at hw3Low_s3
  change ctx.w3LowCnt s4 = ctx.load s4 - M45.card at hw3Low_s4
  change ctx.w3LowCnt s5 = 4 - M45.card at hw3Low_s5
  change ctx.smLowCnt s3 = 5 - Q3.card at hsmLow_s3
  change ctx.smLowCnt ctx.c_bo + Q3.card ≤ ctx.load ctx.c_bo at hsmLow_c_le
  change ∀ v ∈ ctx.A s3, v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 at hv_w3low_s3
  change ∀ v ∈ Q3, v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card at hQ3_not_smLow
  have hD1_eq := ctx.hD1_w3_eq_idx3 hn7 hw66 h34 h35
  change D1.card + 2 * M45.card + (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
    ctx.load s3 + ctx.load s4 + ctx.load s5 at hD1_eq
  have hW3_sum : ∑ c ∈ ctx.w3, ctx.load c = 5 + ctx.load s4 + 4 := by
    rw [hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; change ctx.load s3 + (ctx.load s4 + ctx.load s5) = _; omega
  have hstar := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).1
  change D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 20 at hstar
  have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
  have hbo_eq_U := ctx.hbo_eq_U hw66
  change ctx.load s4 = 5 at hl4_5
  change M45.card = 2 at hov2
  have hsm5_le2 : ctx.smLowCnt s5 ≤ 2 := (hsmLow_le_w3Low s5).trans (by omega)
  have hQ3_sub_U5 : Q3 ⊆ ctx.U s5 := fun v hv => by
    have hv3 := (mem_sdiff.mp (mem_inter.mp hv).1).1
    have hnb0 := (mem_sdiff.mp (mem_inter.mp hv).1).2
    have hns5 : s5 ∉ ctx.S v := fun h => hnb0 (h35 (mem_inter.mpr ⟨hv3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
    by_contra hU5
    exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv3 hns5 hU5 (hv_w3low_s3 v hv3)
      (Or.inl (hQ3_not_smLow v hv)) (by omega)
  have hQ3_le3 : Q3.card ≤ 3 := (card_le_card hQ3_sub_U5).trans (by change ctx.w s5 ≤ 3; omega)
  change ¬ctx.smLowCnt s3 ≤ ctx.smLowCnt s5 at hcb
  have hca : ctx.smLowCnt s5 + 1 ≤ ctx.smLowCnt s3 := by omega
  have hA3_sub_5 : ctx.A s3 ⊆ ctx.A s5 ∪ ctx.U s5 := fun v hv => by
    by_contra hnot; rw [mem_union, not_or] at hnot
    exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv
      (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (hv_w3low_s3 v hv) (Or.inr hca) (by omega)
  have h35_ge2 : 2 ≤ (ctx.A s3 ∩ ctx.A s5).card := by
    have h1 : ctx.A s3 \ ctx.A s5 ⊆ ctx.U s5 := fun v hv => (mem_union.mp (hA3_sub_5 (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
    have h2 := card_le_card h1; change _ ≤ ctx.w s5 at h2
    have h3 := card_sdiff_add_card_inter (ctx.A s3) (ctx.A s5); change _ + _ = ctx.load s3 at h3; omega
  have hdj_35_M45 : Disjoint (ctx.A s3 ∩ ctx.A s5) M45 := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 (h35 h1)
  have hA5_eq : ctx.A s5 = (ctx.A s3 ∩ ctx.A s5) ∪ M45 := by
    have hsub : (ctx.A s3 ∩ ctx.A s5) ∪ M45 ⊆ ctx.A s5 := union_subset inter_subset_right (sdiff_subset.trans inter_subset_right)
    exact (eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdj_35_M45]; change ctx.load s5 ≤ _; omega)).symm
  have h35_eq2 : (ctx.A s3 ∩ ctx.A s5).card = 2 := by
    have hc := congrArg Finset.card hA5_eq; rw [card_union_of_disjoint hdj_35_M45] at hc; change ctx.load s5 = _ at hc; omega
  have hA3_eq : ctx.A s3 = (ctx.A s3 ∩ ctx.A s5) ∪ ctx.U s5 := by
    have hdj : Disjoint (ctx.A s3 ∩ ctx.A s5) (ctx.U s5) := (ctx.hdisj_A_U_optN7 opt s5).mono_left inter_subset_right
    exact eq_of_subset_of_card_le (fun v hv => by rcases mem_union.mp (hA3_sub_5 hv) with h5 | hU; exact mem_union_left _ (mem_inter.mpr ⟨hv, h5⟩); exact mem_union_right _ hU)
      (by rw [card_union_of_disjoint hdj, h35_eq2]; change _ + ctx.w s5 ≤ ctx.load s3; omega)
  have hA5b0_eq : ctx.A s5 ∩ ctx.bstarNoS0 = ctx.A s3 ∩ ctx.A s5 := by
    ext v; simp only [mem_inter]
    constructor
    · rintro ⟨h5, hb⟩; rw [hA5_eq] at h5
      rcases mem_union.mp h5 with h | hM
      · exact mem_inter.mp h
      · exact absurd hb (mem_sdiff.mp hM).2
    · intro ⟨h3, h5⟩; exact ⟨h5, h35 (mem_inter.mpr ⟨h3, h5⟩)⟩
  have hsm5_eq2 : ctx.smLowCnt s5 = 2 := by
    have hge2 : 2 ≤ ctx.smLowCnt s5 := by
      have hsub : ctx.A s3 ∩ ctx.A s5 ⊆ Finset.univ.filter fun x : Fin 13 => s5 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1) :=
        fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hx).2).2, Or.inl (h35 hx)⟩
      exact h35_eq2.symm.le.trans (card_le_card hsub)
    omega
  have hsm3_ge3 : 3 ≤ ctx.smLowCnt s3 := by omega
  have hQ3_le2 : Q3.card ≤ 2 := by omega
  -- Also d3 s0 ≤ 2 (since A s3 ∩ A s5 ⊆ b0 has size 2 > 0)!
  obtain ⟨vb, hvb⟩ := card_pos.mp (by omega : 0 < (ctx.A s3 ∩ ctx.A s5).card)
  have hd3_s0 : ctx.d3 ctx.s0 ≤ 2 := ctx.hd3_s0_le2_of_b0_need_pos (h35 hvb) (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_inter.mp hvb).1).2)
  have hsum5 : ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.k_bo = 5 := by
    have h := ctx.hsum_load_w66_eq opt hn7 hw66; change ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.load s3 + ctx.load s4 + ctx.load s5 + ctx.k_bo = _ at h; rw [if_neg (by omega)] at h; omega
  -- A s4 ∩ (A s3 ∩ A s5) = ∅ => |A s4 ∩ b0| ≤ 1!
  have hA4b0_le1 : (ctx.A s4 ∩ ctx.bstarNoS0).card ≤ 1 := by
    have hdj : Disjoint (ctx.A s4 ∩ ctx.bstarNoS0) (ctx.A s3 ∩ ctx.A s5) := disjoint_left.mpr fun v h1 h2 =>
      hno3 v ⟨(mem_filter.mp (mem_inter.mp h2).1).2, (mem_filter.mp (mem_inter.mp h1).1).2, (mem_filter.mp (mem_inter.mp h2).2).2⟩
    have hc := (card_le_card (union_subset (inter_subset_right : ctx.A s4 ∩ ctx.bstarNoS0 ⊆ ctx.bstarNoS0) h35)).trans (le_of_eq hb0_card3)
    rw [card_union_of_disjoint hdj, h35_eq2] at hc; omega
  -- |A s3 ∩ U c_bo| ≤ 2 (since A s3 = (A s3 ∩ A s5) ∪ U s5, |bstar ∩ bother| ≤ 1 and |U s5 ∩ bother| ≤ 1)!
  have hA3_cap_Uc_le2 : (ctx.A s3 ∩ ctx.U ctx.c_bo).card ≤ 2 := by
    have hsub : ctx.A s3 ∩ ctx.U ctx.c_bo ⊆ (ctx.bstar ∩ ctx.bother) ∪ (ctx.U s5 ∩ ctx.bother) := fun v hv => by
      have hvA := (mem_inter.mp hv).1; have hvbo : v ∈ ctx.bother := hbo_eq_U ▸ (mem_inter.mp hv).2
      rw [hA3_eq] at hvA
      rcases mem_union.mp hvA with h35m | hU5
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp (h35 h35m)).2, hvbo⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hU5, hvbo⟩)
    have h1 : (ctx.bstar ∩ ctx.bother).card ≤ 1 := ctx.hbstar_bother_le1
    have h2 := ctx.hU_w3_inter_bother_le1 hw5
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  -- Subcase load c_bo ≤ 2: |A s3 \ U c_bo| ≥ 3 > 2 ≥ load c_bo => move1_E1_n7!
  by_cases hlc2 : ctx.load ctx.c_bo ≤ 2
  · have hsub : ctx.A s3 \ ctx.U ctx.c_bo ⊆ ctx.A ctx.c_bo := fun v hv => by
      by_contra hnot
      exact ctx.move1_E1_n7 opt hn7 hsc3 (mem_sdiff.mp hv).1 (fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩))
        (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp hv).1).2) (mem_sdiff.mp hv).2)
        (by dsimp only [Lval]; omega)
    have hsp := card_sdiff_add_card_inter (ctx.A s3) (ctx.U ctx.c_bo); change _ + _ = ctx.load s3 at hsp
    have hc := card_le_card hsub; change _ ≤ ctx.load ctx.c_bo at hc; omega
  -- Subcase load c_bo = 3: k_bo ≤ 2!
  by_cases hlc3 : ctx.load ctx.c_bo = 3
  · have hkbo_le2 : ctx.k_bo ≤ 2 := by omega
    -- Wait: M45 ⊆ A c_bo ∪ U c_bo (by move1_w3_to_cbo_Ew3_n7 on s4 → c_bo, since M45 has ¬isSmLow)!
    have hM45_sub : M45 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun u hu => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      have hu4 := (mem_inter.mp (mem_sdiff.mp hu).1).1
      have hu5 := (mem_inter.mp (mem_sdiff.mp hu).1).2
      have hunb0 := (mem_sdiff.mp hu).2
      have h2c : 2 ≤ (ctx.S u ∩ ctx.small).card := by
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hu4).2, hs4_sm⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hu5).2, hs5_sm⟩)))
        rw [card_pair hs45] at hc; exact hc
      exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs4_w3 hl4_5 hu4
        (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inl ⟨hunb0, h2c⟩)
    -- If A s3 \ (A c_bo ∪ U c_bo) ≠ ∅ => smLowCnt s3 ≤ smLowCnt c_bo ≤ 3 - Q3.card => 5 - Q3.card ≤ 3 - Q3.card (False)!
    have hA3_sub_cU : ctx.A s3 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun v hv => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 hl3 hv
        (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inr (by omega))
    -- Since |A s3| = 5, |A c_bo| = 3, |A s3 ∩ U c_bo| ≤ 2 => A c_bo ⊆ A s3 AND |A s3 ∩ U c_bo| = 2!
    have hAc_sub_A3 : ctx.A ctx.c_bo ⊆ ctx.A s3 := by
      have hsub : ctx.A s3 \ ctx.U ctx.c_bo ⊆ ctx.A ctx.c_bo := fun v hv => (mem_union.mp (hA3_sub_cU (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2
      have hsp := card_sdiff_add_card_inter (ctx.A s3) (ctx.U ctx.c_bo); change _ + _ = ctx.load s3 at hsp
      have heq : ctx.A s3 \ ctx.U ctx.c_bo = ctx.A ctx.c_bo := eq_of_subset_of_card_le hsub (by change ctx.load ctx.c_bo ≤ _; omega)
      exact heq ▸ sdiff_subset
    have hA3_cap_Uc_2 : (ctx.A s3 ∩ ctx.U ctx.c_bo).card = 2 := by
      have hsub : ctx.A s3 \ ctx.U ctx.c_bo ⊆ ctx.A ctx.c_bo := fun v hv => (mem_union.mp (hA3_sub_cU (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2
      have hsp := card_sdiff_add_card_inter (ctx.A s3) (ctx.U ctx.c_bo); change _ + _ = ctx.load s3 at hsp
      have hc := card_le_card hsub; change _ ≤ ctx.load ctx.c_bo at hc; omega
    -- Now M45 is disjoint from A s3 ⊇ A c_bo => M45 ⊆ U c_bo! And M45 ∩ (A s3 ∩ U c_bo) = ∅ => k_bo ≥ 2 + 2 = 4 > 2!
    have hM45_dj_A3 : Disjoint M45 (ctx.A s3) := disjoint_left.mpr fun u hM hu3 =>
      (mem_sdiff.mp hM).2 (h34 (mem_inter.mpr ⟨hu3, (mem_inter.mp (mem_sdiff.mp hM).1).1⟩))
    have hM45_sub_Uc : M45 ⊆ ctx.U ctx.c_bo := fun u hu =>
      (mem_union.mp (hM45_sub hu)).resolve_left fun hc => disjoint_left.mp hM45_dj_A3 hu (hAc_sub_A3 hc)
    have hsub_k : (ctx.A s3 ∩ ctx.U ctx.c_bo) ∪ M45 ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 :=
      union_subset (fun v hv => mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hv).2,
          ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_inter.mp hv).1).2)⟩)
        (fun v hv => mem_filter.mpr ⟨hbo_eq_U ▸ hM45_sub_Uc hv,
          ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hv).1).1).2)⟩)
    have hdj_k : Disjoint (ctx.A s3 ∩ ctx.U ctx.c_bo) M45 := hM45_dj_A3.symm.mono_left inter_subset_left
    have hc := card_le_card hsub_k; rw [card_union_of_disjoint hdj_k] at hc; change _ + _ ≤ ctx.k_bo at hc; omega
  -- =========================================================================
  -- Subcase load c_bo = 4 (ov45 = 2, case=a): 20-line proof!
  -- =========================================================================
  have hlc4 : ctx.load ctx.c_bo = 4 := by omega
  have hsum_rem : ctx.load b0 + ctx.load b1 + ctx.k_bo = 1 := by omega
  -- WAIT A SECOND!! load b0 + load b1 + k_bo = 1 (since d3 s0 ≤ 2 => sum = 5, load c_bo = 4 => 5 - 4 = 1)!!
  -- Even better than 2!! k_bo ≤ 1 AND load b0 + load b1 ≤ 1!
  set D4 := (ctx.A s4 \ ctx.bstarNoS0) \ M45
  have hD4_ge2 : 2 ≤ D4.card := by
    have hsp := card_sdiff_add_card_inter (ctx.A s4) ctx.bstarNoS0; change _ + _ = ctx.load s4 at hsp
    have hsubM : M45 ⊆ ctx.A s4 \ ctx.bstarNoS0 := fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    have h2 := card_sdiff_add_card_eq_card hsubM; change D4.card + M45.card = _ at h2; omega
  have hD4_dj_A3 : Disjoint D4 (ctx.A s3) := disjoint_left.mpr fun x h4 h3 =>
    (mem_sdiff.mp (mem_sdiff.mp h4).1).2 (h34 (mem_inter.mpr ⟨h3, (mem_sdiff.mp (mem_sdiff.mp h4).1).1⟩))
  -- 1. smLowCnt c_bo + 1 ≤ smLowCnt s3 holds unconditionally (smLowCnt c_bo ≤ 4 - Q3.card < 5 - Q3.card = smLowCnt s3)!
  have hgap_c3 : ctx.smLowCnt ctx.c_bo + 1 ≤ ctx.smLowCnt s3 := by omega
  -- 2. A s3 \ (A c_bo ∪ U c_bo) is NONEMPTY! (Because |A s3 ∩ U c_bo| ≤ k_bo ≤ 1, |A s3 ∩ A c_bo| ≤ 4, wait: if = 4 then A c_bo ⊆ A s3,
  --    so D4 ∩ A c_bo = ∅ AND D4 ∩ U c_bo = ∅ (since A s3 uses k_bo = 1!), leaving |D4| ≤ load b0 + load b1 + ind[s0] = 1 < 2!)
  have hex_v3 : ((ctx.A s3 \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hA3_sub : ctx.A s3 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun x hx => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      exact (eq_empty_iff_forall_notMem.mp hemp x) (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, hnot.1⟩, hnot.2⟩)
    -- Every u ∈ D4 is in D1 (not b0, w3Cnt u = 1), so 1 ≤ bgCnt u + ind[c_bo ∈ S u] + ind[u ∈ bother ∧ d3 ≤ 2] + ind[u = s0 ∧ d3 ≤ 2]!
    have hD4_pt : ∀ u ∈ D4, 1 ≤ (ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
        (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) := fun u hu => by
      have hu4 := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
      have hunb0 := (mem_sdiff.mp (mem_sdiff.mp hu).1).2
      have hunM := (mem_sdiff.mp hu).2
      have hw3_1 : (ctx.S u ∩ ctx.w3).card = 1 := by
        have hsub : ctx.S u ∩ ctx.w3 ⊆ {s4} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
          rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u, hcS⟩, hu4⟩)) hunb0
          · rfl
          · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu4, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩, hunb0⟩) hunM
        have hge : 1 ≤ (ctx.S u ∩ ctx.w3).card := card_pos.mpr ⟨s4, mem_inter.mpr ⟨(mem_filter.mp hu4).2, hs4_w3⟩⟩
        have hle : (ctx.S u ∩ ctx.w3).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton]); omega
      have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hu4).2
      by_cases hubo : u ∈ ctx.bother
      · have hb : u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 := ⟨hubo, ctx.hd3_le2_of_need_pos hnd_pos⟩
        simp only [hb, and_self, ↓reduceIte]; omega
      · by_cases hus0 : u = ctx.s0
        · have hs0' : u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 := ⟨hus0, hd3_s0⟩
          simp only [hs0', and_self, ↓reduceIte]; omega
        · have heven := (ctx.hneed_parity_not_bother hubo).2 hus0
          have hw3_eq' := ctx.hw3_eq_small_erase_w66 hw66
          have htot : (ctx.S u ∩ ctx.w3).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) + (ctx.S u ∩ ctx.big).card = ctx.need u := by
            have hsm_sp : (ctx.S u ∩ ctx.w3).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) = (ctx.S u ∩ ctx.small).card := by
              by_cases hcb : ctx.c_bo ∈ ctx.S u
              · rw [if_pos hcb]
                have heq : ctx.S u ∩ ctx.small = insert ctx.c_bo (ctx.S u ∩ ctx.w3) := by
                  ext x; simp only [mem_inter, mem_insert, hw3_eq', mem_erase]
                  constructor
                  · rintro ⟨hxS, hxsm⟩; by_cases h : x = ctx.c_bo
                    · exact Or.inl h
                    · exact Or.inr ⟨hxS, h, hxsm⟩
                  · rintro (rfl | ⟨hxS, _, hxsm⟩); exact ⟨hcb, hc_sm⟩; exact ⟨hxS, hxsm⟩
                rw [heq, card_insert_of_notMem (fun h => (mem_erase.mp (hw3_eq' ▸ (mem_inter.mp h).2)).1 rfl)]
              · rw [if_neg hcb, add_zero]; congr 1; ext x; simp only [mem_inter, hw3_eq', mem_erase]
                exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun e => hcb (e ▸ h1), h2⟩⟩
            have htot' : (ctx.S u ∩ ctx.small).card + (ctx.S u ∩ ctx.big).card = ctx.need u := by
              rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
              have heq : (ctx.S u ∩ ctx.small) ∪ (ctx.S u ∩ ctx.big) = ctx.S u := by
                ext x; simp only [mem_union, mem_inter]
                exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1, fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
              rw [heq, opt.hS_card u]
            omega
          omega
    have hD4_sum : D4.card ≤ (ctx.load b0 + ctx.load b1) + (D4 ∩ ctx.A ctx.c_bo).card +
        (D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card + 1 := by
      have h1 : D4.card ≤ ∑ u ∈ D4, ((ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
          (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) := by
        calc D4.card = ∑ _u ∈ D4, 1 := by simp
          _ ≤ _ := sum_le_sum hD4_pt
      simp only [sum_add_distrib] at h1
      have hbg : ∑ u ∈ D4, (ctx.S u ∩ ctx.big).card ≤ ctx.load b0 + ctx.load b1 := by
        calc ∑ u ∈ D4, (ctx.S u ∩ ctx.big).card
            ≤ ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = ∑ u : Fin 13, ∑ c ∈ ctx.big, if c ∈ ctx.S u then 1 else 0 := sum_congr rfl fun u _ => by
                rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
          _ = ∑ c ∈ ctx.big, ∑ u : Fin 13, if c ∈ ctx.S u then 1 else 0 := sum_comm
          _ = ∑ c ∈ ctx.big, ctx.load c := sum_congr rfl fun c _ => by dsimp only [load]; rw [card_filter]
          _ = ctx.load b0 + ctx.load b1 := by rw [hbg_eq, sum_pair (ctx.ord.injective.ne (by decide))]
      have hc : ∑ u ∈ D4, (if ctx.c_bo ∈ ctx.S u then 1 else 0) = (D4 ∩ ctx.A ctx.c_bo).card := by
        rw [← card_filter]; congr 1; ext u; simp [A, mem_filter, mem_inter]
      have hbo : ∑ u ∈ D4, (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) = (D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card := by
        rw [← card_filter]; congr 1; ext u; simp [mem_filter, mem_inter]
      have hs0 : ∑ u ∈ D4, (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) ≤ 1 := by
        rw [← card_filter]
        exact (card_le_card (show D4.filter (fun u => u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2) ⊆ {ctx.s0} from fun u hu => mem_singleton.mpr (mem_filter.mp hu).2.1)).trans (by simp)
      omega
    have hA3_cnt : 5 ≤ (ctx.A s3 ∩ ctx.A ctx.c_bo).card + (ctx.A s3 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card := by
      have hsub : ctx.A s3 ⊆ (ctx.A s3 ∩ ctx.A ctx.c_bo) ∪ (ctx.A s3 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)) := fun x hx => by
        rcases mem_union.mp (hA3_sub hx) with hc | hU
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, hc⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_filter.mpr ⟨hbo_eq_U ▸ hU, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hx).2)⟩⟩)
      have hc := (card_le_card hsub).trans (card_union_le _ _); change ctx.load s3 ≤ _ at hc; omega
    have hAc_sum : (D4 ∩ ctx.A ctx.c_bo).card + (ctx.A s3 ∩ ctx.A ctx.c_bo).card ≤ 4 := by
      have hdj : Disjoint (D4 ∩ ctx.A ctx.c_bo) (ctx.A s3 ∩ ctx.A ctx.c_bo) := hD4_dj_A3.mono inter_subset_left inter_subset_left
      have hc := card_le_card (union_subset (inter_subset_right : D4 ∩ ctx.A ctx.c_bo ⊆ ctx.A ctx.c_bo)
        (inter_subset_right : ctx.A s3 ∩ ctx.A ctx.c_bo ⊆ ctx.A ctx.c_bo))
      rw [card_union_of_disjoint hdj] at hc; change _ + _ ≤ ctx.load ctx.c_bo at hc; omega
    have hk_sum : (D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card +
        (ctx.A s3 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card ≤ ctx.k_bo := by
      have hdj : Disjoint (D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2))
          (ctx.A s3 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)) := hD4_dj_A3.mono inter_subset_left inter_subset_left
      have hc := card_le_card (union_subset
        (inter_subset_right : D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2) ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2)
        (inter_subset_right : ctx.A s3 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2) ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2))
      rw [card_union_of_disjoint hdj] at hc; exact hc
    omega
  -- 3. Pick v3 ∈ A s3 \ (A c_bo ∪ U c_bo): by path2_w3_cbo_E7_n7, D4 ∩ A c_bo = ∅!
  obtain ⟨v3, hv3⟩ := hex_v3
  have hv3_A3 := (mem_sdiff.mp (mem_sdiff.mp hv3).1).1
  have hv3_nc := (mem_sdiff.mp (mem_sdiff.mp hv3).1).2
  have hv3_nUc := (mem_sdiff.mp hv3).2
  have hv3_w3 := hv_w3low_s3 v3 hv3_A3
  have hv3_sm : v3 ∈ ctx.bstarNoS0 ∨ (ctx.S v3 ∩ ctx.small).card ≤ 1 := by
    rcases hv3_w3 with hb | hw1
    · exact Or.inl hb
    · refine Or.inr ?_
      have heq : ctx.S v3 ∩ ctx.small = ctx.S v3 ∩ ctx.w3 := by
        ext c; simp only [mem_inter, hsm_eq, hw3_eq, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hcS, rfl | h⟩; exact absurd (mem_filter.mpr ⟨mem_univ v3, hcS⟩) hv3_nc; exact ⟨hcS, h⟩
        · rintro ⟨hcS, h⟩; exact ⟨hcS, Or.inr h⟩
      rw [heq]; exact hw1
  have hD4_dj_Ac : Disjoint D4 (ctx.A ctx.c_bo) := disjoint_left.mpr fun w hwD hwc => by
    have hw_A4 := (mem_sdiff.mp (mem_sdiff.mp hwD).1).1
    have hwnb0 := (mem_sdiff.mp (mem_sdiff.mp hwD).1).2
    have hwnM := (mem_sdiff.mp hwD).2
    have hw_not5 : s5 ∉ ctx.S w := fun h5 => hwnM (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hw_A4, mem_filter.mpr ⟨mem_univ _, h5⟩⟩, hwnb0⟩)
    have hw_notU5 : w ∉ ctx.U s5 := fun hU5 => disjoint_left.mp hD4_dj_A3 hwD (hA3_eq.symm ▸ mem_union_right _ hU5)
    have hw_w3_1 : (ctx.S w ∩ ctx.w3).card = 1 := by
      have hsub : ctx.S w ∩ ctx.w3 ⊆ {s4} := fun c hc => by
        have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
        rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
        rcases hcw with rfl | rfl | rfl
        · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ w, hcS⟩, hw_A4⟩)) hwnb0
        · rfl
        · exact absurd hcS hw_not5
      have hge : 1 ≤ (ctx.S w ∩ ctx.w3).card := card_pos.mpr ⟨s4, mem_inter.mpr ⟨(mem_filter.mp hw_A4).2, hs4_w3⟩⟩
      have hle : (ctx.S w ∩ ctx.w3).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton]); omega
    exact ctx.path2_w3_cbo_E7_n7 opt hn7 hw66 hs3_w3 hs5_w3 hs35 hl3 hl5
      (mem_filter.mp hv3_A3).2 (fun h => hv3_nc (mem_filter.mpr ⟨mem_univ _, h⟩)) hv3_nUc hv3_sm hv3_w3
      hwnb0 (mem_filter.mp hwc).2 hw_not5 hw_notU5 hw_w3_1 hgap_c3
  -- 4. Now EVERY u ∈ D4 (|D4| ≥ 2) has u ∉ A c_bo, so D4 uses ALL of load b0 + load b1 + k_bo + ind[s0] = 2!
  --    And D3 := A s3 \ b0 = U s5 \ b0 has |D3| ≥ 2, disjoint from D4, and must be ⊆ A c_bo (so Q3 = D3, |Q3| = 2)!
  --    AND EVERY v ∈ bother with d3 ≤ 2 lies in D4 (so M45 ∩ U c_bo = ∅ AND b0 ∩ U c_bo = ∅)!
  -- Let's prove the exact tightness via sum over D4 ∪ D3!
  set D3 := ctx.A s3 \ ctx.bstarNoS0
  have hD3_ge2 : 2 ≤ D3.card := by
    have hsp := card_sdiff_add_card_inter (ctx.A s3) ctx.bstarNoS0; change D3.card + _ = ctx.load s3 at hsp
    have hle := (card_le_card (inter_subset_right (s₁ := ctx.A s3) (s₂ := ctx.bstarNoS0))).trans (le_of_eq hb0_card3)
    omega
  have hD4_dj_D3 : Disjoint D4 D3 := hD4_dj_A3.mono_right sdiff_subset
  have hD34_pt : ∀ u ∈ D4 ∪ D3, 1 ≤ (ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
      (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) := fun u hu => by
    have hw3_1 : (ctx.S u ∩ ctx.w3).card = 1 ∧ u ∉ ctx.bstarNoS0 := by
      rcases mem_union.mp hu with h4 | h3
      · have hu4 := (mem_sdiff.mp (mem_sdiff.mp h4).1).1; have hunb0 := (mem_sdiff.mp (mem_sdiff.mp h4).1).2
        have hunM := (mem_sdiff.mp h4).2
        refine ⟨?_, hunb0⟩
        have hsub : ctx.S u ∩ ctx.w3 ⊆ {s4} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
          rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · exact absurd (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ u, hcS⟩, hu4⟩)) hunb0
          · rfl
          · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu4, mem_filter.mpr ⟨mem_univ _, hcS⟩⟩, hunb0⟩) hunM
        have hge : 1 ≤ (ctx.S u ∩ ctx.w3).card := card_pos.mpr ⟨s4, mem_inter.mpr ⟨(mem_filter.mp hu4).2, hs4_w3⟩⟩
        have hle : (ctx.S u ∩ ctx.w3).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · have hu3 := (mem_sdiff.mp h3).1; have hunb0 := (mem_sdiff.mp h3).2
        refine ⟨?_, hunb0⟩
        have hle1 := (hv_w3low_s3 u hu3).resolve_left hunb0
        have hge1 : 1 ≤ (ctx.S u ∩ ctx.w3).card := card_pos.mpr ⟨s3, mem_inter.mpr ⟨(mem_filter.mp hu3).2, hs3_w3⟩⟩
        omega
    obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (ctx.S u ∩ ctx.w3).card)
    have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_inter.mp hs).1
    by_cases hubo : u ∈ ctx.bother
    · have hb : u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 := ⟨hubo, ctx.hd3_le2_of_need_pos hnd_pos⟩
      simp only [hb, and_self, ↓reduceIte]; omega
    · by_cases hus0 : u = ctx.s0
      · have hs0' : u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 := ⟨hus0, hd3_s0⟩
        simp only [hs0', and_self, ↓reduceIte]; omega
      · have heven := (ctx.hneed_parity_not_bother hubo).2 hus0
        have hw3_eq' := ctx.hw3_eq_small_erase_w66 hw66
        have hsm_sp : (ctx.S u ∩ ctx.w3).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) = (ctx.S u ∩ ctx.small).card := by
          by_cases hcb : ctx.c_bo ∈ ctx.S u
          · rw [if_pos hcb]
            have heq : ctx.S u ∩ ctx.small = insert ctx.c_bo (ctx.S u ∩ ctx.w3) := by
              ext x; simp only [mem_inter, mem_insert, hw3_eq', mem_erase]
              constructor
              · rintro ⟨hxS, hxsm⟩; by_cases h : x = ctx.c_bo
                · exact Or.inl h
                · exact Or.inr ⟨hxS, h, hxsm⟩
              · rintro (rfl | ⟨hxS, _, hxsm⟩); exact ⟨hcb, hc_sm⟩; exact ⟨hxS, hxsm⟩
            rw [heq, card_insert_of_notMem (fun h => (mem_erase.mp (hw3_eq' ▸ (mem_inter.mp h).2)).1 rfl)]
          · rw [if_neg hcb, add_zero]; congr 1; ext x; simp only [mem_inter, hw3_eq', mem_erase]
            exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun e => hcb (e ▸ h1), h2⟩⟩
        have htot' : (ctx.S u ∩ ctx.small).card + (ctx.S u ∩ ctx.big).card = ctx.need u := by
          rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
          have heq : (ctx.S u ∩ ctx.small) ∪ (ctx.S u ∩ ctx.big) = ctx.S u := by
            ext x; simp only [mem_union, mem_inter]
            exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1, fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
          rw [heq, opt.hS_card u]
        omega
  -- Sum over D4 alone (where c_bo ∉ S u!) gives:
  -- 2 ≤ D4.card ≤ (load b0 + load b1) + (D4 ∩ bother_d3le2).card + 1 ≤ 2!
  have hD4_sum_exact : D4.card = 2 ∧
      (D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card = ctx.k_bo ∧
      (ctx.A s4 ∩ ctx.bstarNoS0).card = 1 ∧
      Q3.card = 2 := by
    have hD4_le : D4.card ≤ (∑ u ∈ D4, (ctx.S u ∩ ctx.big).card) +
        (D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card +
        (∑ u ∈ D4, if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) := by
      have h1 : D4.card ≤ ∑ u ∈ D4, ((ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
          (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) := by
        calc D4.card = ∑ _u ∈ D4, 1 := by simp
          _ ≤ _ := sum_le_sum fun u hu => hD34_pt u (mem_union_left _ hu)
      simp only [sum_add_distrib] at h1
      have hc0 : ∑ u ∈ D4, (if ctx.c_bo ∈ ctx.S u then 1 else 0) = 0 := sum_eq_zero fun u hu =>
        if_neg fun h => disjoint_left.mp hD4_dj_Ac hu (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hbo : ∑ u ∈ D4, (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) = (D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card := by
        rw [← card_filter]; congr 1; ext u; simp [mem_filter, mem_inter]
      omega
    have hD34_le : D4.card + D3.card ≤ (ctx.load b0 + ctx.load b1) + Q3.card + ctx.k_bo + 1 := by
      have h1 : (D4 ∪ D3).card ≤ ∑ u ∈ D4 ∪ D3, ((ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
          (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0)) := by
        calc (D4 ∪ D3).card = ∑ _u ∈ D4 ∪ D3, 1 := by simp
          _ ≤ _ := sum_le_sum hD34_pt
      rw [card_union_of_disjoint hD4_dj_D3] at h1; simp only [sum_add_distrib] at h1
      have hbg : ∑ u ∈ D4 ∪ D3, (ctx.S u ∩ ctx.big).card ≤ ctx.load b0 + ctx.load b1 := by
        calc ∑ u ∈ D4 ∪ D3, (ctx.S u ∩ ctx.big).card
            ≤ ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = ∑ u : Fin 13, ∑ c ∈ ctx.big, if c ∈ ctx.S u then 1 else 0 := sum_congr rfl fun u _ => by
                rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
          _ = ∑ c ∈ ctx.big, ∑ u : Fin 13, if c ∈ ctx.S u then 1 else 0 := sum_comm
          _ = ∑ c ∈ ctx.big, ctx.load c := sum_congr rfl fun c _ => by dsimp only [load]; rw [card_filter]
          _ = ctx.load b0 + ctx.load b1 := by rw [hbg_eq, sum_pair (ctx.ord.injective.ne (by decide))]
      have hc : ∑ u ∈ D4 ∪ D3, (if ctx.c_bo ∈ ctx.S u then 1 else 0) = Q3.card := by
        rw [← card_filter]; congr 1; ext u; simp only [Q3, D3, A, mem_filter, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        constructor
        · rintro ⟨h4 | h3, huc⟩
          · exact absurd (mem_filter.mpr ⟨mem_univ u, huc⟩) (disjoint_left.mp hD4_dj_Ac h4)
          · exact ⟨h3, huc⟩
        · rintro ⟨h3, huc⟩; exact ⟨Or.inr h3, huc⟩
      have hbo : ∑ u ∈ D4 ∪ D3, (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) ≤ ctx.k_bo := by
        rw [← card_filter]; exact card_le_card fun u hu => mem_filter.mpr (mem_filter.mp hu).2
      have hs0 : ∑ u ∈ D4 ∪ D3, (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) ≤ 1 := by
        rw [← card_filter]
        exact (card_le_card (show (D4 ∪ D3).filter (fun u => u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2) ⊆ {ctx.s0} from fun u hu => mem_singleton.mpr (mem_filter.mp hu).2.1)).trans (by simp)
      omega
    have hbg_le : ∑ u ∈ D4, (ctx.S u ∩ ctx.big).card ≤ ctx.load b0 + ctx.load b1 := by
      calc ∑ u ∈ D4, (ctx.S u ∩ ctx.big).card
          ≤ ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        _ = ∑ u : Fin 13, ∑ c ∈ ctx.big, if c ∈ ctx.S u then 1 else 0 := sum_congr rfl fun u _ => by
              rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
        _ = ∑ c ∈ ctx.big, ∑ u : Fin 13, if c ∈ ctx.S u then 1 else 0 := sum_comm
        _ = ∑ c ∈ ctx.big, ctx.load c := sum_congr rfl fun c _ => by dsimp only [load]; rw [card_filter]
        _ = ctx.load b0 + ctx.load b1 := by rw [hbg_eq, sum_pair (ctx.ord.injective.ne (by decide))]
    have hbo_le : (D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card ≤ ctx.k_bo := card_le_card inter_subset_right
    have hs0_le : ∑ u ∈ D4, (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) ≤ 1 := by
      rw [← card_filter]
      exact (card_le_card (show D4.filter (fun u => u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2) ⊆ {ctx.s0} from fun u hu => mem_singleton.mpr (mem_filter.mp hu).2.1)).trans (by simp)
    have hsp4 := card_sdiff_add_card_inter (ctx.A s4) ctx.bstarNoS0; change _ + _ = ctx.load s4 at hsp4
    have hsubM : M45 ⊆ ctx.A s4 \ ctx.bstarNoS0 := fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    have hspM := card_sdiff_add_card_eq_card hsubM; change D4.card + M45.card = _ at hspM
    refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨_, hbo_in_D4, hA4b0_1, hQ3_2⟩ := hD4_sum_exact
  -- Every vertex of bother with d3 ≤ 2 lies in D4!
  have hbo_sub_D4 : (ctx.bother.filter fun v => ctx.d3 v ≤ 2) ⊆ D4 := by
    have heq : D4 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2) = ctx.bother.filter fun v => ctx.d3 v ≤ 2 :=
      eq_of_subset_of_card_le inter_subset_right (le_of_eq hbo_in_D4.symm)
    exact heq ▸ inter_subset_left
  -- So M45 ∩ U c_bo = ∅ AND (A s4 ∩ b0) ∩ U c_bo = ∅!
  have hM45_notUc : ∀ m ∈ M45, m ∉ ctx.U ctx.c_bo := fun m hm hUc =>
    (mem_sdiff.mp (hbo_sub_D4 (mem_filter.mpr ⟨hbo_eq_U ▸ hUc,
      ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hm).1).1).2)⟩))).2 hm
  have hQ3_w3_1 : ∀ u ∈ Q3, (ctx.S u ∩ ctx.w3).card = 1 := fun u hu => by
    have hu3 := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hnb0 := (mem_sdiff.mp (mem_inter.mp hu).1).2
    have hle1 := (hv_w3low_s3 u hu3).resolve_left hnb0
    have hge1 : 1 ≤ (ctx.S u ∩ ctx.w3).card := card_pos.mpr ⟨s3, mem_inter.mpr ⟨(mem_filter.mp hu3).2, hs3_w3⟩⟩
    omega
  -- 5. Case split on M45 ⊆ A c_bo!
  by_cases hM_sub_c : M45 ⊆ ctx.A ctx.c_bo
  · -- A c_bo = Q3 ∪ M45 => smLowCnt c_bo = 0 AND v4 ∈ A s4 ∩ b0 has v4 ∉ A c_bo ∪ U c_bo => swap_w3_cbo_E7_n7 gives Q3 ⊆ U s4 ∩ U s5 (2 ≤ 1)!
    have hdjQM : Disjoint Q3 M45 := disjoint_left.mpr fun x hQ hM =>
      (mem_sdiff.mp (mem_inter.mp hQ).1).2 (h34 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hQ).1).1, (mem_inter.mp (mem_sdiff.mp hM).1).1⟩))
    have hAc_eq : ctx.A ctx.c_bo = Q3 ∪ M45 :=
      (eq_of_subset_of_card_le (union_subset inter_subset_right hM_sub_c) (by rw [card_union_of_disjoint hdjQM]; change ctx.load ctx.c_bo ≤ _; omega)).symm
    have hsm_c0 : ctx.smLowCnt ctx.c_bo = 0 := by
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
      have hxAc : x ∈ ctx.A ctx.c_bo := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
      rw [hAc_eq] at hxAc
      rcases mem_union.mp hxAc with hQ | hM
      · have := hQ3_not_smLow x hQ; rcases (mem_filter.mp hx).2.2 with hb | hle1; exact this.1 hb; omega
      · have hnb0 := (mem_sdiff.mp hM).2
        have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hM).1).1).2
        have h5 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hM).1).2).2
        have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h4, hs4_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h5, hs5_sm⟩)))
          rw [card_pair hs45] at hc; exact hc
        rcases (mem_filter.mp hx).2.2 with hb | hle1; exact hnb0 hb; omega
    obtain ⟨w4, hw4m⟩ := card_pos.mp (by omega : 0 < (ctx.A s4 ∩ ctx.bstarNoS0).card)
    have hw4_A4 := (mem_inter.mp hw4m).1; have hw4_b0 := (mem_inter.mp hw4m).2
    have hw4_nc : ctx.c_bo ∉ ctx.S w4 := fun hc => by
      have hm : w4 ∈ ctx.A ctx.c_bo := mem_filter.mpr ⟨mem_univ _, hc⟩
      rw [hAc_eq] at hm
      rcases mem_union.mp hm with hQ | hM
      · exact (mem_sdiff.mp (mem_inter.mp hQ).1).2 hw4_b0
      · exact (mem_sdiff.mp hM).2 hw4_b0
    have hw4_nUc : w4 ∉ ctx.U ctx.c_bo := fun hUc =>
      (mem_sdiff.mp (mem_sdiff.mp (hbo_sub_D4 (mem_filter.mpr ⟨hbo_eq_U ▸ hUc,
        ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hw4_A4).2)⟩))).1).2 hw4_b0
    have hsm4_pos : 1 ≤ ctx.smLowCnt s4 := card_pos.mpr ⟨w4, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw4_A4).2, Or.inl hw4_b0⟩⟩
    have hQ3_sub_U4 : Q3 ⊆ ctx.U s4 := fun u hu => by
      have hu3 := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hunb0 := (mem_sdiff.mp (mem_inter.mp hu).1).2
      have huc := (mem_inter.mp hu).2
      by_contra hnotU4
      exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs4_w3 hw4_A4 hw4_nc hw4_nUc (Or.inl hw4_b0) (Or.inl hw4_b0)
        huc (fun h => hunb0 (h34 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))) hnotU4 hunb0
        (hQ3_w3_1 u hu) (by omega)
    have hc := (card_le_card (subset_inter hQ3_sub_U4 hQ3_sub_U5)).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45); omega
  · -- ∃ m ∈ M45 \ A c_bo: m ∉ U c_bo, so swap_w3_cbo_E78_n7 gives Q3 ⊆ U s4 ∩ U s5 (2 ≤ 1)!
    rw [subset_iff] at hM_sub_c; push Not at hM_sub_c
    obtain ⟨m, hmM, hmnc⟩ := hM_sub_c
    have hm4 := (mem_inter.mp (mem_sdiff.mp hmM).1).1
    have hm5 := (mem_inter.mp (mem_sdiff.mp hmM).1).2
    have hmnb0 := (mem_sdiff.mp hmM).2
    have hmns3 : s3 ∉ ctx.S m := fun h => hmnb0 (h34 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, hm4⟩))
    have hmnUc : m ∉ ctx.U ctx.c_bo := hM45_notUc m hmM
    have hQ3_sub_U4 : Q3 ⊆ ctx.U s4 := fun u hu => by
      have hu3 := (mem_sdiff.mp (mem_inter.mp hu).1).1; have hunb0 := (mem_sdiff.mp (mem_inter.mp hu).1).2
      have huc := (mem_inter.mp hu).2
      have huns4 : s4 ∉ ctx.S u := fun h => hunb0 (h34 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
      have huns5 : s5 ∉ ctx.S u := fun h => hunb0 (h35 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
      by_contra hnotU4
      exact ctx.swap_w3_cbo_E78_n7 opt hn7 hw66 hs4_w3 hs5_w3 hs3_w3 hs45 hs34.symm hs35.symm
        hmnb0 (mem_filter.mp hm4).2 (mem_filter.mp hm5).2 (fun h => hmnc (mem_filter.mpr ⟨mem_univ _, h⟩)) hmnUc hmns3
        hunb0 (mem_filter.mp huc).2 (mem_filter.mp hu3).2 huns4 huns5 hnotU4 (Or.inl (by omega))
    have hc := (card_le_card (subset_inter hQ3_sub_U4 hQ3_sub_U5)).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45); omega


/-- Case 7 (`W66`, `idx = 3`, `load s3 = 5`, `load s5 = 4`, `(R2)`). -/
lemma hstair_w3_w66_idx3_l5_4_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (hall : ∀ v ∈ ctx.A (ctx.ord 3), ctx.score 3 v ≤ 4) : False := by
  obtain ⟨_, _, _, _, hwj3, _, hw3_eq, _⟩ := ctx.hw66_ord_profile hn7 hw66
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  change ctx.load s3 = 5 at hl3; change ctx.load s5 = 4 at hl5
  obtain ⟨h34, h35, _, hb0_sum_le6, hw3Low_s3, _, hw3Low_s5, hsmLow_s3,
    hsmLow_le_w3Low, _, hv_w3low_s3, hQ3_not_smLow⟩ := ctx.hidx3_base_facts opt hn7 hw66 hl3 hl5 hall
  change ctx.A s3 ∩ ctx.A s4 ⊆ ctx.bstarNoS0 at h34
  change ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h35
  change (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 6 at hb0_sum_le6
  change ctx.w3LowCnt s3 = 5 at hw3Low_s3
  change ctx.w3LowCnt s5 = 4 - ((ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0).card at hw3Low_s5
  change ctx.smLowCnt s3 = 5 - ((ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo).card at hsmLow_s3
  change ∀ v ∈ ctx.A s3, v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 at hv_w3low_s3
  change ∀ v ∈ (ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo, v ∉ ctx.bstarNoS0 ∧ 2 ≤ (ctx.S v ∩ ctx.small).card at hQ3_not_smLow
  have hl4_ge : 4 ≤ ctx.load s4 := by
    have h := ctx.hord_load_anti (show (4 : Fin 6) ≤ 5 by decide) (by rw [hwj3 4 (by decide), hwj3 5 (by decide)])
    change ctx.load s5 ≤ ctx.load s4 at h; omega
  have hl4_le : ctx.load s4 ≤ 5 := ctx.hload_u3_le5_optN7 opt s4 hw4
  by_cases hl4_4 : ctx.load s4 = 4
  · exact ctx.hidx3_l4_4 opt hn7 hw66 hl3 hl4_4 hl5 hall
  · have hl4_5 : ctx.load s4 = 5 := by omega
    set M45 := (ctx.A s4 ∩ ctx.A s5) \ ctx.bstarNoS0
    set Q3 := (ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo
    set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
    have hD1_eq := ctx.hD1_w3_eq_idx3 hn7 hw66 h34 h35
    change D1.card + 2 * M45.card + (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
      ctx.load s3 + ctx.load s4 + ctx.load s5 at hD1_eq
    have hW3_sum : ∑ c ∈ ctx.w3, ctx.load c = 14 := by
      rw [hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; change ctx.load s3 + (ctx.load s4 + ctx.load s5) = _; omega
    have hstar := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).1
    change D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 20 at hstar
    change ctx.w3LowCnt s5 = 4 - M45.card at hw3Low_s5
    change ctx.smLowCnt s3 = 5 - Q3.card at hsmLow_s3
    have hov_ge1 : 1 ≤ M45.card := by omega
    by_cases hov3 : 3 ≤ M45.card
    · have hQ3_sub_U5 : Q3 ⊆ ctx.U s5 := fun v hv => by
        have hv3 := (mem_sdiff.mp (mem_inter.mp hv).1).1
        have hnb0 := (mem_sdiff.mp (mem_inter.mp hv).1).2
        have hns5 : s5 ∉ ctx.S v := fun h => hnb0 (h35 (mem_inter.mpr ⟨hv3, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
        by_contra hU5
        exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv3 hns5 hU5 (hv_w3low_s3 v hv3)
          (Or.inl (hQ3_not_smLow v hv)) (by omega)
      have hQ3_le3 : Q3.card ≤ 3 := (card_le_card hQ3_sub_U5).trans (by change ctx.w s5 ≤ 3; omega)
      have hsm5_le1 : ctx.smLowCnt s5 ≤ 1 := (hsmLow_le_w3Low s5).trans (by omega)
      have hA3_sub : ctx.A s3 ⊆ ctx.A s5 ∪ ctx.U s5 := fun v hv => by
        by_contra hnot; rw [mem_union, not_or] at hnot
        exact ctx.move1_w3_E7_n7 opt hn7 hs3_w3 hs5_w3 hs35 hl3 hl5 hv
          (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (hv_w3low_s3 v hv) (Or.inr (by omega)) (by omega)
      have h35_ge2 : 2 ≤ (ctx.A s3 ∩ ctx.A s5).card := by
        have h1 : ctx.A s3 \ ctx.A s5 ⊆ ctx.U s5 := fun v hv => (mem_union.mp (hA3_sub (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
        have h2 := card_le_card h1; change _ ≤ ctx.w s5 at h2
        have h3 := card_sdiff_add_card_inter (ctx.A s3) (ctx.A s5); change _ + _ = ctx.load s3 at h3; omega
      have hdj : Disjoint (ctx.A s3 ∩ ctx.A s5) M45 := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 (h35 h1)
      have hsub : (ctx.A s3 ∩ ctx.A s5) ∪ M45 ⊆ ctx.A s5 := union_subset inter_subset_right (sdiff_subset.trans inter_subset_right)
      have hc := card_le_card hsub; rw [card_union_of_disjoint hdj] at hc; change _ + _ ≤ ctx.load s5 at hc; omega
    · by_cases hov1 : M45.card = 1
      · exact ctx.hidx3_l4_5_ov1 opt hn7 hw66 hl3 hl4_5 hl5 hall hov1
      · have hov2 : M45.card = 2 := by omega
        by_cases hcb : ctx.smLowCnt s3 ≤ ctx.smLowCnt s5
        · exact ctx.hidx3_l4_5_ov2_b opt hn7 hw66 hl3 hl4_5 hl5 hall hov2 hcb
        · exact ctx.hidx3_l4_5_ov2_a opt hn7 hw66 hl3 hl4_5 hl5 hall hov2 hcb


end

end H4Ctx

end E19H42TwoFoursW66Leaf

open Finset E19H42TwoFoursW66Leaf in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  classical
  intro b U s0 S
  dsimp only
  intro hb4 ho4 hbo1 hs0 hd3 hmax hw0 hw1 hw3 hw4 hw5 hsm_lin hsm_bg_lin hsum h10 h43 h54
    hvc hminE1 hminE6 hminEw3 hminE7 hminE8 hl3 hl5 hall
  let ctx : H4Ctx := {
    bstar := b, U := U, s0 := s0, S := S,
    hbstar4 := hb4, hbother4 := ho4, hbstar_sm_le1 := hbo1, hs0_mem := hs0,
    hdeg := hd3, hs0_max := hmax,
    hw0 := hw0, hw1 := hw1, hw3_3 := hw3, hw3_4 := hw4, hw3_5 := hw5,
    hsm_lin := hsm_lin, hsm_bg_lin := hsm_bg_lin, hsum_load_eq := hsum,
    hld_10 := h10, hld_43 := h43, hld_54 := h54
  }
  have hsm_eq : ({2, 3, 4, 5} : Finset (Fin 6)) = ctx.small := ctx.hsmall_eq_set.symm
  have hw3_eq : ({3, 4, 5} : Finset (Fin 6)) = ctx.w3 := ctx.hw3_eq_set.symm
  have hbg_eq : ({0, 1} : Finset (Fin 6)) = ctx.big := ctx.hbig_eq_set.symm
  have hnd_eq : ∀ v : Fin 13,
      ((12 - 2 * ((univ.filter fun c : Fin 6 => v ∈ U c).card + if v ∈ b then 1 else 0) -
        (if v ∈ b then 1 else 0) - if v ∈ U 2 then 1 else 0) -
        if v ∈ b.erase s0 then 5 else 6) = ctx.need v := fun v => by
    have hbase : (if v ∈ b.erase s0 then 5 else 6) = ctx.base v := by
      dsimp only [H4Ctx.base, ctx]
      by_cases h : v ∈ b.erase s0
      · rw [if_pos h, if_pos ⟨(mem_erase.mp h).2, (mem_erase.mp h).1⟩]
      · rw [if_neg h, if_neg (fun h' => h (mem_erase.mpr ⟨h'.2, h'.1⟩))]
    dsimp only [H4Ctx.need, H4Ctx.d2, H4Ctx.d3, H4Ctx.uCnt, H4Ctx.bother, ctx]
    rw [hbase]; rfl
  have hfb_eq : ∀ v : Fin 13,
      (if ctx.need v = 0 then univ
       else if v ∈ b.erase s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U c)).card
       then (univ.filter fun c => v ∈ U c) ∪ {0, 1} else univ.filter fun c => v ∈ U c) = ctx.forbid v := fun v => by
    have hsmf : (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U c)).card = (ctx.smFree v).card := by
      dsimp only [H4Ctx.smFree]; rw [ctx.hforbid1_eq v, hsm_eq]; rfl
    dsimp only [H4Ctx.forbid]
    by_cases h0 : ctx.need v = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      by_cases h1' : v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ (ctx.smFree v).card
      · have h1'' : v ∈ b.erase s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U c)).card :=
          ⟨h1'.1, hsmf.symm ▸ h1'.2⟩
        rw [if_pos h1'', if_pos h1', ctx.hforbid1_eq v, hbg_eq]; rfl
      · have h1'' : ¬(v ∈ b.erase s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U c)).card) :=
          fun h => h1' ⟨h.1, hsmf ▸ h.2⟩
        rw [if_neg h1'', if_neg h1', ctx.hforbid1_eq v]; rfl
  have hvc_to : ∀ T : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 T →
      ((∀ v, (T v).card = ctx.need v) ∧ ∀ v, Disjoint (T v) (ctx.forbid v)) ∧
      (∀ c, (univ.filter fun v => c ∈ T v).card + (U c).card ≤ if c ∈ ({0, 1} : Finset (Fin 6)) then 9 else 8) ∧
      ∃ c ∈ ({3, 4, 5} : Finset (Fin 6)), (univ.filter fun v => c ∈ T v).card ≤ 4 := fun T ⟨h1, _, h3, h4, c4, hwc4, hlc4⟩ => by
    refine ⟨⟨h1, h3⟩, fun c => ?_, ⟨c4, ?_, hlc4⟩⟩
    · have hc := h4 c
      have hw := ctx.hw_val c
      change (univ.filter fun v => c ∈ T v).card + ctx.w c ≤ _
      rw [hw] at hc ⊢; fin_cases c <;> simp at hc ⊢ <;> exact hc
    · have hw := ctx.hw_val c4; rw [hw] at hwc4; fin_cases c4 <;> simp at hwc4 ⊢
  have hvc_S : ctx.ValidCapN7 S := by
    simp_rw [hnd_eq, hfb_eq] at hvc
    obtain ⟨⟨h1, h2⟩, h3, c4, hc4, hlc4⟩ := hvc
    refine ⟨h1, fun _ => empty_subset _, h2, fun c => ?_, ⟨c4, ?_, hlc4⟩⟩
    · have hc := h3 c
      have hw := ctx.hw_val c
      change (univ.filter fun v => c ∈ S v).card + ctx.w c ≤ _ at hc
      rw [hw] at hc ⊢; fin_cases c <;> simp at hc ⊢ <;> exact hc
    · have hw := ctx.hw_val c4; rw [hw]; fin_cases c4 <;> simp at hc4 ⊢
  have opt : ctx.H4OptN7 := ⟨hvc_S.1, hvc_S.2.1, hvc_S.2.2.1, hvc_S.2.2.2.1, hvc_S.2.2.2.2,
    fun T ⟨h1, _, h3⟩ => hminE1 T (by simp_rw [hnd_eq, hfb_eq]; exact ⟨h1, h3⟩),
    fun T hT hE1 hbg hsm => by
      have h := hminE6 T ⟨by simp_rw [hnd_eq, hfb_eq]; exact hvc_to T hT, hE1, by rw [hbg_eq]; exact hbg, by rw [hsm_eq]; exact hsm⟩
      rw [hsm_eq] at h; exact h,
    fun T hT hE1 hbg hsm hE6 => by
      have h := hminEw3 T ⟨⟨by simp_rw [hnd_eq, hfb_eq]; exact hvc_to T hT, hE1, by rw [hbg_eq]; exact hbg, by rw [hsm_eq]; exact hsm⟩, by rw [hsm_eq]; exact hE6⟩
      rw [hw3_eq] at h; exact h,
    fun T hT hE1 hbg hsm hE6 hEw => by
      have h := hminE7 T ⟨⟨by simp_rw [hnd_eq, hfb_eq]; exact hvc_to T hT, hE1, by rw [hbg_eq]; exact hbg, by rw [hsm_eq]; exact hsm⟩, by rw [hsm_eq]; exact hE6⟩ (by rw [hw3_eq]; exact hEw)
      rw [hw3_eq] at h; exact h,
    fun T hT hE1 hbg hsm hE6 hEw hE7 => by
      have h := hminE8 T ⟨⟨by simp_rw [hnd_eq, hfb_eq]; exact hvc_to T hT, hE1, by rw [hbg_eq]; exact hbg, by rw [hsm_eq]; exact hsm⟩, by rw [hsm_eq]; exact hE6⟩ (by rw [hw3_eq]; exact hEw) (by rw [hw3_eq]; exact hE7)
      rw [hw3_eq] at h; exact h⟩
  refine ctx.hstair_w3_w66_idx3_l5_4_n7 opt rfl ctx.hbother4 hl3 hl5 fun v hv => ?_
  have hsc := hall v (mem_filter.mp hv).2
  have hfut_eq : ctx.fut 3 v = (univ.filter fun j : Fin 6 => 3 < j ∧ j ∈ S v).card := by
    dsimp only [H4Ctx.fut, H4Ctx.ord, ctx]; simp only [Equiv.refl_apply]; rfl
  dsimp only [H4Ctx.score, H4Ctx.base, H4Ctx.ord, H4Ctx.w, ctx]
  rw [Equiv.refl_apply, hw3, hfut_eq]
  by_cases hb0 : v ∈ b.erase s0
  · rw [if_pos ⟨(mem_erase.mp hb0).2, (mem_erase.mp hb0).1⟩]; rw [if_pos hb0] at hsc; omega
  · rw [if_neg (fun h => hb0 (mem_erase.mpr ⟨h.2, h.1⟩))]; rw [if_neg hb0] at hsc; omega
