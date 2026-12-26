import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2` (W66 idx=4, load s5 <= 4)

Proves the sorted `W66` (`w = [6, 6, 4, 3, 3, 3]`, `n_3 = 7`) obstruction `H2` using the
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
/-- 1-move lemma `s1 → s3` (`s1, s2, s3 ∈ w3` distinct, `load s1 = 5, load s3 = 4`):
    moving `v ∈ (A s1 ∩ A s2) \ b0` (`S v ∩ w3 = {s1, s2}`, `v ∉ U s3`, `(A s2 ∩ A s3) ⊆ b0`)
    preserves `ValidCapN7, E1..E7` and strictly drops `E8` when `2 ≤ |(A s1 ∩ A s2) \ b0|`! -/
lemma move1_w3_E8_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    {s1 s2 s3 : Fin 6} (hs1 : s1 ∈ ctx.w3) (hs2 : s2 ∈ ctx.w3) (hs3 : s3 ∈ ctx.w3)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (hl1 : ctx.load s1 = 5) (hl3 : ctx.load s3 = 4)
    {v : Fin 13} (hv1 : v ∈ ctx.A s1) (hv2 : v ∈ ctx.A s2) (hvnb0 : v ∉ ctx.bstarNoS0)
    (hv_w3_eq : ctx.S v ∩ ctx.w3 = {s1, s2}) (hv_notU3 : v ∉ ctx.U s3)
    (h23_sub : ctx.A s2 ∩ ctx.A s3 ⊆ ctx.bstarNoS0)
    (hov12_ge2 : 2 ≤ (Finset.univ.filter fun x : Fin 13 => s1 ∈ ctx.S x ∧ s2 ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0).card) : False := by
  have hvS1 := (mem_filter.mp hv1).2; have hvS2 := (mem_filter.mp hv2).2
  have hw1 : ctx.w s1 = 3 := (mem_filter.mp hs1).2
  have hw3 : ctx.w s3 = 3 := (mem_filter.mp hs3).2
  have hs1_sm : s1 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hs3_sm : s3 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hv3_notS : s3 ∉ ctx.S v := fun h => by
    have hm : s3 ∈ ctx.S v ∩ ctx.w3 := mem_inter.mpr ⟨h, hs3⟩
    rw [hv_w3_eq] at hm; rcases mem_insert.mp hm with e | e
    · exact h13 e.symm
    · exact h23 (mem_singleton.mp e).symm
  have hv3_notF := ctx.hnot_forbid_of_small_n7 hs3_sm (ctx.hneed_pos_of_mem_S_optN7 opt hvS1) hv_notU3
  let S' : Fin 13 → Finset (Fin 6) := fun x => if x = v then insert s3 ((ctx.S v).erase s1) else ctx.S x
  have hS'_v : S' v = insert s3 ((ctx.S v).erase s1) := if_pos rfl
  have hS'_other : ∀ x, x ≠ v → S' x = ctx.S x := fun x hx => if_neg hx
  have hload_1 : (Finset.univ.filter fun x : Fin 13 => s1 ∈ S' x).card = 4 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s1 ∈ S' x) = (ctx.A s1).erase v := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_erase, A]
      by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, h13]
    rw [heq, card_erase_of_mem hv1]; change ctx.load s1 - 1 = 4; omega
  have hload_3 : (Finset.univ.filter fun x : Fin 13 => s3 ∈ S' x).card = 5 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s3 ∈ S' x) = insert v (ctx.A s3) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, A]
      by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1]
    have hnot : v ∉ ctx.A s3 := fun h => hv3_notS (mem_filter.mp h).2
    rw [heq, card_insert_of_notMem hnot]; change ctx.load s3 + 1 = 5; omega
  have hload_other : ∀ y : Fin 6, y ≠ s1 → y ≠ s3 →
      (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card = ctx.load y := fun y h1 h3 => by
    congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
    by_cases hx : x = v <;> simp [hS'_v, hS'_other, hx, h1, h3]
  have hVC : ctx.ValidCapN7 S' := by
    refine ⟨fun x => ?_, fun x => by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 x]; exact empty_subset _, fun x => ?_, fun y => ?_,
      ⟨s1, hw1, by rw [hload_1]⟩⟩
    · by_cases h1 : x = v
      · rw [h1, hS'_v, card_insert_of_notMem (fun h => hv3_notS (mem_erase.mp h).2),
          card_erase_of_mem hvS1, opt.hS_card v]; have := ctx.hneed_pos_of_mem_S_optN7 opt hvS1; omega
      · rw [hS'_other x h1, opt.hS_card x]
    · by_cases h1 : x = v
      · rw [h1, hS'_v]; exact disjoint_insert_left.mpr ⟨hv3_notF, disjoint_of_subset_left (erase_subset _ _) (opt.hS_disj v)⟩
      · rw [hS'_other x h1]; exact opt.hS_disj x
    · by_cases hy1 : y = s1
      · rw [hy1, hload_1, hw1]; decide
      · by_cases hy3 : y = s3
        · rw [hy3, hload_3, hw3]; decide
        · rw [hload_other y hy1 hy3]; exact opt.hcap y
  have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 := by
    have hsp1 := sum_sdiff (subset_univ ({s1, s3} : Finset (Fin 6)))
      (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2)
    have hsp2 := sum_sdiff (subset_univ ({s1, s3} : Finset (Fin 6)))
      (f := fun y : Fin 6 => ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2)
    have hrest : ∑ y ∈ Finset.univ \ ({s1, s3} : Finset (Fin 6)),
        ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
        ∑ y ∈ Finset.univ \ ({s1, s3} : Finset (Fin 6)),
        ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        rw [hload_other y (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))]; rfl
    rw [sum_pair h13, hload_1, hload_3, hw1, hw3] at hsp1; rw [sum_pair h13] at hsp2
    change _ + ((ctx.load s1 + ctx.w s1) ^ 2 + (ctx.load s3 + ctx.w s3) ^ 2) = _ at hsp2
    rw [hl1, hw1, hl3, hw3] at hsp2; omega
  have hsm_card_eq : ∀ x : Fin 13, (S' x ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
    by_cases h1 : x = v
    · rw [h1, hS'_v]
      have heq : insert s3 ((ctx.S v).erase s1) ∩ ctx.small = insert s3 ((ctx.S v ∩ ctx.small).erase s1) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hsm⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, hsm⟩
        · rintro (rfl | ⟨h1, h2, hsm⟩); exact ⟨Or.inl rfl, hs3_sm⟩; exact ⟨Or.inr ⟨h1, h2⟩, hsm⟩
      rw [heq, card_insert_of_notMem (fun h => hv3_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hvS1, hs1_sm⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.small).card := card_pos.mpr ⟨s1, mem_inter.mpr ⟨hvS1, hs1_sm⟩⟩; omega
    · rw [hS'_other x h1]
  have hw3_card_eq : ∀ x : Fin 13, (S' x ∩ ctx.w3).card = (ctx.S x ∩ ctx.w3).card := fun x => by
    by_cases h1 : x = v
    · rw [h1, hS'_v]
      have heq : insert s3 ((ctx.S v).erase s1) ∩ ctx.w3 = insert s3 ((ctx.S v ∩ ctx.w3).erase s1) := by
        ext y; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hsm⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, hsm⟩
        · rintro (rfl | ⟨h1, h2, hsm⟩); exact ⟨Or.inl rfl, hs3⟩; exact ⟨Or.inr ⟨h1, h2⟩, hsm⟩
      rw [heq, card_insert_of_notMem (fun h => hv3_notS (mem_inter.mp (mem_erase.mp h).2).1),
          card_erase_of_mem (mem_inter.mpr ⟨hvS1, hs1⟩)]
      have hpos : 1 ≤ (ctx.S v ∩ ctx.w3).card := card_pos.mpr ⟨s1, mem_inter.mpr ⟨hvS1, hs1⟩⟩; omega
    · rw [hS'_other x h1]
  have hv_w3_2 : (ctx.S v ∩ ctx.w3).card = 2 := by rw [hv_w3_eq, card_pair h12]
  have hv_sm_2 : 2 ≤ (ctx.S v ∩ ctx.small).card := by
    have hsub : ctx.S v ∩ ctx.w3 ⊆ ctx.S v ∩ ctx.small := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1, by rw [hsmall_iff]; have := (mem_filter.mp (mem_inter.mp hx).2).2; omega⟩
    have := card_le_card hsub; omega
  have hbig_mem_eq : ∀ y ∈ ctx.big, ∀ x : Fin 13, y ∈ S' x ↔ y ∈ ctx.S x := fun y hy x => by
    have hy1 : y ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs1_sm) hy
    have hy3 : y ≠ s3 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs3_sm) hy
    by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hy1, hy3]
  have hE4_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hy1 : y ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs1_sm) hy
      have hy3 : y ≠ s3 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs3_sm) hy
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and]
      have hdj_iff : Disjoint (S' x) ctx.small ↔ Disjoint (ctx.S x) ctx.small := by
        rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← card_eq_zero, ← card_eq_zero, hsm_card_eq x]
      rw [hdj_iff]; by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hy1, hy3]
  have hE5_eq : ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
      ∑ y ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 :=
    sum_congr rfl fun y hy => by
      have hy1 : y ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs1_sm) hy
      have hy3 : y ≠ s3 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs3_sm) hy
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
      by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, hy1, hy3]
  have hE6_eq : ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
      ∑ y ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 :=
    sum_congr rfl fun y _ => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hsm_card_eq x]
      by_cases h1 : x = v
      · rw [h1]; simp [hvnb0, show ¬((ctx.S v ∩ ctx.small).card ≤ 1) by omega]
      · simp [hS'_other x h1]
  have hEw3_eq : ctx.Ew3val S' = ctx.Ew3val ctx.S := by
    dsimp only [Ew3val]
    have hsub : ({s1, s3} : Finset (Fin 6)) ⊆ ctx.w3 := insert_subset hs1 (singleton_subset_iff.mpr hs3)
    have hsp1 := sum_sdiff hsub (f := fun y : Fin 6 => (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card)
    have hsp2 := sum_sdiff hsub (f := fun y : Fin 6 => (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card)
    have hrest : ∑ y ∈ ctx.w3 \ ({s1, s3} : Finset (Fin 6)), (Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card =
        ∑ y ∈ ctx.w3 \ ({s1, s3} : Finset (Fin 6)), (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card :=
      sum_congr rfl fun y hy => by
        have hyn := (mem_sdiff.mp hy).2
        exact hload_other y (fun e => hyn (e ▸ mem_insert_self _ _)) (fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _)))
    rw [sum_pair h13, hload_1, hload_3] at hsp1; rw [sum_pair h13] at hsp2
    change _ + (ctx.load s1 + ctx.load s3) = _ at hsp2; omega
  have hE7_eq : ∑ y ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)).card ^ 2 =
      ∑ y ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)).card ^ 2 :=
    sum_congr rfl fun y _ => by
      congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hw3_card_eq x]
      by_cases h1 : x = v
      · rw [h1]; simp [hvnb0, show ¬((ctx.S v ∩ ctx.w3).card ≤ 1) by omega]
      · simp [hS'_other x h1]
  have hE8_le := opt.hminE8 S' hVC hE1_eq (fun x => by ext y; simp only [mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hbig_mem_eq y h2 x).mpr h1, h2⟩⟩) hsm_card_eq hE6_eq hEw3_eq hE7_eq
  -- Compare E8val S' vs E8val ctx.S: only pairs {s1, s2} and {s2, s3} change!
  let ov0 (a b : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x => a ∈ ctx.S x ∧ b ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0
  let ov1 (a b : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun x => a ∈ S' x ∧ b ∈ S' x ∧ x ∉ ctx.bstarNoS0
  have hov_sym : ∀ a b, (ov0 a b).card = (ov0 b a).card ∧ (ov1 a b).card = (ov1 b a).card := fun a b =>
    ⟨by congr 1; ext x; simp only [ov0, mem_filter]; tauto, by congr 1; ext x; simp only [ov1, mem_filter]; tauto⟩
  have hov_other : ∀ a ∈ ctx.w3, ∀ b ∈ ctx.w3.erase a,
      ¬((a = s1 ∧ b = s2) ∨ (a = s2 ∧ b = s1) ∨ (a = s2 ∧ b = s3) ∨ (a = s3 ∧ b = s2)) →
      ov1 a b = ov0 a b := fun a ha b hb hnot => by
    have hab : a ≠ b := (mem_erase.mp hb).1.symm
    have hbw3 : b ∈ ctx.w3 := (mem_erase.mp hb).2
    ext x; simp only [ov1, ov0, mem_filter, mem_univ, true_and]
    by_cases h1 : x = v
    · rw [h1]
      have h0 : ¬(a ∈ ctx.S v ∧ b ∈ ctx.S v) := fun ⟨haS, hbS⟩ => by
        have ham : a ∈ ({s1, s2} : Finset (Fin 6)) := hv_w3_eq ▸ mem_inter.mpr ⟨haS, ha⟩
        have hbm : b ∈ ({s1, s2} : Finset (Fin 6)) := hv_w3_eq ▸ mem_inter.mpr ⟨hbS, hbw3⟩
        rcases mem_insert.mp ham with rfl | h1' <;> rcases mem_insert.mp hbm with rfl | h2'
        · exact hab rfl
        · exact hnot (Or.inl ⟨rfl, mem_singleton.mp h2'⟩)
        · exact hnot (Or.inr (Or.inl ⟨mem_singleton.mp h1', rfl⟩))
        · exact hab (by rw [mem_singleton.mp h1', mem_singleton.mp h2'])
      have h1' : ¬(a ∈ S' v ∧ b ∈ S' v) := fun ⟨haS, hbS⟩ => by
        have hS'w3 : S' v ∩ ctx.w3 = {s3, s2} := by
          ext y; simp only [hS'_v, mem_inter, mem_insert, mem_erase, mem_singleton]
          constructor
          · rintro ⟨rfl | ⟨h1', hyS⟩, hyw3⟩; exact Or.inl rfl
            have ym : y ∈ ({s1, s2} : Finset (Fin 6)) := hv_w3_eq ▸ mem_inter.mpr ⟨hyS, hyw3⟩
            rcases mem_insert.mp ym with rfl | h2'; exact absurd rfl h1'; exact Or.inr (mem_singleton.mp h2')
          · rintro (rfl | rfl); exact ⟨Or.inl rfl, hs3⟩; exact ⟨Or.inr ⟨h12.symm, hvS2⟩, hs2⟩
        have ham : a ∈ ({s3, s2} : Finset (Fin 6)) := hS'w3 ▸ mem_inter.mpr ⟨haS, ha⟩
        have hbm : b ∈ ({s3, s2} : Finset (Fin 6)) := hS'w3 ▸ mem_inter.mpr ⟨hbS, hbw3⟩
        rcases mem_insert.mp ham with rfl | h1' <;> rcases mem_insert.mp hbm with rfl | h2'
        · exact hab rfl
        · exact hnot (Or.inr (Or.inr (Or.inr ⟨rfl, mem_singleton.mp h2'⟩)))
        · exact hnot (Or.inr (Or.inr (Or.inl ⟨mem_singleton.mp h1', rfl⟩)))
        · exact hab (by rw [mem_singleton.mp h1', mem_singleton.mp h2'])
      exact ⟨fun h => (h1' ⟨h.1, h.2.1⟩).elim, fun h => (h0 ⟨h.1, h.2.1⟩).elim⟩
    · simp [hS'_other x h1]
  have hov12 : (ov1 s1 s2).card = (ov0 s1 s2).card - 1 := by
    have heq : ov1 s1 s2 = (ov0 s1 s2).erase v := by
      ext x; simp only [ov1, ov0, mem_filter, mem_univ, true_and, mem_erase]
      by_cases h1 : x = v <;> simp [hS'_v, hS'_other, h1, h13]
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hvS1, hvS2, hvnb0⟩)]
  have hov23_0 : (ov0 s2 s3).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
    (mem_filter.mp hx).2.2.2 (h23_sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2.1⟩⟩)))
  have hov23_1 : (ov1 s2 s3).card = 1 := by
    have heq : ov1 s2 s3 = {v} := by
      ext x; simp only [ov1, mem_filter, mem_univ, true_and, mem_singleton]
      by_cases h1 : x = v
      · rw [h1]; simp [hS'_v, hvS2, h12.symm, hvnb0]
      · simp only [hS'_other x h1, h1, iff_false]; rintro ⟨h2, h3, hnb⟩
        exact hnb (h23_sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h2⟩, mem_filter.mpr ⟨mem_univ _, h3⟩⟩))
    rw [heq, card_singleton]
  -- Split E8val sum by c1 ∈ {s1, s2, s3} vs rest
  have hrow_other : ∀ c1 ∈ ctx.w3, c1 ≠ s1 → c1 ≠ s2 → c1 ≠ s3 →
      ∑ c2 ∈ ctx.w3.erase c1, (ov1 c1 c2).card ^ 2 = ∑ c2 ∈ ctx.w3.erase c1, (ov0 c1 c2).card ^ 2 := fun c1 hc1 h1 h2 h3 =>
    sum_congr rfl fun c2 hc2 => by rw [hov_other c1 hc1 c2 hc2 (by tauto)]
  have hrow_s1 : ∑ c2 ∈ ctx.w3.erase s1, (ov1 s1 c2).card ^ 2 + (ov0 s1 s2).card ^ 2 =
      ∑ c2 ∈ ctx.w3.erase s1, (ov0 s1 c2).card ^ 2 + (ov1 s1 s2).card ^ 2 := by
    have hm : s2 ∈ ctx.w3.erase s1 := mem_erase.mpr ⟨h12.symm, hs2⟩
    rw [← add_sum_erase (ctx.w3.erase s1) _ hm, ← add_sum_erase (ctx.w3.erase s1) _ hm]
    have hr : ∑ c2 ∈ (ctx.w3.erase s1).erase s2, (ov1 s1 c2).card ^ 2 =
        ∑ c2 ∈ (ctx.w3.erase s1).erase s2, (ov0 s1 c2).card ^ 2 :=
      sum_congr rfl fun c2 hc2 => by
        have hne2 := (mem_erase.mp hc2).1
        rw [hov_other s1 hs1 c2 (mem_erase.mp hc2).2 (by intro h; rcases h with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> [exact hne2 e; exact h12 e; exact h12 e; exact h13 e])]
    rw [hr]; omega
  have hrow_s3 : ∑ c2 ∈ ctx.w3.erase s3, (ov1 s3 c2).card ^ 2 + (ov0 s2 s3).card ^ 2 =
      ∑ c2 ∈ ctx.w3.erase s3, (ov0 s3 c2).card ^ 2 + (ov1 s2 s3).card ^ 2 := by
    have hm : s2 ∈ ctx.w3.erase s3 := mem_erase.mpr ⟨h23, hs2⟩
    rw [← add_sum_erase (ctx.w3.erase s3) _ hm, ← add_sum_erase (ctx.w3.erase s3) _ hm]
    have hr : ∑ c2 ∈ (ctx.w3.erase s3).erase s2, (ov1 s3 c2).card ^ 2 =
        ∑ c2 ∈ (ctx.w3.erase s3).erase s2, (ov0 s3 c2).card ^ 2 :=
      sum_congr rfl fun c2 hc2 => by
        have hne2 := (mem_erase.mp hc2).1
        rw [hov_other s3 hs3 c2 (mem_erase.mp hc2).2 (by intro h; rcases h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e⟩ <;> [exact h13 e.symm; exact h23 e.symm; exact h23 e.symm; exact hne2 e])]
    rw [hr, (hov_sym s3 s2).1, (hov_sym s3 s2).2]; omega
  have hrow_s2 : ∑ c2 ∈ ctx.w3.erase s2, (ov1 s2 c2).card ^ 2 + ((ov0 s1 s2).card ^ 2 + (ov0 s2 s3).card ^ 2) =
      ∑ c2 ∈ ctx.w3.erase s2, (ov0 s2 c2).card ^ 2 + ((ov1 s1 s2).card ^ 2 + (ov1 s2 s3).card ^ 2) := by
    have hsub : ({s1, s3} : Finset (Fin 6)) ⊆ ctx.w3.erase s2 :=
      insert_subset (mem_erase.mpr ⟨h12, hs1⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨h23.symm, hs3⟩))
    have hsp1 := sum_sdiff hsub (f := fun c2 => (ov1 s2 c2).card ^ 2)
    have hsp2 := sum_sdiff hsub (f := fun c2 => (ov0 s2 c2).card ^ 2)
    have hr : ∑ c2 ∈ (ctx.w3.erase s2) \ ({s1, s3} : Finset (Fin 6)), (ov1 s2 c2).card ^ 2 =
        ∑ c2 ∈ (ctx.w3.erase s2) \ ({s1, s3} : Finset (Fin 6)), (ov0 s2 c2).card ^ 2 :=
      sum_congr rfl fun c2 hc2 => by
        have hyn := (mem_sdiff.mp hc2).2
        have hne1 : c2 ≠ s1 := fun e => hyn (e ▸ mem_insert_self _ _)
        have hne3 : c2 ≠ s3 := fun e => hyn (e ▸ mem_insert_of_mem (mem_singleton_self _))
        rw [hov_other s2 hs2 c2 (mem_sdiff.mp hc2).1 (by intro h; rcases h with ⟨e, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _⟩ <;> [exact h12 e.symm; exact hne1 e; exact hne3 e; exact h23 e])]
    rw [sum_pair h13, (hov_sym s2 s1).2] at hsp1; rw [sum_pair h13, (hov_sym s2 s1).1] at hsp2; omega
  have hsub3 : ({s1, s2, s3} : Finset (Fin 6)) ⊆ ctx.w3 :=
    insert_subset hs1 (insert_subset hs2 (singleton_subset_iff.mpr hs3))
  have hE8_sp1 := sum_sdiff hsub3 (f := fun c1 => ∑ c2 ∈ ctx.w3.erase c1, (ov1 c1 c2).card ^ 2)
  have hE8_sp2 := sum_sdiff hsub3 (f := fun c1 => ∑ c2 ∈ ctx.w3.erase c1, (ov0 c1 c2).card ^ 2)
  have hE8_rest : ∑ c1 ∈ ctx.w3 \ ({s1, s2, s3} : Finset (Fin 6)), ∑ c2 ∈ ctx.w3.erase c1, (ov1 c1 c2).card ^ 2 =
      ∑ c1 ∈ ctx.w3 \ ({s1, s2, s3} : Finset (Fin 6)), ∑ c2 ∈ ctx.w3.erase c1, (ov0 c1 c2).card ^ 2 :=
    sum_congr rfl fun c1 hc1 => by
      have hyn := (mem_sdiff.mp hc1).2
      exact hrow_other c1 (mem_sdiff.mp hc1).1 (fun e => hyn (e ▸ mem_insert_self _ _))
        (fun e => hyn (e ▸ mem_insert_of_mem (mem_insert_self _ _)))
        (fun e => hyn (e ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  rw [sum_insert (by simp [h12, h13]), sum_pair h23] at hE8_sp1 hE8_sp2
  have hstrict : (ov1 s1 s2).card ^ 2 + (ov1 s2 s3).card ^ 2 < (ov0 s1 s2).card ^ 2 + (ov0 s2 s3).card ^ 2 := by
    rw [hov12, hov23_0, hov23_1]
    have haux : ∀ a : ℕ, 2 ≤ a → (a - 1) ^ 2 + 1 ^ 2 < a ^ 2 + 0 ^ 2 := fun a ha => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
      have hsub1 : 2 + k - 1 = k + 1 := by omega
      rw [hsub1]; ring_nf; omega
    exact haux _ hov12_ge2
  change ∑ c1 ∈ ctx.w3, ∑ c2 ∈ ctx.w3.erase c1, (ov0 c1 c2).card ^ 2 ≤
      ∑ c1 ∈ ctx.w3, ∑ c2 ∈ ctx.w3.erase c1, (ov1 c1 c2).card ^ 2 at hE8_le
  omega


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
/-- Case 6 (`W66`, `idx = 4`, `load s3 = load s4 = 5`, `load s5 ≤ 3`, with `A s3 ∩ A s5 ⊆ b0` and `A s4 ∩ A s5 ⊆ b0`). -/
lemma hstair_w3_w66_idx4_l5_le3_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl4 : ctx.load (ctx.ord 4) = 5) (hl5_le3 : ctx.load (ctx.ord 5) ≤ 3)
    (h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (h45 : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0) : False := by
  obtain ⟨hw0, hw1, hord2_eq, hw2, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  set b0 := ctx.ord 0; set b1 := ctx.ord 1
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hl3 : ctx.load s3 = 5 := by
    have hge := ctx.hord_load_anti (show (3 : Fin 6) ≤ 4 by decide) (by rw [hwj3 3 (by decide), hwj3 4 (by decide)])
    change ctx.load s4 ≤ ctx.load s3 at hge
    have hle := ctx.hload_u3_le5_optN7 opt s3 hw3; omega
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hsub_W : ∀ s : Fin 6, (s = s3 ∨ s = s4) → ctx.A s ⊆ ctx.A s5 ∪ ctx.U s5 := fun s hs v hv => by
    by_contra hnot; rw [mem_union, not_or] at hnot
    have hne : s ≠ s5 := by rcases hs with rfl | rfl <;> assumption
    have hgap : ctx.Lval s5 + 2 ≤ ctx.Lval s := by
      dsimp only [Lval]; rcases hs with rfl | rfl <;> omega
    exact ctx.move1_E1_n7 opt hn7 hne hv (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩))
      (ctx.hnot_forbid_of_small_n7 hs5_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv).2) hnot.2) hgap
  have h35_ge2 : 2 ≤ (ctx.A s3 ∩ ctx.A s5).card := by
    have h1 : ctx.A s3 \ ctx.A s5 ⊆ ctx.U s5 := fun v hv =>
      (mem_union.mp (hsub_W s3 (Or.inl rfl) (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
    have h2 := card_le_card h1; change _ ≤ ctx.w s5 at h2
    have h3 := card_sdiff_add_card_inter (ctx.A s3) (ctx.A s5); change _ + _ = ctx.load s3 at h3; omega
  have h45_ge2 : 2 ≤ (ctx.A s4 ∩ ctx.A s5).card := by
    have h1 : ctx.A s4 \ ctx.A s5 ⊆ ctx.U s5 := fun v hv =>
      (mem_union.mp (hsub_W s4 (Or.inr rfl) (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
    have h2 := card_le_card h1; change _ ≤ ctx.w s5 at h2
    have h3 := card_sdiff_add_card_inter (ctx.A s4) (ctx.A s5); change _ + _ = ctx.load s4 at h3; omega
  have hb0_card3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  -- Pigeonhole on bstarNoS0 (size 3) gives v* ∈ A s3 ∩ A s4 ∩ A s5 ⊆ b0 => need v* ≥ 3 => need s0 = 3, d3 s0 = 1, s0 ∉ bother, ∀ c, s0 ∉ U c!
  have hex_vstar : ((ctx.A s3 ∩ ctx.A s5) ∩ (ctx.A s4 ∩ ctx.A s5)).Nonempty := by
    refine card_pos.mp ?_
    have hu := card_union_add_card_inter (ctx.A s3 ∩ ctx.A s5) (ctx.A s4 ∩ ctx.A s5)
    have hle := (card_le_card (union_subset h35 h45)).trans (le_of_eq hb0_card3)
    omega
  obtain ⟨vs, hvs⟩ := hex_vstar
  have hvs3 := (mem_inter.mp (mem_inter.mp hvs).1).1
  have hvs4 := (mem_inter.mp (mem_inter.mp hvs).2).1
  have hvs5 := (mem_inter.mp (mem_inter.mp hvs).1).2
  have hvs_b0 : vs ∈ ctx.bstarNoS0 := h35 (mem_inter.mp hvs).1
  have hnd_vs_ge3 : 3 ≤ ctx.need vs := by
    rw [← opt.hS_card vs]
    have hsub : ({s3, s4, s5} : Finset (Fin 6)) ⊆ ctx.S vs :=
      insert_subset (mem_filter.mp hvs3).2 (insert_subset (mem_filter.mp hvs4).2 (singleton_subset_iff.mpr (mem_filter.mp hvs5).2))
    have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [hs34, hs35]), card_pair hs45] at hc; exact hc
  have hd2_s0_ge8 : 8 ≤ ctx.d2 ctx.s0 := by
    have hmax := ctx.hs0_max vs (mem_erase.mp hvs_b0).2
    have hnd_vs : ctx.need vs = ctx.d2 vs - 5 := by
      dsimp only [need, base]; rw [if_pos ⟨(mem_erase.mp hvs_b0).2, (mem_erase.mp hvs_b0).1⟩]
    change ctx.d2 vs - 5 ≤ ctx.d2 ctx.s0 - 5 at hmax; omega
  have hd3_s0_1 : ctx.d3 ctx.s0 = 1 := by
    have hge1 : 1 ≤ ctx.d3 ctx.s0 := by rw [ctx.hd3_eq_uCnt ctx.s0, if_pos ctx.hs0_mem]; omega
    dsimp only [d2] at hd2_s0_ge8; rw [if_pos ctx.hs0_mem] at hd2_s0_ge8; split_ifs at hd2_s0_ge8 <;> omega
  have hs0_notU : ∀ c : Fin 6, ctx.s0 ∉ ctx.U c := fun c h => by
    have h1 := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at h1
    have hpos : 1 ≤ ctx.uCnt ctx.s0 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
  have hs0_not_bo : ctx.s0 ∉ ctx.bother := fun h => hs0_notU ctx.c_bo ((ctx.hbo_eq_U hw66).symm ▸ h)
  have hnd_s0_3 : ctx.need ctx.s0 = 3 := by
    dsimp only [need, d2, base]; simp [ctx.hs0_mem, hs0_not_bo, hd3_s0_1]
  have hs0_not3 : ctx.s0 ∉ ctx.A s3 := fun h => by
    rcases mem_union.mp (hsub_W s3 (Or.inl rfl) h) with h5 | hU
    · exact (mem_erase.mp (h35 (mem_inter.mpr ⟨h, h5⟩))).1 rfl
    · exact hs0_notU s5 hU
  have hs0_not4 : ctx.s0 ∉ ctx.A s4 := fun h => by
    rcases mem_union.mp (hsub_W s4 (Or.inr rfl) h) with h5 | hU
    · exact (mem_erase.mp (h45 (mem_inter.mpr ⟨h, h5⟩))).1 rfl
    · exact hs0_notU s5 hU
  have hs0_S_sub : ctx.S ctx.s0 ⊆ {b0, b1, ctx.c_bo, s5} := fun c hc => by
    have hne3 : c ≠ s3 := fun e => hs0_not3 (mem_filter.mpr ⟨mem_univ _, e ▸ hc⟩)
    have hne4 : c ≠ s4 := fun e => hs0_not4 (mem_filter.mpr ⟨mem_univ _, e ▸ hc⟩)
    rcases ctx.hsmall_or_big c with hsm | hbg
    · rw [hsm_eq] at hsm; simp only [mem_insert, mem_singleton] at hsm
      rcases hsm with rfl | rfl | rfl | rfl <;> simp [hne3, hne4] at *
    · rw [hbg_eq] at hbg; simp only [mem_insert, mem_singleton] at hbg
      rcases hbg with rfl | rfl <;> simp
  have hl5_ge2 : 2 ≤ ctx.load s5 := le_trans h35_ge2 (card_le_card inter_subset_right)
  -- Subcase 1: load s5 = 2 => A s5 ⊆ b0 => s0 ∉ A s5 => s0 ∈ A b for some b ∈ big => Lval b ≥ 7 = Lval s5 + 2 => move1_E1_n7!
  by_cases hl5_2 : ctx.load s5 = 2
  · have hA5_sub_b0 : ctx.A s5 ⊆ ctx.bstarNoS0 := by
      have heq : ctx.A s3 ∩ ctx.A s5 = ctx.A s5 := eq_of_subset_of_card_le inter_subset_right (by change ctx.load s5 ≤ _; omega)
      exact heq ▸ h35
    have hs0_not5 : ctx.s0 ∉ ctx.A s5 := fun h => (mem_erase.mp (hA5_sub_b0 h)).1 rfl
    have hsub3 : ctx.S ctx.s0 ⊆ {b0, b1, ctx.c_bo} := fun c hc => by
      have hm := hs0_S_sub hc; simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd (mem_filter.mpr ⟨mem_univ ctx.s0, hc⟩) hs0_not5
    have hb0_in : b0 ∈ ctx.S ctx.s0 := by
      by_contra hnb0
      have hsub2 : ctx.S ctx.s0 ⊆ {b1, ctx.c_bo} := fun c hc => by
        have hm := hsub3 hc; simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | h; exact absurd hc hnb0; exact h
      have hc := (card_le_card hsub2).trans (card_le_two); rw [opt.hS_card ctx.s0] at hc; omega
    have hlb0_pos : 1 ≤ ctx.load b0 := card_pos.mpr ⟨ctx.s0, mem_filter.mpr ⟨mem_univ _, hb0_in⟩⟩
    exact ctx.move1_E1_n7 opt hn7 (show b0 ≠ s5 from ctx.ord.injective.ne (by decide))
      (mem_filter.mpr ⟨mem_univ _, hb0_in⟩) (fun h => hs0_not5 (mem_filter.mpr ⟨mem_univ _, h⟩))
      (ctx.hnot_forbid_of_small_n7 hs5_sm (by omega) (hs0_notU s5))
      (by dsimp only [Lval]; omega)
  -- Subcase 2: load s5 = 3!
  have hl5_3 : ctx.load s5 = 3 := by omega
  have hsum_all : ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.k_bo = 6 := by
    have htot := (ctx.hsum_load_optN7 opt hn7).1; rw [if_neg (by omega)] at htot
    have h1 := sum_union ctx.hdisj_sm_big (f := ctx.load)
    have hu : ctx.small ∪ ctx.big = Finset.univ := by ext x; simp only [mem_union, mem_univ, iff_true]; exact ctx.hsmall_or_big x
    rw [hu, hbg_eq, hsm_eq, sum_pair (show b0 ≠ b1 from ctx.ord.injective.ne (by decide)),
        sum_insert (by rw [← hord2_eq]; simp [s3, s4, s5, ctx.ord.injective.eq_iff]),
        sum_insert (by simp [s3, s4, s5, ctx.ord.injective.eq_iff]),
        sum_pair hs45] at h1
    omega
  have hbo_eq_U : ctx.U ctx.c_bo = ctx.bother := ctx.hbo_eq_U hw66
  -- Subcase 2a: s0 ∉ A s5 => S s0 = {b0, b1, c_bo} => load b0 = load b1 = 1 (else move1_E1 to s5), load c_bo + k_bo = 4!
  by_cases hs0_5 : ctx.s0 ∈ ctx.A s5
  · -- s0 ∈ A s5 => |A s5 ∩ b0| = 2 => A s3 = A s4 = (A s5 ∩ b0) ∪ U s5!
    have hA5b0_card : (ctx.A s5 ∩ ctx.bstarNoS0).card = 2 := by
      have hge : 2 ≤ (ctx.A s5 ∩ ctx.bstarNoS0).card :=
        h35_ge2.trans (card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).2, h35 hv⟩)
      have hsub : ctx.A s5 ∩ ctx.bstarNoS0 ⊆ (ctx.A s5).erase ctx.s0 := fun v hv =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hv).2).1, (mem_inter.mp hv).1⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hs0_5] at hle; change _ ≤ ctx.load s5 - 1 at hle; omega
    have hA3_eq : ctx.A s3 = (ctx.A s5 ∩ ctx.bstarNoS0) ∪ ctx.U s5 := by
      have hsub : ctx.A s3 ⊆ (ctx.A s5 ∩ ctx.bstarNoS0) ∪ ctx.U s5 := fun v hv => by
        rcases mem_union.mp (hsub_W s3 (Or.inl rfl) hv) with h5 | hU
        · exact mem_union_left _ (mem_inter.mpr ⟨h5, h35 (mem_inter.mpr ⟨hv, h5⟩)⟩)
        · exact mem_union_right _ hU
      have hdj : Disjoint (ctx.A s5 ∩ ctx.bstarNoS0) (ctx.U s5) := (ctx.hdisj_A_U_optN7 opt s5).mono_left inter_subset_left
      exact eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdj, hA5b0_card]; change _ + ctx.w s5 ≤ ctx.load s3; omega)
    have hA4_eq : ctx.A s4 = (ctx.A s5 ∩ ctx.bstarNoS0) ∪ ctx.U s5 := by
      have hsub : ctx.A s4 ⊆ (ctx.A s5 ∩ ctx.bstarNoS0) ∪ ctx.U s5 := fun v hv => by
        rcases mem_union.mp (hsub_W s4 (Or.inr rfl) hv) with h5 | hU
        · exact mem_union_left _ (mem_inter.mpr ⟨h5, h45 (mem_inter.mpr ⟨hv, h5⟩)⟩)
        · exact mem_union_right _ hU
      have hdj : Disjoint (ctx.A s5 ∩ ctx.bstarNoS0) (ctx.U s5) := (ctx.hdisj_A_U_optN7 opt s5).mono_left inter_subset_left
      exact eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdj, hA5b0_card]; change _ + ctx.w s5 ≤ ctx.load s4; omega)
    -- Every v ∈ A s5 ∩ b0 has s3, s4, s5 ∈ S v => need v ≥ 3 => d3 v = 1 => v ∉ U c_bo (= bother)!
    have hA5b0_notUc : ∀ v ∈ ctx.A s5 ∩ ctx.bstarNoS0, v ∉ ctx.U ctx.c_bo := fun v hv hUc => by
      have hv3 : s3 ∈ ctx.S v := (mem_filter.mp (show v ∈ ctx.A s3 from hA3_eq.symm ▸ mem_union_left _ hv)).2
      have hv4 : s4 ∈ ctx.S v := (mem_filter.mp (show v ∈ ctx.A s4 from hA4_eq.symm ▸ mem_union_left _ hv)).2
      have hv5 : s5 ∈ ctx.S v := (mem_filter.mp (mem_inter.mp hv).1).2
      have hnd3 : 3 ≤ ctx.need v := by
        rw [← opt.hS_card v]
        have hc := card_le_card (insert_subset hv3 (insert_subset hv4 (singleton_subset_iff.mpr hv5)))
        rw [card_insert_of_notMem (by simp [hs34, hs35]), card_pair hs45] at hc; exact hc
      have hd1 := ctx.hd3_le1_of_need_ge3 hnd3
      have hu1 : 1 ≤ ctx.uCnt v := card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, hbo_eq_U ▸ hUc⟩⟩
      have hd2 : 2 ≤ ctx.d3 v := by rw [ctx.hd3_eq_uCnt v, if_pos (mem_erase.mp (mem_inter.mp hv).2).2]; omega
      omega
    -- |A s3 \ U c_bo| ≥ 4 (since A s5 ∩ b0 disjoint from U c_bo and |U s5 ∩ U c_bo| ≤ 1)!
    have hA3_sdiff_Uc : 4 ≤ (ctx.A s3 \ ctx.U ctx.c_bo).card := by
      have hsub : ctx.A s3 ∩ ctx.U ctx.c_bo ⊆ ctx.U s5 ∩ ctx.bother := fun v hv => by
        have hvA := (mem_inter.mp hv).1; have hvUc := (mem_inter.mp hv).2
        rw [hA3_eq] at hvA
        rcases mem_union.mp hvA with hb0 | hU5
        · exact absurd hvUc (hA5b0_notUc v hb0)
        · exact mem_inter.mpr ⟨hU5, hbo_eq_U ▸ hvUc⟩
      have hle := (card_le_card hsub).trans (ctx.hU_w3_inter_bother_le1 hw5)
      have hsp := card_sdiff_add_card_inter (ctx.A s3) (ctx.U ctx.c_bo); change _ + _ = ctx.load s3 at hsp; omega
    have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
    -- Case load c_bo ≤ 2: move1_E1_n7 forces A s3 \ U c_bo ⊆ A c_bo (4 ≤ 2)!
    by_cases hlc2 : ctx.load ctx.c_bo ≤ 2
    · have hsub : ctx.A s3 \ ctx.U ctx.c_bo ⊆ ctx.A ctx.c_bo := fun v hv => by
        by_contra hnot
        exact ctx.move1_E1_n7 opt hn7 (show s3 ≠ ctx.c_bo from by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide))
          (mem_sdiff.mp hv).1 (fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩))
          (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp hv).1).2) (mem_sdiff.mp hv).2)
          (by dsimp only [Lval]; omega)
      have hc := card_le_card hsub; change _ ≤ ctx.load ctx.c_bo at hc; omega
    -- Case load c_bo = 3: every x ∈ (U s5 \ b0) \ U c_bo has ¬isSmLow x (in A s3 ∩ A s4) => in A c_bo by move1_w3_to_cbo_Ew3_n7!
    by_cases hlc3 : ctx.load ctx.c_bo = 3
    · have hU5_nb0_sub : (ctx.U s5 \ ctx.bstarNoS0) \ ctx.U ctx.c_bo ⊆ ctx.A ctx.c_bo := fun x hx => by
        have hxU5 := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
        have hxnb0 := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
        have hxnotUc := (mem_sdiff.mp hx).2
        have hx3 : x ∈ ctx.A s3 := hA3_eq.symm ▸ mem_union_right _ hxU5
        have hx4 : x ∈ ctx.A s4 := hA4_eq.symm ▸ mem_union_right _ hxU5
        have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hx3).2, hs3_sm⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hx4).2, hs4_sm⟩)))
          rw [card_pair hs34] at hc; exact hc
        by_contra hnot
        exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 (by omega) hx3 (fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)) hxnotUc
          (Or.inl ⟨hxnb0, h2c⟩)
      -- Every x ∈ (U s5 \ b0) \ U c_bo is NOT smLow in c_bo!
      have hsmLow_c_le : ctx.smLowCnt ctx.c_bo + ((ctx.U s5 \ ctx.bstarNoS0) \ ctx.U ctx.c_bo).card ≤ 3 := by
        have hdj : Disjoint (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1))
            ((ctx.U s5 \ ctx.bstarNoS0) \ ctx.U ctx.c_bo) := disjoint_left.mpr fun x h1 h2 => by
          have hxU5 := (mem_sdiff.mp (mem_sdiff.mp h2).1).1; have hxnb0 := (mem_sdiff.mp (mem_sdiff.mp h2).1).2
          have hx3 : s3 ∈ ctx.S x := (mem_filter.mp (show x ∈ ctx.A s3 from hA3_eq.symm ▸ mem_union_right _ hxU5)).2
          have hx4 : s4 ∈ ctx.S x := (mem_filter.mp (show x ∈ ctx.A s4 from hA4_eq.symm ▸ mem_union_right _ hxU5)).2
          have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
            have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hx3, hs3_sm⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx4, hs4_sm⟩)))
            rw [card_pair hs34] at hc; exact hc
          rcases (mem_filter.mp h1).2.2 with hb | hle; exact hxnb0 hb; omega
        have hsub : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) ∪
            ((ctx.U s5 \ ctx.bstarNoS0) \ ctx.U ctx.c_bo) ⊆ ctx.A ctx.c_bo :=
          union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩) hU5_nb0_sub
        have hc := card_le_card hsub; rw [card_union_of_disjoint hdj] at hc
        change ctx.smLowCnt ctx.c_bo + _ ≤ ctx.load ctx.c_bo at hc; omega
      -- Meanwhile smLowCnt s3 ≥ |A s3 ∩ b0| = 2 + |U s5 ∩ b0|, AND |(U s5 \ b0) \ U c_bo| ≥ 2 - |U s5 ∩ b0|!
      have hU5_nb0_ge : 2 - (ctx.U s5 ∩ ctx.bstarNoS0).card ≤ ((ctx.U s5 \ ctx.bstarNoS0) \ ctx.U ctx.c_bo).card := by
        have h1 := card_sdiff_add_card_inter (ctx.U s5) ctx.bstarNoS0; change _ + _ = ctx.w s5 at h1
        have h2 := card_sdiff_add_card_inter (ctx.U s5 \ ctx.bstarNoS0) (ctx.U ctx.c_bo)
        have h3 : ((ctx.U s5 \ ctx.bstarNoS0) ∩ ctx.U ctx.c_bo).card ≤ 1 :=
          (card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, hbo_eq_U ▸ (mem_inter.mp hx).2⟩).trans (ctx.hU_w3_inter_bother_le1 hw5)
        omega
      have hsmLow_s3_ge : 2 + (ctx.U s5 ∩ ctx.bstarNoS0).card ≤ ctx.smLowCnt s3 := by
        have hdj : Disjoint (ctx.A s5 ∩ ctx.bstarNoS0) (ctx.U s5 ∩ ctx.bstarNoS0) := (ctx.hdisj_A_U_optN7 opt s5).mono inter_subset_left inter_subset_left
        have hsub : (ctx.A s5 ∩ ctx.bstarNoS0) ∪ (ctx.U s5 ∩ ctx.bstarNoS0) ⊆
            Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1) := fun x hx => by
          rcases mem_union.mp hx with h1 | h2
          · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (show x ∈ ctx.A s3 from hA3_eq.symm ▸ mem_union_left _ h1)).2, Or.inl (mem_inter.mp h1).2⟩
          · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (show x ∈ ctx.A s3 from hA3_eq.symm ▸ mem_union_right _ (mem_inter.mp h2).1)).2, Or.inl (mem_inter.mp h2).2⟩
        have hc := card_le_card hsub; rw [card_union_of_disjoint hdj, hA5b0_card] at hc; exact hc
      have hU5b0_le1 : (ctx.U s5 ∩ ctx.bstarNoS0).card ≤ 1 :=
        (card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_erase.mp (mem_inter.mp hx).2).2⟩).trans (ctx.hU_w3_inter_bstar_le1 hw5)
      have hgap6 : ctx.smLowCnt ctx.c_bo + 1 ≤ ctx.smLowCnt s3 := by omega
      -- Since |A s3 \ U c_bo| ≥ 4 > 3 = load c_bo, ∃ v ∈ (A s3 \ U c_bo) \ A c_bo!
      have hex : ((ctx.A s3 \ ctx.U ctx.c_bo) \ ctx.A ctx.c_bo).Nonempty := by
        refine card_pos.mp ?_
        have h1 := card_sdiff_add_card_inter (ctx.A s3 \ ctx.U ctx.c_bo) (ctx.A ctx.c_bo)
        have h2 : ((ctx.A s3 \ ctx.U ctx.c_bo) ∩ ctx.A ctx.c_bo).card ≤ 3 :=
          (card_le_card inter_subset_right).trans (by change ctx.load ctx.c_bo ≤ 3; omega)
        omega
      obtain ⟨v, hv⟩ := hex
      exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 (by omega)
        (mem_sdiff.mp (mem_sdiff.mp hv).1).1 (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
        (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (Or.inr hgap6)
    -- Case load c_bo = 4: Lval c_bo = 8 = Lval s5 + 2 => A c_bo ⊆ A s5 ∪ U s5!
    have hlc4 : ctx.load ctx.c_bo = 4 := by omega
    have hAc_sub : ctx.A ctx.c_bo ⊆ ctx.A s5 ∪ ctx.U s5 := fun v hv => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      exact ctx.move1_E1_n7 opt hn7 (show ctx.c_bo ≠ s5 from by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide))
        hv (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩))
        (ctx.hnot_forbid_of_small_n7 hs5_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv).2) hnot.2)
        (by dsimp only [Lval]; omega)
    -- Show load b0 + load b1 ≥ 2 => k_bo = 0 => every v ∈ bother has d3 v = 3 => need v = 0 => U s5 ∩ bother = ∅ => 1 ≤ k_bo!
    have hbg_ge2 : 2 ≤ ctx.load b0 + ctx.load b1 := by
      by_cases hs0c : ctx.c_bo ∈ ctx.S ctx.s0
      · -- s0 ∈ A c_bo: S s0 ⊆ {b0, b1, c_bo, s5} of size 3 => s0 in at least one big color!
        have hs0_bg : 1 ≤ (ctx.S ctx.s0 ∩ ctx.big).card := by
          by_contra h0; push Not at h0
          have hsub2 : ctx.S ctx.s0 ⊆ {ctx.c_bo, s5} := fun c hc => by
            have hm := hs0_S_sub hc; simp only [mem_insert, mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl
            · have hpos : 0 < (ctx.S ctx.s0 ∩ ctx.big).card := card_pos.mpr ⟨b0, mem_inter.mpr ⟨hc, by rw [hbg_eq]; simp⟩⟩; omega
            · have hpos : 0 < (ctx.S ctx.s0 ∩ ctx.big).card := card_pos.mpr ⟨b1, mem_inter.mpr ⟨hc, by rw [hbg_eq]; simp⟩⟩; omega
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hc := (card_le_card hsub2).trans card_le_two; rw [opt.hS_card ctx.s0] at hc; omega
        -- Also A c_bo \ A s5 ⊆ U s5 has size ≥ 4 - 3 = 1, pick u1 ∈ A c_bo ∩ U s5!
        -- u1 ∉ b0? Even if u1 ∈ b0, u1 ∉ bother (since u1 ∈ A c_bo) and u1 ≠ s0 (since u1 ∈ U s5) => need u1 is EVEN!
        -- And u1 ∈ A s3 ∩ A s4 ∩ A c_bo => need u1 ≥ 3 => need u1 ≥ 4 => u1 ∈ A b0 ∪ A b1!
        have hex_u1 : (ctx.A ctx.c_bo \ ctx.A s5).Nonempty := by
          refine card_pos.mp ?_
          have h1 := card_sdiff_add_card_inter (ctx.A ctx.c_bo) (ctx.A s5)
          have h2 : (ctx.A ctx.c_bo ∩ ctx.A s5).card ≤ 3 := (card_le_card inter_subset_right).trans (by change ctx.load s5 ≤ 3; omega)
          change _ + _ = ctx.load ctx.c_bo at h1; omega
        obtain ⟨u1, hu1⟩ := hex_u1
        have hu1_c := (mem_sdiff.mp hu1).1; have hu1_not5 := (mem_sdiff.mp hu1).2
        have hu1_U5 : u1 ∈ ctx.U s5 := (mem_union.mp (hAc_sub hu1_c)).resolve_left hu1_not5
        have hu1_3 : s3 ∈ ctx.S u1 := (mem_filter.mp (show u1 ∈ ctx.A s3 from hA3_eq.symm ▸ mem_union_right _ hu1_U5)).2
        have hu1_4 : s4 ∈ ctx.S u1 := (mem_filter.mp (show u1 ∈ ctx.A s4 from hA4_eq.symm ▸ mem_union_right _ hu1_U5)).2
        have hu1_not_bo : u1 ∉ ctx.bother := fun h => disjoint_left.mp (ctx.hdisj_A_U_optN7 opt ctx.c_bo) hu1_c (hbo_eq_U.symm ▸ h)
        have hu1_ne_s0 : u1 ≠ ctx.s0 := fun e => hs0_notU s5 (e ▸ hu1_U5)
        have hu1_nd_ge3 : 3 ≤ ctx.need u1 := by
          rw [← opt.hS_card u1]
          have hsub : ({ctx.c_bo, s3, s4} : Finset (Fin 6)) ⊆ ctx.S u1 :=
            insert_subset (mem_filter.mp hu1_c).2 (insert_subset hu1_3 (singleton_subset_iff.mpr hu1_4))
          have hc := card_le_card hsub
          rw [card_insert_of_notMem (by rw [← hord2_eq]; simp [s3, s4, ctx.ord.injective.eq_iff]), card_pair hs34] at hc; exact hc
        have hu1_even := (ctx.hneed_parity_not_bother hu1_not_bo).2 hu1_ne_s0
        have hu1_sm_le3 : (ctx.S u1 ∩ ctx.small).card ≤ 3 := by
          have hsub : ctx.S u1 ∩ ctx.small ⊆ ctx.small.erase s5 := fun x hx =>
            mem_erase.mpr ⟨fun e => hu1_not5 (mem_filter.mpr ⟨mem_univ _, e ▸ (mem_inter.mp hx).1⟩), (mem_inter.mp hx).2⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hs5_sm] at hc
          have hsm4 : ctx.small.card = 4 := ctx.hsmall_card
          omega
        have hu1_bg : 1 ≤ (ctx.S u1 ∩ ctx.big).card := by
          have htot_u1 : (ctx.S u1 ∩ ctx.small).card + (ctx.S u1 ∩ ctx.big).card = ctx.need u1 := by
            rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
            have heq : (ctx.S u1 ∩ ctx.small) ∪ (ctx.S u1 ∩ ctx.big) = ctx.S u1 := by
              ext x; simp only [mem_union, mem_inter]
              exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1, fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
            rw [heq, opt.hS_card u1]
          omega
        have hsum_bg : ctx.load b0 + ctx.load b1 = ∑ v : Fin 13, (ctx.S v ∩ ctx.big).card := by
          calc ctx.load b0 + ctx.load b1 = ∑ c ∈ ctx.big, ctx.load c := by rw [hbg_eq, sum_pair (show b0 ≠ b1 from ctx.ord.injective.ne (by decide))]
            _ = ∑ c ∈ ctx.big, ∑ v : Fin 13, if c ∈ ctx.S v then 1 else 0 := sum_congr rfl fun c _ => by dsimp only [load]; rw [card_filter]
            _ = ∑ v : Fin 13, ∑ c ∈ ctx.big, if c ∈ ctx.S v then 1 else 0 := sum_comm
            _ = ∑ v : Fin 13, (ctx.S v ∩ ctx.big).card := sum_congr rfl fun v _ => by
                  rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
        have hsub2 : ({ctx.s0, u1} : Finset (Fin 13)) ⊆ Finset.univ := subset_univ _
        have hle := sum_le_sum_of_subset_of_nonneg hsub2 (f := fun v => (ctx.S v ∩ ctx.big).card) fun _ _ _ => Nat.zero_le _
        rw [sum_pair hu1_ne_s0.symm] at hle; omega
      · -- s0 ∉ A c_bo => S s0 = {b0, b1, s5} => load b0 ≥ 1, load b1 ≥ 1!
        have hb0_in : b0 ∈ ctx.S ctx.s0 := by
          by_contra hnb0
          have hsub2 : ctx.S ctx.s0 ⊆ {b1, s5} := fun c hc => by
            have hm := hs0_S_sub hc; simp only [mem_insert, mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl
            · exact absurd hc hnb0
            · exact Or.inl rfl
            · exact absurd hc hs0c
            · exact Or.inr rfl
          have hc := (card_le_card hsub2).trans card_le_two; rw [opt.hS_card ctx.s0] at hc; omega
        have hb1_in : b1 ∈ ctx.S ctx.s0 := by
          by_contra hnb1
          have hsub2 : ctx.S ctx.s0 ⊆ {b0, s5} := fun c hc => by
            have hm := hs0_S_sub hc; simp only [mem_insert, mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hc hnb1
            · exact absurd hc hs0c
            · exact Or.inr rfl
          have hc := (card_le_card hsub2).trans card_le_two; rw [opt.hS_card ctx.s0] at hc; omega
        have h1 : 1 ≤ ctx.load b0 := card_pos.mpr ⟨ctx.s0, mem_filter.mpr ⟨mem_univ _, hb0_in⟩⟩
        have h2 : 1 ≤ ctx.load b1 := card_pos.mpr ⟨ctx.s0, mem_filter.mpr ⟨mem_univ _, hb1_in⟩⟩
        omega
    have hk0 : ctx.k_bo = 0 := by omega
    have hdj_U5_bo : Disjoint (ctx.U s5) ctx.bother := disjoint_left.mpr fun v hvU hvbo => by
      have hv3 : s3 ∈ ctx.S v := (mem_filter.mp (show v ∈ ctx.A s3 from hA3_eq.symm ▸ mem_union_right _ hvU)).2
      have hpos : 1 ≤ ctx.k_bo := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvbo, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt hv3)⟩⟩
      omega
    have := ctx.hkbo_ge1_of_U_disj_bother_w66 hn7 hw66 hw5 hdj_U5_bo; omega
  · -- Subcase 2b: s0 ∉ A s5 => S s0 = {b0, b1, c_bo}!
    have hsub3 : ctx.S ctx.s0 ⊆ {b0, b1, ctx.c_bo} := fun c hc => by
      have hm := hs0_S_sub hc; simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd (mem_filter.mpr ⟨mem_univ ctx.s0, hc⟩) hs0_5
    have hcard3 : ({b0, b1, ctx.c_bo} : Finset (Fin 6)).card = 3 := by
      rw [← hord2_eq, card_insert_of_notMem (by simp [b0, b1, ctx.ord.injective.eq_iff]),
          card_pair (show b1 ≠ ctx.ord 2 from ctx.ord.injective.ne (by decide))]
    have hSs0_eq : ctx.S ctx.s0 = {b0, b1, ctx.c_bo} := eq_of_subset_of_card_le hsub3 (by rw [hcard3, opt.hS_card ctx.s0]; omega)
    have hs0_b0 : b0 ∈ ctx.S ctx.s0 := by rw [hSs0_eq]; simp
    have hs0_b1 : b1 ∈ ctx.S ctx.s0 := by rw [hSs0_eq]; simp
    have hs0_c : ctx.c_bo ∈ ctx.S ctx.s0 := by rw [hSs0_eq]; simp
    have hlb0_1 : ctx.load b0 = 1 := by
      have hge1 : 1 ≤ ctx.load b0 := card_pos.mpr ⟨ctx.s0, mem_filter.mpr ⟨mem_univ _, hs0_b0⟩⟩
      by_contra hne1
      exact ctx.move1_E1_n7 opt hn7 (show b0 ≠ s5 from ctx.ord.injective.ne (by decide))
        (mem_filter.mpr ⟨mem_univ _, hs0_b0⟩) (fun h => hs0_5 (mem_filter.mpr ⟨mem_univ _, h⟩))
        (ctx.hnot_forbid_of_small_n7 hs5_sm (by omega) (hs0_notU s5))
        (by dsimp only [Lval]; omega)
    have hlb1_1 : ctx.load b1 = 1 := by
      have hge1 : 1 ≤ ctx.load b1 := card_pos.mpr ⟨ctx.s0, mem_filter.mpr ⟨mem_univ _, hs0_b1⟩⟩
      by_contra hne1
      exact ctx.move1_E1_n7 opt hn7 (show b1 ≠ s5 from ctx.ord.injective.ne (by decide))
        (mem_filter.mpr ⟨mem_univ _, hs0_b1⟩) (fun h => hs0_5 (mem_filter.mpr ⟨mem_univ _, h⟩))
        (ctx.hnot_forbid_of_small_n7 hs5_sm (by omega) (hs0_notU s5))
        (by dsimp only [Lval]; omega)
    have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
    -- Note load c_bo = 4 is IMMEDIATELY impossible: Lval c_bo = 8 = Lval s5 + 2 => s0 ∈ A c_bo ⊆ A s5 ∪ U s5!
    have hlc_le3 : ctx.load ctx.c_bo ≤ 3 := by
      by_contra hgt; push Not at hgt
      exact ctx.move1_E1_n7 opt hn7 (show ctx.c_bo ≠ s5 from by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide))
        (mem_filter.mpr ⟨mem_univ _, hs0_c⟩) (fun h => hs0_5 (mem_filter.mpr ⟨mem_univ _, h⟩))
        (ctx.hnot_forbid_of_small_n7 hs5_sm (by omega) (hs0_notU s5))
        (by dsimp only [Lval]; omega)
    -- Also |A s3 \ U c_bo| ≥ 3 (since |A s3 ∩ U c_bo| ≤ |bstar ∩ bother| + |U s5 ∩ bother| ≤ 2)!
    have hA3_sdiff_Uc : 3 ≤ (ctx.A s3 \ ctx.U ctx.c_bo).card := by
      have hsub : ctx.A s3 ∩ ctx.U ctx.c_bo ⊆ (ctx.bstar ∩ ctx.bother) ∪ (ctx.U s5 ∩ ctx.bother) := fun v hv => by
        have hvA := (mem_inter.mp hv).1; have hvbo : v ∈ ctx.bother := hbo_eq_U ▸ (mem_inter.mp hv).2
        rcases mem_union.mp (hsub_W s3 (Or.inl rfl) hvA) with h5 | hU
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp (h35 (mem_inter.mpr ⟨hvA, h5⟩))).2, hvbo⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hU, hvbo⟩)
      have hle1 : (ctx.bstar ∩ ctx.bother).card ≤ 1 := ctx.hbstar_bother_le1
      have hle2 := ctx.hU_w3_inter_bother_le1 hw5
      have hle : (ctx.A s3 ∩ ctx.U ctx.c_bo).card ≤ 2 := (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      have hsp := card_sdiff_add_card_inter (ctx.A s3) (ctx.U ctx.c_bo); change _ + _ = ctx.load s3 at hsp; omega
    -- Also s0 ∈ A c_bo \ A s3, so |A s3 ∩ A c_bo| ≤ load c_bo - 1!
    have hA3_cap_c_le : (ctx.A s3 ∩ ctx.A ctx.c_bo).card ≤ ctx.load ctx.c_bo - 1 := by
      have hsub : ctx.A s3 ∩ ctx.A ctx.c_bo ⊆ (ctx.A ctx.c_bo).erase ctx.s0 := fun v hv =>
        mem_erase.mpr ⟨fun e => hs0_not3 (e ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
      have hc := card_le_card hsub; rw [card_erase_of_mem (show ctx.s0 ∈ ctx.A ctx.c_bo from mem_filter.mpr ⟨mem_univ _, hs0_c⟩)] at hc
      exact hc
    -- Case load c_bo ≤ 2: |A s3 \ U c_bo| ≥ 3 > 1 ≥ |A s3 ∩ A c_bo| => move1_E1_n7!
    by_cases hlc2 : ctx.load ctx.c_bo ≤ 2
    · have hex : ((ctx.A s3 \ ctx.U ctx.c_bo) \ ctx.A ctx.c_bo).Nonempty := by
        refine card_pos.mp ?_
        have h1 := card_sdiff_add_card_inter (ctx.A s3 \ ctx.U ctx.c_bo) (ctx.A ctx.c_bo)
        have h2 : ((ctx.A s3 \ ctx.U ctx.c_bo) ∩ ctx.A ctx.c_bo).card ≤ (ctx.A s3 ∩ ctx.A ctx.c_bo).card :=
          card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
        omega
      obtain ⟨v, hv⟩ := hex
      exact ctx.move1_E1_n7 opt hn7 (show s3 ≠ ctx.c_bo from by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide))
        (mem_sdiff.mp (mem_sdiff.mp hv).1).1 (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
        (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2)
          (mem_sdiff.mp (mem_sdiff.mp hv).1).2)
        (by dsimp only [Lval]; omega)
    -- Case load c_bo = 3: k_bo = 1! And v* ∈ A s3 ∩ A s4 ∩ A s5 ∩ b0 has d3 v* = 1 => v* ∉ bother = U c_bo!
    have hlc3 : ctx.load ctx.c_bo = 3 := by omega
    have hkbo1 : ctx.k_bo = 1 := by omega
    -- Wait: vs ∈ A s3 ∩ A s4 ∩ A s5 ∩ b0 => d3 vs = 1 => vs ∉ bother = U c_bo!
    have hvs_notUc : vs ∉ ctx.U ctx.c_bo := fun hUc => by
      have hd1 := ctx.hd3_le1_of_need_ge3 hnd_vs_ge3
      have hu1 : 1 ≤ ctx.uCnt vs := card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, hbo_eq_U ▸ hUc⟩⟩
      have hd2 : 2 ≤ ctx.d3 vs := by rw [ctx.hd3_eq_uCnt vs, if_pos (mem_erase.mp hvs_b0).2]; omega
      omega
    -- Every v ∈ A s3 ∩ U c_bo has need v ≥ 1 => d3 v ≤ 2 => v ∈ bother.filter (d3 ≤ 2) (card = k_bo = 1)!
    have hA3_cap_Uc_le1 : (ctx.A s3 ∩ ctx.U ctx.c_bo).card ≤ 1 := by
      have hsub : ctx.A s3 ∩ ctx.U ctx.c_bo ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 := fun v hv =>
        mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hv).2, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_inter.mp hv).1).2)⟩
      have hc := card_le_card hsub; change _ ≤ ctx.k_bo at hc; omega
    have hA4_cap_Uc_le1 : (ctx.A s4 ∩ ctx.U ctx.c_bo).card ≤ 1 := by
      have hsub : ctx.A s4 ∩ ctx.U ctx.c_bo ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 := fun v hv =>
        mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hv).2, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_inter.mp hv).1).2)⟩
      have hc := card_le_card hsub; change _ ≤ ctx.k_bo at hc; omega
    -- So |A s3 \ U c_bo| ≥ 4 while |A s3 ∩ A c_bo| ≤ 2 => |(A s3 \ U c_bo) \ A c_bo| ≥ 2!
    -- Pick ANY v ∈ (A s3 \ U c_bo) \ A c_bo (and same for s4): by move1_w3_to_cbo_Ew3_n7,
    -- if ¬isSmLow v we get False immediately; else smLowCnt s3 ≤ smLowCnt c_bo (and same for s4)!
    have hA3_free_ge2 : 2 ≤ ((ctx.A s3 \ ctx.U ctx.c_bo) \ ctx.A ctx.c_bo).card := by
      have hsp := card_sdiff_add_card_inter (ctx.A s3) (ctx.U ctx.c_bo); change _ + _ = ctx.load s3 at hsp
      have h1 := card_sdiff_add_card_inter (ctx.A s3 \ ctx.U ctx.c_bo) (ctx.A ctx.c_bo)
      have h2 : ((ctx.A s3 \ ctx.U ctx.c_bo) ∩ ctx.A ctx.c_bo).card ≤ (ctx.A s3 ∩ ctx.A ctx.c_bo).card :=
        card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
      omega
    have hA4_free_ge2 : 2 ≤ ((ctx.A s4 \ ctx.U ctx.c_bo) \ ctx.A ctx.c_bo).card := by
      have hA4_cap_c_le : (ctx.A s4 ∩ ctx.A ctx.c_bo).card ≤ 2 := by
        have hsub : ctx.A s4 ∩ ctx.A ctx.c_bo ⊆ (ctx.A ctx.c_bo).erase ctx.s0 := fun v hv =>
          mem_erase.mpr ⟨fun e => hs0_not4 (e ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
        have hc := card_le_card hsub; rw [card_erase_of_mem (show ctx.s0 ∈ ctx.A ctx.c_bo from mem_filter.mpr ⟨mem_univ _, hs0_c⟩)] at hc
        change _ ≤ ctx.load ctx.c_bo - 1 at hc; omega
      have hsp := card_sdiff_add_card_inter (ctx.A s4) (ctx.U ctx.c_bo); change _ + _ = ctx.load s4 at hsp
      have h1 := card_sdiff_add_card_inter (ctx.A s4 \ ctx.U ctx.c_bo) (ctx.A ctx.c_bo)
      have h2 : ((ctx.A s4 \ ctx.U ctx.c_bo) ∩ ctx.A ctx.c_bo).card ≤ (ctx.A s4 ∩ ctx.A ctx.c_bo).card :=
        card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
      omega
    -- Every x ∈ (A s3 ∩ A s4) \ b0 has ¬isSmLow x => x ∈ A c_bo ∪ U c_bo!
    have h34_nb0_sub : (ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun x hx => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      have hx3 := (mem_inter.mp (mem_sdiff.mp hx).1).1
      have hx4 := (mem_inter.mp (mem_sdiff.mp hx).1).2
      have hxnb0 := (mem_sdiff.mp hx).2
      have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hx3).2, hs3_sm⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hx4).2, hs4_sm⟩)))
        rw [card_pair hs34] at hc; exact hc
      exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 (by omega) hx3 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2
        (Or.inl ⟨hxnb0, h2c⟩)
    -- Count |(A s3 ∩ A s4) \ b0| ≥ |A s3 \ b0| + |A s4 \ b0| - |U s5 \ b0|!
    have hU5_sdiff_b0_le3 : (ctx.U s5 \ ctx.bstarNoS0).card ≤ 3 := (card_le_card sdiff_subset).trans (by change ctx.w s5 ≤ 3; omega)
    have h3_nb0_sub : ctx.A s3 \ ctx.bstarNoS0 ⊆ ctx.U s5 \ ctx.bstarNoS0 := fun x hx => by
      have hx3 := (mem_sdiff.mp hx).1; have hnb0 := (mem_sdiff.mp hx).2
      exact mem_sdiff.mpr ⟨(mem_union.mp (hsub_W s3 (Or.inl rfl) hx3)).resolve_left fun h5 => hnb0 (h35 (mem_inter.mpr ⟨hx3, h5⟩)), hnb0⟩
    have h4_nb0_sub : ctx.A s4 \ ctx.bstarNoS0 ⊆ ctx.U s5 \ ctx.bstarNoS0 := fun x hx => by
      have hx4 := (mem_sdiff.mp hx).1; have hnb0 := (mem_sdiff.mp hx).2
      exact mem_sdiff.mpr ⟨(mem_union.mp (hsub_W s4 (Or.inr rfl) hx4)).resolve_left fun h5 => hnb0 (h45 (mem_inter.mpr ⟨hx4, h5⟩)), hnb0⟩
    have h34_nb0_ge : (ctx.A s3 \ ctx.bstarNoS0).card + (ctx.A s4 \ ctx.bstarNoS0).card - (ctx.U s5 \ ctx.bstarNoS0).card ≤
        ((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0).card := by
      have hu := card_union_add_card_inter (ctx.A s3 \ ctx.bstarNoS0) (ctx.A s4 \ ctx.bstarNoS0)
      have hle := card_le_card (union_subset h3_nb0_sub h4_nb0_sub)
      have heq : (ctx.A s3 \ ctx.bstarNoS0) ∩ (ctx.A s4 \ ctx.bstarNoS0) = (ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0 := by
        ext x; simp only [mem_inter, mem_sdiff]; tauto
      rw [heq] at hu; omega
    -- Also smLowCnt s3 ≤ smLowCnt c_bo (from any v ∈ (A s3 \ U c_bo) \ A c_bo) and smLowCnt s4 ≤ smLowCnt c_bo!
    have hsm_le_c3 : ctx.smLowCnt s3 ≤ ctx.smLowCnt ctx.c_bo := by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((ctx.A s3 \ ctx.U ctx.c_bo) \ ctx.A ctx.c_bo).card)
      by_contra hgt; push Not at hgt
      exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 (by omega)
        (mem_sdiff.mp (mem_sdiff.mp hv).1).1 (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
        (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (Or.inr (by omega))
    have hsm_le_c4 : ctx.smLowCnt s4 ≤ ctx.smLowCnt ctx.c_bo := by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((ctx.A s4 \ ctx.U ctx.c_bo) \ ctx.A ctx.c_bo).card)
      by_contra hgt; push Not at hgt
      exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs4_w3 (by omega)
        (mem_sdiff.mp (mem_sdiff.mp hv).1).1 (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
        (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (Or.inr (by omega))
    -- Note: every x ∈ A c_bo \ {s0} that lies in (A s3 ∩ A s4) \ b0 is NOT smLow in c_bo!
    -- In fact EVERY x ∈ A c_bo ∩ (A s3 \ b0) is NOT smLow in c_bo (c_bo, s3 ∈ S x)!
    -- Wait: EVERY x ∈ A c_bo \ ({s0} ∪ b0) that lies in A s3 ∪ A s4 is NOT smLow in c_bo!
    have hsm_c_le : ctx.smLowCnt ctx.c_bo + (ctx.A ctx.c_bo ∩ ((ctx.A s3 ∪ ctx.A s4) \ ctx.bstarNoS0)).card ≤ 3 := by
      have hdj : Disjoint (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1))
          (ctx.A ctx.c_bo ∩ ((ctx.A s3 ∪ ctx.A s4) \ ctx.bstarNoS0)) := disjoint_left.mpr fun x h1 h2 => by
        have hxnb0 := (mem_sdiff.mp (mem_inter.mp h2).2).2
        have hxc := (mem_filter.mp (mem_inter.mp h2).1).2
        have hx34 := (mem_sdiff.mp (mem_inter.mp h2).2).1
        have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
          rcases mem_union.mp hx34 with hx3 | hx4
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hxc, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hx3).2, hs3_sm⟩)))
            rw [card_pair (show ctx.c_bo ≠ s3 from by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide))] at hc; exact hc
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hxc, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hx4).2, hs4_sm⟩)))
            rw [card_pair (show ctx.c_bo ≠ s4 from by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide))] at hc; exact hc
        rcases (mem_filter.mp h1).2.2 with hb | hle; exact hxnb0 hb; omega
      have hsub : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) ∪
          (ctx.A ctx.c_bo ∩ ((ctx.A s3 ∪ ctx.A s4) \ ctx.bstarNoS0)) ⊆ ctx.A ctx.c_bo :=
        union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩) inter_subset_left
      have hc := card_le_card hsub; rw [card_union_of_disjoint hdj] at hc
      change ctx.smLowCnt ctx.c_bo + _ ≤ ctx.load ctx.c_bo at hc; omega
    -- Also smLowCnt s3 ≥ |A s3 ∩ b0| ≥ 2 and smLowCnt s4 ≥ |A s4 ∩ b0| ≥ 2!
    have hsm3_b0 : (ctx.A s3 ∩ ctx.bstarNoS0).card ≤ ctx.smLowCnt s3 :=
      card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hx).1).2, Or.inl (mem_inter.mp hx).2⟩
    have hsm4_b0 : (ctx.A s4 ∩ ctx.bstarNoS0).card ≤ ctx.smLowCnt s4 :=
      card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hx).1).2, Or.inl (mem_inter.mp hx).2⟩
    have h3b0_ge2 : 2 ≤ (ctx.A s3 ∩ ctx.bstarNoS0).card :=
      h35_ge2.trans (card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, h35 hx⟩)
    have h4b0_ge2 : 2 ≤ (ctx.A s4 ∩ ctx.bstarNoS0).card :=
      h45_ge2.trans (card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, h45 hx⟩)
    have h3b0_le3 : (ctx.A s3 ∩ ctx.bstarNoS0).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hb0_card3)
    have h4b0_le3 : (ctx.A s4 ∩ ctx.bstarNoS0).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hb0_card3)
    have h3sp := card_sdiff_add_card_inter (ctx.A s3) ctx.bstarNoS0; change _ + _ = ctx.load s3 at h3sp
    have h4sp := card_sdiff_add_card_inter (ctx.A s4) ctx.bstarNoS0; change _ + _ = ctx.load s4 at h4sp
    -- Since smLowCnt c_bo ≥ 2, |A c_bo ∩ ((A s3 ∪ A s4) \ b0)| ≤ 1!
    -- Meanwhile ((A s3 ∩ A s4) \ b0) ⊆ A c_bo ∪ U c_bo, and |((A s3 ∩ A s4) \ b0) ∩ U c_bo| ≤ |U s5 ∩ bother| ≤ 1!
    -- Wait: if |(A s3 ∩ A s4) \ b0| ≥ 2, then |A c_bo ∩ ((A s3 ∩ A s4) \ b0)| ≥ 1 => smLowCnt c_bo ≤ 2 => |A s3 ∩ b0| = |A s4 ∩ b0| = 2!
    -- Then |A s3 \ b0| = |A s4 \ b0| = 3 => (A s3 ∩ A s4) \ b0 = U s5 \ b0 has size 3 => |A c_bo ∩ (U s5 \ b0)| ≥ 2 => smLowCnt c_bo ≤ 1 < 2!
    have h34_cap_Uc_le1 : (((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0) ∩ ctx.U ctx.c_bo).card ≤ 1 := by
      have hsub : ((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0) ∩ ctx.U ctx.c_bo ⊆ ctx.U s5 ∩ ctx.bother := fun x hx =>
        mem_inter.mpr ⟨(mem_sdiff.mp (h3_nb0_sub (mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩))).1,
          hbo_eq_U ▸ (mem_inter.mp hx).2⟩
      exact (card_le_card hsub).trans (ctx.hU_w3_inter_bother_le1 hw5)
    have h34_cap_Ac_le : (((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo).card ≤
        (ctx.A ctx.c_bo ∩ ((ctx.A s3 ∪ ctx.A s4) \ ctx.bstarNoS0)).card :=
      card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, mem_sdiff.mpr ⟨mem_union_left _ (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩⟩
    have h34_le_sum : ((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0).card ≤
        (((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo).card +
        (((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0) ∩ ctx.U ctx.c_bo).card := by
      have hsub : (ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0 ⊆
          (((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo) ∪
          (((ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0) ∩ ctx.U ctx.c_bo) := fun x hx => by
        rcases mem_union.mp (h34_nb0_sub hx) with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hx, h2⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    -- Check the ONLY remaining possibility: |A s3 ∩ b0| = 3 or |A s4 ∩ b0| = 3!
    -- Wait: if |A s3 ∩ b0| = 3 (or |A s4 ∩ b0| = 3), then smLowCnt c_bo = 3 => A c_bo ∩ ((A s3 ∪ A s4) \ b0) = ∅ =>
    -- (A s3 ∩ A s4) \ b0 ⊆ U c_bo (size ≤ 1), AND |A s3 \ b0| ≥ 2, |A s4 \ b0| ≥ 2, so |(A s3 ∩ A s4) \ b0| ≥ 1!
    -- Wait: if |A s3 ∩ b0| = 3 and |A s4 ∩ b0| = 3, then |U s5 ∩ b0| = 0? No, A s5 ∩ b0 has size 3 (so A s5 = b0)!
    -- Wait: if A c_bo ∩ ((A s3 ∪ A s4) \ b0) = ∅, then since s0 ∈ A c_bo and smLowCnt c_bo = 3,
    -- ALL 3 vertices of A c_bo are smLow! So A c_bo \ {s0} (2 vertices) are EITHER in b0 OR disjoint from A s3 ∪ A s4!
    -- Wait: if A s3 ∩ b0 = b0 (size 3), then ANY x ∈ A c_bo ∩ b0 IS in A s3 ∩ b0, so |A s3 ∩ A c_bo| = |A c_bo ∩ b0| ≤ 2!
    -- Even better: if |(A s3 ∩ A s4) \ b0| = 1, then |A s3 \ b0| + |A s4 \ b0| ≤ 4 => BOTH |A s3 ∩ b0| = 3 AND |A s4 ∩ b0| = 3!
    -- Then |A s3 \ b0| = 2, |A s4 \ b0| = 2, |U s5 \ b0| = 3 (so U s5 ∩ b0 = ∅!), and A s5 = b0!
    -- Wait: then A c_bo \ {s0} has 2 vertices, NEITHER in U s5 (= (A s3 ∪ A s4) \ b0!), so |A c_bo ∩ b0| + |A c_bo \ (bstar ∪ U s5)| = 2!
    -- WAIT: for ANY u ∈ A s3 \ (b0 ∪ U c_bo) (at least 2 - 1 = 1 vertex!):
    -- u ∉ A c_bo (since A c_bo ∩ (A s3 \ b0) = ∅!), AND u ∉ A s4 (since (A s3 ∩ A s4) \ b0 ⊆ U c_bo!),
    -- so S u ∩ small = {s3} (u IS smLow in s3!) => smLowCnt s3 ≥ 3 + 1 = 4 > 3 = smLowCnt c_bo!! BOOM!!
    have hsm3_ge4_of_3 : (ctx.A s3 ∩ ctx.bstarNoS0).card = 3 → 4 ≤ ctx.smLowCnt s3 := fun h3 => by
      have hc0 : (ctx.A ctx.c_bo ∩ ((ctx.A s3 ∪ ctx.A s4) \ ctx.bstarNoS0)).card = 0 := by omega
      have hex_u : ((ctx.A s3 \ ctx.bstarNoS0) \ ctx.U ctx.c_bo).Nonempty := by
        refine card_pos.mp ?_
        have h1 := card_sdiff_add_card_inter (ctx.A s3 \ ctx.bstarNoS0) (ctx.U ctx.c_bo)
        have h2 : ((ctx.A s3 \ ctx.bstarNoS0) ∩ ctx.U ctx.c_bo).card ≤ 1 :=
          (card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩).trans hA3_cap_Uc_le1
        omega
      obtain ⟨u, hu⟩ := hex_u
      have hu3 := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
      have hunb0 := (mem_sdiff.mp (mem_sdiff.mp hu).1).2
      have hunotUc := (mem_sdiff.mp hu).2
      have hunotc : u ∉ ctx.A ctx.c_bo := fun h => by
        have hpos : 1 ≤ (ctx.A ctx.c_bo ∩ ((ctx.A s3 ∪ ctx.A s4) \ ctx.bstarNoS0)).card :=
          card_pos.mpr ⟨u, mem_inter.mpr ⟨h, mem_sdiff.mpr ⟨mem_union_left _ hu3, hunb0⟩⟩⟩
        omega
      have hunot4 : u ∉ ctx.A s4 := fun h => by
        rcases mem_union.mp (h34_nb0_sub (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu3, h⟩, hunb0⟩)) with h1 | h2
        · exact hunotc h1
        · exact hunotUc h2
      have hunot5 : u ∉ ctx.A s5 := fun h => hunb0 (h35 (mem_inter.mpr ⟨hu3, h⟩))
      have hu_sm1 : (ctx.S u ∩ ctx.small).card ≤ 1 := by
        have hsub : ctx.S u ∩ ctx.small ⊆ {s3} := fun x hx => by
          have hxS := (mem_inter.mp hx).1; have hxsm := (mem_inter.mp hx).2; rw [hsm_eq] at hxsm
          simp only [mem_insert, mem_singleton] at hxsm ⊢
          rcases hxsm with rfl | rfl | rfl | rfl
          · exact absurd (mem_filter.mpr ⟨mem_univ u, hxS⟩) hunotc
          · rfl
          · exact absurd (mem_filter.mpr ⟨mem_univ u, hxS⟩) hunot4
          · exact absurd (mem_filter.mpr ⟨mem_univ u, hxS⟩) hunot5
        exact (card_le_card hsub).trans (by simp)
      have hsub : insert u (ctx.A s3 ∩ ctx.bstarNoS0) ⊆
          Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1) :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu3).2, Or.inr hu_sm1⟩)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hx).1).2, Or.inl (mem_inter.mp hx).2⟩)
      have hc := card_le_card hsub; rw [card_insert_of_notMem (fun h => hunb0 (mem_inter.mp h).2), h3] at hc; exact hc
    have hsm4_ge4_of_3 : (ctx.A s4 ∩ ctx.bstarNoS0).card = 3 → 4 ≤ ctx.smLowCnt s4 := fun h4 => by
      have hc0 : (ctx.A ctx.c_bo ∩ ((ctx.A s3 ∪ ctx.A s4) \ ctx.bstarNoS0)).card = 0 := by omega
      have hex_u : ((ctx.A s4 \ ctx.bstarNoS0) \ ctx.U ctx.c_bo).Nonempty := by
        refine card_pos.mp ?_
        have h1 := card_sdiff_add_card_inter (ctx.A s4 \ ctx.bstarNoS0) (ctx.U ctx.c_bo)
        have h2 : ((ctx.A s4 \ ctx.bstarNoS0) ∩ ctx.U ctx.c_bo).card ≤ 1 :=
          (card_le_card fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩).trans hA4_cap_Uc_le1
        omega
      obtain ⟨u, hu⟩ := hex_u
      have hu4 := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
      have hunb0 := (mem_sdiff.mp (mem_sdiff.mp hu).1).2
      have hunotUc := (mem_sdiff.mp hu).2
      have hunotc : u ∉ ctx.A ctx.c_bo := fun h => by
        have hpos : 1 ≤ (ctx.A ctx.c_bo ∩ ((ctx.A s3 ∪ ctx.A s4) \ ctx.bstarNoS0)).card :=
          card_pos.mpr ⟨u, mem_inter.mpr ⟨h, mem_sdiff.mpr ⟨mem_union_right _ hu4, hunb0⟩⟩⟩
        omega
      have hunot3 : u ∉ ctx.A s3 := fun h => by
        rcases mem_union.mp (h34_nb0_sub (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h, hu4⟩, hunb0⟩)) with h1 | h2
        · exact hunotc h1
        · exact hunotUc h2
      have hunot5 : u ∉ ctx.A s5 := fun h => hunb0 (h45 (mem_inter.mpr ⟨hu4, h⟩))
      have hu_sm1 : (ctx.S u ∩ ctx.small).card ≤ 1 := by
        have hsub : ctx.S u ∩ ctx.small ⊆ {s4} := fun x hx => by
          have hxS := (mem_inter.mp hx).1; have hxsm := (mem_inter.mp hx).2; rw [hsm_eq] at hxsm
          simp only [mem_insert, mem_singleton] at hxsm ⊢
          rcases hxsm with rfl | rfl | rfl | rfl
          · exact absurd (mem_filter.mpr ⟨mem_univ u, hxS⟩) hunotc
          · exact absurd (mem_filter.mpr ⟨mem_univ u, hxS⟩) hunot3
          · rfl
          · exact absurd (mem_filter.mpr ⟨mem_univ u, hxS⟩) hunot5
        exact (card_le_card hsub).trans (by simp)
      have hsub : insert u (ctx.A s4 ∩ ctx.bstarNoS0) ⊆
          Finset.univ.filter fun x : Fin 13 => s4 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1) :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu4).2, Or.inr hu_sm1⟩)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hx).1).2, Or.inl (mem_inter.mp hx).2⟩)
      have hc := card_le_card hsub; rw [card_insert_of_notMem (fun h => hunb0 (mem_inter.mp h).2), h4] at hc; exact hc
    by_cases h3_3 : (ctx.A s3 ∩ ctx.bstarNoS0).card = 3
    · have := hsm3_ge4_of_3 h3_3; omega
    · by_cases h4_3 : (ctx.A s4 ∩ ctx.bstarNoS0).card = 3
      · have := hsm4_ge4_of_3 h4_3; omega
      · omega


private lemma hsum_load_w66_idx4 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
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


/-- Every `v ∈ bstarNoS0` satisfies `(S v ∩ w3).card ≤ 2 + [c_bo ∈ S v]`. -/
private lemma hb0_w3_sub_cbo_le2 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4) {v : Fin 13} (hvb0 : v ∈ ctx.bstarNoS0) :
    (ctx.S v ∩ ctx.w3).card ≤ 2 + (if ctx.c_bo ∈ ctx.S v then 1 else 0) := by
  obtain ⟨_, _, _, _, hwj3, _, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  have hw3c : ctx.w3.card = 3 := by
    rw [hw3_eq, card_insert_of_notMem (by simp [ctx.ord.injective.eq_iff]), card_pair (ctx.ord.injective.ne (by decide))]
  by_cases hcb : ctx.c_bo ∈ ctx.S v
  · rw [if_pos hcb]; exact (card_le_card inter_subset_right).trans (by omega)
  · rw [if_neg hcb, add_zero]
    by_contra hgt; push Not at hgt
    have hnd3 : 3 ≤ ctx.need v := by
      rw [← opt.hS_card v]; exact (by omega : 3 ≤ (ctx.S v ∩ ctx.w3).card).trans (card_le_card inter_subset_left)
    have hd1 : ctx.d3 v = 1 := by
      have hle1 := ctx.hd3_le1_of_need_ge3 hnd3
      have hge1 : 1 ≤ ctx.d3 v := by rw [ctx.hd3_eq_uCnt v, if_pos (mem_erase.mp hvb0).2]; omega
      omega
    have hu0 : ctx.uCnt v = 0 := by have := ctx.hd3_eq_uCnt v; rw [if_pos (mem_erase.mp hvb0).2] at this; omega
    have hnotU : ∀ c : Fin 6, v ∉ ctx.U c := fun c h => by
      have : 1 ≤ ctx.uCnt v := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
    have hnot_bo : v ∉ ctx.bother := fun h => hnotU ctx.c_bo ((ctx.hbo_eq_U hw66).symm ▸ h)
    have hnd4 : ctx.need v = 4 := by
      dsimp only [need, d2, base]; simp [(mem_erase.mp hvb0).1, (mem_erase.mp hvb0).2, hnot_bo, hd1]
    have hsmFree4 : (ctx.smFree v).card = 4 := by
      have heq : ctx.smFree v = ctx.small := by
        ext c; simp only [smFree, mem_sdiff, and_iff_left_iff_imp]; intro hsm hF
        dsimp only [forbid1] at hF; split_ifs at hF with h0
        · rcases mem_insert.mp hF with rfl | h0'
          · have := (ctx.hsmall_iff _).mp hsm; omega
          · exact hnotU c (mem_filter.mp h0').2
        · exact hnotU c (mem_filter.mp hF).2
      rw [heq]; exact ctx.hsmall_card
    -- Since need v = 4 ≤ smFree v = 4, forbid v = forbid1 v ∪ big => S v ⊆ small!
    have hS_sub_sm : ctx.S v ⊆ ctx.small := fun c hc => by
      by_contra hnsm
      have hbg : c ∈ ctx.big := (ctx.hsmall_or_big c).resolve_left hnsm
      have hF : c ∈ ctx.forbid v := by
        dsimp only [forbid]; rw [if_neg (by omega), if_pos ⟨hvb0, by omega⟩]
        exact mem_union_right _ hbg
      exact disjoint_left.mp (opt.hS_disj v) hc hF
    have hsm4 : ctx.small.card = 4 := ctx.hsmall_card
    have hSeq : ctx.S v = ctx.small := eq_of_subset_of_card_le hS_sub_sm (by rw [opt.hS_card v, hsm4, hnd4])
    exact hcb (hSeq.symm ▸ (by rw [ctx.hsmall_iff]; omega : ctx.c_bo ∈ ctx.small))


private lemma hb0_sum_sub_cbo_le6 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4) :
    (ctx.A (ctx.ord 3) ∩ ctx.bstarNoS0).card + (ctx.A (ctx.ord 4) ∩ ctx.bstarNoS0).card +
      (ctx.A (ctx.ord 5) ∩ ctx.bstarNoS0).card ≤ 6 + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card := by
  obtain ⟨_, _, _, _, _, _, hw3_eq, _⟩ := ctx.hw66_ord_profile hn7 hw66
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hb0_3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  have hf : ∀ c : Fin 6, (ctx.A c ∩ ctx.bstarNoS0).card = ∑ v ∈ ctx.bstarNoS0, if c ∈ ctx.S v then 1 else 0 := fun c => by
    rw [← card_filter]; congr 1; ext v; simp [A, mem_filter, mem_inter, and_comm]
  have hsum : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
      ∑ v ∈ ctx.bstarNoS0, (ctx.S v ∩ ctx.w3).card := by
    rw [hf s3, hf s4, hf s5, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have : (ctx.S v ∩ ctx.w3).card = ∑ c ∈ ctx.w3, if c ∈ ctx.S v then 1 else 0 := by
      rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
    rw [this, hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; ring
  rw [hsum, hf ctx.c_bo]
  calc ∑ v ∈ ctx.bstarNoS0, (ctx.S v ∩ ctx.w3).card
      ≤ ∑ v ∈ ctx.bstarNoS0, (2 + (if ctx.c_bo ∈ ctx.S v then 1 else 0)) := sum_le_sum fun v hv => ctx.hb0_w3_sub_cbo_le2 opt hn7 hw66 hv
    _ = 6 + ∑ v ∈ ctx.bstarNoS0, (if ctx.c_bo ∈ ctx.S v then 1 else 0) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, hb0_3]


/-- Exact `D1_w3` incidence count when `A s3 ∩ A s5 ⊆ b0` and `A s4 ∩ A s5 ⊆ b0`. -/
private lemma hD1_w3_eq_idx4 (ctx : H4Ctx) (hn7 : ctx.n3 = 7) (hw66 : ctx.w ctx.c_bo = 4)
    (h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (h45 : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0) :
    let s3 := ctx.ord 3; let s4 := ctx.ord 4; let s5 := ctx.ord 5
    let D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
    let M34 := (ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0
    D1.card + 2 * M34.card +
      (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
      ctx.load s3 + ctx.load s4 + ctx.load s5 := by
  intro s3 s4 s5 D1 M34
  obtain ⟨_, _, _, _, _, _, hw3_eq, _⟩ := ctx.hw66_ord_profile hn7 hw66
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := by rw [hw3_eq]; simp [s3]
  have hs4_w3 : s4 ∈ ctx.w3 := by rw [hw3_eq]; simp [s4]
  have hs5_w3 : s5 ∈ ctx.w3 := by rw [hw3_eq]; simp [s5]
  let nb0 : Finset (Fin 13) := Finset.univ \ ctx.bstarNoS0
  have hsum_nb0 : ∑ u ∈ nb0, (ctx.S u ∩ ctx.w3).card =
      (ctx.A s3 \ ctx.bstarNoS0).card + (ctx.A s4 \ ctx.bstarNoS0).card + (ctx.A s5 \ ctx.bstarNoS0).card := by
    calc ∑ u ∈ nb0, (ctx.S u ∩ ctx.w3).card
        = ∑ u ∈ nb0, ∑ c ∈ ctx.w3, if c ∈ ctx.S u then 1 else 0 := sum_congr rfl fun u _ => by
            rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
      _ = ∑ c ∈ ctx.w3, ∑ u ∈ nb0, if c ∈ ctx.S u then 1 else 0 := sum_comm
      _ = ∑ c ∈ ctx.w3, (ctx.A c \ ctx.bstarNoS0).card := sum_congr rfl fun c _ => by
            rw [← card_filter]; congr 1; ext u; simp [nb0, A, mem_filter, mem_sdiff, and_comm]
      _ = _ := by rw [hw3_eq, sum_insert (by simp [ctx.ord.injective.eq_iff]), sum_pair (ctx.ord.injective.ne (by decide))]; ring
  have hpt : ∀ u ∈ nb0, (ctx.S u ∩ ctx.w3).card =
      (if u ∈ D1 then 1 else 0) + 2 * (if u ∈ M34 then 1 else 0) := fun u hu => by
    have hunb0 : u ∉ ctx.bstarNoS0 := (mem_sdiff.mp hu).2
    have hcard_le2 : (ctx.S u ∩ ctx.w3).card ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hw3c : ctx.w3.card = 3 := by rw [hw3_eq, card_insert_of_notMem (by simp [ctx.ord.injective.eq_iff]), card_pair (ctx.ord.injective.ne (by decide))]
      have heq : ctx.S u ∩ ctx.w3 = ctx.w3 := eq_of_subset_of_card_le inter_subset_right (by omega)
      have h3 : s3 ∈ ctx.S u := (mem_inter.mp (heq.symm ▸ hs3_w3)).1
      have h5 : s5 ∈ ctx.S u := (mem_inter.mp (heq.symm ▸ hs5_w3)).1
      exact hunb0 (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, mem_filter.mpr ⟨mem_univ _, h5⟩⟩))
    have hM_iff : u ∈ M34 ↔ (ctx.S u ∩ ctx.w3).card = 2 := by
      constructor
      · intro hM
        have h3 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hM).1).1).2
        have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hM).1).2).2
        have hge2 : 2 ≤ (ctx.S u ∩ ctx.w3).card := by
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_w3⟩)))
          rw [card_pair hs34] at hc; exact hc
        omega
      · intro h2
        have hnot5 : s5 ∉ ctx.S u := fun h5 => by
          have hsub : ctx.S u ∩ ctx.w3 ⊆ {s5} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
            rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
            rcases hcw with rfl | rfl | rfl
            · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, mem_filter.mpr ⟨mem_univ _, h5⟩⟩)) hunb0
            · exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcS⟩, mem_filter.mpr ⟨mem_univ _, h5⟩⟩)) hunb0
            · rfl
          have hc : (ctx.S u ∩ ctx.w3).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton]); omega
        have hsub : ctx.S u ∩ ctx.w3 ⊆ {s3, s4} := fun c hc => by
          have hcw := (mem_inter.mp hc).2; rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (mem_inter.mp hc).1 hnot5
        have heq : ctx.S u ∩ ctx.w3 = {s3, s4} := eq_of_subset_of_card_le hsub (by rw [card_pair hs34]; omega)
        have h3 : s3 ∈ ctx.S u := (mem_inter.mp (heq.symm ▸ (by simp : s3 ∈ ({s3, s4} : Finset (Fin 6))))).1
        have h4 : s4 ∈ ctx.S u := (mem_inter.mp (heq.symm ▸ (by simp : s4 ∈ ({s3, s4} : Finset (Fin 6))))).1
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, mem_filter.mpr ⟨mem_univ _, h4⟩⟩, hunb0⟩
    have hD_iff : u ∈ D1 ↔ (ctx.S u ∩ ctx.w3).card = 1 := by simp [D1, hunb0]
    by_cases h1 : (ctx.S u ∩ ctx.w3).card = 1
    · rw [if_pos (hD_iff.mpr h1), if_neg (fun h => by have := hM_iff.mp h; omega)]; omega
    · by_cases h2 : (ctx.S u ∩ ctx.w3).card = 2
      · rw [if_neg (fun h => h1 (hD_iff.mp h)), if_pos (hM_iff.mpr h2)]; omega
      · rw [if_neg (fun h => h1 (hD_iff.mp h)), if_neg (fun h => h2 (hM_iff.mp h))]; omega
  have hsum2 : ∑ u ∈ nb0, (ctx.S u ∩ ctx.w3).card = D1.card + 2 * M34.card := by
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum]
    have hD_eq : ∑ u ∈ nb0, (if u ∈ D1 then 1 else 0) = D1.card := by
      rw [← card_filter]; congr 1; ext u; simp [nb0, D1, mem_filter, mem_sdiff]
    have hM_eq : ∑ u ∈ nb0, (if u ∈ M34 then 1 else 0) = M34.card := by
      rw [← card_filter]; congr 1; ext u; simp [nb0, M34, mem_filter, mem_sdiff]
    rw [hD_eq, hM_eq]
  have hsp3 := card_sdiff_add_card_inter (ctx.A s3) ctx.bstarNoS0
  have hsp4 := card_sdiff_add_card_inter (ctx.A s4) ctx.bstarNoS0
  have hsp5 := card_sdiff_add_card_inter (ctx.A s5) ctx.bstarNoS0
  change _ + _ = ctx.load s3 at hsp3; change _ + _ = ctx.load s4 at hsp4; change _ + _ = ctx.load s5 at hsp5
  omega


/-- If `v ∈ bstarNoS0 ∩ bother`, then `need v ≤ 1`. -/
private lemma hneed_le1_of_b0_bother (ctx : H4Ctx) {v : Fin 13}
    (hvb0 : v ∈ ctx.bstarNoS0) (hvbo : v ∈ ctx.bother) : ctx.need v ≤ 1 := by
  have hd2 : 2 ≤ ctx.d3 v := by
    have hu1 : 1 ≤ ctx.uCnt v := card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, hvbo⟩⟩
    rw [ctx.hd3_eq_uCnt v, if_pos (mem_erase.mp hvb0).2]; omega
  dsimp only [need, d2, base]; rw [if_pos (mem_erase.mp hvb0).2, if_pos hvbo, if_pos ⟨(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1⟩]; omega


/-- If `v ∉ bstarNoS0` lies in `U c1 ∩ U c2 ∩ U c3` for 3 pairwise distinct colors, then `need v = 0`. -/
private lemma hneed0_of_three_U (ctx : H4Ctx) {v : Fin 13} (hvnb0 : v ∉ ctx.bstarNoS0)
    {c1 c2 c3 : Fin 6} (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (hv1 : v ∈ ctx.U c1) (hv2 : v ∈ ctx.U c2) (hv3 : v ∈ ctx.U c3) : ctx.need v = 0 := by
  have hu3 : 3 ≤ ctx.uCnt v := by
    have hsub : ({c1, c2, c3} : Finset (Fin 6)) ⊆ Finset.univ.filter fun c => v ∈ ctx.U c :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hv1⟩) (insert_subset (mem_filter.mpr ⟨mem_univ _, hv2⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv3⟩)))
    have hc := card_le_card hsub; rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23] at hc; exact hc
  have hd3 : 3 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; split_ifs at this <;> omega
  dsimp only [need, d2, base]
  have hnb : ¬(v ∈ ctx.bstar ∧ v ≠ ctx.s0) := fun h => hvnb0 (mem_erase.mpr ⟨h.2, h.1⟩)
  rw [if_neg hnb]; split_ifs <;> omega


/-- If `d3 s0 = 1` and `A s3 ∩ A s5, A s4 ∩ A s5 ⊆ b0`, then `D1.card + |A c_bo ∩ b0| ≤ 4` (slack ≥ 2 at `s0`). -/
private lemma hD1_le4_of_d3s0_1 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl4 : ctx.load (ctx.ord 4) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (h45 : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (hd3_1 : ctx.d3 ctx.s0 = 1) :
    (Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1).card +
      (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 4 := by
  obtain ⟨_, _, hord2_eq, _, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  have hs34 : ctx.ord 3 ≠ ctx.ord 4 := ctx.ord.injective.ne (by decide)
  have hs35 : ctx.ord 3 ≠ ctx.ord 5 := ctx.ord.injective.ne (by decide)
  have hs45 : ctx.ord 4 ≠ ctx.ord 5 := ctx.ord.injective.ne (by decide)
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  -- s0 ∉ U c ∀ c, s0 ∉ bother, need s0 = 3, (S s0 ∩ w3).card ≤ 2!
  have hs0_notU : ∀ c : Fin 6, ctx.s0 ∉ ctx.U c := fun c h => by
    have h1 := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at h1
    have hpos : 1 ≤ ctx.uCnt ctx.s0 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
  have hs0_not_bo : ctx.s0 ∉ ctx.bother := fun h => hs0_notU ctx.c_bo ((ctx.hbo_eq_U hw66).symm ▸ h)
  have hnd_s0_3 : ctx.need ctx.s0 = 3 := by dsimp only [need, d2, base]; simp [ctx.hs0_mem, hs0_not_bo, hd3_1]
  have hs0_w3_le2 : (ctx.S ctx.s0 ∩ ctx.w3).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hw3c : ctx.w3.card = 3 := by rw [hw3_eq, card_insert_of_notMem (by simp [hs34, hs35]), card_pair hs45]
    have heq : ctx.S ctx.s0 ∩ ctx.w3 = ctx.w3 := eq_of_subset_of_card_le inter_subset_right (by omega)
    have h3 : ctx.ord 3 ∈ ctx.S ctx.s0 := (mem_inter.mp (heq.symm ▸ (by rw [hw3_eq]; simp : ctx.ord 3 ∈ ctx.w3))).1
    have h5 : ctx.ord 5 ∈ ctx.S ctx.s0 := (mem_inter.mp (heq.symm ▸ (by rw [hw3_eq]; simp : ctx.ord 5 ∈ ctx.w3))).1
    exact (mem_erase.mp (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, mem_filter.mpr ⟨mem_univ _, h5⟩⟩))).1 rfl
  have hs0_sp : (ctx.S ctx.s0 ∩ ctx.w3).card + (if ctx.c_bo ∈ ctx.S ctx.s0 then 1 else 0) + (ctx.S ctx.s0 ∩ ctx.big).card = 3 := by
    have hw3_eq' := ctx.hw3_eq_small_erase_w66 hw66
    have hsm_sp : (ctx.S ctx.s0 ∩ ctx.w3).card + (if ctx.c_bo ∈ ctx.S ctx.s0 then 1 else 0) = (ctx.S ctx.s0 ∩ ctx.small).card := by
      by_cases hcb : ctx.c_bo ∈ ctx.S ctx.s0
      · rw [if_pos hcb]
        have heq : ctx.S ctx.s0 ∩ ctx.small = insert ctx.c_bo (ctx.S ctx.s0 ∩ ctx.w3) := by
          ext x; simp only [mem_inter, mem_insert, hw3_eq', mem_erase]
          constructor
          · rintro ⟨hxS, hxsm⟩; by_cases h : x = ctx.c_bo
            · exact Or.inl h
            · exact Or.inr ⟨hxS, h, hxsm⟩
          · rintro (rfl | ⟨hxS, _, hxsm⟩); exact ⟨hcb, hc_sm⟩; exact ⟨hxS, hxsm⟩
        rw [heq, card_insert_of_notMem (fun h => (mem_erase.mp (hw3_eq' ▸ (mem_inter.mp h).2)).1 rfl)]
      · rw [if_neg hcb, add_zero]; congr 1; ext x; simp only [mem_inter, hw3_eq', mem_erase]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun e => hcb (e ▸ h1), h2⟩⟩
    have htot : (ctx.S ctx.s0 ∩ ctx.small).card + (ctx.S ctx.s0 ∩ ctx.big).card = ctx.need ctx.s0 := by
      rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
      have heq : (ctx.S ctx.s0 ∩ ctx.small) ∪ (ctx.S ctx.s0 ∩ ctx.big) = ctx.S ctx.s0 := by
        ext x; simp only [mem_union, mem_inter]
        exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1, fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
      rw [heq, opt.hS_card ctx.s0]
    omega
  -- Sum vertexwise bound over nb0 \ {s0}, and add slack ≥ 2 at s0!
  let nb0 : Finset (Fin 13) := Finset.univ \ ctx.bstarNoS0
  have hs0_nb0 : ctx.s0 ∈ nb0 := mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_erase.mp h).1 rfl⟩
  have hpt : ∀ u ∈ nb0, (if (ctx.S u ∩ ctx.w3).card = 1 then 1 else 0) + (if u = ctx.s0 then 2 else 0) ≤
      (ctx.S u ∩ ctx.big).card + (if ctx.c_bo ∈ ctx.S u then 1 else 0) +
      (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) + (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) := fun u hu => by
    by_cases hus0 : u = ctx.s0
    · subst hus0; simp only [↓reduceIte, hs0_not_bo, false_and, hd3_1, show (1 : ℕ) ≤ 2 by decide, and_self]
      split_ifs at hs0_sp ⊢ <;> omega
    · rw [if_neg hus0, add_zero]
      by_cases ha1 : (ctx.S u ∩ ctx.w3).card = 1
      · rw [if_pos ha1]
        obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (ctx.S u ∩ ctx.w3).card)
        have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_inter.mp hs).1
        by_cases hubo : u ∈ ctx.bother
        · have hb : u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 := ⟨hubo, ctx.hd3_le2_of_need_pos hnd_pos⟩
          simp only [hb, and_self, ↓reduceIte]; omega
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
          have htot : (ctx.S u ∩ ctx.small).card + (ctx.S u ∩ ctx.big).card = ctx.need u := by
            rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
            have heq : (ctx.S u ∩ ctx.small) ∪ (ctx.S u ∩ ctx.big) = ctx.S u := by
              ext x; simp only [mem_union, mem_inter]
              exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1, fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
            rw [heq, opt.hS_card u]
          omega
      · rw [if_neg ha1]; omega
  have hsum := sum_le_sum hpt
  simp only [sum_add_distrib] at hsum
  have hL1 : ∑ u ∈ nb0, (if (ctx.S u ∩ ctx.w3).card = 1 then 1 else 0) =
      (Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1).card := by
    rw [← card_filter]; congr 1; ext u; simp [nb0, mem_filter, mem_sdiff]
  have hL2 : ∑ u ∈ nb0, (if u = ctx.s0 then 2 else 0) = 2 := by rw [sum_ite_eq' nb0 ctx.s0 (fun _ => 2), if_pos hs0_nb0]
  have hR1 : ∑ u ∈ nb0, (ctx.S u ∩ ctx.big).card ≤ ctx.load (ctx.ord 0) + ctx.load (ctx.ord 1) := by
    calc ∑ u ∈ nb0, (ctx.S u ∩ ctx.big).card
        ≤ ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = ∑ u : Fin 13, ∑ c ∈ ctx.big, if c ∈ ctx.S u then 1 else 0 := sum_congr rfl fun u _ => by
            rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
      _ = ∑ c ∈ ctx.big, ∑ u : Fin 13, if c ∈ ctx.S u then 1 else 0 := sum_comm
      _ = ∑ c ∈ ctx.big, ctx.load c := sum_congr rfl fun c _ => by dsimp only [load]; rw [card_filter]
      _ = ctx.load (ctx.ord 0) + ctx.load (ctx.ord 1) := by rw [hbg_eq, sum_pair (ctx.ord.injective.ne (by decide))]
  have hR2 : ∑ u ∈ nb0, (if ctx.c_bo ∈ ctx.S u then 1 else 0) = ctx.load ctx.c_bo - (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card := by
    have hsp := card_sdiff_add_card_inter (ctx.A ctx.c_bo) ctx.bstarNoS0; change _ + _ = ctx.load ctx.c_bo at hsp
    have heq : ∑ u ∈ nb0, (if ctx.c_bo ∈ ctx.S u then 1 else 0) = (ctx.A ctx.c_bo \ ctx.bstarNoS0).card := by
      rw [← card_filter]; congr 1; ext u; simp [nb0, A, mem_filter, mem_sdiff, and_comm]
    omega
  have hR3 : ∑ u ∈ nb0, (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) ≤ ctx.k_bo := by
    rw [← card_filter]; exact card_le_card fun u hu => mem_filter.mpr (mem_filter.mp hu).2
  have hR4 : ∑ u ∈ nb0, (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) ≤ 1 := by
    rw [← card_filter]
    exact (card_le_card (show nb0.filter (fun u => u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2) ⊆ {ctx.s0} from
      fun u hu => mem_singleton.mpr (mem_filter.mp hu).2.1)).trans (by simp)
  have htot := ctx.hsum_load_w66_idx4 opt hn7 hw66; rw [if_neg (by omega)] at htot
  have hcb_le : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ ctx.load ctx.c_bo := card_le_card inter_subset_left
  omega


set_option maxHeartbeats 600000 in
/-- Subcase `m34 = 3` (`M34 = U s5`): 35 lines across `load c_bo ≤ 2`, `= 3`, `= 4`. -/
private lemma hidx4_m34_3 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl4 : ctx.load (ctx.ord 4) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (h45 : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (hm3 : ((ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 4)) \ ctx.bstarNoS0).card = 3)
    (hM_sub : (ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 4)) \ ctx.bstarNoS0 ⊆ ctx.U (ctx.ord 5))
    (hsum5 : ctx.load (ctx.ord 0) + ctx.load (ctx.ord 1) + ctx.load ctx.c_bo + ctx.k_bo = 5) : False := by
  obtain ⟨hw0, hw1, hord2_eq, hw2, hwj3, _, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  set b0 := ctx.ord 0; set b1 := ctx.ord 1
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  set M34 := (ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0
  change ctx.load s3 = 5 at hl3; change ctx.load s4 = 5 at hl4; change ctx.load s5 = 4 at hl5
  change ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h35; change ctx.A s4 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h45
  change M34.card = 3 at hm3; change M34 ⊆ ctx.U s5 at hM_sub
  change ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.k_bo = 5 at hsum5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hsc3 : s3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc4 : s4 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
  have hbo_eq_U := ctx.hbo_eq_U hw66
  -- Case load c_bo = 4: load b1 = 0 => M34 ⊆ U b1 ∩ U s5 => 3 ≤ 2!
  by_cases hlc4 : ctx.load ctx.c_bo = 4
  · have hlb1_0 : ctx.load b1 = 0 := by
      have hanti := ctx.hord_load_anti (show (0 : Fin 6) ≤ 1 by decide) (by rw [hw0, hw1])
      change ctx.load b1 ≤ ctx.load b0 at hanti; omega
    have hM_sub_Ub1 : M34 ⊆ ctx.U b1 := fun u hu => by
      by_contra hnot
      have hu3 := (mem_inter.mp (mem_sdiff.mp hu).1).1; have hunb0 := (mem_sdiff.mp hu).2
      have hnot_b1 : b1 ∉ ctx.S u := fun h => by
        have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
      have hnotF := ctx.hnot_forbid_of_big_w6_n7 hw1 hunb0 (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hu3).2) hnot
      exact ctx.move1_E1_n7 opt hn7 (ctx.ord.injective.ne (by decide)) hu3 hnot_b1 hnotF
        (by dsimp only [Lval]; change ctx.load b1 + ctx.w b1 + 2 ≤ ctx.load s3 + ctx.w s3; omega)
    have hc := (card_le_card (subset_inter hM_sub hM_sub_Ub1)).trans (ctx.hU_inter_w3_w6_le2 hw5 hw1); omega
  -- Helper: if A s3 ∪ A s4 ⊆ A c_bo ∪ U c_bo and |M34 ∩ A c_bo| ≥ 2, contradiction (6 ≤ 5)!
  have hkill_cover : ctx.A s3 ∪ ctx.A s4 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo →
      2 ≤ (M34 ∩ ctx.A ctx.c_bo).card → False := fun hcov hMc2 => by
    have h34_le5 : (ctx.A s3 ∪ ctx.A s4).card ≤ 5 := by
      have hsub : (ctx.A s3 ∪ ctx.A s4) \ ctx.A ctx.c_bo ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 := fun v hv => by
        have hv34 := (mem_sdiff.mp hv).1; have hvnc := (mem_sdiff.mp hv).2
        have hvnd : 1 ≤ ctx.need v := by
          rcases mem_union.mp hv34 with h3 | h4
          · exact ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp h3).2
          · exact ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp h4).2
        exact mem_filter.mpr ⟨hbo_eq_U ▸ (mem_union.mp (hcov hv34)).resolve_left hvnc, ctx.hd3_le2_of_need_pos hvnd⟩
      have hsp := card_sdiff_add_card_inter (ctx.A s3 ∪ ctx.A s4) (ctx.A ctx.c_bo)
      have h1 : ((ctx.A s3 ∪ ctx.A s4) \ ctx.A ctx.c_bo).card ≤ ctx.k_bo := card_le_card hsub
      have h2 : ((ctx.A s3 ∪ ctx.A s4) ∩ ctx.A ctx.c_bo).card ≤ ctx.load ctx.c_bo := card_le_card inter_subset_right
      omega
    have hcap_b0_sub : ctx.A s3 ∩ ctx.A s4 ∩ ctx.bstarNoS0 ⊆ ctx.A ctx.c_bo ∩ ctx.bstarNoS0 := fun v hv => by
      have hv34 := (mem_inter.mp hv).1; have hvb0 := (mem_inter.mp hv).2
      have hvcU : v ∈ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := hcov (mem_union_left _ (mem_inter.mp hv34).1)
      refine mem_inter.mpr ⟨(mem_union.mp hvcU).resolve_right fun hUc => ?_, hvb0⟩
      have hle1 := ctx.hneed_le1_of_b0_bother hvb0 (hbo_eq_U ▸ hUc)
      have hge2 : 2 ≤ ctx.need v := by
        rw [← opt.hS_card v]
        have hc := card_le_card (insert_subset (mem_filter.mp (mem_inter.mp hv34).1).2
          (singleton_subset_iff.mpr (mem_filter.mp (mem_inter.mp hv34).2).2))
        rw [card_pair hs34] at hc; exact hc
      omega
    have hcb_le1 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 1 := by
      have hdj : Disjoint (M34 ∩ ctx.A ctx.c_bo) (ctx.A ctx.c_bo ∩ ctx.bstarNoS0) :=
        disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).1).2 (mem_inter.mp h2).2
      have hc := card_le_card (union_subset (inter_subset_right : M34 ∩ ctx.A ctx.c_bo ⊆ ctx.A ctx.c_bo)
        (inter_subset_left : ctx.A ctx.c_bo ∩ ctx.bstarNoS0 ⊆ ctx.A ctx.c_bo))
      rw [card_union_of_disjoint hdj] at hc; change _ + _ ≤ ctx.load ctx.c_bo at hc; omega
    have hcap_split := card_sdiff_add_card_inter (ctx.A s3 ∩ ctx.A s4) ctx.bstarNoS0
    change M34.card + (ctx.A s3 ∩ ctx.A s4 ∩ ctx.bstarNoS0).card = (ctx.A s3 ∩ ctx.A s4).card at hcap_split
    have hcap_le4 : (ctx.A s3 ∩ ctx.A s4).card ≤ 4 := by have := card_le_card hcap_b0_sub; omega
    have hu := card_union_add_card_inter (ctx.A s3) (ctx.A s4); change _ + _ = ctx.load s3 + ctx.load s4 at hu; omega
  have hM_Uc_le1 : (M34 ∩ ctx.U ctx.c_bo).card ≤ 1 :=
    (card_le_card fun v hv => mem_inter.mpr ⟨hM_sub (mem_inter.mp hv).1, hbo_eq_U ▸ (mem_inter.mp hv).2⟩).trans (ctx.hU_w3_inter_bother_le1 hw5)
  -- Case load c_bo ≤ 2: move1_E1_n7 forces A s3 ∪ A s4 ⊆ A c_bo ∪ U c_bo!
  by_cases hlc2 : ctx.load ctx.c_bo ≤ 2
  · have hcov : ctx.A s3 ∪ ctx.A s4 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun v hv => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      rcases mem_union.mp hv with hv3 | hv4
      · exact ctx.move1_E1_n7 opt hn7 hsc3 hv3 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩))
          (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv3).2) hnot.2) (by dsimp only [Lval]; omega)
      · exact ctx.move1_E1_n7 opt hn7 hsc4 hv4 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩))
          (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv4).2) hnot.2) (by dsimp only [Lval]; omega)
    have hMc2 : 2 ≤ (M34 ∩ ctx.A ctx.c_bo).card := by
      have hsub : M34 \ ctx.U ctx.c_bo ⊆ M34 ∩ ctx.A ctx.c_bo := fun v hv =>
        mem_inter.mpr ⟨(mem_sdiff.mp hv).1, (mem_union.mp (hcov (mem_union_left _ (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).1))).resolve_right (mem_sdiff.mp hv).2⟩
      have hsp := card_sdiff_add_card_inter M34 (ctx.U ctx.c_bo)
      exact (by omega : 2 ≤ (M34 \ ctx.U ctx.c_bo).card).trans (card_le_card hsub)
    exact hkill_cover hcov hMc2
  -- Case load c_bo = 3: M34 ⊆ A c_bo ∪ U c_bo => |M34 ∩ A c_bo| ≥ 2 => smLowCnt c_bo + 1 ≤ smLowCnt s3, s4 => A s3 ∪ A s4 ⊆ A c_bo ∪ U c_bo!
  have hlc3 : ctx.load ctx.c_bo = 3 := by omega
  have hM_cov : M34 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun u hu => by
    by_contra hnot; rw [mem_union, not_or] at hnot
    have hu3 := (mem_inter.mp (mem_sdiff.mp hu).1).1; have hu4 := (mem_inter.mp (mem_sdiff.mp hu).1).2
    have h2c : 2 ≤ (ctx.S u ∩ ctx.small).card := by
      have hc := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hu3).2, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hu4).2, hs4_sm⟩)))
      rw [card_pair hs34] at hc; exact hc
    exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 hl3 hu3
      (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inl ⟨(mem_sdiff.mp hu).2, h2c⟩)
  have hMc2 : 2 ≤ (M34 ∩ ctx.A ctx.c_bo).card := by
    have hsub : M34 \ ctx.U ctx.c_bo ⊆ M34 ∩ ctx.A ctx.c_bo := fun v hv =>
      mem_inter.mpr ⟨(mem_sdiff.mp hv).1, (mem_union.mp (hM_cov (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2⟩
    have hsp := card_sdiff_add_card_inter M34 (ctx.U ctx.c_bo)
    exact (by omega : 2 ≤ (M34 \ ctx.U ctx.c_bo).card).trans (card_le_card hsub)
  have hgap : ∀ s : Fin 6, (s = s3 ∨ s = s4) → ctx.smLowCnt ctx.c_bo + 1 ≤ ctx.smLowCnt s := fun s hs => by
    set Cs := ((ctx.A s \ ctx.bstarNoS0) \ M34) ∩ ctx.A ctx.c_bo
    have hdj_c : Disjoint (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1))
        ((M34 ∩ ctx.A ctx.c_bo) ∪ Cs) := disjoint_left.mpr fun x h1 h2 => by
      have hxc := (mem_filter.mp h1).2.1
      rcases mem_union.mp h2 with hM | hCs
      · have hnb0 := (mem_sdiff.mp (mem_inter.mp hM).1).2
        have h3 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).1).2
        have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).2).2
        have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_sm⟩)))
          rw [card_pair hs34] at hc; exact hc
        rcases (mem_filter.mp h1).2.2 with hb | hle; exact hnb0 hb; omega
      · have hxAs := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hCs).1).1).1
        have hnb0 := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hCs).1).1).2
        have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
          have hne : ctx.c_bo ≠ s := by rcases hs with rfl | rfl; exact hsc3.symm; exact hsc4.symm
          have hssm : s ∈ ctx.small := by rcases hs with rfl | rfl; exact hs3_sm; exact hs4_sm
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hxc, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hxAs).2, hssm⟩)))
          rw [card_pair hne] at hc; exact hc
        rcases (mem_filter.mp h1).2.2 with hb | hle; exact hnb0 hb; omega
    have hdj_MC : Disjoint (M34 ∩ ctx.A ctx.c_bo) Cs := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
    have hsub_c : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) ∪
        ((M34 ∩ ctx.A ctx.c_bo) ∪ Cs) ⊆ ctx.A ctx.c_bo :=
      union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩) (union_subset inter_subset_right inter_subset_right)
    have hc_le := card_le_card hsub_c; rw [card_union_of_disjoint hdj_c, card_union_of_disjoint hdj_MC] at hc_le
    change ctx.smLowCnt ctx.c_bo + ((M34 ∩ ctx.A ctx.c_bo).card + Cs.card) ≤ ctx.load ctx.c_bo at hc_le
    have hs_ge : 2 - Cs.card ≤ ctx.smLowCnt s := by
      have hsub_s : (ctx.A s \ M34) \ Cs ⊆ Finset.univ.filter fun x : Fin 13 => s ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1) :=
        fun x hx => by
          have hxAs := (mem_sdiff.mp (mem_sdiff.mp hx).1).1; have hxnM := (mem_sdiff.mp (mem_sdiff.mp hx).1).2; have hxnC := (mem_sdiff.mp hx).2
          refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxAs).2, ?_⟩
          by_cases hb : x ∈ ctx.bstarNoS0
          · exact Or.inl hb
          · refine Or.inr ?_
            have hsub1 : ctx.S x ∩ ctx.small ⊆ {s} := fun c hc => by
              have hcS := (mem_inter.mp hc).1; have hcsm := (mem_inter.mp hc).2
              rw [hsm_eq] at hcsm; simp only [mem_insert, mem_singleton] at hcsm ⊢
              rcases hs with rfl | rfl <;> rcases hcsm with rfl | rfl | rfl | rfl
              · exact absurd (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxAs, hb⟩, hxnM⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩) hxnC
              · rfl
              · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxAs, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩, hb⟩) hxnM
              · exact absurd (h35 (mem_inter.mpr ⟨hxAs, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hb
              · exact absurd (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxAs, hb⟩, hxnM⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩) hxnC
              · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hcS⟩, hxAs⟩, hb⟩) hxnM
              · rfl
              · exact absurd (h45 (mem_inter.mpr ⟨hxAs, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hb
            exact (card_le_card hsub1).trans (by rw [card_singleton])
      have h1 := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s from by rcases hs with rfl | rfl; exact sdiff_subset.trans inter_subset_left; exact sdiff_subset.trans inter_subset_right)
      have h2 := card_sdiff_add_card_eq_card (show Cs ⊆ ctx.A s \ M34 from fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩)
      have h3 : ((ctx.A s \ M34) \ Cs).card ≤ ctx.smLowCnt s := card_le_card hsub_s
      have hls : ctx.load s = 5 := by rcases hs with rfl | rfl; exact hl3; exact hl4
      change _ + _ = ctx.load s at h1; omega
    omega
  have hcov : ctx.A s3 ∪ ctx.A s4 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun v hv => by
    by_contra hnot; rw [mem_union, not_or] at hnot
    rcases mem_union.mp hv with hv3 | hv4
    · exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 hl3 hv3 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inr (hgap s3 (Or.inl rfl)))
    · exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs4_w3 hl4 hv4 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inr (hgap s4 (Or.inr rfl)))
  exact hkill_cover hcov hMc2


set_option maxHeartbeats 600000 in
/-- Subcase `m34 = 1`: Formula ★ is tight (`d3 s0 = 2, A c_bo ∩ b0 = ∅, u0 ∉ A c_bo ∪ U c_bo`), killing `load c_bo ≤ 2, 3, 4`. -/
private lemma hidx4_m34_1 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl4 : ctx.load (ctx.ord 4) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (h45 : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (hm1 : ((ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 4)) \ ctx.bstarNoS0).card = 1)
    (hsum5 : ctx.load (ctx.ord 0) + ctx.load (ctx.ord 1) + ctx.load ctx.c_bo + ctx.k_bo = 5) : False := by
  obtain ⟨_, _, hord2_eq, _, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  set b0 := ctx.ord 0; set b1 := ctx.ord 1
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
  set M34 := (ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0
  change ctx.load s3 = 5 at hl3; change ctx.load s4 = 5 at hl4; change ctx.load s5 = 4 at hl5
  change ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h35; change ctx.A s4 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h45
  change M34.card = 1 at hm1
  change ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.k_bo = 5 at hsum5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide); have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide); have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hsc3 : s3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
  have hbo_eq_U := ctx.hbo_eq_U hw66
  have hD1_eq := ctx.hD1_w3_eq_idx4 hn7 hw66 h35 h45
  change D1.card + 2 * M34.card + (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
    ctx.load s3 + ctx.load s4 + ctx.load s5 at hD1_eq
  have hb0_diff := ctx.hb0_sum_sub_cbo_le6 opt hn7 hw66
  change (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤
    6 + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card at hb0_diff
  have hW3_sum : ∑ c ∈ ctx.w3, ctx.load c = 14 := by
    rw [hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; change ctx.load s3 + (ctx.load s4 + ctx.load s5) = _; omega
  have hstar := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).1
  change D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 20 at hstar
  -- Formula ★ MUST be tight (D1 + |A c_bo ∩ b0| = 6), which IMMEDIATELY kills d3 s0 = 1!
  have htight : D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 20 := by omega
  have hd3s0_ne1 : ctx.d3 ctx.s0 ≠ 1 := fun h1 => by
    have h4 := ctx.hD1_le4_of_d3s0_1 opt hn7 hw66 hl3 hl4 hl5 h35 h45 h1
    change D1.card + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 4 at h4; omega
  have hd3s0_ge2 : 2 ≤ ctx.d3 ctx.s0 := by
    have hge1 : 1 ≤ ctx.d3 ctx.s0 := by rw [ctx.hd3_eq_uCnt ctx.s0, if_pos ctx.hs0_mem]; omega
    omega
  -- Hence ∀ v ∈ b0, need v ≤ 2!
  have hb0_nd_le2 : ∀ v ∈ ctx.bstarNoS0, ctx.need v ≤ 2 := fun v hv => by
    have hmax := ctx.hs0_max v (mem_erase.mp hv).2
    have hnd : ctx.need v = ctx.d2 v - 5 := by dsimp only [need, base]; rw [if_pos ⟨(mem_erase.mp hv).2, (mem_erase.mp hv).1⟩]
    have hs0_le7 : ctx.d2 ctx.s0 ≤ 7 := by dsimp only [d2]; rw [if_pos ctx.hs0_mem]; split_ifs <;> omega
    change ctx.d2 v - 5 ≤ ctx.d2 ctx.s0 - 5 at hmax; omega
  -- So b0_w3_sum + |A c_bo ∩ b0| ≤ 6! Combined with b0_w3_sum - |A c_bo ∩ b0| = 6 => A c_bo ∩ b0 = ∅ and b0_w3_sum = 6!
  have hb0_add_le6 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
      (ctx.A s5 ∩ ctx.bstarNoS0).card + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 6 := by
    have hf : ∀ c : Fin 6, (ctx.A c ∩ ctx.bstarNoS0).card = ∑ v ∈ ctx.bstarNoS0, if c ∈ ctx.S v then 1 else 0 := fun c => by
      rw [← card_filter]; congr 1; ext v; simp [A, mem_filter, mem_inter, and_comm]
    have h1 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card =
        ∑ v ∈ ctx.bstarNoS0, (ctx.S v ∩ ctx.small).card := by
      rw [hf s3, hf s4, hf s5, hf ctx.c_bo, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have : (ctx.S v ∩ ctx.small).card = ∑ c ∈ ctx.small, if c ∈ ctx.S v then 1 else 0 := by
        rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
      rw [this, hsm_eq, sum_insert (by rw [← hord2_eq]; simp [s3, s4, s5, ctx.ord.injective.eq_iff]),
          sum_insert (by simp [hs34, hs35]), sum_pair hs45]; ring
    rw [h1]
    have hb0_3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
    calc ∑ v ∈ ctx.bstarNoS0, (ctx.S v ∩ ctx.small).card
        ≤ ∑ v ∈ ctx.bstarNoS0, 2 := sum_le_sum fun v hv => (card_le_card inter_subset_left).trans (by rw [opt.hS_card v]; exact hb0_nd_le2 v hv)
      _ = 6 := by rw [sum_const, smul_eq_mul, hb0_3]
  have hAc_b0_0 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 0 := by omega
  have hb0_sum6 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card = 6 := by omega
  have hdj_Ac : Disjoint (ctx.A ctx.c_bo) ctx.bstarNoS0 := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hAc_b0_0)
  -- Equality in hsum_w3_deg1_le_w66_n7!
  have hEq := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).2 htight
  -- Unique u0 ∈ M34 has w3Cnt u0 = 2 ≠ 1 => u0 ∉ A c_bo AND u0 ∉ U c_bo!
  obtain ⟨u0, hu0M⟩ := card_pos.mp (by omega : 0 < M34.card)
  have hu0_3 := (mem_inter.mp (mem_sdiff.mp hu0M).1).1; have hu0_4 := (mem_inter.mp (mem_sdiff.mp hu0M).1).2
  have hu0_nb0 := (mem_sdiff.mp hu0M).2
  have hu0_w3_ge2 : 2 ≤ (ctx.S u0 ∩ ctx.w3).card := by
    have hc := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hu0_3).2, hs3_w3⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hu0_4).2, hs4_w3⟩)))
    rw [card_pair hs34] at hc; exact hc
  have hu0_eq := hEq u0 hu0_nb0; rw [if_neg (by omega)] at hu0_eq
  have hu0_nc : ctx.c_bo ∉ ctx.S u0 := fun h => by rw [if_pos h] at hu0_eq; omega
  have hu0_nUc : u0 ∉ ctx.U ctx.c_bo := fun h => by
    have h1 : u0 ∈ ctx.bother ∧ ctx.d3 u0 ≤ 2 := ⟨hbo_eq_U ▸ h, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hu0_3).2)⟩
    rw [if_pos h1] at hu0_eq; omega
  -- Case load c_bo ≤ 2: move1_E1_n7 on u0: s3 → c_bo!
  by_cases hlc2 : ctx.load ctx.c_bo ≤ 2
  · exact ctx.move1_E1_n7 opt hn7 hsc3 hu0_3 hu0_nc
      (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hu0_3).2) hu0_nUc) (by dsimp only [Lval]; omega)
  -- Case load c_bo = 3: move1_w3_to_cbo_Ew3_n7 on u0: s3 → c_bo!
  by_cases hlc3 : ctx.load ctx.c_bo = 3
  · have h2c : 2 ≤ (ctx.S u0 ∩ ctx.small).card := by
      have hc := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hu0_3).2, hs3_sm⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hu0_4).2, hs4_sm⟩)))
      rw [card_pair hs34] at hc; exact hc
    exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 hl3 hu0_3 hu0_nc hu0_nUc (Or.inl ⟨hu0_nb0, h2c⟩)
  -- Case load c_bo = 4: k_bo ≤ 1, smLowCnt c_bo = 0, ∀ u ∈ A c_bo, w3Cnt u = 1, bother ∩ b0 = ∅!
  have hlc4 : ctx.load ctx.c_bo = 4 := by omega
  have hkbo_le1 : ctx.k_bo ≤ 1 := by omega
  have hu_w3 : ∀ u ∈ ctx.A ctx.c_bo, (ctx.S u ∩ ctx.w3).card = 1 := fun u hu => by
    have h1 := hEq u (disjoint_left.mp hdj_Ac hu); rw [if_pos (mem_filter.mp hu).2] at h1
    by_contra hne; rw [if_neg hne] at h1; omega
  have hsm_c0 : ctx.smLowCnt ctx.c_bo = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun u hu => ?_)
    have huA : u ∈ ctx.A ctx.c_bo := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.1⟩
    rcases (mem_filter.mp hu).2.2 with hb | hle1
    · exact disjoint_left.mp hdj_Ac huA hb
    · obtain ⟨s, hs⟩ := card_pos.mp (by rw [hu_w3 u huA]; decide : 0 < (ctx.S u ∩ ctx.w3).card)
      have hws : ctx.w s = 3 := (mem_filter.mp (mem_inter.mp hs).2).2
      have hne : ctx.c_bo ≠ s := fun e => by rw [← e] at hws; omega
      have h2 := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hu).2.1, hc_sm⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hs).1, by rw [ctx.hsmall_iff]; omega⟩)))
      rw [card_pair hne] at h2; omega
  have hAc_dj_M34 : Disjoint (ctx.A ctx.c_bo) M34 := disjoint_left.mpr fun u huc huM => by
    have hw1 := hu_w3 u huc
    have hc := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp (mem_sdiff.mp huM).1).1).2, hs3_w3⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp (mem_sdiff.mp huM).1).2).2, hs4_w3⟩)))
    rw [card_pair hs34] at hc; omega
  -- Every v ∈ b0 has need v = 2 => v ∉ U c_bo (since v ∈ b0 ∩ bother => need v ≤ 1)!
  have hb0_nd2 : ∀ v ∈ ctx.bstarNoS0, ctx.need v = 2 := fun v hv => by
    by_contra hne
    have hle1 : ctx.need v ≤ 1 := by have := hb0_nd_le2 v hv; omega
    have hsum_le5 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤ 5 := by
      have hf : ∀ c : Fin 6, (ctx.A c ∩ ctx.bstarNoS0).card = ∑ x ∈ ctx.bstarNoS0, if c ∈ ctx.S x then 1 else 0 := fun c => by
        rw [← card_filter]; congr 1; ext x; simp [A, mem_filter, mem_inter, and_comm]
      rw [hf s3, hf s4, hf s5, ← sum_add_distrib, ← sum_add_distrib]
      have hb0_3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
      rw [← add_sum_erase _ _ hv]
      have hv_le1 : (if s3 ∈ ctx.S v then 1 else 0) + (if s4 ∈ ctx.S v then 1 else 0) + (if s5 ∈ ctx.S v then 1 else 0) ≤ 1 := by
        have h : (ctx.S v ∩ ctx.w3).card = (if s3 ∈ ctx.S v then 1 else 0) + (if s4 ∈ ctx.S v then 1 else 0) + (if s5 ∈ ctx.S v then 1 else 0) := by
          have : (ctx.S v ∩ ctx.w3).card = ∑ c ∈ ctx.w3, if c ∈ ctx.S v then 1 else 0 := by
            rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
          rw [this, hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; ring
        have hle : (ctx.S v ∩ ctx.w3).card ≤ 1 := (card_le_card inter_subset_left).trans (by rw [opt.hS_card v]; exact hle1)
        omega
      have hrest : ∑ x ∈ ctx.bstarNoS0.erase v, ((if s3 ∈ ctx.S x then 1 else 0) + (if s4 ∈ ctx.S x then 1 else 0) + (if s5 ∈ ctx.S x then 1 else 0)) ≤ 4 := by
        calc _ ≤ ∑ _x ∈ ctx.bstarNoS0.erase v, 2 := sum_le_sum fun x hx => by
                have h : (ctx.S x ∩ ctx.w3).card = (if s3 ∈ ctx.S x then 1 else 0) + (if s4 ∈ ctx.S x then 1 else 0) + (if s5 ∈ ctx.S x then 1 else 0) := by
                  have : (ctx.S x ∩ ctx.w3).card = ∑ c ∈ ctx.w3, if c ∈ ctx.S x then 1 else 0 := by
                    rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
                  rw [this, hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; ring
                have hle : (ctx.S x ∩ ctx.w3).card ≤ 2 := (card_le_card inter_subset_left).trans (by rw [opt.hS_card x]; exact hb0_nd_le2 x (mem_erase.mp hx).2)
                omega
          _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hb0_3]
      omega
    omega
  have hdj_Uc : Disjoint (ctx.U ctx.c_bo) ctx.bstarNoS0 := disjoint_left.mpr fun v hvU hvb0 => by
    have := ctx.hneed_le1_of_b0_bother hvb0 (hbo_eq_U ▸ hvU); have := hb0_nd2 v hvb0; omega
  -- Partition A c_bo into C3, C4, C5 (sum = 4)
  have hAc_part : (ctx.A ctx.c_bo ∩ ctx.A s3).card + (ctx.A ctx.c_bo ∩ ctx.A s4).card + (ctx.A ctx.c_bo ∩ ctx.A s5).card = 4 := by
    have h1 : ∀ u ∈ ctx.A ctx.c_bo, (if s3 ∈ ctx.S u then 1 else 0) + (if s4 ∈ ctx.S u then 1 else 0) + (if s5 ∈ ctx.S u then 1 else 0) = 1 := fun u hu => by
      have hw1 := hu_w3 u hu
      have hsum : (ctx.S u ∩ ctx.w3).card = ∑ c ∈ ctx.w3, if c ∈ ctx.S u then 1 else 0 := by
        rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
      have hw3_eq' : ctx.w3 = {s3, s4, s5} := hw3_eq
      rw [hw1, hw3_eq', sum_insert (by simp [hs34, hs35]), sum_pair hs45] at hsum; omega
    have htot : ∑ u ∈ ctx.A ctx.c_bo, ((if s3 ∈ ctx.S u then 1 else 0) + (if s4 ∈ ctx.S u then 1 else 0) + (if s5 ∈ ctx.S u then 1 else 0)) = 4 := by
      rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]; exact hlc4
    simp only [sum_add_distrib] at htot
    have hf : ∀ c : Fin 6, ∑ u ∈ ctx.A ctx.c_bo, (if c ∈ ctx.S u then 1 else 0) = (ctx.A ctx.c_bo ∩ ctx.A c).card := fun c => by
      rw [← card_filter]; congr 1; ext u; simp [A, mem_filter, mem_inter]
    rw [hf s3, hf s4, hf s5] at htot; exact htot
  -- Helper: any s ∈ w3 with ∃ v ∈ (A s \ M34) \ (A c_bo ∪ U c_bo) gives A c_bo \ A s ⊆ U s!
  have hAc_sub_Us : ∀ s : Fin 6, s ∈ ctx.w3 →
      (∃ v ∈ ctx.A s \ M34, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo) →
      ctx.A ctx.c_bo \ ctx.A s ⊆ ctx.U s := fun s hs ⟨v, hvM, hvnc, hvnUc⟩ u hu => by
    have hvAs := (mem_sdiff.mp hvM).1; have hvnM := (mem_sdiff.mp hvM).2
    have huc := (mem_sdiff.mp hu).1; have huns := (mem_sdiff.mp hu).2
    have hunb0 : u ∉ ctx.bstarNoS0 := disjoint_left.mp hdj_Ac huc
    have hv_w3 : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 := by
      by_cases hb : v ∈ ctx.bstarNoS0
      · exact Or.inl hb
      · refine Or.inr ?_
        have hsub : ctx.S v ∩ ctx.w3 ⊆ {s} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
          rw [hw3_eq] at hcw hs; simp only [mem_insert, mem_singleton] at hcw hs ⊢
          rcases hs with rfl | rfl | rfl <;> rcases hcw with rfl | rfl | rfl
          · rfl
          · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvAs, mem_filter.mpr ⟨mem_univ v, hcS⟩⟩, hb⟩) hvnM
          · exact absurd (h35 (mem_inter.mpr ⟨hvAs, mem_filter.mpr ⟨mem_univ v, hcS⟩⟩)) hb
          · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hcS⟩, hvAs⟩, hb⟩) hvnM
          · rfl
          · exact absurd (h45 (mem_inter.mpr ⟨hvAs, mem_filter.mpr ⟨mem_univ v, hcS⟩⟩)) hb
          · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hcS⟩, hvAs⟩)) hb
          · exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hcS⟩, hvAs⟩)) hb
          · rfl
        exact (card_le_card hsub).trans (by rw [card_singleton])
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
  -- Since |A s \ M34| = 4 for ALL s ∈ {s3, s4, s5} and k_bo ≤ 1, ANY s with |A c_bo ∩ A s| ≤ 2 has a free v!
  have hfree_of_cap2 : ∀ s : Fin 6, s ∈ ctx.w3 → (ctx.A ctx.c_bo ∩ ctx.A s).card ≤ 2 →
      ∃ v ∈ ctx.A s \ M34, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := fun s hs hcap => by
    have hcard4 : (ctx.A s \ M34).card = 4 := by
      rw [hw3_eq] at hs; simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · have h := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s3 from sdiff_subset.trans inter_subset_left); change _ + _ = ctx.load s3 at h; omega
      · have h := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s4 from sdiff_subset.trans inter_subset_right); change _ + _ = ctx.load s4 at h; omega
      · have hdj : Disjoint (ctx.A s5) M34 := disjoint_left.mpr fun v h5 hM => (mem_sdiff.mp hM).2 (h35 (mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hM).1).1, h5⟩))
        rw [sdiff_eq_left.mpr hdj]; exact hl5
    have hpos : 0 < (((ctx.A s \ M34) \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).card := by
      have h1 := card_sdiff_add_card_inter (ctx.A s \ M34) (ctx.A ctx.c_bo)
      have h1b : ((ctx.A s \ M34) ∩ ctx.A ctx.c_bo).card ≤ (ctx.A ctx.c_bo ∩ ctx.A s).card :=
        card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).1⟩
      have h2 := card_sdiff_add_card_inter ((ctx.A s \ M34) \ ctx.A ctx.c_bo) (ctx.U ctx.c_bo)
      have h2b : (((ctx.A s \ M34) \ ctx.A ctx.c_bo) ∩ ctx.U ctx.c_bo).card ≤ ctx.k_bo :=
        card_le_card fun x hx => mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hx).2,
          ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1).2)⟩
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    exact ⟨v, (mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
  -- Since |C3| + |C4| + |C5| = 4, AT LEAST TWO have |C_s| ≤ 2!
  -- If |C_s| ≥ 3, then the OTHER TWO have |C_a| ≤ 1, |C_b| ≤ 1 => BOTH give A c_bo \ A_a ⊆ U_a, A c_bo \ A_b ⊆ U_b => C_s ⊆ U_a ∩ U_b (3 ≤ 1)!
  -- Else ALL THREE have |C_s| ≤ 2 => ALL THREE give C_i ⊆ U_j ∩ U_k (each ≤ 1) => 4 ≤ 3!
  have hle2_all : (ctx.A ctx.c_bo ∩ ctx.A s3).card ≤ 2 ∧ (ctx.A ctx.c_bo ∩ ctx.A s4).card ≤ 2 ∧ (ctx.A ctx.c_bo ∩ ctx.A s5).card ≤ 2 := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have hsub4 := hAc_sub_Us s4 hs4_w3 (hfree_of_cap2 s4 hs4_w3 (by omega))
      have hsub5 := hAc_sub_Us s5 hs5_w3 (hfree_of_cap2 s5 hs5_w3 (by omega))
      have hsub : ctx.A ctx.c_bo ∩ ctx.A s3 ⊆ ctx.U s4 ∩ ctx.U s5 := fun u hu => by
        have huc := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
        exact mem_inter.mpr ⟨hsub4 (mem_sdiff.mpr ⟨huc, fun h4 => disjoint_left.mp hAc_dj_M34 huc (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu3, h4⟩, hunb0⟩)⟩),
          hsub5 (mem_sdiff.mpr ⟨huc, fun h5 => hunb0 (h35 (mem_inter.mpr ⟨hu3, h5⟩))⟩)⟩
      have hc := (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45); omega
    · by_contra hgt; push Not at hgt
      have hsub3 := hAc_sub_Us s3 hs3_w3 (hfree_of_cap2 s3 hs3_w3 (by omega))
      have hsub5 := hAc_sub_Us s5 hs5_w3 (hfree_of_cap2 s5 hs5_w3 (by omega))
      have hsub : ctx.A ctx.c_bo ∩ ctx.A s4 ⊆ ctx.U s3 ∩ ctx.U s5 := fun u hu => by
        have huc := (mem_inter.mp hu).1; have hu4 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
        exact mem_inter.mpr ⟨hsub3 (mem_sdiff.mpr ⟨huc, fun h3 => disjoint_left.mp hAc_dj_M34 huc (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h3, hu4⟩, hunb0⟩)⟩),
          hsub5 (mem_sdiff.mpr ⟨huc, fun h5 => hunb0 (h45 (mem_inter.mpr ⟨hu4, h5⟩))⟩)⟩
      have hc := (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw5 hs35); omega
    · by_contra hgt; push Not at hgt
      have hsub3 := hAc_sub_Us s3 hs3_w3 (hfree_of_cap2 s3 hs3_w3 (by omega))
      have hsub4 := hAc_sub_Us s4 hs4_w3 (hfree_of_cap2 s4 hs4_w3 (by omega))
      have hsub : ctx.A ctx.c_bo ∩ ctx.A s5 ⊆ ctx.U s3 ∩ ctx.U s4 := fun u hu => by
        have huc := (mem_inter.mp hu).1; have hu5 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
        exact mem_inter.mpr ⟨hsub3 (mem_sdiff.mpr ⟨huc, fun h3 => hunb0 (h35 (mem_inter.mpr ⟨h3, hu5⟩))⟩),
          hsub4 (mem_sdiff.mpr ⟨huc, fun h4 => hunb0 (h45 (mem_inter.mpr ⟨h4, hu5⟩))⟩)⟩
      have hc := (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw4 hs34); omega
  have hsub3 := hAc_sub_Us s3 hs3_w3 (hfree_of_cap2 s3 hs3_w3 hle2_all.1)
  have hsub4 := hAc_sub_Us s4 hs4_w3 (hfree_of_cap2 s4 hs4_w3 hle2_all.2.1)
  have hsub5 := hAc_sub_Us s5 hs5_w3 (hfree_of_cap2 s5 hs5_w3 hle2_all.2.2)
  have hc3_le1 : (ctx.A ctx.c_bo ∩ ctx.A s3).card ≤ 1 := by
    have hsub : ctx.A ctx.c_bo ∩ ctx.A s3 ⊆ ctx.U s4 ∩ ctx.U s5 := fun u hu => by
      have huc := (mem_inter.mp hu).1; have hu3 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
      exact mem_inter.mpr ⟨hsub4 (mem_sdiff.mpr ⟨huc, fun h4 => disjoint_left.mp hAc_dj_M34 huc (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu3, h4⟩, hunb0⟩)⟩),
        hsub5 (mem_sdiff.mpr ⟨huc, fun h5 => hunb0 (h35 (mem_inter.mpr ⟨hu3, h5⟩))⟩)⟩
    exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw4 hw5 hs45)
  have hc4_le1 : (ctx.A ctx.c_bo ∩ ctx.A s4).card ≤ 1 := by
    have hsub : ctx.A ctx.c_bo ∩ ctx.A s4 ⊆ ctx.U s3 ∩ ctx.U s5 := fun u hu => by
      have huc := (mem_inter.mp hu).1; have hu4 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
      exact mem_inter.mpr ⟨hsub3 (mem_sdiff.mpr ⟨huc, fun h3 => disjoint_left.mp hAc_dj_M34 huc (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h3, hu4⟩, hunb0⟩)⟩),
        hsub5 (mem_sdiff.mpr ⟨huc, fun h5 => hunb0 (h45 (mem_inter.mpr ⟨hu4, h5⟩))⟩)⟩
    exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw5 hs35)
  have hc5_le1 : (ctx.A ctx.c_bo ∩ ctx.A s5).card ≤ 1 := by
    have hsub : ctx.A ctx.c_bo ∩ ctx.A s5 ⊆ ctx.U s3 ∩ ctx.U s4 := fun u hu => by
      have huc := (mem_inter.mp hu).1; have hu5 := (mem_inter.mp hu).2; have hunb0 := disjoint_left.mp hdj_Ac huc
      exact mem_inter.mpr ⟨hsub3 (mem_sdiff.mpr ⟨huc, fun h3 => hunb0 (h35 (mem_inter.mpr ⟨h3, hu5⟩))⟩),
        hsub4 (mem_sdiff.mpr ⟨huc, fun h4 => hunb0 (h45 (mem_inter.mpr ⟨h4, hu5⟩))⟩)⟩
    exact (card_le_card hsub).trans (ctx.hU_w3_inter_w3_le1 hw3 hw4 hs34)
  omega


set_option maxHeartbeats 800000 in
/-- Subcase `m34 = 2` (`M34 ⊆ U s5`): clean elementary proof using `load b1 = 0`, `hneed0_of_three_U`, and `swap_w3_cbo_E78_n7`. -/
private lemma hidx4_m34_2 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl3 : ctx.load (ctx.ord 3) = 5) (hl4 : ctx.load (ctx.ord 4) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (h45 : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (hm2 : ((ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 4)) \ ctx.bstarNoS0).card = 2)
    (hM_sub : (ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 4)) \ ctx.bstarNoS0 ⊆ ctx.U (ctx.ord 5))
    (hsum5 : ctx.load (ctx.ord 0) + ctx.load (ctx.ord 1) + ctx.load ctx.c_bo + ctx.k_bo = 5) : False := by
  obtain ⟨hw0, hw1, hord2_eq, hw2, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  set b0 := ctx.ord 0; set b1 := ctx.ord 1
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
  set M34 := (ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0
  change ctx.load s3 = 5 at hl3; change ctx.load s4 = 5 at hl4; change ctx.load s5 = 4 at hl5
  change ctx.A s3 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h35; change ctx.A s4 ∩ ctx.A s5 ⊆ ctx.bstarNoS0 at h45
  change M34.card = 2 at hm2; change M34 ⊆ ctx.U s5 at hM_sub
  change ctx.load b0 + ctx.load b1 + ctx.load ctx.c_bo + ctx.k_bo = 5 at hsum5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide); have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide); have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs3_sm : s3 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hc_sm : ctx.c_bo ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hsc3 : s3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc4 : s4 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hsc5 : s5 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
  have hlc_le4 := ctx.hload_u4_le4_optN7 opt ctx.c_bo hw66
  have hbo_eq_U := ctx.hbo_eq_U hw66
  -- Helper for load c_bo ≤ 3: if A s3 ∪ A s4 ⊆ A c_bo ∪ U c_bo and |A c_bo ∩ b0| ≤ 2, contradiction (6 ≤ 5)!
  have hkill_cover : ctx.A s3 ∪ ctx.A s4 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo →
      (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 2 → False := fun hcov hcb2 => by
    have h34_le5 : (ctx.A s3 ∪ ctx.A s4).card ≤ 5 := by
      have hsub : (ctx.A s3 ∪ ctx.A s4) \ ctx.A ctx.c_bo ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 := fun v hv => by
        have hv34 := (mem_sdiff.mp hv).1; have hvnc := (mem_sdiff.mp hv).2
        have hvnd : 1 ≤ ctx.need v := by
          rcases mem_union.mp hv34 with h3 | h4
          · exact ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp h3).2
          · exact ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp h4).2
        exact mem_filter.mpr ⟨hbo_eq_U ▸ (mem_union.mp (hcov hv34)).resolve_left hvnc, ctx.hd3_le2_of_need_pos hvnd⟩
      have hsp := card_sdiff_add_card_inter (ctx.A s3 ∪ ctx.A s4) (ctx.A ctx.c_bo)
      have h1 : ((ctx.A s3 ∪ ctx.A s4) \ ctx.A ctx.c_bo).card ≤ ctx.k_bo := card_le_card hsub
      have h2 : ((ctx.A s3 ∪ ctx.A s4) ∩ ctx.A ctx.c_bo).card ≤ ctx.load ctx.c_bo := card_le_card inter_subset_right
      omega
    have hcap_b0_sub : ctx.A s3 ∩ ctx.A s4 ∩ ctx.bstarNoS0 ⊆ ctx.A ctx.c_bo ∩ ctx.bstarNoS0 := fun v hv => by
      have hv34 := (mem_inter.mp hv).1; have hvb0 := (mem_inter.mp hv).2
      have hvcU : v ∈ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := hcov (mem_union_left _ (mem_inter.mp hv34).1)
      refine mem_inter.mpr ⟨(mem_union.mp hvcU).resolve_right fun hUc => ?_, hvb0⟩
      have hle1 := ctx.hneed_le1_of_b0_bother hvb0 (hbo_eq_U ▸ hUc)
      have hge2 : 2 ≤ ctx.need v := by
        rw [← opt.hS_card v]
        have hc := card_le_card (insert_subset (mem_filter.mp (mem_inter.mp hv34).1).2
          (singleton_subset_iff.mpr (mem_filter.mp (mem_inter.mp hv34).2).2))
        rw [card_pair hs34] at hc; exact hc
      omega
    have hcap_split := card_sdiff_add_card_inter (ctx.A s3 ∩ ctx.A s4) ctx.bstarNoS0
    change M34.card + (ctx.A s3 ∩ ctx.A s4 ∩ ctx.bstarNoS0).card = (ctx.A s3 ∩ ctx.A s4).card at hcap_split
    have hcap_le4 : (ctx.A s3 ∩ ctx.A s4).card ≤ 4 := by have := card_le_card hcap_b0_sub; omega
    have hu := card_union_add_card_inter (ctx.A s3) (ctx.A s4); change _ + _ = ctx.load s3 + ctx.load s4 at hu; omega
  -- Case load c_bo ≤ 2:
  by_cases hlc2 : ctx.load ctx.c_bo ≤ 2
  · have hcov : ctx.A s3 ∪ ctx.A s4 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun v hv => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      rcases mem_union.mp hv with hv3 | hv4
      · exact ctx.move1_E1_n7 opt hn7 hsc3 hv3 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩))
          (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv3).2) hnot.2) (by dsimp only [Lval]; omega)
      · exact ctx.move1_E1_n7 opt hn7 hsc4 hv4 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩))
          (ctx.hnot_forbid_of_small_n7 hc_sm (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv4).2) hnot.2) (by dsimp only [Lval]; omega)
    exact hkill_cover hcov ((card_le_card inter_subset_left).trans (by change ctx.load ctx.c_bo ≤ 2; omega))
  -- Case load c_bo = 3:
  by_cases hlc3 : ctx.load ctx.c_bo = 3
  · have hM_cov : M34 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun u hu => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      have hu3 := (mem_inter.mp (mem_sdiff.mp hu).1).1; have hu4 := (mem_inter.mp (mem_sdiff.mp hu).1).2
      have h2c : 2 ≤ (ctx.S u ∩ ctx.small).card := by
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hu3).2, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hu4).2, hs4_sm⟩)))
        rw [card_pair hs34] at hc; exact hc
      exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 hl3 hu3
        (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inl ⟨(mem_sdiff.mp hu).2, h2c⟩)
    have hM_Uc_le1 : (M34 ∩ ctx.U ctx.c_bo).card ≤ 1 :=
      (card_le_card fun v hv => mem_inter.mpr ⟨hM_sub (mem_inter.mp hv).1, hbo_eq_U ▸ (mem_inter.mp hv).2⟩).trans (ctx.hU_w3_inter_bother_le1 hw5)
    have hMc1 : 1 ≤ (M34 ∩ ctx.A ctx.c_bo).card := by
      have hsub : M34 \ ctx.U ctx.c_bo ⊆ M34 ∩ ctx.A ctx.c_bo := fun v hv =>
        mem_inter.mpr ⟨(mem_sdiff.mp hv).1, (mem_union.mp (hM_cov (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2⟩
      have hsp := card_sdiff_add_card_inter M34 (ctx.U ctx.c_bo)
      exact (by omega : 1 ≤ (M34 \ ctx.U ctx.c_bo).card).trans (card_le_card hsub)
    have hgap : ∀ s : Fin 6, (s = s3 ∨ s = s4) → ctx.smLowCnt ctx.c_bo + 1 ≤ ctx.smLowCnt s := fun s hs => by
      set Cs := ((ctx.A s \ ctx.bstarNoS0) \ M34) ∩ ctx.A ctx.c_bo
      have hdj_c : Disjoint (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1))
          ((M34 ∩ ctx.A ctx.c_bo) ∪ Cs) := disjoint_left.mpr fun x h1 h2 => by
        have hxc := (mem_filter.mp h1).2.1
        rcases mem_union.mp h2 with hM | hCs
        · have hnb0 := (mem_sdiff.mp (mem_inter.mp hM).1).2
          have h3 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).1).2
          have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).2).2
          have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
            have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_sm⟩)))
            rw [card_pair hs34] at hc; exact hc
          rcases (mem_filter.mp h1).2.2 with hb | hle; exact hnb0 hb; omega
        · have hxAs := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hCs).1).1).1
          have hnb0 := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hCs).1).1).2
          have h2c : 2 ≤ (ctx.S x ∩ ctx.small).card := by
            have hne : ctx.c_bo ≠ s := by rcases hs with rfl | rfl; exact hsc3.symm; exact hsc4.symm
            have hssm : s ∈ ctx.small := by rcases hs with rfl | rfl; exact hs3_sm; exact hs4_sm
            have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hxc, hc_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hxAs).2, hssm⟩)))
            rw [card_pair hne] at hc; exact hc
          rcases (mem_filter.mp h1).2.2 with hb | hle; exact hnb0 hb; omega
      have hdj_MC : Disjoint (M34 ∩ ctx.A ctx.c_bo) Cs := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
      have hsub_c : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) ∪
          ((M34 ∩ ctx.A ctx.c_bo) ∪ Cs) ⊆ ctx.A ctx.c_bo :=
        union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩) (union_subset inter_subset_right inter_subset_right)
      have hc_le := card_le_card hsub_c; rw [card_union_of_disjoint hdj_c, card_union_of_disjoint hdj_MC] at hc_le
      change ctx.smLowCnt ctx.c_bo + ((M34 ∩ ctx.A ctx.c_bo).card + Cs.card) ≤ ctx.load ctx.c_bo at hc_le
      have hs_ge : 3 - Cs.card ≤ ctx.smLowCnt s := by
        have hsub_s : (ctx.A s \ M34) \ Cs ⊆ Finset.univ.filter fun x : Fin 13 => s ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1) :=
          fun x hx => by
            have hxAs := (mem_sdiff.mp (mem_sdiff.mp hx).1).1; have hxnM := (mem_sdiff.mp (mem_sdiff.mp hx).1).2; have hxnC := (mem_sdiff.mp hx).2
            refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxAs).2, ?_⟩
            by_cases hb : x ∈ ctx.bstarNoS0
            · exact Or.inl hb
            · refine Or.inr ?_
              have hsub1 : ctx.S x ∩ ctx.small ⊆ {s} := fun c hc => by
                have hcS := (mem_inter.mp hc).1; have hcsm := (mem_inter.mp hc).2
                rw [hsm_eq] at hcsm; simp only [mem_insert, mem_singleton] at hcsm ⊢
                rcases hs with rfl | rfl <;> rcases hcsm with rfl | rfl | rfl | rfl
                · exact absurd (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxAs, hb⟩, hxnM⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩) hxnC
                · rfl
                · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxAs, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩, hb⟩) hxnM
                · exact absurd (h35 (mem_inter.mpr ⟨hxAs, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hb
                · exact absurd (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxAs, hb⟩, hxnM⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩) hxnC
                · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hcS⟩, hxAs⟩, hb⟩) hxnM
                · rfl
                · exact absurd (h45 (mem_inter.mpr ⟨hxAs, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hb
              exact (card_le_card hsub1).trans (by rw [card_singleton])
        have h1 := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s from by rcases hs with rfl | rfl; exact sdiff_subset.trans inter_subset_left; exact sdiff_subset.trans inter_subset_right)
        have h2 := card_sdiff_add_card_eq_card (show Cs ⊆ ctx.A s \ M34 from fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩)
        have h3 : ((ctx.A s \ M34) \ Cs).card ≤ ctx.smLowCnt s := card_le_card hsub_s
        have hls : ctx.load s = 5 := by rcases hs with rfl | rfl; exact hl3; exact hl4
        change _ + _ = ctx.load s at h1; omega
      omega
    have hcov : ctx.A s3 ∪ ctx.A s4 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun v hv => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      rcases mem_union.mp hv with hv3 | hv4
      · exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs3_w3 hl3 hv3 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inr (hgap s3 (Or.inl rfl)))
      · exact ctx.move1_w3_to_cbo_Ew3_n7 opt hn7 hw66 hlc3 hs4_w3 hl4 hv4 (fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)) hnot.2 (Or.inr (hgap s4 (Or.inr rfl)))
    have hcb2 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 2 := by
      have hdj : Disjoint (M34 ∩ ctx.A ctx.c_bo) (ctx.A ctx.c_bo ∩ ctx.bstarNoS0) :=
        disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).1).2 (mem_inter.mp h2).2
      have hc := card_le_card (union_subset (inter_subset_right : M34 ∩ ctx.A ctx.c_bo ⊆ ctx.A ctx.c_bo)
        (inter_subset_left : ctx.A ctx.c_bo ∩ ctx.bstarNoS0 ⊆ ctx.A ctx.c_bo))
      rw [card_union_of_disjoint hdj] at hc; change _ + _ ≤ ctx.load ctx.c_bo at hc; omega
    exact hkill_cover hcov hcb2
  -- =========================================================================
  -- Case load c_bo = 4: load b1 = 0, load b0 + k_bo = 1!
  -- =========================================================================
  have hlc4 : ctx.load ctx.c_bo = 4 := by omega
  have hlb1_0 : ctx.load b1 = 0 := by
    have hanti := ctx.hord_load_anti (show (0 : Fin 6) ≤ 1 by decide) (by rw [hw0, hw1])
    change ctx.load b1 ≤ ctx.load b0 at hanti; omega
  have hsum_rem : ctx.load b0 + ctx.k_bo = 1 := by omega
  -- Every v ∈ (A s3 ∪ A s4 ∪ A c_bo) \ b0 lies in U b1 (by move1_E1_n7 since load b1 = 0, Lval b1 = 6)!
  have hsub_Ub1 : ∀ c : Fin 6, (c = s3 ∨ c = s4 ∨ c = ctx.c_bo) → ctx.A c \ ctx.bstarNoS0 ⊆ ctx.U b1 := fun c hc v hv => by
    by_contra hnot
    have hvA := (mem_sdiff.mp hv).1; have hvnb0 := (mem_sdiff.mp hv).2
    have hnot_b1 : b1 ∉ ctx.S v := fun h => by
      have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
    have hnotF := ctx.hnot_forbid_of_big_w6_n7 hw1 hvnb0 (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hvA).2) hnot
    have hne : c ≠ b1 := by rcases hc with rfl | rfl | rfl; exact ctx.ord.injective.ne (by decide); exact ctx.ord.injective.ne (by decide); rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
    have hgap : ctx.Lval b1 + 2 ≤ ctx.Lval c := by dsimp only [Lval]; rcases hc with rfl | rfl | rfl <;> omega
    exact ctx.move1_E1_n7 opt hn7 hne hvA hnot_b1 hnotF hgap
  -- d3 s0 = 1 is IMMEDIATELY impossible: s0 ∉ U b1 => s0 ∉ A s3, A s4, A c_bo, A b1 => S s0 ⊆ {b0, s5} (3 ≤ 2)!
  have hd3s0_ne1 : ctx.d3 ctx.s0 ≠ 1 := fun h1 => by
    have hs0_notU : ∀ c : Fin 6, ctx.s0 ∉ ctx.U c := fun c h => by
      have h2 := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at h2
      have hpos : 1 ≤ ctx.uCnt ctx.s0 := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
    have hs0_nb0 : ctx.s0 ∉ ctx.bstarNoS0 := fun h => (mem_erase.mp h).1 rfl
    have hnd3 : ctx.need ctx.s0 = 3 := by
      have hnot_bo : ctx.s0 ∉ ctx.bother := fun h => hs0_notU ctx.c_bo ((ctx.hbo_eq_U hw66).symm ▸ h)
      dsimp only [need, d2, base]; simp [ctx.hs0_mem, hnot_bo, h1]
    have hsub2 : ctx.S ctx.s0 ⊆ {b0, s5} := fun c hc => by
      have hmA : ctx.s0 ∈ ctx.A c := mem_filter.mpr ⟨mem_univ _, hc⟩
      rcases ctx.hsmall_or_big c with hsm | hbg
      · rw [hsm_eq] at hsm; simp only [mem_insert, mem_singleton] at hsm
        rcases hsm with rfl | rfl | rfl | rfl
        · exact absurd (hsub_Ub1 ctx.c_bo (Or.inr (Or.inr rfl)) (mem_sdiff.mpr ⟨hmA, hs0_nb0⟩)) (hs0_notU b1)
        · exact absurd (hsub_Ub1 s3 (Or.inl rfl) (mem_sdiff.mpr ⟨hmA, hs0_nb0⟩)) (hs0_notU b1)
        · exact absurd (hsub_Ub1 s4 (Or.inr (Or.inl rfl)) (mem_sdiff.mpr ⟨hmA, hs0_nb0⟩)) (hs0_notU b1)
        · simp
      · rw [hbg_eq] at hbg; simp only [mem_insert, mem_singleton] at hbg
        rcases hbg with rfl | rfl
        · simp
        · have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨ctx.s0, hmA⟩; omega
    have hc := (card_le_card hsub2).trans card_le_two; rw [opt.hS_card ctx.s0] at hc; omega
  have hd3s0_ge2 : 2 ≤ ctx.d3 ctx.s0 := by
    have hge1 : 1 ≤ ctx.d3 ctx.s0 := by rw [ctx.hd3_eq_uCnt ctx.s0, if_pos ctx.hs0_mem]; omega
    omega
  -- So ∀ v ∈ b0, need v ≤ 2 => b0_w3_sum + |A c_bo ∩ b0| ≤ 6!
  have hb0_nd_le2 : ∀ v ∈ ctx.bstarNoS0, ctx.need v ≤ 2 := fun v hv => by
    have hmax := ctx.hs0_max v (mem_erase.mp hv).2
    have hnd : ctx.need v = ctx.d2 v - 5 := by dsimp only [need, base]; rw [if_pos ⟨(mem_erase.mp hv).2, (mem_erase.mp hv).1⟩]
    have hs0_le7 : ctx.d2 ctx.s0 ≤ 7 := by dsimp only [d2]; rw [if_pos ctx.hs0_mem]; split_ifs <;> omega
    change ctx.d2 v - 5 ≤ ctx.d2 ctx.s0 - 5 at hmax; omega
  have hb0_add_le6 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card +
      (ctx.A s5 ∩ ctx.bstarNoS0).card + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 6 := by
    have hf : ∀ c : Fin 6, (ctx.A c ∩ ctx.bstarNoS0).card = ∑ v ∈ ctx.bstarNoS0, if c ∈ ctx.S v then 1 else 0 := fun c => by
      rw [← card_filter]; congr 1; ext v; simp [A, mem_filter, mem_inter, and_comm]
    have h1 : (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card =
        ∑ v ∈ ctx.bstarNoS0, (ctx.S v ∩ ctx.small).card := by
      rw [hf s3, hf s4, hf s5, hf ctx.c_bo, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have : (ctx.S v ∩ ctx.small).card = ∑ c ∈ ctx.small, if c ∈ ctx.S v then 1 else 0 := by
        rw [← card_filter]; congr 1; ext c; simp [mem_filter, mem_inter, and_comm]
      rw [this, hsm_eq, sum_insert (by rw [← hord2_eq]; simp [s3, s4, s5, ctx.ord.injective.eq_iff]),
          sum_insert (by simp [hs34, hs35]), sum_pair hs45]; ring
    rw [h1]
    have hb0_3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
    calc ∑ v ∈ ctx.bstarNoS0, (ctx.S v ∩ ctx.small).card
        ≤ ∑ v ∈ ctx.bstarNoS0, 2 := sum_le_sum fun v hv => (card_le_card inter_subset_left).trans (by rw [opt.hS_card v]; exact hb0_nd_le2 v hv)
      _ = 6 := by rw [sum_const, smul_eq_mul, hb0_3]
  -- Define C3, C4, Q5 (all subsets of D1 ∩ A c_bo ⊆ U b1!)
  set C3 := ((ctx.A s3 \ ctx.bstarNoS0) \ M34) ∩ ctx.A ctx.c_bo
  set C4 := ((ctx.A s4 \ ctx.bstarNoS0) \ M34) ∩ ctx.A ctx.c_bo
  set Q5 := (ctx.A s5 \ ctx.bstarNoS0) ∩ ctx.A ctx.c_bo
  have hD1_eq := ctx.hD1_w3_eq_idx4 hn7 hw66 h35 h45
  change D1.card + 2 * M34.card + (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
    ctx.load s3 + ctx.load s4 + ctx.load s5 at hD1_eq
  -- Partition D1 ∩ A c_bo = C3 ∪ C4 ∪ Q5 (pairwise disjoint!)
  have hdj_34 : Disjoint C3 C4 := disjoint_left.mpr fun x h3 h4 =>
    (mem_sdiff.mp (mem_inter.mp h3).1).2 (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).1,
      (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h4).1).1).1⟩, (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).2⟩)
  have hdj_35 : Disjoint C3 Q5 := disjoint_left.mpr fun x h3 h5 =>
    (mem_sdiff.mp (mem_inter.mp h5).1).2 (h35 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).1, (mem_sdiff.mp (mem_inter.mp h5).1).1⟩))
  have hdj_45 : Disjoint C4 Q5 := disjoint_left.mpr fun x h4 h5 =>
    (mem_sdiff.mp (mem_inter.mp h5).1).2 (h45 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h4).1).1).1, (mem_sdiff.mp (mem_inter.mp h5).1).1⟩))
  have hD1c_eq : D1 ∩ ctx.A ctx.c_bo = C3 ∪ C4 ∪ Q5 := by
    ext x; simp only [D1, C3, C4, Q5, M34, A, mem_inter, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hnb0, hw1⟩, hxc⟩
      obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (ctx.S x ∩ ctx.w3).card)
      have hsS := (mem_inter.mp hs).1; have hsw := (mem_inter.mp hs).2; rw [hw3_eq] at hsw
      simp only [mem_insert, mem_singleton] at hsw
      rcases hsw with rfl | rfl | rfl
      · left; left; refine ⟨⟨⟨hsS, hnb0⟩, fun ⟨⟨_, h4⟩, _⟩ => ?_⟩, hxc⟩
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hsS, hs3_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_w3⟩)))
        rw [card_pair hs34] at hc; omega
      · left; right; refine ⟨⟨⟨hsS, hnb0⟩, fun ⟨⟨h3, _⟩, _⟩ => ?_⟩, hxc⟩
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hsS, hs4_w3⟩)))
        rw [card_pair hs34] at hc; omega
      · right; exact ⟨⟨hsS, hnb0⟩, hxc⟩
    · rintro ((⟨⟨⟨h3, hnb0⟩, hnm⟩, hxc⟩ | ⟨⟨⟨h4, hnb0⟩, hnm⟩, hxc⟩) | ⟨⟨h5, hnb0⟩, hxc⟩)
      · refine ⟨⟨hnb0, ?_⟩, hxc⟩
        have hsub : ctx.S x ∩ ctx.w3 ⊆ {s3} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2; rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl; rfl; exact absurd ⟨⟨h3, hcS⟩, hnb0⟩ hnm
          exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, h3⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hnb0
        have hge : 1 ≤ (ctx.S x ∩ ctx.w3).card := card_pos.mpr ⟨s3, mem_inter.mpr ⟨h3, hs3_w3⟩⟩
        have hle : (ctx.S x ∩ ctx.w3).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · refine ⟨⟨hnb0, ?_⟩, hxc⟩
        have hsub : ctx.S x ∩ ctx.w3 ⊆ {s4} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2; rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl; exact absurd ⟨⟨hcS, h4⟩, hnb0⟩ hnm; rfl
          exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, h4⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hnb0
        have hge : 1 ≤ (ctx.S x ∩ ctx.w3).card := card_pos.mpr ⟨s4, mem_inter.mpr ⟨h4, hs4_w3⟩⟩
        have hle : (ctx.S x ∩ ctx.w3).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · refine ⟨⟨hnb0, ?_⟩, hxc⟩
        have hsub : ctx.S x ∩ ctx.w3 ⊆ {s5} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2; rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hcS⟩, mem_filter.mpr ⟨mem_univ x, h5⟩⟩)) hnb0
          · exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hcS⟩, mem_filter.mpr ⟨mem_univ x, h5⟩⟩)) hnb0
          · rfl
        have hge : 1 ≤ (ctx.S x ∩ ctx.w3).card := card_pos.mpr ⟨s5, mem_inter.mpr ⟨h5, hs5_w3⟩⟩
        have hle : (ctx.S x ∩ ctx.w3).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton]); omega
  have hD1c_card : (D1 ∩ ctx.A ctx.c_bo).card = C3.card + C4.card + Q5.card := by
    rw [hD1c_eq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_35, hdj_45⟩), card_union_of_disjoint hdj_34]
  -- D1 \ A c_bo bound: every u ∈ D1 \ A c_bo is in A b0 ∪ (bother ∩ d3 ≤ 2) ∪ {s0}!
  have hD1_sdiff_le : (D1 \ ctx.A ctx.c_bo).card ≤ ctx.load b0 + (D1 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card + 1 := by
    have hsub : D1 \ ctx.A ctx.c_bo ⊆ ctx.A b0 ∪ (D1 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)) ∪ {ctx.s0} := fun u hu => by
      have huD := (mem_sdiff.mp hu).1; have hunc := (mem_sdiff.mp hu).2
      have hunb0 := (mem_filter.mp huD).2.1; have hw1 := (mem_filter.mp huD).2.2
      obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (ctx.S u ∩ ctx.w3).card)
      have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_inter.mp hs).1
      by_cases hus0 : u = ctx.s0
      · exact mem_union_right _ (mem_singleton.mpr hus0)
      · by_cases hubo : u ∈ ctx.bother
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨huD, mem_filter.mpr ⟨hubo, ctx.hd3_le2_of_need_pos hnd_pos⟩⟩))
        · have heven := (ctx.hneed_parity_not_bother hubo).2 hus0
          have hw3_eq' := ctx.hw3_eq_small_erase_w66 hw66
          have hsm1 : (ctx.S u ∩ ctx.small).card = 1 := by
            have heq : ctx.S u ∩ ctx.small = ctx.S u ∩ ctx.w3 := by
              ext c; simp only [mem_inter, hw3_eq', mem_erase]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun e => hunc (mem_filter.mpr ⟨mem_univ u, e ▸ h1⟩), h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
            rw [heq]; exact hw1
          have hbg_pos : 1 ≤ (ctx.S u ∩ ctx.big).card := by
            have htot : (ctx.S u ∩ ctx.small).card + (ctx.S u ∩ ctx.big).card = ctx.need u := by
              rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
              have heq : (ctx.S u ∩ ctx.small) ∪ (ctx.S u ∩ ctx.big) = ctx.S u := by
                ext x; simp only [mem_union, mem_inter]
                exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1, fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
              rw [heq, opt.hS_card u]
            omega
          obtain ⟨b, hb⟩ := card_pos.mp hbg_pos
          have hbS := (mem_inter.mp hb).1; have hbb := (mem_inter.mp hb).2; rw [hbg_eq] at hbb
          rcases mem_insert.mp hbb with rfl | hb1
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hbS⟩))
          · rw [mem_singleton.mp hb1] at hbS
            have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hbS⟩⟩; omega
    have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add (card_union_le _ _) (le_of_eq (card_singleton _))))
    exact hc
  -- Disjointness inside A c_bo: (M34 ∩ A c_bo), (D1 ∩ A c_bo), (A c_bo ∩ b0) are pairwise disjoint!
  have hAc_sum_le4 : (M34 ∩ ctx.A ctx.c_bo).card + (C3.card + C4.card + Q5.card) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 4 := by
    have h1 : Disjoint (M34 ∩ ctx.A ctx.c_bo) (D1 ∩ ctx.A ctx.c_bo) := disjoint_left.mpr fun x hM hD => by
      have hw1 := (mem_filter.mp (mem_inter.mp hD).1).2.2
      have h3 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).1).2
      have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).2).2
      have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_w3⟩)))
      rw [card_pair hs34] at hc; omega
    have h2 : Disjoint ((M34 ∩ ctx.A ctx.c_bo) ∪ (D1 ∩ ctx.A ctx.c_bo)) (ctx.A ctx.c_bo ∩ ctx.bstarNoS0) :=
      disjoint_union_left.mpr ⟨disjoint_left.mpr fun x hM hb => (mem_sdiff.mp (mem_inter.mp hM).1).2 (mem_inter.mp hb).2,
        disjoint_left.mpr fun x hD hb => (mem_filter.mp (mem_inter.mp hD).1).2.1 (mem_inter.mp hb).2⟩
    have hc := card_le_card (union_subset (union_subset
      (inter_subset_right : M34 ∩ ctx.A ctx.c_bo ⊆ ctx.A ctx.c_bo)
      (inter_subset_right : D1 ∩ ctx.A ctx.c_bo ⊆ ctx.A ctx.c_bo))
      (inter_subset_left : ctx.A ctx.c_bo ∩ ctx.bstarNoS0 ⊆ ctx.A ctx.c_bo))
    rw [card_union_of_disjoint h2, card_union_of_disjoint h1, hD1c_card] at hc
    change _ + _ ≤ ctx.load ctx.c_bo at hc; omega
  have hD1_sp := card_sdiff_add_card_inter D1 (ctx.A ctx.c_bo)
  have hbo_D1_le : (D1 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card ≤ ctx.k_bo := card_le_card inter_subset_right
  -- Exact smLowCnt formulas:
  have hsm_s3 : ctx.smLowCnt s3 = 3 - C3.card := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) = (ctx.A s3 \ M34) \ C3 := by
      ext x; simp only [A, M34, C3, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
      constructor
      · rintro ⟨h3, hb | hle1⟩
        · exact ⟨⟨h3, fun h => h.2 hb⟩, fun h => h.1.1.2 hb⟩
        · refine ⟨⟨h3, fun ⟨⟨_, h4⟩, _⟩ => ?_⟩, fun ⟨_, hxc⟩ => ?_⟩
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_sm⟩)))
            rw [card_pair hs34] at hc; omega
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxc, hc_sm⟩)))
            rw [card_pair hsc3] at hc; omega
      · rintro ⟨⟨h3, hnm⟩, hnc⟩; refine ⟨h3, ?_⟩
        by_cases hb : x ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hsub : ctx.S x ∩ ctx.small ⊆ {s3} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcsm := (mem_inter.mp hc).2; rw [hsm_eq] at hcsm; simp only [mem_insert, mem_singleton] at hcsm ⊢
            rcases hcsm with rfl | rfl | rfl | rfl
            · exact absurd ⟨⟨⟨h3, hb⟩, hnm⟩, hcS⟩ hnc
            · rfl
            · exact absurd ⟨⟨h3, hcS⟩, hb⟩ hnm
            · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, h3⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hb
          exact (card_le_card hsub).trans (by rw [card_singleton])
    change (Finset.univ.filter _).card = _; rw [heq]
    have h1 := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s3 from sdiff_subset.trans inter_subset_left)
    have h2 := card_sdiff_add_card_eq_card (show C3 ⊆ ctx.A s3 \ M34 from fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩)
    change _ + _ = ctx.load s3 at h1; omega
  have hsm_s4 : ctx.smLowCnt s4 = 3 - C4.card := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s4 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) = (ctx.A s4 \ M34) \ C4 := by
      ext x; simp only [A, M34, C4, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
      constructor
      · rintro ⟨h4, hb | hle1⟩
        · exact ⟨⟨h4, fun h => h.2 hb⟩, fun h => h.1.1.2 hb⟩
        · refine ⟨⟨h4, fun ⟨⟨h3, _⟩, _⟩ => ?_⟩, fun ⟨_, hxc⟩ => ?_⟩
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_sm⟩)))
            rw [card_pair hs34] at hc; omega
          · have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h4, hs4_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxc, hc_sm⟩)))
            rw [card_pair hsc4] at hc; omega
      · rintro ⟨⟨h4, hnm⟩, hnc⟩; refine ⟨h4, ?_⟩
        by_cases hb : x ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hsub : ctx.S x ∩ ctx.small ⊆ {s4} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcsm := (mem_inter.mp hc).2; rw [hsm_eq] at hcsm; simp only [mem_insert, mem_singleton] at hcsm ⊢
            rcases hcsm with rfl | rfl | rfl | rfl
            · exact absurd ⟨⟨⟨h4, hb⟩, hnm⟩, hcS⟩ hnc
            · exact absurd ⟨⟨hcS, h4⟩, hb⟩ hnm
            · rfl
            · exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, h4⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hb
          exact (card_le_card hsub).trans (by rw [card_singleton])
    change (Finset.univ.filter _).card = _; rw [heq]
    have h1 := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s4 from sdiff_subset.trans inter_subset_right)
    have h2 := card_sdiff_add_card_eq_card (show C4 ⊆ ctx.A s4 \ M34 from fun x hx => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩)
    change _ + _ = ctx.load s4 at h1; omega
  have hsm_s5 : ctx.smLowCnt s5 = 4 - Q5.card := by
    have heq : (Finset.univ.filter fun x : Fin 13 => s5 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) = ctx.A s5 \ Q5 := by
      ext x; simp only [A, Q5, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
      constructor
      · rintro ⟨h5, hb | hle1⟩
        · exact ⟨h5, fun h => h.1.2 hb⟩
        · refine ⟨h5, fun ⟨_, hxc⟩ => ?_⟩
          have hs5_sm : s5 ∈ ctx.small := by rw [ctx.hsmall_iff]; omega
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h5, hs5_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxc, hc_sm⟩)))
          rw [card_pair hsc5] at hc; omega
      · rintro ⟨h5, hnc⟩; refine ⟨h5, ?_⟩
        by_cases hb : x ∈ ctx.bstarNoS0
        · exact Or.inl hb
        · refine Or.inr ?_
          have hsub : ctx.S x ∩ ctx.small ⊆ {s5} := fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcsm := (mem_inter.mp hc).2; rw [hsm_eq] at hcsm; simp only [mem_insert, mem_singleton] at hcsm ⊢
            rcases hcsm with rfl | rfl | rfl | rfl
            · exact absurd ⟨⟨h5, hb⟩, hcS⟩ hnc
            · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hcS⟩, mem_filter.mpr ⟨mem_univ x, h5⟩⟩)) hb
            · exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hcS⟩, mem_filter.mpr ⟨mem_univ x, h5⟩⟩)) hb
            · rfl
          exact (card_le_card hsub).trans (by rw [card_singleton])
    change (Finset.univ.filter _).card = _; rw [heq]
    have h1 := card_sdiff_add_card_eq_card (show Q5 ⊆ ctx.A s5 from inter_subset_left.trans sdiff_subset)
    change _ + _ = ctx.load s5 at h1; omega
  have hsm_c_le : ctx.smLowCnt ctx.c_bo + (M34 ∩ ctx.A ctx.c_bo).card + (C3.card + C4.card + Q5.card) ≤ 4 := by
    have hdj : Disjoint (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1))
        ((M34 ∩ ctx.A ctx.c_bo) ∪ (D1 ∩ ctx.A ctx.c_bo)) := disjoint_left.mpr fun x h1 h2 => by
      have hxc := (mem_filter.mp h1).2.1
      rcases mem_union.mp h2 with hM | hD
      · have hnb0 := (mem_sdiff.mp (mem_inter.mp hM).1).2
        have h3 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).1).2
        have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).2).2
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_sm⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_sm⟩)))
        rw [card_pair hs34] at hc; rcases (mem_filter.mp h1).2.2 with hb | hle; exact hnb0 hb; omega
      · have hnb0 := (mem_filter.mp (mem_inter.mp hD).1).2.1
        obtain ⟨s, hs⟩ := card_pos.mp (by have := (mem_filter.mp (mem_inter.mp hD).1).2.2; omega : 0 < (ctx.S x ∩ ctx.w3).card)
        have hws : ctx.w s = 3 := (mem_filter.mp (mem_inter.mp hs).2).2
        have hne : ctx.c_bo ≠ s := fun e => by rw [← e] at hws; omega
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hxc, hc_sm⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hs).1, by rw [ctx.hsmall_iff]; omega⟩)))
        rw [card_pair hne] at hc; rcases (mem_filter.mp h1).2.2 with hb | hle; exact hnb0 hb; omega
    have hdj_MD : Disjoint (M34 ∩ ctx.A ctx.c_bo) (D1 ∩ ctx.A ctx.c_bo) := disjoint_left.mpr fun x hM hD => by
      have hw1 := (mem_filter.mp (mem_inter.mp hD).1).2.2
      have h3 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).1).2
      have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hM).1).1).2).2
      have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_w3⟩)))
      rw [card_pair hs34] at hc; omega
    have hsub_c : (Finset.univ.filter fun x : Fin 13 => ctx.c_bo ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)) ∪
        ((M34 ∩ ctx.A ctx.c_bo) ∪ (D1 ∩ ctx.A ctx.c_bo)) ⊆ ctx.A ctx.c_bo :=
      union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩) (union_subset inter_subset_right inter_subset_right)
    have hc := card_le_card hsub_c
    rw [card_union_of_disjoint hdj, card_union_of_disjoint hdj_MD, hD1c_card] at hc
    change ctx.smLowCnt ctx.c_bo + _ ≤ ctx.load ctx.c_bo at hc; omega
  -- Helper: any u ∈ D1 ∩ A c_bo lies in U b1; if u ∈ U sa ∩ U sb for distinct sa, sb ∈ w3, False by hneed0_of_three_U!
  have hno_2U_in_D1c : ∀ {sa sb : Fin 6}, sa ∈ ctx.w3 → sb ∈ ctx.w3 → sa ≠ sb →
      ∀ u ∈ D1 ∩ ctx.A ctx.c_bo, u ∈ ctx.U sa → u ∈ ctx.U sb → False := fun {sa sb} hsa hsb hne u hu hua hub => by
    have hunb0 := (mem_filter.mp (mem_inter.mp hu).1).2.1
    have huc := (mem_inter.mp hu).2
    have huUb1 : u ∈ ctx.U b1 := hsub_Ub1 ctx.c_bo (Or.inr (Or.inr rfl)) (mem_sdiff.mpr ⟨huc, hunb0⟩)
    have hsa_ne : sa ≠ b1 := fun e => by have h1 : ctx.w sa = 3 := (mem_filter.mp hsa).2; rw [e] at h1; omega
    have hsb_ne : sb ≠ b1 := fun e => by have h1 : ctx.w sb = 3 := (mem_filter.mp hsb).2; rw [e] at h1; omega
    have hnd0 := ctx.hneed0_of_three_U hunb0 hne hsa_ne hsb_ne hua hub huUb1
    have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp huc).2; omega
  -- Helper: swap_w3_cbo_E7_n7 wrapper for s ∈ w3 with smLowCnt c_bo + 1 ≤ smLowCnt s and free v ∈ (A s \ M34) \ (A c_bo ∪ U c_bo)!
  have hD1c_sub_Us : ∀ s : Fin 6, s ∈ ctx.w3 → ctx.smLowCnt ctx.c_bo + 1 ≤ ctx.smLowCnt s →
      (∃ v ∈ ctx.A s \ M34, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo) →
      (D1 ∩ ctx.A ctx.c_bo) \ ctx.A s ⊆ ctx.U s := fun s hs hgap ⟨v, hvM, hvnc, hvnUc⟩ u hu => by
    have hvAs := (mem_sdiff.mp hvM).1; have hvnM := (mem_sdiff.mp hvM).2
    have huD := (mem_inter.mp (mem_sdiff.mp hu).1).1; have huc := (mem_inter.mp (mem_sdiff.mp hu).1).2
    have huns := (mem_sdiff.mp hu).2
    have hv_w3 : v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.w3).card ≤ 1 := by
      by_cases hb : v ∈ ctx.bstarNoS0
      · exact Or.inl hb
      · refine Or.inr ?_
        have hsub : ctx.S v ∩ ctx.w3 ⊆ {s} := fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2
          rw [hw3_eq] at hcw hs; simp only [mem_insert, mem_singleton] at hcw hs ⊢
          rcases hs with rfl | rfl | rfl <;> rcases hcw with rfl | rfl | rfl
          · rfl
          · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvAs, mem_filter.mpr ⟨mem_univ v, hcS⟩⟩, hb⟩) hvnM
          · exact absurd (h35 (mem_inter.mpr ⟨hvAs, mem_filter.mpr ⟨mem_univ v, hcS⟩⟩)) hb
          · exact absurd (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hcS⟩, hvAs⟩, hb⟩) hvnM
          · rfl
          · exact absurd (h45 (mem_inter.mpr ⟨hvAs, mem_filter.mpr ⟨mem_univ v, hcS⟩⟩)) hb
          · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hcS⟩, hvAs⟩)) hb
          · exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hcS⟩, hvAs⟩)) hb
          · rfl
        exact (card_le_card hsub).trans (by rw [card_singleton])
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
    by_contra hnotU
    exact ctx.swap_w3_cbo_E7_n7 opt hn7 hw66 hs hvAs (fun h => hvnc (mem_filter.mpr ⟨mem_univ _, h⟩)) hvnUc
      hv_sm hv_w3 huc (fun h => huns (mem_filter.mpr ⟨mem_univ _, h⟩)) hnotU
      (mem_filter.mp huD).2.1 (mem_filter.mp huD).2.2 hgap
  -- Helper: free vertex existence when |A s \ M34| - |A c_bo ∩ (A s \ M34)| > k_bo
  have hfree_s5 : Q5.card + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card + ctx.k_bo < 4 →
      ∃ v ∈ ctx.A s5 \ M34, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := fun hlt => by
    have hdj : Disjoint (ctx.A s5) M34 := disjoint_left.mpr fun v h5 hM => (mem_sdiff.mp hM).2 (h35 (mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hM).1).1, h5⟩))
    have hpos : 0 < ((ctx.A s5 \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).card := by
      have h1 := card_sdiff_add_card_inter (ctx.A s5) (ctx.A ctx.c_bo); change _ + _ = ctx.load s5 at h1
      have hsub : ctx.A s5 ∩ ctx.A ctx.c_bo ⊆ Q5 ∪ (ctx.A ctx.c_bo ∩ ctx.bstarNoS0) := fun v hv => by
        by_cases hb : v ∈ ctx.bstarNoS0
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, hb⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).1, hb⟩, (mem_inter.mp hv).2⟩)
      have h1b := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := card_sdiff_add_card_inter (ctx.A s5 \ ctx.A ctx.c_bo) (ctx.U ctx.c_bo)
      have h2b : ((ctx.A s5 \ ctx.A ctx.c_bo) ∩ ctx.U ctx.c_bo).card ≤ ctx.k_bo :=
        card_le_card fun x hx => mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hx).2,
          ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).2)⟩
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    exact ⟨v, (sdiff_eq_left.mpr hdj).symm ▸ (mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
  -- Helper: if C3 ∪ C4 ⊆ U s5, then C3.card + C4.card ≤ 1 (since M34 ⊆ U s5 has size 2, disjoint from C3 ∪ C4)!
  have hC34_le1_of_sub_U5 : C3 ∪ C4 ⊆ ctx.U s5 → C3.card + C4.card ≤ 1 := fun hsub => by
    have hdj : Disjoint M34 (C3 ∪ C4) := disjoint_union_right.mpr
      ⟨disjoint_left.mpr fun x hM h3 => (mem_sdiff.mp (mem_inter.mp h3).1).2 hM,
       disjoint_left.mpr fun x hM h4 => (mem_sdiff.mp (mem_inter.mp h4).1).2 hM⟩
    have hc := card_le_card (union_subset hM_sub hsub)
    rw [card_union_of_disjoint hdj, card_union_of_disjoint hdj_34] at hc
    change _ + _ ≤ ctx.w s5 at hc; omega
  -- Now split on ∃ u ∈ M34 \ (A c_bo ∪ U c_bo)!
  by_cases hM_free : ((M34 \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).Nonempty
  · -- Subcase A: ∃ u ∈ M34 \ (A c_bo ∪ U c_bo) => swap_w3_cbo_E78_n7 forces Q5 ⊆ U s3 ∩ U s4 => Q5 = ∅!
    obtain ⟨u, hu⟩ := hM_free
    have huM := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
    have hunc := (mem_sdiff.mp (mem_sdiff.mp hu).1).2
    have hunUc := (mem_sdiff.mp hu).2
    have hu3 := (mem_inter.mp (mem_sdiff.mp huM).1).1; have hu4 := (mem_inter.mp (mem_sdiff.mp huM).1).2
    have hunb0 := (mem_sdiff.mp huM).2
    have huns5 : s5 ∉ ctx.S u := fun h5 => hunb0 (h35 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ _, h5⟩⟩))
    have hw3Low_s3 : ctx.w3LowCnt s3 = 3 := by
      have heq : (Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)) = ctx.A s3 \ M34 := by
        ext x; simp only [A, M34, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
        constructor
        · rintro ⟨h3, hb | hle1⟩; exact ⟨h3, fun h => h.2 hb⟩
          refine ⟨h3, fun ⟨⟨_, h4⟩, _⟩ => ?_⟩
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_w3⟩)))
          rw [card_pair hs34] at hc; omega
        · rintro ⟨h3, hnm⟩; refine ⟨h3, ?_⟩
          by_cases hb : x ∈ ctx.bstarNoS0; exact Or.inl hb
          refine Or.inr ((card_le_card (show ctx.S x ∩ ctx.w3 ⊆ {s3} from fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2; rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
            rcases hcw with rfl | rfl | rfl; rfl; exact absurd ⟨⟨h3, hcS⟩, hb⟩ hnm
            exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, h3⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hb)).trans (by rw [card_singleton]))
      change (Finset.univ.filter _).card = 3; rw [heq]
      have h1 := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s3 from sdiff_subset.trans inter_subset_left); change _ + _ = ctx.load s3 at h1; omega
    have hw3Low_s4 : ctx.w3LowCnt s4 = 3 := by
      have heq : (Finset.univ.filter fun x : Fin 13 => s4 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)) = ctx.A s4 \ M34 := by
        ext x; simp only [A, M34, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
        constructor
        · rintro ⟨h4, hb | hle1⟩; exact ⟨h4, fun h => h.2 hb⟩
          refine ⟨h4, fun ⟨⟨h3, _⟩, _⟩ => ?_⟩
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_w3⟩)))
          rw [card_pair hs34] at hc; omega
        · rintro ⟨h4, hnm⟩; refine ⟨h4, ?_⟩
          by_cases hb : x ∈ ctx.bstarNoS0; exact Or.inl hb
          refine Or.inr ((card_le_card (show ctx.S x ∩ ctx.w3 ⊆ {s4} from fun c hc => by
            have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2; rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
            rcases hcw with rfl | rfl | rfl; exact absurd ⟨⟨hcS, h4⟩, hb⟩ hnm; rfl
            exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, h4⟩, mem_filter.mpr ⟨mem_univ x, hcS⟩⟩)) hb)).trans (by rw [card_singleton]))
      change (Finset.univ.filter _).card = 3; rw [heq]
      have h1 := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s4 from sdiff_subset.trans inter_subset_right); change _ + _ = ctx.load s4 at h1; omega
    have hw3Low_s5 : ctx.w3LowCnt s5 = 4 := by
      have heq : (Finset.univ.filter fun x : Fin 13 => s5 ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)) = ctx.A s5 := by
        ext x; simp only [A, mem_filter, mem_univ, true_and, and_iff_left_iff_imp]; intro h5
        by_cases hb : x ∈ ctx.bstarNoS0; exact Or.inl hb
        refine Or.inr ((card_le_card (show ctx.S x ∩ ctx.w3 ⊆ {s5} from fun c hc => by
          have hcS := (mem_inter.mp hc).1; have hcw := (mem_inter.mp hc).2; rw [hw3_eq] at hcw; simp only [mem_insert, mem_singleton] at hcw ⊢
          rcases hcw with rfl | rfl | rfl
          · exact absurd (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hcS⟩, mem_filter.mpr ⟨mem_univ x, h5⟩⟩)) hb
          · exact absurd (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x, hcS⟩, mem_filter.mpr ⟨mem_univ x, h5⟩⟩)) hb
          · rfl)).trans (by rw [card_singleton]))
      change (Finset.univ.filter _).card = 4; rw [heq]; exact hl5
    have hQ5_0 : Q5.card = 0 := by
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
      have hw5 := (mem_sdiff.mp (mem_inter.mp hw).1).1; have hwnb0 := (mem_sdiff.mp (mem_inter.mp hw).1).2
      have hwc := (mem_inter.mp hw).2
      have hwn3 : s3 ∉ ctx.S w := fun h3 => hwnb0 (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h3⟩, hw5⟩))
      have hwn4 : s4 ∉ ctx.S w := fun h4 => hwnb0 (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h4⟩, hw5⟩))
      have hwU3 : w ∈ ctx.U s3 := by
        by_contra hnot
        have hM_eq : (Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ s4 ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0) = M34 := by
          ext x; simp [M34, A, mem_filter, mem_sdiff, mem_inter, and_assoc]
        have h35_emp : (Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ s5 ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x hx => (mem_filter.mp hx).2.2.2 (h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2.1⟩⟩))
        exact ctx.swap_w3_cbo_E78_n7 opt hn7 hw66 hs3_w3 hs4_w3 hs5_w3 hs34 hs35 hs45 hunb0
          (mem_filter.mp hu3).2 (mem_filter.mp hu4).2 (fun h => hunc (mem_filter.mpr ⟨mem_univ _, h⟩)) hunUc huns5
          hwnb0 (mem_filter.mp hwc).2 (mem_filter.mp hw5).2 hwn3 hwn4 hnot (Or.inr ⟨by omega, by rw [hM_eq]; omega, h35_emp⟩)
      have hwU4 : w ∈ ctx.U s4 := by
        by_contra hnot
        have hM_eq : (Finset.univ.filter fun x : Fin 13 => s4 ∈ ctx.S x ∧ s3 ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0) = M34 := by
          ext x; simp [M34, A, mem_filter, mem_sdiff, mem_inter, and_assoc, and_left_comm]
        have h45_emp : (Finset.univ.filter fun x : Fin 13 => s4 ∈ ctx.S x ∧ s5 ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x hx => (mem_filter.mp hx).2.2.2 (h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2.1⟩⟩))
        exact ctx.swap_w3_cbo_E78_n7 opt hn7 hw66 hs4_w3 hs3_w3 hs5_w3 hs34.symm hs45 hs35 hunb0
          (mem_filter.mp hu4).2 (mem_filter.mp hu3).2 (fun h => hunc (mem_filter.mpr ⟨mem_univ _, h⟩)) hunUc huns5
          hwnb0 (mem_filter.mp hwc).2 (mem_filter.mp hw5).2 hwn4 hwn3 hnot (Or.inr ⟨by omega, by rw [hM_eq]; omega, h45_emp⟩)
      exact hno_2U_in_D1c hs3_w3 hs4_w3 hs34 w (hD1c_eq.symm ▸ mem_union_right _ hw) hwU3 hwU4
    -- Now Q5 = ∅, smLowCnt s5 = 4! Since (C3 + C4) ≥ 2 (else D1 ≤ 1 + 2 = 3 => b0_w3_sum ≥ 7 > 6!), smLowCnt c_bo ≤ 2 < 4!
    have hC34_ge2 : 2 ≤ C3.card + C4.card := by omega
    have hcb_le1 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 1 := by omega
    have hsub_U5 := hD1c_sub_Us s5 hs5_w3 (by omega) (hfree_s5 (by omega))
    have hC34_sub : C3 ∪ C4 ⊆ ctx.U s5 := fun x hx =>
      hsub_U5 (mem_sdiff.mpr ⟨hD1c_eq.symm ▸ mem_union_left _ hx, fun h5 => by
        rcases mem_union.mp hx with h3 | h4
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).2 (h35 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).1, h5⟩))
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h4).1).1).2 (h45 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h4).1).1).1, h5⟩))⟩)
    have hle1 := hC34_le1_of_sub_U5 hC34_sub; omega
  · -- Subcase B: M34 ⊆ A c_bo ∪ U c_bo!
    rw [not_nonempty_iff_eq_empty] at hM_free
    have hM_cov : M34 ⊆ ctx.A ctx.c_bo ∪ ctx.U ctx.c_bo := fun u hu => by
      by_contra hnot; rw [mem_union, not_or] at hnot
      exact (eq_empty_iff_forall_notMem.mp hM_free u) (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu, hnot.1⟩, hnot.2⟩)
    -- Split: M34 ⊆ A c_bo (m_c = 2) vs |M34 ∩ U c_bo| = 1 (k_bo = 1, load b0 = 0, D1 ∩ bother = ∅)!
    by_cases hMc2 : (M34 ∩ ctx.A ctx.c_bo).card = 2
    · -- m_c = 2 => cb = 0, b0_w3_sum = 6, C3 + C4 + Q5 = 2, smLowCnt c_bo = 0!
      have hcb0 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 0 := by omega
      have hC345_2 : C3.card + C4.card + Q5.card = 2 := by omega
      have hsm_c0 : ctx.smLowCnt ctx.c_bo = 0 := by omega
      -- Free vertex helper for s3, s4 when C_s ≤ 1 (since |A s \ M34| = 3, A c_bo ∩ b0 = ∅, k_bo ≤ 1, 3 - 1 - 1 = 1 ≥ 1!)
      have hfree_34 : ∀ s : Fin 6, (s = s3 ∨ s = s4) →
          ((ctx.A s \ ctx.bstarNoS0) \ M34 ∩ ctx.A ctx.c_bo).card ≤ 1 →
          ∃ v ∈ ctx.A s \ M34, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := fun s hs hle1 => by
        have hpos : 0 < (((ctx.A s \ M34) \ ctx.A ctx.c_bo) \ ctx.U ctx.c_bo).card := by
          have h1 := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s from by rcases hs with rfl | rfl; exact sdiff_subset.trans inter_subset_left; exact sdiff_subset.trans inter_subset_right)
          have h2 := card_sdiff_add_card_inter (ctx.A s \ M34) (ctx.A ctx.c_bo)
          have h2b : ((ctx.A s \ M34) ∩ ctx.A ctx.c_bo).card ≤ ((ctx.A s \ ctx.bstarNoS0) \ M34 ∩ ctx.A ctx.c_bo).card :=
            card_le_card fun x hx => by
              have hxnb0 : x ∉ ctx.bstarNoS0 := fun hb => by
                have : 1 ≤ (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, hb⟩⟩; omega
              exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, hxnb0⟩, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩, (mem_inter.mp hx).2⟩
          have h3 := card_sdiff_add_card_inter ((ctx.A s \ M34) \ ctx.A ctx.c_bo) (ctx.U ctx.c_bo)
          have h3b : (((ctx.A s \ M34) \ ctx.A ctx.c_bo) ∩ ctx.U ctx.c_bo).card ≤ ctx.k_bo :=
            card_le_card fun x hx => mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hx).2,
              ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).1).1).1).2)⟩
          have hls : ctx.load s = 5 := by rcases hs with rfl | rfl; exact hl3; exact hl4
          change _ + _ = ctx.load s at h1; omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        exact ⟨v, (mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
      -- s5 ALWAYS has a free vertex (Q5.card ≤ 2, cb = 0, k_bo ≤ 1 => 2 + 0 + 1 < 4) and smLowCnt s5 ≥ 2 > 0!
      have hsub_U5 := hD1c_sub_Us s5 hs5_w3 (by omega) (hfree_s5 (by omega))
      have hC34_le1 : C3.card + C4.card ≤ 1 := hC34_le1_of_sub_U5 fun x hx =>
        hsub_U5 (mem_sdiff.mpr ⟨hD1c_eq.symm ▸ mem_union_left _ hx, fun h5 => by
          rcases mem_union.mp hx with h3 | h4
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).2 (h35 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).1, h5⟩))
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h4).1).1).2 (h45 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h4).1).1).1, h5⟩))⟩)
      -- So BOTH C3.card ≤ 1 AND C4.card ≤ 1 => BOTH s3 and s4 have free vertices and smLowCnt ≥ 2 > 0 => Q5 = ∅!
      have hsub_U3 := hD1c_sub_Us s3 hs3_w3 (by omega) (hfree_34 s3 (Or.inl rfl) (show C3.card ≤ 1 by omega))
      have hsub_U4 := hD1c_sub_Us s4 hs4_w3 (by omega) (hfree_34 s4 (Or.inr rfl) (show C4.card ≤ 1 by omega))
      have hQ5_0 : Q5.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => by
        have hw5 := (mem_sdiff.mp (mem_inter.mp hw).1).1; have hwnb0 := (mem_sdiff.mp (mem_inter.mp hw).1).2
        exact hno_2U_in_D1c hs3_w3 hs4_w3 hs34 w (hD1c_eq.symm ▸ mem_union_right _ hw)
          (hsub_U3 (mem_sdiff.mpr ⟨hD1c_eq.symm ▸ mem_union_right _ hw, fun h3 => hwnb0 (h35 (mem_inter.mpr ⟨h3, hw5⟩))⟩))
          (hsub_U4 (mem_sdiff.mpr ⟨hD1c_eq.symm ▸ mem_union_right _ hw, fun h4 => hwnb0 (h45 (mem_inter.mpr ⟨h4, hw5⟩))⟩)))
      omega
    · -- |M34 ∩ U c_bo| = 1 => k_bo = 1, load b0 = 0, D1 ∩ bother = ∅ => |D1 \ A c_bo| ≤ 1 => cb = 0, C3 + C4 + Q5 = 3, smLowCnt c_bo = 0!
      have hMUc_pos : 1 ≤ (M34 ∩ ctx.U ctx.c_bo).card := by
        have hsub : M34 \ ctx.A ctx.c_bo ⊆ M34 ∩ ctx.U ctx.c_bo := fun v hv =>
          mem_inter.mpr ⟨(mem_sdiff.mp hv).1, (mem_union.mp (hM_cov (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2⟩
        have hsp := card_sdiff_add_card_inter M34 (ctx.A ctx.c_bo)
        have hle := card_le_card hsub; omega
      have hMUc_in_k : (M34 ∩ ctx.U ctx.c_bo) ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 := fun v hv =>
        mem_filter.mpr ⟨hbo_eq_U ▸ (mem_inter.mp hv).2,
          ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hv).1).1).1).2)⟩
      have hk1 : ctx.k_bo = 1 := by have := card_le_card hMUc_in_k; change _ ≤ ctx.k_bo at this; omega
      have hlb0_0 : ctx.load b0 = 0 := by omega
      have hbo_eq_MUc : (ctx.bother.filter fun v => ctx.d3 v ≤ 2) = M34 ∩ ctx.U ctx.c_bo :=
        (eq_of_subset_of_card_le hMUc_in_k (by change ctx.k_bo ≤ _; omega)).symm
      have hD1_bo_0 : (D1 ∩ (ctx.bother.filter fun v => ctx.d3 v ≤ 2)).card = 0 := by
        rw [hbo_eq_MUc]; refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
        have hw1 := (mem_filter.mp (mem_inter.mp hx).1).2.2
        have h3 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hx).2).1).1).1).2
        have h4 := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hx).2).1).1).2).2
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h3, hs3_w3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h4, hs4_w3⟩)))
        rw [card_pair hs34] at hc; omega
      have hMc1 : (M34 ∩ ctx.A ctx.c_bo).card = 1 := by
        have hsp := card_sdiff_add_card_inter M34 (ctx.U ctx.c_bo)
        have hsub : M34 \ ctx.U ctx.c_bo ⊆ M34 ∩ ctx.A ctx.c_bo := fun v hv =>
          mem_inter.mpr ⟨(mem_sdiff.mp hv).1, (mem_union.mp (hM_cov (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2⟩
        have hle1 : (M34 ∩ ctx.U ctx.c_bo).card ≤ 1 := by have := card_le_card hMUc_in_k; change _ ≤ ctx.k_bo at this; omega
        have hge1 : 1 ≤ (M34 ∩ ctx.A ctx.c_bo).card := (by omega : 1 ≤ (M34 \ ctx.U ctx.c_bo).card).trans (card_le_card hsub)
        omega
      have hcb0 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card = 0 := by omega
      have hC345_3 : C3.card + C4.card + Q5.card = 3 := by omega
      have hsm_c0 : ctx.smLowCnt ctx.c_bo = 0 := by omega
      -- Every v ∈ A s \ M34 has v ∉ U c_bo (since bother ∩ d3 ≤ 2 = M34 ∩ U c_bo ⊆ M34)!
      have hnotUc_of_notM : ∀ s : Fin 6, ∀ v ∈ ctx.A s \ M34, v ∉ ctx.U ctx.c_bo := fun s v hv hUc => by
        have hm : v ∈ M34 ∩ ctx.U ctx.c_bo := hbo_eq_MUc ▸ mem_filter.mpr
          ⟨hbo_eq_U ▸ hUc, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_sdiff.mp hv).1).2)⟩
        exact (mem_sdiff.mp hv).2 (mem_inter.mp hm).1
      -- s5 has free vertex (|A s5| = 4 > 3 ≥ Q5.card, and A s5 disjoint from M34 hence disjoint from U c_bo)!
      have hfree5 : ∃ v ∈ ctx.A s5 \ M34, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := by
        have hdj : Disjoint (ctx.A s5) M34 := disjoint_left.mpr fun v h5 hM => (mem_sdiff.mp hM).2 (h35 (mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hM).1).1, h5⟩))
        have hpos : 0 < (ctx.A s5 \ ctx.A ctx.c_bo).card := by
          have h1 := card_sdiff_add_card_inter (ctx.A s5) (ctx.A ctx.c_bo); change _ + _ = ctx.load s5 at h1
          have hsub : ctx.A s5 ∩ ctx.A ctx.c_bo ⊆ Q5 := fun v hv => by
            have hnb0 : v ∉ ctx.bstarNoS0 := fun hb => by
              have : 1 ≤ (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).2, hb⟩⟩; omega
            exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).1, hnb0⟩, (mem_inter.mp hv).2⟩
          have h1b := card_le_card hsub; omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        have hv' : v ∈ ctx.A s5 \ M34 := (sdiff_eq_left.mpr hdj).symm ▸ (mem_sdiff.mp hv).1
        exact ⟨v, hv', (mem_sdiff.mp hv).2, hnotUc_of_notM s5 v hv'⟩
      have hsub_U5 := hD1c_sub_Us s5 hs5_w3 (by omega) hfree5
      have hC34_le1 : C3.card + C4.card ≤ 1 := hC34_le1_of_sub_U5 fun x hx =>
        hsub_U5 (mem_sdiff.mpr ⟨hD1c_eq.symm ▸ mem_union_left _ hx, fun h5 => by
          rcases mem_union.mp hx with h3 | h4
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).2 (h35 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h3).1).1).1, h5⟩))
          · exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h4).1).1).2 (h45 (mem_inter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h4).1).1).1, h5⟩))⟩)
      -- Now C3 ≤ 1, C4 ≤ 1, Q5 ≥ 2! Both s3 and s4 have free vertices (3 - 1 = 2 > 0, disjoint from U c_bo) => Q5 = ∅!
      have hfree_34 : ∀ s : Fin 6, (s = s3 ∨ s = s4) →
          ((ctx.A s \ ctx.bstarNoS0) \ M34 ∩ ctx.A ctx.c_bo).card ≤ 1 →
          ∃ v ∈ ctx.A s \ M34, v ∉ ctx.A ctx.c_bo ∧ v ∉ ctx.U ctx.c_bo := fun s hs hle1 => by
        have hpos : 0 < ((ctx.A s \ M34) \ ctx.A ctx.c_bo).card := by
          have h1 := card_sdiff_add_card_eq_card (show M34 ⊆ ctx.A s from by rcases hs with rfl | rfl; exact sdiff_subset.trans inter_subset_left; exact sdiff_subset.trans inter_subset_right)
          have h2 := card_sdiff_add_card_inter (ctx.A s \ M34) (ctx.A ctx.c_bo)
          have h2b : ((ctx.A s \ M34) ∩ ctx.A ctx.c_bo).card ≤ ((ctx.A s \ ctx.bstarNoS0) \ M34 ∩ ctx.A ctx.c_bo).card :=
            card_le_card fun x hx => by
              have hxnb0 : x ∉ ctx.bstarNoS0 := fun hb => by
                have : 1 ≤ (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, hb⟩⟩; omega
              exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, hxnb0⟩, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩, (mem_inter.mp hx).2⟩
          have hls : ctx.load s = 5 := by rcases hs with rfl | rfl; exact hl3; exact hl4
          change _ + _ = ctx.load s at h1; omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        exact ⟨v, (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2, hnotUc_of_notM s v (mem_sdiff.mp hv).1⟩
      have hsub_U3 := hD1c_sub_Us s3 hs3_w3 (by omega) (hfree_34 s3 (Or.inl rfl) (show C3.card ≤ 1 by omega))
      have hsub_U4 := hD1c_sub_Us s4 hs4_w3 (by omega) (hfree_34 s4 (Or.inr rfl) (show C4.card ≤ 1 by omega))
      have hQ5_0 : Q5.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => by
        have hw5 := (mem_sdiff.mp (mem_inter.mp hw).1).1; have hwnb0 := (mem_sdiff.mp (mem_inter.mp hw).1).2
        exact hno_2U_in_D1c hs3_w3 hs4_w3 hs34 w (hD1c_eq.symm ▸ mem_union_right _ hw)
          (hsub_U3 (mem_sdiff.mpr ⟨hD1c_eq.symm ▸ mem_union_right _ hw, fun h3 => hwnb0 (h35 (mem_inter.mpr ⟨h3, hw5⟩))⟩))
          (hsub_U4 (mem_sdiff.mpr ⟨hD1c_eq.symm ▸ mem_union_right _ hw, fun h4 => hwnb0 (h45 (mem_inter.mpr ⟨h4, hw5⟩))⟩)))
      omega


/-- Case 8 (`W66`, `idx = 4`, `load s3 = load s4 = 5`, `load s5 = 4`, `(R3')`). -/
lemma hstair_w3_w66_idx4_l5_4_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (hw66 : ctx.w ctx.c_bo = 4)
    (hl4 : ctx.load (ctx.ord 4) = 5) (hl5 : ctx.load (ctx.ord 5) = 4)
    (h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
    (h45 : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0) : False := by
  obtain ⟨_, _, _, _, hwj3, _, hw3_eq, _⟩ := ctx.hw66_ord_profile hn7 hw66
  set s3 := ctx.ord 3; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hw3 : ctx.w s3 = 3 := hwj3 3 (by decide)
  have hw4 : ctx.w s4 = 3 := hwj3 4 (by decide)
  have hw5 : ctx.w s5 = 3 := hwj3 5 (by decide)
  have hl3 : ctx.load s3 = 5 := by
    have hge := ctx.hord_load_anti (show (3 : Fin 6) ≤ 4 by decide) (by rw [hwj3 3 (by decide), hwj3 4 (by decide)])
    change ctx.load s4 ≤ ctx.load s3 at hge
    have hle := ctx.hload_u3_le5_optN7 opt s3 hw3; omega
  have hs3_w3 : s3 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw3⟩
  have hs4_w3 : s4 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw4⟩
  have hs5_w3 : s5 ∈ ctx.w3 := mem_filter.mpr ⟨mem_univ _, hw5⟩
  have hs34 : s3 ≠ s4 := ctx.ord.injective.ne (by decide)
  have hs35 : s3 ≠ s5 := ctx.ord.injective.ne (by decide)
  have hs45 : s4 ≠ s5 := ctx.ord.injective.ne (by decide)
  set D1 := Finset.univ.filter fun u : Fin 13 => u ∉ ctx.bstarNoS0 ∧ (ctx.S u ∩ ctx.w3).card = 1
  set M34 := (ctx.A s3 ∩ ctx.A s4) \ ctx.bstarNoS0
  have hD1_eq := ctx.hD1_w3_eq_idx4 hn7 hw66 h35 h45
  change D1.card + 2 * M34.card + (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card =
    ctx.load s3 + ctx.load s4 + ctx.load s5 at hD1_eq
  have hW3_sum : ∑ c ∈ ctx.w3, ctx.load c = 14 := by
    rw [hw3_eq, sum_insert (by simp [hs34, hs35]), sum_pair hs45]; change ctx.load s3 + (ctx.load s4 + ctx.load s5) = _; omega
  have hstar := (ctx.hsum_w3_deg1_le_w66_n7 opt hn7 hw66).1
  change D1.card + (∑ c ∈ ctx.w3, ctx.load c) + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 20 at hstar
  -- 1. m34 = 0: impossible in 2 lines by hb0_sum_sub_cbo_le6!
  have hm_pos : 1 ≤ M34.card := by
    have hb0_diff := ctx.hb0_sum_sub_cbo_le6 opt hn7 hw66
    change (ctx.A s3 ∩ ctx.bstarNoS0).card + (ctx.A s4 ∩ ctx.bstarNoS0).card + (ctx.A s5 ∩ ctx.bstarNoS0).card ≤
      6 + (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card at hb0_diff
    omega
  -- 2. If m34 ≥ 2: move1_w3_E8_n7 forces M34 ⊆ U s5 => m34 ≤ 3!
  have hM_sub_of_ge2 : 2 ≤ M34.card → M34 ⊆ ctx.U s5 := fun hge2 u hu => by
    by_contra hnot
    have hu3 := (mem_inter.mp (mem_sdiff.mp hu).1).1; have hu4 := (mem_inter.mp (mem_sdiff.mp hu).1).2
    have hunb0 := (mem_sdiff.mp hu).2
    have hu_w3_eq : ctx.S u ∩ ctx.w3 = {s3, s4} := by
      ext c; simp only [mem_inter, hw3_eq, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hcS, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl
        exact absurd (h35 (mem_inter.mpr ⟨hu3, mem_filter.mpr ⟨mem_univ u, hcS⟩⟩)) hunb0
      · rintro (rfl | rfl); exact ⟨(mem_filter.mp hu3).2, Or.inl rfl⟩; exact ⟨(mem_filter.mp hu4).2, Or.inr (Or.inl rfl)⟩
    have hM_eq : (Finset.univ.filter fun x : Fin 13 => s3 ∈ ctx.S x ∧ s4 ∈ ctx.S x ∧ x ∉ ctx.bstarNoS0) = M34 := by
      ext x; simp [M34, A, mem_filter, mem_sdiff, mem_inter, and_assoc]
    exact ctx.move1_w3_E8_n7 opt hn7 hs3_w3 hs4_w3 hs5_w3 hs34 hs35 hs45 hl3 hl5 hu3 hu4 hunb0 hu_w3_eq hnot h45 (by rw [hM_eq]; exact hge2)
  have hm_le3 : M34.card ≤ 3 := by
    by_cases hge2 : 2 ≤ M34.card
    · exact (card_le_card (hM_sub_of_ge2 hge2)).trans (by change ctx.w s5 ≤ 3; omega)
    · omega
  -- 3. d3 s0 ≠ 3 (else ∀ v ∈ b0, need v = 0 => b0_w3_sum = 0 => D1 = 14 - 2*m34 ≥ 8 > 6)!
  have hd3s0_ne3 : ctx.d3 ctx.s0 ≠ 3 := fun h3 => by
    have hz : ∀ c : Fin 6, (ctx.A c ∩ ctx.bstarNoS0).card = 0 := fun c =>
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hpos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp (mem_inter.mp hv).1).2
        have h0 := ctx.hneed0_of_d3s0_3 h3 v (mem_erase.mp (mem_inter.mp hv).2).2; omega)
    have h3z := hz s3; have h4z := hz s4; have h5z := hz s5; omega
  have hsum5 : ctx.load (ctx.ord 0) + ctx.load (ctx.ord 1) + ctx.load ctx.c_bo + ctx.k_bo = 5 := by
    have h := ctx.hsum_load_w66_idx4 opt hn7 hw66
    change ctx.load (ctx.ord 0) + ctx.load (ctx.ord 1) + ctx.load ctx.c_bo + ctx.load s3 + ctx.load s4 + ctx.load s5 + ctx.k_bo = _ at h
    rw [if_neg hd3s0_ne3] at h; omega
  -- 4. Dispatch m34 = 1, 2, 3!
  by_cases hm1 : M34.card = 1
  · exact ctx.hidx4_m34_1 opt hn7 hw66 hl3 hl4 hl5 h35 h45 hm1 hsum5
  · by_cases hm2 : M34.card = 2
    · exact ctx.hidx4_m34_2 opt hn7 hw66 hl3 hl4 hl5 h35 h45 hm2 (hM_sub_of_ge2 (by omega)) hsum5
    · have hm3 : M34.card = 3 := by omega
      exact ctx.hidx4_m34_3 opt hn7 hw66 hl3 hl4 hl5 h35 h45 hm3 (hM_sub_of_ge2 (by omega)) hsum5


end

end H4Ctx

end E19H42TwoFoursW66Leaf

open Finset E19H42TwoFoursW66Leaf in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  classical
  intro b U s0 S
  dsimp only
  intro hb4 ho4 hbo1 hs0 hd3 hmax hw0 hw1 hw3 hw4 hw5 hsm_lin hsm_bg_lin hsum h10 h43 h54
    hvc hminE1 hminE6 hminEw3 hminE7 hminE8 _hl3 hl4 hl5 h35 h45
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
  have h35' : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0 := fun v hv =>
    h35 v (mem_filter.mp (mem_inter.mp hv).1).2 (mem_filter.mp (mem_inter.mp hv).2).2
  have h45' : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0 := fun v hv =>
    h45 v (mem_filter.mp (mem_inter.mp hv).1).2 (mem_filter.mp (mem_inter.mp hv).2).2
  have hl5' : ctx.load (ctx.ord 5) ≤ 4 := hl5
  by_cases hle3 : ctx.load (ctx.ord 5) ≤ 3
  · exact ctx.hstair_w3_w66_idx4_l5_le3_n7 opt rfl ctx.hbother4 hl4 hle3 h35' h45'
  · exact ctx.hstair_w3_w66_idx4_l5_4_n7 opt rfl ctx.hbother4 hl4 (by omega) h35' h45'
