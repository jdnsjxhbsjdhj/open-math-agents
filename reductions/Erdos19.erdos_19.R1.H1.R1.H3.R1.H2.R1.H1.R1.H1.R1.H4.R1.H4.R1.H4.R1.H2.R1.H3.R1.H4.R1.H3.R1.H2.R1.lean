import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3.R1.H2.R1` (`W66`, `n = 13`, `n_4 = 2`, `|L_3| = 9`)

Reduces the `W66` branch (`w = [6, 6, 4, 3, 3, 3]`, `n_3 = 7`) of `H4.R1.H3.R1.H2` by constructing the
7-tier capped optimal schedule `H4OptN7`, discharging `w = 6`, `w = 4`, and `idx = 3` (`load s5 ≤ 3`),
and splitting the two remaining `w = 3` load-5 obstructions (`H1`: `idx = 3, load s5 = 4`; `H2`: `idx = 4`
with `A s3 ∩ A s5 ⊆ b0` and `A s4 ∩ A s5 ⊆ b0` after optional `ord 3 ↔ ord 4` swap).
-/

namespace E19H42TwoFoursW66R1

open Finset E19H42TwoFoursH4 E19H42TwoFoursH4Sched E19H42TwoFoursH4Main
open scoped Classical

/-- Complete context for a `BASE.R1.H3.R1.H4` instance after `exists_solo7_bal` and `exists_opt_schedule`. -/
private structure H4Ctx where
  L : Finset (Finset (Fin 13))
  L3 : Finset (Finset (Fin 13))
  hL3_def : L3 = L.filter fun b => 3 ≤ b.card
  bstar : Finset (Fin 13)
  bother : Finset (Fin 13)
  c3 : ↑L3 → Fin 7
  U : Fin 6 → Finset (Fin 13)
  n3 : ℕ
  c_bo : Fin 6
  s0 : Fin 13
  S : Fin 13 → Finset (Fin 6)
  ord : Fin 6 ≃ Fin 6
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hbstarL : bstar ∈ L
  hbotherL : bother ∈ L
  hbbne : bstar ≠ bother
  hbstar4 : bstar.card = 4
  hbother4 : bother.card = 4
  hb3 : ∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3
  hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3
  hW12 : 12 ≤ (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ L3, v ∈ b).card
  hn3_lo : 7 ≤ n3
  hn3_hi : n3 ≤ 9
  hL3_card : L3.card = n3 + 2
  hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  hc6 : ∀ A : ↑L3, c3 A = 6 ↔ A.1 = bstar
  hU_mem : ∀ (c : Fin 6) (v : Fin 13), v ∈ U c ↔
    ∃ A : ↑L3, c3 A = c.castSucc ∧ v ∈ A.1
  hw_anti : ∀ i j : Fin 6, i ≤ j → (U j).card ≤ (U i).card
  hbo_sub : bother ⊆ U c_bo
  hw_bo : (U c_bo).card = 4 ∨ (U c_bo).card = 7
  hw_other : ∀ c : Fin 6, c ≠ c_bo → (U c).card = 3 ∨ (U c).card = 6
  hbo_eq_U : (U c_bo).card = 4 → U c_bo = bother
  hsmall_mem_L3 : ∀ c : Fin 6, (U c).card ≤ 4 → U c ∈ L3
  hsmall_ne_bstar : ∀ c : Fin 6, (U c).card ≤ 4 → U c ≠ bstar
  hsmall_inj : ∀ c1 c2 : Fin 6, (U c1).card ≤ 4 → (U c2).card ≤ 4 → c1 ≠ c2 → U c1 ≠ U c2
  hsum_w : ∑ c : Fin 6, (U c).card = 3 * n3 + 4
  hbig_card : (Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card).card = n3 - 5
  hsmall_card : (Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4).card = 11 - n3
  hs0_mem : s0 ∈ bstar
  hs0_max : ∀ v ∈ bstar,
    let d3x := fun x => (L3.filter fun b => x ∈ b).card
    let d2x := fun x => 12 - 2 * d3x x - (if x ∈ bstar then 1 else 0) - (if x ∈ bother then 1 else 0)
    d2x v - 5 ≤ d2x s0 - 5
  hord_anti : ∀ i j : Fin 6, i ≤ j →
    100 * (U (ord j)).card + (Finset.univ.filter fun v : Fin 13 => ord j ∈ S v).card ≤
    100 * (U (ord i)).card + (Finset.univ.filter fun v : Fin 13 => ord i ∈ S v).card


namespace H4Ctx

noncomputable section

private def w (ctx : H4Ctx) (c : Fin 6) : ℕ := (ctx.U c).card


private def small (ctx : H4Ctx) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => ctx.w c ≤ 4


private def big (ctx : H4Ctx) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => 6 ≤ ctx.w c


private def bstarNoS0 (ctx : H4Ctx) : Finset (Fin 13) := ctx.bstar.erase ctx.s0


private def d3 (ctx : H4Ctx) (v : Fin 13) : ℕ := (ctx.L3.filter fun b => v ∈ b).card


private def uCnt (ctx : H4Ctx) (v : Fin 13) : ℕ := (Finset.univ.filter fun c : Fin 6 => v ∈ ctx.U c).card


private def d2 (ctx : H4Ctx) (v : Fin 13) : ℕ :=
  12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0)


private def base (ctx : H4Ctx) (v : Fin 13) : ℕ := if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6


private def need (ctx : H4Ctx) (v : Fin 13) : ℕ := ctx.d2 v - ctx.base v


private def k_bo (ctx : H4Ctx) : ℕ := (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2).card


private def load (ctx : H4Ctx) (c : Fin 6) : ℕ := (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v).card


private def Lval (ctx : H4Ctx) (c : Fin 6) : ℕ := ctx.load c + ctx.w c


private def A (ctx : H4Ctx) (c : Fin 6) : Finset (Fin 13) := Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v


private def forbid0 (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => v ∈ ctx.U c


private def forbid1 (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) :=
  if ctx.need v ≤ 2 ∧ ctx.w 0 = 7 then insert 0 (ctx.forbid0 v) else ctx.forbid0 v


private def smFree (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) := ctx.small \ ctx.forbid1 v


private def forbid (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) :=
  if ctx.need v = 0 then Finset.univ
  else if v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ (ctx.smFree v).card then ctx.forbid1 v ∪ ctx.big
  else ctx.forbid1 v


private def forced (ctx : H4Ctx) (v : Fin 13) : Finset (Fin 6) :=
  if ctx.need v = 0 then ∅
  else if v ∈ ctx.bstarNoS0 ∧ (ctx.smFree v).card < ctx.need v then ctx.smFree v
  else ∅


private def w3 (ctx : H4Ctx) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => ctx.w c = 3


private def smLowCnt (ctx : H4Ctx) (c : Fin 6) : ℕ :=
  (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ (v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)).card


private def fut (ctx : H4Ctx) (idx : Fin 6) (v : Fin 13) : ℕ :=
  (Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v).card


private def score (ctx : H4Ctx) (idx : Fin 6) (v : Fin 13) : ℕ :=
  ctx.base v + 1 + ctx.fut idx v - ctx.w (ctx.ord idx)


private lemma hw_cases (ctx : H4Ctx) (c : Fin 6) : ctx.w c = 3 ∨ ctx.w c = 4 ∨ ctx.w c = 6 ∨ ctx.w c = 7 := by
  by_cases h : c = ctx.c_bo
  · subst h; rcases ctx.hw_bo with h4 | h7
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inr h7))
  · rcases ctx.hw_other c h with h3 | h6
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inl h6))


private lemma hsmall_or_big (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.small ∨ c ∈ ctx.big := by
  simp only [small, big, mem_filter, mem_univ, true_and]
  rcases ctx.hw_cases c with h | h | h | h <;> omega


private lemma hdisj_sm_big (ctx : H4Ctx) : Disjoint ctx.small ctx.big :=
  disjoint_left.mpr fun c h1 h2 => by
    simp only [small, big, mem_filter] at h1 h2; omega


private lemma hsmall_iff (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.small ↔ ctx.w c ≤ 4 := by
  simp [small]


private lemma hbig_iff (ctx : H4Ctx) (c : Fin 6) : c ∈ ctx.big ↔ 6 ≤ ctx.w c := by
  simp [big]


private lemma hord_w_anti (ctx : H4Ctx) {i j : Fin 6} (hij : i ≤ j) : ctx.w (ctx.ord j) ≤ ctx.w (ctx.ord i) := by
  have h := ctx.hord_anti i j hij
  have hli : (Finset.univ.filter fun v : Fin 13 => ctx.ord i ∈ ctx.S v).card ≤ 13 :=
    (card_le_univ _).trans (by simp)
  change 100 * ctx.w (ctx.ord j) + _ ≤ 100 * ctx.w (ctx.ord i) + _ at h
  omega


private lemma hord_load_anti (ctx : H4Ctx) {i j : Fin 6} (hij : i ≤ j) (hweq : ctx.w (ctx.ord i) = ctx.w (ctx.ord j)) :
    ctx.load (ctx.ord j) ≤ ctx.load (ctx.ord i) := by
  have h := ctx.hord_anti i j hij
  change 100 * ctx.w (ctx.ord j) + ctx.load (ctx.ord j) ≤ 100 * ctx.w (ctx.ord i) + ctx.load (ctx.ord i) at h
  omega


private lemma hord_big_lt_small (ctx : H4Ctx) {i j : Fin 6} (hi : ctx.ord i ∈ ctx.big) (hj : ctx.ord j ∈ ctx.small) :
    i < j := by
  by_contra hle; push Not at hle
  have hw := ctx.hord_w_anti hle
  rw [hbig_iff] at hi; rw [hsmall_iff] at hj; omega


private lemma hsmall_lin (ctx : H4Ctx) {c1 c2 : Fin 6} (h1 : c1 ∈ ctx.small) (h2 : c2 ∈ ctx.small) (hne : c1 ≠ c2) :
    (ctx.U c1 ∩ ctx.U c2).card ≤ 1 := by
  rw [hsmall_iff] at h1 h2
  have hL1 := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 c1 h1)).1
  have hL2 := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 c2 h2)).1
  exact ctx.hlin _ hL1 _ hL2 (ctx.hsmall_inj c1 c2 h1 h2 hne)


private lemma hbstar_lin (ctx : H4Ctx) {c : Fin 6} (hc : c ∈ ctx.small) : (ctx.bstar ∩ ctx.U c).card ≤ 1 := by
  rw [hsmall_iff] at hc
  have hL := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 c hc)).1
  exact ctx.hlin ctx.bstar ctx.hbstarL (ctx.U c) hL (ctx.hsmall_ne_bstar c hc).symm


private lemma hbother_lin (ctx : H4Ctx) {c : Fin 6} (hc : ctx.w c = 3) : (ctx.bother ∩ ctx.U c).card ≤ 1 := by
  have hU3 : (ctx.U c).card = 3 := hc
  have hL := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 c (by omega))).1
  have hne : ctx.bother ≠ ctx.U c := fun h => by
    have h4 := ctx.hbother4; rw [← h] at hU3; omega
  exact ctx.hlin ctx.bother ctx.hbotherL (ctx.U c) hL hne


private lemma hd3_eq_uCnt (ctx : H4Ctx) (v : Fin 13) :
    ctx.d3 v = (if v ∈ ctx.bstar then 1 else 0) + ctx.uCnt v := by
  have hL3b : ctx.bstar ∈ ctx.L3 := ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbstarL, by have := ctx.hbstar4; omega⟩
  have hsplit : (ctx.L3.filter fun b => v ∈ b).card =
      (if v ∈ ctx.bstar then 1 else 0) + ((ctx.L3.erase ctx.bstar).filter fun b => v ∈ b).card := by
    by_cases hv : v ∈ ctx.bstar
    · rw [if_pos hv]
      have hmem : ctx.bstar ∈ ctx.L3.filter fun b => v ∈ b := mem_filter.mpr ⟨hL3b, hv⟩
      have heq : (ctx.L3.erase ctx.bstar).filter (fun b => v ∈ b) =
          (ctx.L3.filter fun b => v ∈ b).erase ctx.bstar := by
        ext b; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem hmem]
      have hpos := card_pos.mpr ⟨ctx.bstar, hmem⟩; omega
    · rw [if_neg hv, zero_add]
      congr 1; ext b; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hb, hvb⟩ => ⟨⟨fun h => hv (h ▸ hvb), hb⟩, hvb⟩, fun ⟨⟨_, hb⟩, hvb⟩ => ⟨hb, hvb⟩⟩
  change (ctx.L3.filter fun b => v ∈ b).card = _
  rw [hsplit]; congr 1; dsimp only [uCnt]
  refine card_bij (fun b hb => ⟨(ctx.c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).1, by
      have hne6 : ctx.c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩ ≠ 6 := fun h =>
        (mem_erase.mp (mem_filter.mp hb).1).1 ((ctx.hc6 _).mp h)
      have hlt := (ctx.c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).2
      have hne' : (ctx.c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).1 ≠ 6 := fun h => hne6 (Fin.ext h)
      omega⟩) ?_ ?_ ?_
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, (ctx.hU_mem _ v).mpr ⟨⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩,
      Fin.ext rfl, (mem_filter.mp hb).2⟩⟩
  · intro b1 hb1 b2 hb2 heq
    have hce : ctx.c3 ⟨b1, (mem_erase.mp (mem_filter.mp hb1).1).2⟩ =
        ctx.c3 ⟨b2, (mem_erase.mp (mem_filter.mp hb2).1).2⟩ := Fin.ext (Fin.mk.inj heq)
    by_contra hne
    exact ctx.hc3 ⟨b1, _⟩ ⟨b2, _⟩ (fun h => hne (congrArg Subtype.val h))
      ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ hce
  · intro c hc
    obtain ⟨A, hAc, hvA⟩ := (ctx.hU_mem c v).mp (mem_filter.mp hc).2
    have hne : A.1 ≠ ctx.bstar := fun h => by
      have h6 := (ctx.hc6 A).mpr h; rw [hAc] at h6
      have hval : (c.castSucc : Fin 7).1 = 6 := congrArg Fin.val h6
      have hc2 := c.2; simp at hval; omega
    refine ⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, A.2⟩, hvA⟩,
      Fin.ext (by have := congrArg Fin.val hAc; simpa using this)⟩


private lemma hsum_d3 (ctx : H4Ctx) : ∑ v : Fin 13, ctx.d3 v = 3 * ctx.n3 + 8 := by
  have h1 : ∑ v : Fin 13, ctx.d3 v = ∑ b ∈ ctx.L3, b.card := by
    calc ∑ v : Fin 13, ctx.d3 v = ∑ v : Fin 13, ∑ b ∈ ctx.L3, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => by rw [d3, card_filter]
      _ = ∑ b ∈ ctx.L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ ctx.L3, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; simp
  rw [h1]
  have hb1 : ctx.bstar ∈ ctx.L3 := ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbstarL, by have := ctx.hbstar4; omega⟩
  have hb2 : ctx.bother ∈ ctx.L3.erase ctx.bstar :=
    mem_erase.mpr ⟨ctx.hbbne.symm, ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbotherL, by have := ctx.hbother4; omega⟩⟩
  rw [← add_sum_erase ctx.L3 Finset.card hb1, ← add_sum_erase (ctx.L3.erase ctx.bstar) Finset.card hb2]
  have hrest : ∑ b ∈ (ctx.L3.erase ctx.bstar).erase ctx.bother, b.card =
      ∑ _b ∈ (ctx.L3.erase ctx.bstar).erase ctx.bother, 3 :=
    sum_congr rfl fun b hb => by
      have hne2 : b ≠ ctx.bother := (mem_erase.mp hb).1
      have hne1 : b ≠ ctx.bstar := (mem_erase.mp (mem_erase.mp hb).2).1
      have hL3b := ctx.hL3_def ▸ (mem_erase.mp (mem_erase.mp hb).2).2
      have hge3 := (mem_filter.mp hL3b).2
      have hle3 := ctx.hb3 b (mem_filter.mp hL3b).1 hne1 hne2
      omega
  rw [hrest, sum_const, smul_eq_mul, card_erase_of_mem hb2, card_erase_of_mem hb1,
      ctx.hbstar4, ctx.hbother4, show ctx.L3.card = ctx.n3 + 2 from ctx.hL3_card]
  have := ctx.hn3_lo; omega


private lemma hsum_need (ctx : H4Ctx) :
    ∑ v : Fin 13, ctx.need v + ctx.k_bo = 61 - 6 * ctx.n3 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) := by
  have hpt : ∀ v : Fin 13,
      ctx.need v + 2 * ctx.d3 v + (if v ∈ ctx.bstar then 1 else 0) + (if v ∈ ctx.bother then 1 else 0) +
      ctx.base v = 12 + (if v ∈ ctx.bother ∧ ctx.d3 v = 3 then 1 else 0) +
      (if v = ctx.s0 ∧ ctx.d3 ctx.s0 = 3 then 1 else 0) := by
    intro v
    have hd := ctx.hdeg v
    change ctx.d3 v ≤ 3 at hd
    dsimp only [need, d2, base]
    by_cases hvs : v = ctx.s0
    · subst hvs; simp only [ctx.hs0_mem, true_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      by_cases hbo : ctx.s0 ∈ ctx.bother
      · simp only [hbo, ↓reduceIte, true_and]
        have : ctx.d3 ctx.s0 = 0 ∨ ctx.d3 ctx.s0 = 1 ∨ ctx.d3 ctx.s0 = 2 ∨ ctx.d3 ctx.s0 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      · simp only [hbo, ↓reduceIte, false_and]
        have : ctx.d3 ctx.s0 = 0 ∨ ctx.d3 ctx.s0 = 1 ∨ ctx.d3 ctx.s0 = 2 ∨ ctx.d3 ctx.s0 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
    · simp only [hvs, false_and, ↓reduceIte, add_zero]
      by_cases hbs : v ∈ ctx.bstar
      · simp only [hbs, ↓reduceIte]
        by_cases hbo : v ∈ ctx.bother
        · simp only [hbo, ↓reduceIte, true_and]
          have : ctx.d3 v = 0 ∨ ctx.d3 v = 1 ∨ ctx.d3 v = 2 ∨ ctx.d3 v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h, hvs]
        · simp only [hbo, ↓reduceIte, false_and]
          have : ctx.d3 v = 0 ∨ ctx.d3 v = 1 ∨ ctx.d3 v = 2 ∨ ctx.d3 v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h, hvs]
      · simp only [hbs, false_and, ↓reduceIte]
        by_cases hbo : v ∈ ctx.bother
        · simp only [hbo, ↓reduceIte, true_and]
          have : ctx.d3 v = 0 ∨ ctx.d3 v = 1 ∨ ctx.d3 v = 2 ∨ ctx.d3 v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
        · simp only [hbo, ↓reduceIte, false_and]
          have : ctx.d3 v = 0 ∨ ctx.d3 v = 1 ∨ ctx.d3 v = 2 ∨ ctx.d3 v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
  have hsum := sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl fun v _ => hpt v
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hsb : ∑ v : Fin 13, (if v ∈ ctx.bstar then 1 else 0) = 4 := by
    rw [← card_filter]; simp [ctx.hbstar4]
  have hso : ∑ v : Fin 13, (if v ∈ ctx.bother then 1 else 0) = 4 := by
    rw [← card_filter]; simp [ctx.hbother4]
  have hsbase : ∑ v : Fin 13, ctx.base v = 75 := by
    have h1 : ∀ v : Fin 13, ctx.base v + (if v ∈ ctx.bstarNoS0 then 1 else 0) = 6 := fun v => by
      by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v = ctx.s0 <;> simp [base, bstarNoS0, h1, h2]
    have hs := sum_congr (s₁ := (Finset.univ : Finset (Fin 13))) rfl fun v _ => h1 v
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have h3 : ∑ v : Fin 13, (if v ∈ ctx.bstarNoS0 then 1 else 0) = 3 := by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
      dsimp only [bstarNoS0]; rw [card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
    omega
  have hsbo3 : ∑ v : Fin 13, (if v ∈ ctx.bother ∧ ctx.d3 v = 3 then 1 else 0) = 4 - ctx.k_bo := by
    have h1 : (Finset.univ.filter fun v : Fin 13 => v ∈ ctx.bother ∧ ctx.d3 v = 3).card + ctx.k_bo = 4 := by
      have hdisj : Disjoint (Finset.univ.filter fun v : Fin 13 => v ∈ ctx.bother ∧ ctx.d3 v = 3)
          (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) :=
        disjoint_left.mpr fun v h1 h2 => by
          have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2; omega
      have hunion : (Finset.univ.filter fun v : Fin 13 => v ∈ ctx.bother ∧ ctx.d3 v = 3) ∪
          (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) = ctx.bother := by
        ext v; simp only [mem_union, mem_filter, mem_univ, true_and]
        have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h3 : ctx.d3 v = 3; exact Or.inl ⟨h, h3⟩; exact Or.inr ⟨h, by omega⟩
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj, ctx.hbother4] at hc; exact hc
    rw [← card_filter]; omega
  have hss0 : ∑ v : Fin 13, (if v = ctx.s0 ∧ ctx.d3 ctx.s0 = 3 then 1 else 0) =
      if ctx.d3 ctx.s0 = 3 then 1 else 0 := by
    by_cases h : ctx.d3 ctx.s0 = 3
    · simp [h]
    · simp [h]
  have hkbo_le4 : ctx.k_bo ≤ 4 := (card_filter_le _ _).trans (le_of_eq ctx.hbother4)
  rw [ctx.hsum_d3, hsb, hso, hsbase, hsbo3, hss0] at hsum
  have := ctx.hn3_lo; have := ctx.hn3_hi; omega


private lemma hsum_load_eq_sum_need (ctx : H4Ctx) (hS_card : ∀ v, (ctx.S v).card = ctx.need v) :
    ∑ c : Fin 6, ctx.load c = ∑ v : Fin 13, ctx.need v := by
  calc ∑ c : Fin 6, ctx.load c = ∑ c : Fin 6, ∑ v : Fin 13, if c ∈ ctx.S v then 1 else 0 :=
        sum_congr rfl fun c _ => by rw [load, card_filter]
    _ = ∑ v : Fin 13, ∑ c : Fin 6, if c ∈ ctx.S v then 1 else 0 := sum_comm
    _ = ∑ v : Fin 13, (ctx.S v).card := sum_congr rfl fun v _ => by rw [← card_filter]; simp
    _ = ∑ v : Fin 13, ctx.need v := sum_congr rfl fun v _ => hS_card v


private lemma hsum_L (ctx : H4Ctx) (hS_card : ∀ v, (ctx.S v).card = ctx.need v) :
    ∑ c : Fin 6, ctx.Lval c + ctx.k_bo = 65 - 3 * ctx.n3 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) := by
  have h1 : ∑ c : Fin 6, ctx.Lval c = (∑ c : Fin 6, ctx.load c) + ∑ c : Fin 6, ctx.w c := sum_add_distrib
  rw [h1, ctx.hsum_load_eq_sum_need hS_card]
  have h2 := ctx.hsum_need
  have h3 : ∑ c : Fin 6, ctx.w c = 3 * ctx.n3 + 4 := ctx.hsum_w
  have := ctx.hn3_lo; have := ctx.hn3_hi; omega


private lemma hload_le4_of_n9 (ctx : H4Ctx) (hS_card : ∀ v, (ctx.S v).card = ctx.need v)
    (hn9 : ctx.n3 = 9) (c : Fin 6) : ctx.load c ≤ 4 := by
  have h1 : ∀ v ∈ ctx.A c, 1 ≤ ctx.need v := fun v hv => by
    have hcv : c ∈ ctx.S v := (mem_filter.mp hv).2
    rw [← hS_card v]; exact card_pos.mpr ⟨c, hcv⟩
  have hneed1_sub : (ctx.A c).filter (fun v => ctx.need v = 1) ⊆
      (ctx.bother.filter fun v => ctx.d3 v ≤ 2) ∪
        (if ctx.d3 ctx.s0 = 2 then {ctx.s0} else ∅) := by
    intro v hv
    have hv1 : ctx.need v = 1 := (mem_filter.mp hv).2
    have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
    rw [mem_union]
    by_cases hbo : v ∈ ctx.bother
    · left; refine mem_filter.mpr ⟨hbo, ?_⟩
      dsimp only [need, d2, base] at hv1
      by_cases hvs : v = ctx.s0
      · subst hvs; simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hv1; omega
      · by_cases hbs : v ∈ ctx.bstar
        · simp [hbs, hvs, hbo] at hv1; omega
        · simp [hbs, hbo] at hv1; omega
    · right
      dsimp only [need, d2, base] at hv1
      by_cases hvs : v = ctx.s0
      · subst hvs; simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hv1
        have hd2 : ctx.d3 ctx.s0 = 2 := by omega
        simp [hd2]
      · by_cases hbs : v ∈ ctx.bstar
        · simp [hbs, hvs, hbo] at hv1; omega
        · simp [hbs, hbo] at hv1; omega
  have hcnt1 : ((ctx.A c).filter fun v => ctx.need v = 1).card ≤
      ctx.k_bo + (if ctx.d3 ctx.s0 = 2 then 1 else 0) := by
    have hc := (card_le_card hneed1_sub).trans (card_union_le _ _)
    split_ifs at hc with h <;> simp_all [k_bo]
  have h2sum : 2 * ctx.load c ≤ (∑ v ∈ ctx.A c, ctx.need v) +
      ((ctx.A c).filter fun v => ctx.need v = 1).card := by
    have hpt : ∀ v ∈ ctx.A c, 2 ≤ ctx.need v + (if ctx.need v = 1 then 1 else 0) := fun v hv => by
      have := h1 v hv; split_ifs <;> omega
    have hs := sum_le_sum hpt
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, ← card_filter] at hs
    exact hs
  have hsub_sum : ∑ v ∈ ctx.A c, ctx.need v ≤ ∑ v : Fin 13, ctx.need v :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsn := ctx.hsum_need
  rw [hn9] at hsn
  split_ifs at hsn hcnt1 <;> omega


private lemma hcut_small (ctx : H4Ctx)
    (hS_forced : ∀ v, ctx.forced v ⊆ ctx.S v)
    (hS_disj : ∀ v, Disjoint (ctx.S v) (ctx.forbid v))
    (R : Finset (Fin 6))
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)
    {c c' : Fin 6} (hcR : c ∈ R) (hc'notR : c' ∉ R) (hc'sm : c' ∈ ctx.small)
    (v : Fin 13) (hvS : c ∈ ctx.S v) :
    c' ∈ ctx.S v ∨ v ∈ ctx.U c' := by
  have hneed_pos : 1 ≤ ctx.need v := by
    by_contra h0; have hne0 : ctx.need v = 0 := by omega
    have hf : ctx.forbid v = Finset.univ := by simp [forbid, hne0]
    exact disjoint_left.mp (hS_disj v) hvS (hf ▸ mem_univ c)
  have h0_not_sm : ctx.w 0 = 7 → c' ≠ 0 := fun h7 h => by
    rw [h, hsmall_iff] at hc'sm; omega
  by_cases hcf : c ∈ ctx.forced v
  · have hcond : v ∈ ctx.bstarNoS0 ∧ (ctx.smFree v).card < ctx.need v := by
      dsimp only [forced] at hcf; split_ifs at hcf with h1 h2
      · exact absurd hcf (notMem_empty _)
      · exact h2
      · exact absurd hcf (notMem_empty _)
    have hfeq : ctx.forced v = ctx.smFree v := by
      dsimp only [forced]; rw [if_neg (by omega), if_pos hcond]
    by_cases hvU : v ∈ ctx.U c'
    · exact Or.inr hvU
    · left; apply hS_forced v; rw [hfeq]; refine mem_sdiff.mpr ⟨hc'sm, fun hf1 => ?_⟩
      dsimp only [forbid1] at hf1; split_ifs at hf1 with h
      · rcases mem_insert.mp hf1 with rfl | h0
        · exact h0_not_sm h.2 rfl
        · exact hvU (mem_filter.mp h0).2
      · exact hvU (mem_filter.mp hf1).2
  · rcases hR c hcR v hvS hcf c' hc'notR with hS | hF
    · exact Or.inl hS
    · right
      dsimp only [forbid] at hF
      rw [if_neg (by omega)] at hF
      have hf1 : c' ∈ ctx.forbid1 v := by
        split_ifs at hF with h
        · rcases mem_union.mp hF with h1 | hbig
          · exact h1
          · exact absurd hbig (disjoint_left.mp ctx.hdisj_sm_big hc'sm)
        · exact hF
      dsimp only [forbid1] at hf1; split_ifs at hf1 with h
      · rcases mem_insert.mp hf1 with rfl | h0
        · exact absurd rfl (h0_not_sm h.2)
        · exact (mem_filter.mp h0).2
      · exact (mem_filter.mp hf1).2


end

end H4Ctx

/-- Optimality and validity bundle for `ctx.S` produced by `exists_opt_schedule`. -/
private structure H4Opt (ctx : H4Ctx) where
  hS_card : ∀ v : Fin 13, (ctx.S v).card = ctx.need v
  hS_forced : ∀ v : Fin 13, ctx.forced v ⊆ ctx.S v
  hS_disj : ∀ v : Fin 13, Disjoint (ctx.S v) (ctx.forbid v)
  hminE1 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2 ≤
    ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2
  hminE2 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2 ≤
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2
  hminE4 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2) →
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 ≤
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2
  hminE5 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 ≤
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2
  hminE6 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) →
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 ≤
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2
  hminE7 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2) →
    ∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)).card ^ 2 ≤
    ∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)).card ^ 2
  hcut_all : ∀ c_hi : Fin 6, ∃ R : Finset (Fin 6),
    c_hi ∈ R ∧
    (∀ c ∈ R, ctx.Lval c_hi - 1 ≤ ctx.Lval c) ∧
    (c_hi ∈ ctx.small → ∀ c ∈ R, c ∈ ctx.big → ctx.Lval c_hi ≤ ctx.Lval c) ∧
    (c_hi ∈ ctx.small → ∀ c ∈ R, c ∈ ctx.small →
      ctx.Lval c + 1 = ctx.Lval c_hi → ctx.load c_hi ≤ ctx.load c + 1) ∧
    (∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)


set_option maxHeartbeats 800000 in
private lemma build_H4Ctx_opt_of_c3_w66 (L L3 : Finset (Finset (Fin 13)))
    (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hge9 : 9 ≤ L3.card)
    (hle11 : L3.card ≤ 11)
    (hW12 : 12 ≤ (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ L3, v ∈ b).card)
    (hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3)
    (bstar bother : Finset (Fin 13))
    (c3_raw : ↑L3 → Fin 7)
    (hbstarL : bstar ∈ L) (hbotherL : bother ∈ L)
    (hbbne : bstar ≠ bother) (hbstar4 : bstar.card = 4) (hbother4 : bother.card = 4)
    (hb3' : ∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3)
    (hc3_raw : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3_raw A ≠ c3_raw B)
    (hc6_raw : ∀ A : ↑L3, c3_raw A = 6 ↔ A.1 = bstar)
    (hbal_lo : ∀ c : Fin 6, 1 ≤ (Finset.univ.filter fun A : ↑L3 => c3_raw A = c.castSucc).card)
    (hbal_hi : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑L3 => c3_raw A = c.castSucc).card ≤ 2)
    (hbotherL3 : bother ∈ L3)
    (hbo_card1 : (Finset.univ.filter fun A : ↑L3 => c3_raw A = c3_raw ⟨bother, hbotherL3⟩).card = 1) :
    ∃ ctx : H4Ctx, Nonempty (H4Opt ctx) ∧ ctx.L = L ∧ ctx.L3 = L3 ∧ ctx.w ctx.c_bo = 4 := by
  subst hL3_def
  let L3 : Finset (Finset (Fin 13)) := L.filter fun b => 3 ≤ b.card
  let U_raw : Fin 6 → Finset (Fin 13) := fun c =>
    ((Finset.univ : Finset ↑L3).filter fun A => c3_raw A = c.castSucc).biUnion fun A => A.1
  obtain ⟨p, hp_anti⟩ := exists_antitone_perm 6 (fun c => (U_raw c).card)
  let U : Fin 6 → Finset (Fin 13) := fun c => U_raw (p c)
  let c3 : ↑L3 → Fin 7 := fun A =>
    if h : (c3_raw A).1 < 6 then (p.symm ⟨(c3_raw A).1, h⟩).castSucc else 6
  have hc3_proper : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro A B hne hint heq
    have hraw := hc3_raw A B hne hint
    dsimp only [c3] at heq
    split_ifs at heq with hA hB hB
    · have h1 : p.symm ⟨(c3_raw A).1, hA⟩ = p.symm ⟨(c3_raw B).1, hB⟩ :=
        Fin.ext (by have := congrArg Fin.val heq; simpa using this)
      exact hraw (Fin.ext (by have := congrArg Fin.val (p.symm.injective h1); simpa using this))
    · have h1 := congrArg Fin.val heq
      have h2 := (p.symm ⟨(c3_raw A).1, hA⟩).2; simp at h1; omega
    · have h1 := congrArg Fin.val heq
      have h2 := (p.symm ⟨(c3_raw B).1, hB⟩).2; simp at h1; omega
    · have hA6 : c3_raw A = 6 := Fin.ext (by have := (c3_raw A).2; omega)
      have hB6 : c3_raw B = 6 := Fin.ext (by have := (c3_raw B).2; omega)
      exact hraw (hA6.trans hB6.symm)
  have hc6 : ∀ A : ↑L3, c3 A = 6 ↔ A.1 = bstar := by
    intro A; rw [← hc6_raw A]; dsimp only [c3]
    split_ifs with hA
    · constructor
      · intro h; have h1 := congrArg Fin.val h; have := (p.symm ⟨(c3_raw A).1, hA⟩).2; simp at h1; omega
      · intro h; rw [h] at hA; simp at hA
    · constructor
      · intro _; exact Fin.ext (by have := (c3_raw A).2; omega)
      · intro _; rfl
  have hc3_cast_iff : ∀ (A : ↑L3) (c : Fin 6), c3 A = c.castSucc ↔ c3_raw A = (p c).castSucc := by
    intro A c; dsimp only [c3]
    split_ifs with hA
    · constructor
      · intro h
        have h1 : p.symm ⟨(c3_raw A).1, hA⟩ = c := Fin.ext (by have := congrArg Fin.val h; simpa using this)
        have h2 : (⟨(c3_raw A).1, hA⟩ : Fin 6) = p c := by rw [← h1, p.apply_symm_apply]
        exact Fin.ext (by have := congrArg Fin.val h2; simpa using this)
      · intro h
        have h1 : (⟨(c3_raw A).1, hA⟩ : Fin 6) = p c := Fin.ext (by have := congrArg Fin.val h; simpa using this)
        rw [h1, p.symm_apply_apply]
    · constructor
      · intro h; have h1 := congrArg Fin.val h; have := c.2; simp at h1; omega
      · intro h; have h1 := congrArg Fin.val h; have := (p c).2; simp at h1; omega
  have hU_mem : ∀ (c : Fin 6) (v : Fin 13), v ∈ U c ↔ ∃ A : ↑L3, c3 A = c.castSucc ∧ v ∈ A.1 := by
    intro c v; simp only [U, U_raw, mem_biUnion, mem_filter, mem_univ, true_and, hc3_cast_iff]; rfl
  have hC_card_lo : ∀ c : Fin 6, 1 ≤ ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card := by
    intro c
    have heq : ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc) =
        ((Finset.univ : Finset ↑L3).filter fun A => c3_raw A = (p c).castSucc) := by
      ext A; simp only [mem_filter, mem_univ, true_and, hc3_cast_iff]
    rw [heq]; exact hbal_lo (p c)
  have hC_card_hi : ∀ c : Fin 6, ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card ≤ 2 := by
    intro c
    have heq : ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc) =
        ((Finset.univ : Finset ↑L3).filter fun A => c3_raw A = (p c).castSucc) := by
      ext A; simp only [mem_filter, mem_univ, true_and, hc3_cast_iff]
    rw [heq]; exact hbal_hi (p c)
  have hbo_ne6 : c3 ⟨bother, hbotherL3⟩ ≠ 6 := fun h => hbbne.symm ((hc6 _).mp h)
  let c_bo : Fin 6 := ⟨(c3 ⟨bother, hbotherL3⟩).1, by
    have hlt := (c3 ⟨bother, hbotherL3⟩).2
    have hne : (c3 ⟨bother, hbotherL3⟩).1 ≠ 6 := fun h => hbo_ne6 (Fin.ext h)
    omega⟩
  have hcbo_eq : c3 ⟨bother, hbotherL3⟩ = c_bo.castSucc := Fin.ext rfl
  have hbo_sub : bother ⊆ U c_bo := fun v hv => (hU_mem c_bo v).mpr ⟨⟨bother, hbotherL3⟩, hcbo_eq, hv⟩
  have hU_card_eq : ∀ c : Fin 6, (U c).card =
      ∑ A ∈ (Finset.univ : Finset ↑L3).filter (fun A => c3 A = c.castSucc), A.1.card := by
    intro c
    have hU_bi : U c = ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).biUnion fun A => A.1 := by
      ext v; simp only [hU_mem c v, mem_biUnion, mem_filter, mem_univ, true_and]
    rw [hU_bi]
    refine card_biUnion fun A hA B hB hne => ?_
    refine disjoint_left.mpr fun v hvA hvB =>
      hc3_proper A B hne ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hC_sizes : ∀ c : Fin 6,
      (U c).card = 3 * ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card +
        (if c = c_bo then 1 else 0) := by
    intro c
    rw [hU_card_eq c]
    let Cc := (Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc
    have hpt : ∀ A ∈ Cc, A.1.card = 3 + if A = ⟨bother, hbotherL3⟩ then 1 else 0 := fun A hA => by
      by_cases hAb : A = ⟨bother, hbotherL3⟩
      · subst hAb; simp [hbother4]
      · have hne1 : A.1 ≠ bstar := fun h => by
          have h6 := (hc6 A).mpr h; rw [(mem_filter.mp hA).2] at h6
          have hval := congrArg Fin.val h6; have hc2 := c.2; simp at hval; omega
        have hne2 : A.1 ≠ bother := fun h => hAb (Subtype.ext h)
        have hge3 := (mem_filter.mp A.2).2
        have hle3 := hb3' A.1 (mem_filter.mp A.2).1 hne1 hne2
        simp [hAb]; omega
    calc ∑ A ∈ Cc, A.1.card = ∑ A ∈ Cc, (3 + if A = ⟨bother, hbotherL3⟩ then 1 else 0) := sum_congr rfl hpt
      _ = (∑ _A ∈ Cc, 3) + ∑ A ∈ Cc, (if A = ⟨bother, hbotherL3⟩ then 1 else 0) := sum_add_distrib
      _ = 3 * Cc.card + if c = c_bo then 1 else 0 := by
        rw [sum_const, smul_eq_mul, mul_comm]; congr 1
        by_cases hc : c = c_bo
        · subst hc
          have hmem : (⟨bother, hbotherL3⟩ : ↑L3) ∈ Cc := mem_filter.mpr ⟨mem_univ _, hcbo_eq⟩
          simp [hmem]
        · have hnot : (⟨bother, hbotherL3⟩ : ↑L3) ∉ Cc := fun h => hc (by
            have h1 := (mem_filter.mp h).2; rw [hcbo_eq] at h1
            exact (Fin.ext (by have := congrArg Fin.val h1; simpa using this)).symm)
          simp [hc, hnot]
  have hw_bo : (U c_bo).card = 4 ∨ (U c_bo).card = 7 := by
    have h1 := hC_sizes c_bo; rw [if_pos rfl] at h1
    have hlo := hC_card_lo c_bo; have hhi := hC_card_hi c_bo; omega
  have hw_other : ∀ c : Fin 6, c ≠ c_bo → (U c).card = 3 ∨ (U c).card = 6 := by
    intro c hne; have h1 := hC_sizes c; rw [if_neg hne] at h1
    have hlo := hC_card_lo c; have hhi := hC_card_hi c; omega
  have hsmall_singleton : ∀ c : Fin 6, (U c).card ≤ 4 →
      ∃ A : ↑L3, c3 A = c.castSucc ∧ U c = A.1 := by
    intro c hle
    have h1 := hC_sizes c
    have hc1 : ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card = 1 := by
      have hlo := hC_card_lo c; split_ifs at h1 <;> omega
    obtain ⟨A, hAeq⟩ := card_eq_one.mp hc1
    have hAc : c3 A = c.castSucc := by
      have hm : A ∈ (Finset.univ : Finset ↑L3).filter fun B => c3 B = c.castSucc := hAeq ▸ mem_singleton_self A
      exact (mem_filter.mp hm).2
    refine ⟨A, hAc, ?_⟩
    ext v; rw [hU_mem c v]
    constructor
    · rintro ⟨B, hBc, hvB⟩
      have hBm : B ∈ ({A} : Finset ↑L3) := hAeq ▸ mem_filter.mpr ⟨mem_univ B, hBc⟩
      rw [mem_singleton.mp hBm] at hvB; exact hvB
    · intro hvA; exact ⟨A, hAc, hvA⟩
  have hbo_eq_U : (U c_bo).card = 4 → U c_bo = bother := by
    intro h4
    obtain ⟨A, hAc, hUA⟩ := hsmall_singleton c_bo (by omega)
    have hsub : bother ⊆ A.1 := hUA ▸ hbo_sub
    have hle : A.1.card ≤ 4 := by rw [← hUA]; omega
    exact hUA.trans (eq_of_subset_of_card_le hsub (by omega)).symm
  have hsmall_mem_L3 : ∀ c : Fin 6, (U c).card ≤ 4 → U c ∈ L3 := by
    intro c hle; obtain ⟨A, _, hUA⟩ := hsmall_singleton c hle; exact hUA ▸ A.2
  have hsmall_ne_bstar : ∀ c : Fin 6, (U c).card ≤ 4 → U c ≠ bstar := by
    intro c hle; obtain ⟨A, hAc, hUA⟩ := hsmall_singleton c hle
    intro heq; have h6 := (hc6 A).mpr (hUA ▸ heq); rw [hAc] at h6
    have hval := congrArg Fin.val h6; have hc2 := c.2; simp at hval; omega
  have hsmall_inj : ∀ c1 c2 : Fin 6, (U c1).card ≤ 4 → (U c2).card ≤ 4 → c1 ≠ c2 → U c1 ≠ U c2 := by
    intro c1 c2 h1 h2 hne heq
    obtain ⟨A1, hA1c, hU1⟩ := hsmall_singleton c1 h1
    obtain ⟨A2, hA2c, hU2⟩ := hsmall_singleton c2 h2
    have hAeq : A1 = A2 := Subtype.ext (hU1.symm.trans (heq.trans hU2))
    rw [hAeq] at hA1c
    have hc := hA1c.symm.trans hA2c
    exact hne (Fin.ext (by have := congrArg Fin.val hc; simpa using this))
  let n3 : ℕ := L3.card - 2
  have hL3_ge9 : 9 ≤ L3.card := hge9
  have hL3_le11 : L3.card ≤ 11 := hle11
  have hn3_lo : 7 ≤ n3 := by omega
  have hn3_hi : n3 ≤ 9 := by omega
  have hL3_card : L3.card = n3 + 2 := by omega
  have hsum_Cc : ∑ c : Fin 6, ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card = n3 + 1 := by
    have hbi : (Finset.univ : Finset (Fin 6)).biUnion
        (fun c => (Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc) =
        (Finset.univ : Finset ↑L3).erase ⟨bstar, mem_filter.mpr ⟨hbstarL, by omega⟩⟩ := by
      ext A; simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro ⟨c, hc⟩ heq; have h6 := (hc6 A).mpr (congrArg Subtype.val heq)
        rw [hc] at h6; have hval := congrArg Fin.val h6; have hc2 := c.2; simp at hval; omega
      · intro hne
        have hne6 : c3 A ≠ 6 := fun h => hne (Subtype.ext ((hc6 A).mp h))
        refine ⟨⟨(c3 A).1, by have := (c3 A).2; have : (c3 A).1 ≠ 6 := fun h => hne6 (Fin.ext h); omega⟩,
          Fin.ext rfl⟩
    have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
        (fun c => (Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc) := by
      intro c1 _ c2 _ hne
      exact disjoint_left.mpr fun A h1 h2 =>
        hne (Fin.ext (by have := congrArg Fin.val ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2); simpa using this))
    have hc := congrArg Finset.card hbi
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe] at hc
    omega
  have hsum_w : ∑ c : Fin 6, (U c).card = 3 * n3 + 4 := by
    calc ∑ c : Fin 6, (U c).card
        = ∑ c : Fin 6, (3 * ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card +
            if c = c_bo then 1 else 0) := sum_congr rfl fun c _ => hC_sizes c
      _ = 3 * (∑ c : Fin 6, ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card) +
            ∑ c : Fin 6, (if c = c_bo then 1 else 0) := by rw [sum_add_distrib, ← mul_sum]
      _ = 3 * (n3 + 1) + 1 := by rw [hsum_Cc]; simp
      _ = 3 * n3 + 4 := by omega
  have hbig_card : (Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card).card = n3 - 5 := by
    have hpt : ∀ c : Fin 6, ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c.castSucc).card =
        1 + if 6 ≤ (U c).card then 1 else 0 := fun c => by
      have h1 := hC_sizes c; have hlo := hC_card_lo c; have hhi := hC_card_hi c
      split_ifs at h1 ⊢ <;> omega
    have hs := sum_congr (s₁ := (Finset.univ : Finset (Fin 6))) rfl fun c _ => hpt c
    rw [hsum_Cc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter] at hs
    omega
  have hsmall_card : (Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4).card = 11 - n3 := by
    have hdisj : Disjoint (Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4)
        (Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card) :=
      disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hunion : (Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4) ∪
        (Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card) = Finset.univ := by
      ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : c = c_bo
      · subst h; rcases hw_bo with h4 | h7 <;> omega
      · rcases hw_other c h with h3 | h6 <;> omega
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hbig_card, card_univ, Fintype.card_fin] at hc; omega
  let d3x : Fin 13 → ℕ := fun x => (L3.filter fun b => x ∈ b).card
  let d2x : Fin 13 → ℕ := fun x => 12 - 2 * d3x x - (if x ∈ bstar then 1 else 0) - (if x ∈ bother then 1 else 0)
  have hbstar_ne : bstar.Nonempty := card_pos.mp (by omega)
  obtain ⟨s0, hs0_mem, hs0_max⟩ := Finset.exists_max_image bstar (fun x => d2x x - 5) hbstar_ne
  let small : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => (U c).card ≤ 4
  let big : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => 6 ≤ (U c).card
  let bstarNoS0 : Finset (Fin 13) := bstar.erase s0
  let base : Fin 13 → ℕ := fun v => if v ∈ bstar ∧ v ≠ s0 then 5 else 6
  let need : Fin 13 → ℕ := fun v => d2x v - base v
  let forbid0 : Fin 13 → Finset (Fin 6) := fun v => Finset.univ.filter fun c : Fin 6 => v ∈ U c
  let forbid1 : Fin 13 → Finset (Fin 6) := fun v =>
    if need v ≤ 2 ∧ (U 0).card = 7 then insert 0 (forbid0 v) else forbid0 v
  let smFree : Fin 13 → Finset (Fin 6) := fun v => small \ forbid1 v
  let forbid : Fin 13 → Finset (Fin 6) := fun v =>
    if need v = 0 then Finset.univ
    else if v ∈ bstarNoS0 ∧ need v ≤ (smFree v).card then forbid1 v ∪ big
    else forbid1 v
  let forced : Fin 13 → Finset (Fin 6) := fun v =>
    if need v = 0 then ∅
    else if v ∈ bstarNoS0 ∧ (smFree v).card < need v then smFree v
    else ∅
  have hsmall_disj : Disjoint small big :=
    disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have huCnt_eq : ∀ v : Fin 13, d3x v = (if v ∈ bstar then 1 else 0) + (forbid0 v).card := by
    intro v
    have hL3b : bstar ∈ L3 := mem_filter.mpr ⟨hbstarL, by omega⟩
    have hsplit : (L3.filter fun b => v ∈ b).card =
        (if v ∈ bstar then 1 else 0) + ((L3.erase bstar).filter fun b => v ∈ b).card := by
      by_cases hv : v ∈ bstar
      · rw [if_pos hv]
        have hmem : bstar ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨hL3b, hv⟩
        have heq : (L3.erase bstar).filter (fun b => v ∈ b) = (L3.filter fun b => v ∈ b).erase bstar := by
          ext b; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq, card_erase_of_mem hmem]; have hpos := card_pos.mpr ⟨bstar, hmem⟩; omega
      · rw [if_neg hv, zero_add]; congr 1; ext b; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hb, hvb⟩ => ⟨⟨fun h => hv (h ▸ hvb), hb⟩, hvb⟩, fun ⟨⟨_, hb⟩, hvb⟩ => ⟨hb, hvb⟩⟩
    change (L3.filter fun b => v ∈ b).card = _; rw [hsplit]; congr 1
    refine card_bij (fun b hb => ⟨(c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).1, by
        have hne6 : c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩ ≠ 6 := fun h =>
          (mem_erase.mp (mem_filter.mp hb).1).1 ((hc6 _).mp h)
        have hlt := (c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).2
        have hne' : (c3 ⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩).1 ≠ 6 := fun h => hne6 (Fin.ext h)
        omega⟩) ?_ ?_ ?_
    · intro b hb; refine mem_filter.mpr ⟨mem_univ _, (hU_mem _ v).mpr
        ⟨⟨b, (mem_erase.mp (mem_filter.mp hb).1).2⟩, Fin.ext rfl, (mem_filter.mp hb).2⟩⟩
    · intro b1 hb1 b2 hb2 heq
      have hce : c3 ⟨b1, (mem_erase.mp (mem_filter.mp hb1).1).2⟩ =
          c3 ⟨b2, (mem_erase.mp (mem_filter.mp hb2).1).2⟩ := Fin.ext (Fin.mk.inj heq)
      by_contra hne
      exact hc3_proper ⟨b1, _⟩ ⟨b2, _⟩ (fun h => hne (congrArg Subtype.val h))
        ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩⟩ hce
    · intro c hc; obtain ⟨A, hAc, hvA⟩ := (hU_mem c v).mp (mem_filter.mp hc).2
      have hne : A.1 ≠ bstar := fun h => by
        have h6 := (hc6 A).mpr h; rw [hAc] at h6
        have hval := congrArg Fin.val h6; have hc2 := c.2; simp at hval; omega
      refine ⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, A.2⟩, hvA⟩,
        Fin.ext (by have := congrArg Fin.val hAc; simpa using this)⟩
  have hforbid_disj : ∀ v, Disjoint (forced v) (forbid v) := fun v => by
    dsimp only [forced, forbid]
    by_cases h0 : need v = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : v ∈ bstarNoS0 ∧ (smFree v).card < need v
      · rw [if_pos h1, if_neg (fun h => by omega)]
        exact disjoint_sdiff_self_left
      · rw [if_neg h1]; exact disjoint_empty_left _
  have hforced_le : ∀ v, (forced v).card ≤ need v := fun v => by
    dsimp only [forced]; split_ifs with h1 h2
    · simp
    · omega
    · simp
  have hfeas : ∀ v, need v + (forbid v).card ≤ 6 := fun v => by
    dsimp only [forbid]
    by_cases h0 : need v = 0
    · rw [if_pos h0, h0, zero_add, card_univ, Fintype.card_fin]
    · rw [if_neg h0]
      by_cases h1 : v ∈ bstarNoS0 ∧ need v ≤ (smFree v).card
      · rw [if_pos h1]
        have hsub : forbid1 v ∪ big ⊆ Finset.univ \ smFree v := by
          intro c hc; refine mem_sdiff.mpr ⟨mem_univ c, fun hsf => ?_⟩
          rcases mem_union.mp hc with hf1 | hbg
          · exact (mem_sdiff.mp hsf).2 hf1
          · exact disjoint_left.mp hsmall_disj (mem_sdiff.mp hsf).1 hbg
        have hle := card_le_card hsub
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle
        have hsf6 : (smFree v).card ≤ 6 := (card_le_univ _).trans (by simp)
        omega
      · rw [if_neg h1]
        have hu := huCnt_eq v; have hd : d3x v ≤ 3 := hdeg v
        have hnf1 : need v + (forbid1 v).card ≤ 6 := by
          dsimp only [forbid1]
          split_ifs with h2
          · have hle : (insert (0 : Fin 6) (forbid0 v)).card ≤ (forbid0 v).card + 1 := card_insert_le _ _
            have hu_le2 : (forbid0 v).card ≤ 2 := by
              by_contra hgt; push Not at hgt
              dsimp only [need, d2x, base] at h0
              by_cases hvs : v = s0
              · subst hvs; by_cases hbs : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
                  simp only [hbs, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hd h0 <;> omega
              · by_cases hbs : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
                  simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hd h0 <;> omega
            omega
          · dsimp only [need, d2x, base] at h0 ⊢
            by_cases hvs : v = s0
            · subst hvs; by_cases hbs : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
                simp only [hbs, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hd h0 ⊢ <;> omega
            · by_cases hbs : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
                simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hd h0 ⊢ <;> omega
        exact hnf1
  obtain ⟨S, hVS, hminE1, hminE2, hminE4, hminE5, hminE6, hminE7, hcut_all⟩ :=
    exists_opt_schedule (fun c => (U c).card) small big hsmall_disj forbid forced need bstarNoS0
      hforbid_disj hforced_le hfeas
  obtain ⟨ord, hord_anti⟩ := exists_antitone_perm 6
    (fun c => 100 * (U c).card + (Finset.univ.filter fun v : Fin 13 => c ∈ S v).card)
  let ctx : H4Ctx := {
    L := L, L3 := L3, hL3_def := rfl, bstar := bstar, bother := bother, c3 := c3, U := U,
    n3 := n3, c_bo := c_bo, s0 := s0, S := S, ord := ord,
    hsize := hsize, hlin := hlin, hcov := hcov, hbstarL := hbstarL, hbotherL := hbotherL,
    hbbne := hbbne, hbstar4 := hbstar4, hbother4 := hbother4, hb3 := hb3', hdeg := hdeg,
    hW12 := by convert hW12, hn3_lo := hn3_lo, hn3_hi := hn3_hi, hL3_card := hL3_card,
    hc3 := hc3_proper, hc6 := hc6, hU_mem := hU_mem, hw_anti := hp_anti, hbo_sub := hbo_sub,
    hw_bo := hw_bo, hw_other := hw_other, hbo_eq_U := hbo_eq_U,
    hsmall_mem_L3 := hsmall_mem_L3, hsmall_ne_bstar := hsmall_ne_bstar, hsmall_inj := hsmall_inj,
    hsum_w := hsum_w, hbig_card := hbig_card, hsmall_card := hsmall_card,
    hs0_mem := hs0_mem, hs0_max := hs0_max, hord_anti := hord_anti
  }
  have hwbo_4 : ctx.w ctx.c_bo = 4 := by
    have hcbo_sz := hC_sizes c_bo
    rw [if_pos rfl] at hcbo_sz
    have hcard_bo : ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c_bo.castSucc).card = 1 := by
      have heq : ((Finset.univ : Finset ↑L3).filter fun A => c3 A = c_bo.castSucc) =
          ((Finset.univ : Finset ↑L3).filter fun A => c3_raw A = c3_raw ⟨bother, hbotherL3⟩) := by
        ext A; simp only [mem_filter, mem_univ, true_and, hc3_cast_iff]
        have h1 : c3_raw ⟨bother, hbotherL3⟩ = (p c_bo).castSucc := (hc3_cast_iff ⟨bother, hbotherL3⟩ c_bo).mp hcbo_eq
        rw [h1]
      rw [heq]; exact hbo_card1
    change (U c_bo).card = 4; omega
  exact ⟨ctx, ⟨⟨hVS.1, hVS.2.1, hVS.2.2, hminE1, hminE2, hminE4, hminE5, hminE6, hminE7, hcut_all⟩⟩, rfl, rfl, hwbo_4⟩


namespace H4Ctx

noncomputable section

private lemma hneed_pos_of_mem_S (ctx : H4Ctx) (opt : H4Opt ctx) {v : Fin 13} {c : Fin 6}
    (hc : c ∈ ctx.S v) : 1 ≤ ctx.need v := by
  rw [← opt.hS_card v]; exact card_pos.mpr ⟨c, hc⟩


private lemma hnot_U_of_mem_S (ctx : H4Ctx) (opt : H4Opt ctx) {v : Fin 13} {c : Fin 6}
    (hc : c ∈ ctx.S v) : v ∉ ctx.U c := by
  intro hvU
  have hpos := ctx.hneed_pos_of_mem_S opt hc
  have hcf : c ∈ ctx.forbid v := by
    dsimp only [forbid]; rw [if_neg (by omega)]
    have hf1 : c ∈ ctx.forbid1 v := by
      dsimp only [forbid1]; split_ifs
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hvU⟩)
      · exact mem_filter.mpr ⟨mem_univ _, hvU⟩
    split_ifs
    · exact mem_union_left _ hf1
    · exact hf1
  exact disjoint_left.mp (opt.hS_disj v) hc hcf


private lemma hdisj_A_U (ctx : H4Ctx) (opt : H4Opt ctx) (c : Fin 6) : Disjoint (ctx.A c) (ctx.U c) :=
  disjoint_left.mpr fun _ hvA => ctx.hnot_U_of_mem_S opt (mem_filter.mp hvA).2


private lemma hnot_forced_of_not_bstarNoS0 (ctx : H4Ctx) {v : Fin 13} (hv : v ∉ ctx.bstarNoS0) (c : Fin 6) :
    c ∉ ctx.forced v := by
  dsimp only [forced]; split_ifs with h1 h2
  · exact notMem_empty _
  · exact absurd h2.1 hv
  · exact notMem_empty _


private lemma hforbid_of_not_bstarNoS0 (ctx : H4Ctx) {v : Fin 13} (hv : v ∉ ctx.bstarNoS0)
    (hpos : 1 ≤ ctx.need v) : ctx.forbid v = ctx.forbid1 v := by
  dsimp only [forbid]; rw [if_neg (by omega), if_neg (fun h => hv h.1)]


private lemma hd3_eq0_le1 (ctx : H4Ctx) : (Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0).card ≤ 1 := by
  have hdisj : Disjoint (Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0)
      (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ ctx.L3, v ∈ b) :=
    disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨b, hbL3, hvb⟩ := (mem_filter.mp h2).2
      have hpos : 1 ≤ ctx.d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩
      have h0 : ctx.d3 v = 0 := (mem_filter.mp h1).2
      omega
  have hc := card_le_univ ((Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0) ∪
      (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ ctx.L3, v ∈ b))
  rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hc
  have := ctx.hW12; omega


private lemma hforbid1_card_le (ctx : H4Ctx) (v : Fin 13) :
    (ctx.forbid1 v).card ≤ ctx.uCnt v + (if ctx.need v ≤ 2 ∧ ctx.w 0 = 7 then 1 else 0) := by
  dsimp only [forbid1]
  split_ifs with h
  · exact (card_insert_le _ _).trans (by simp [uCnt, forbid0])
  · simp [uCnt, forbid0]


private lemma hneed_add_forbid1_ge6 (ctx : H4Ctx) (v : Fin 13) (hpos : 1 ≤ ctx.need v)
    (hge : 6 ≤ ctx.need v + (ctx.forbid1 v).card) : ctx.d3 v = 0 := by
  have hu := ctx.hd3_eq_uCnt v
  have hf := ctx.hforbid1_card_le v
  have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
  dsimp only [need, d2, base] at hpos hge hf
  by_cases hvs : v = ctx.s0
  · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
      simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos hge hf <;>
      split_ifs at hf <;> omega
  · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
      simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos hge hf <;>
      split_ifs at hf <;> omega


private lemma hload_ge_sub_kbo_of_cut_bo (ctx : H4Ctx) (opt : H4Opt ctx)
    (R : Finset (Fin 6))
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)
    {c c' : Fin 6} (hcR : c ∈ R) (hc'notR : c' ∉ R) (hw4 : ctx.w c' = 4) :
    ctx.load c ≤ ctx.load c' + ctx.k_bo := by
  have hcbo : c' = ctx.c_bo := by
    by_contra hne; rcases ctx.hw_other c' hne with h | h <;> change ctx.w c' = _ at h <;> omega
  have hUbo : ctx.U c' = ctx.bother := hcbo ▸ ctx.hbo_eq_U (hcbo ▸ hw4)
  have hsub : ctx.A c ⊆ ctx.A c' ∪ (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) := fun v hv => by
    rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR hcR hc'notR (by rw [hsmall_iff]; omega)
        v (mem_filter.mp hv).2 with hS | hU
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
    · apply mem_union_right; rw [hUbo] at hU
      have hpos := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2
      have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
      refine mem_filter.mpr ⟨hU, ?_⟩
      dsimp only [need, d2, base] at hpos
      by_cases hvs : v = ctx.s0
      · subst hvs; simp only [ctx.hs0_mem, hU, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hpos; omega
      · by_cases hbs : v ∈ ctx.bstar <;>
          simp only [hbs, hU, hvs, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte] at hpos <;> omega
  exact (card_le_card hsub).trans (card_union_le _ _)


private lemma hneed_le2_all_of_not_bstarNoS0 (ctx : H4Ctx)
    (h : ∀ v : Fin 13, v ∉ ctx.bstarNoS0 → ctx.need v ≤ 2) :
    ∀ v : Fin 13, ctx.need v ≤ 2 := by
  intro v
  by_cases hvb : v ∈ ctx.bstarNoS0
  · have hvb' := mem_erase.mp hvb
    have hs0_not : ctx.s0 ∉ ctx.bstarNoS0 := fun hm => (mem_erase.mp hm).1 rfl
    have hs0_le2 : ctx.need ctx.s0 ≤ 2 := h ctx.s0 hs0_not
    have hmax := ctx.hs0_max v hvb'.2
    have hd_v : 1 ≤ ctx.d3 v ∧ ctx.d3 v ≤ 3 := by
      have h1 := ctx.hd3_eq_uCnt v; rw [if_pos hvb'.2] at h1
      have h2 := ctx.hdeg v; change ctx.d3 v ≤ 3 at h2; omega
    have hd_s : 1 ≤ ctx.d3 ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 3 := by
      have h1 := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at h1
      have h2 := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at h2; omega
    have hds_bo : ctx.s0 ∈ ctx.bother → 2 ≤ ctx.d3 ctx.s0 := fun hbo => by
      have hsub : ({ctx.bstar, ctx.bother} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => ctx.s0 ∈ b :=
        insert_subset (mem_filter.mpr ⟨ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbstarL, by have := ctx.hbstar4; omega⟩, ctx.hs0_mem⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbotherL, by have := ctx.hbother4; omega⟩, hbo⟩))
      have hc := card_le_card hsub; rw [card_pair ctx.hbbne] at hc; exact hc
    change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
      12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
    dsimp only [need, d2, base] at hs0_le2 ⊢
    by_cases h1 : v ∈ ctx.bother <;> by_cases h2 : ctx.s0 ∈ ctx.bother
    · have := hds_bo h2; simp only [hvb'.2, hvb'.1, ctx.hs0_mem, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax hs0_le2 ⊢; omega
    · simp only [hvb'.2, hvb'.1, ctx.hs0_mem, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax hs0_le2 ⊢; omega
    · have := hds_bo h2; simp only [hvb'.2, hvb'.1, ctx.hs0_mem, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax hs0_le2 ⊢; omega
    · simp only [hvb'.2, hvb'.1, ctx.hs0_mem, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax hs0_le2 ⊢; omega
  · exact h v hvb


private lemma hsum_load_le_of_need_le2 (ctx : H4Ctx) (opt : H4Opt ctx)
    (h : ∀ v : Fin 13, ctx.need v ≤ 2) :
    ∑ c : Fin 6, ctx.load c ≤ 18 + 2 * ctx.k_bo := by
  rw [ctx.hsum_load_eq_sum_need opt.hS_card]
  let B3 := ctx.bother.filter fun v : Fin 13 => ctx.d3 v = 3
  have hB3_card : B3.card = 4 - ctx.k_bo := by
    have hdisj : Disjoint B3 (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : B3 ∪ (ctx.bother.filter fun v : Fin 13 => ctx.d3 v ≤ 2) = ctx.bother := by
      ext v; simp only [B3, mem_union, mem_filter]
      have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb; by_cases h3 : ctx.d3 v = 3; exact Or.inl ⟨hb, h3⟩; exact Or.inr ⟨hb, by omega⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, ctx.hbother4] at hc
    change B3.card + ctx.k_bo = 4 at hc; omega
  have hB3_zero : ∀ v ∈ B3, ctx.need v = 0 := fun v hv => by
    have hbo := (mem_filter.mp hv).1; have hd3 := (mem_filter.mp hv).2
    dsimp only [need, d2, base]
    by_cases hvs : v = ctx.s0
    · subst hvs; simp only [ctx.hs0_mem, hbo, hd3, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    · by_cases hbs : v ∈ ctx.bstar <;>
        simp only [hbs, hbo, hvs, hd3, ne_eq, not_false_eq_true, and_true, ↓reduceIte] <;> omega
  have hsp : ∑ v : Fin 13, ctx.need v = (∑ v ∈ B3, ctx.need v) + ∑ v ∈ Finset.univ \ B3, ctx.need v := by
    rw [← sum_sdiff (subset_univ B3), add_comm]
  have h0 : ∑ v ∈ B3, ctx.need v = 0 := sum_eq_zero hB3_zero
  have hrest : ∑ v ∈ Finset.univ \ B3, ctx.need v ≤ 2 * (13 - B3.card) := by
    calc ∑ v ∈ Finset.univ \ B3, ctx.need v
        ≤ ∑ _v ∈ Finset.univ \ B3, 2 := sum_le_sum fun v _ => h v
      _ = 2 * (Finset.univ \ B3).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = 2 * (13 - B3.card) := by rw [card_sdiff_of_subset (subset_univ B3), card_univ, Fintype.card_fin]
  have hkbo_le4 : ctx.k_bo ≤ 4 := (card_filter_le _ _).trans (le_of_eq ctx.hbother4)
  omega


private lemma hsum_load_le_of_two_zero_out (ctx : H4Ctx) (opt : H4Opt ctx)
    (R : Finset (Fin 6)) (hR2 : 2 ≤ R.card)
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)
    {c1 c2 : Fin 6} (hc1 : c1 ∉ R) (hc2 : c2 ∉ R) (hne : c1 ≠ c2)
    (hl1 : ctx.load c1 = 0) (hl2 : ctx.load c2 = 0) :
    ∑ c : Fin 6, ctx.load c ≤ 18 + 2 * ctx.k_bo := by
  apply ctx.hsum_load_le_of_need_le2 opt
  apply ctx.hneed_le2_all_of_not_bstarNoS0
  intro v hvnotb
  by_contra hgt; push Not at hgt
  have hnotS1 : c1 ∉ ctx.S v := fun h => by
    have hpos : 1 ≤ ctx.load c1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
  have hnotS2 : c2 ∉ ctx.S v := fun h => by
    have hpos : 1 ≤ ctx.load c2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
  have hdisjR : Disjoint (ctx.S v) R := by
    refine disjoint_left.mpr fun c hcS hcR => ?_
    have hnf := ctx.hnot_forced_of_not_bstarNoS0 hvnotb c
    have hf_eq : ctx.forbid v = ctx.forbid0 v := by
      rw [ctx.hforbid_of_not_bstarNoS0 hvnotb (by omega)]
      dsimp only [forbid1]; rw [if_neg (fun h => by omega)]
    have hc1U : c1 ∈ ctx.forbid0 v := by
      rcases hR c hcR v hcS hnf c1 hc1 with hS | hF
      · exact absurd hS hnotS1
      · exact hf_eq ▸ hF
    have hc2U : c2 ∈ ctx.forbid0 v := by
      rcases hR c hcR v hcS hnf c2 hc2 with hS | hF
      · exact absurd hS hnotS2
      · exact hf_eq ▸ hF
    have hu2 : 2 ≤ ctx.uCnt v := by
      have hsub : ({c1, c2} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
        insert_subset hc1U (singleton_subset_iff.mpr hc2U)
      have hc := card_le_card hsub; rw [card_pair hne] at hc; exact hc
    have hu := ctx.hd3_eq_uCnt v
    dsimp only [need, d2, base] at hgt
    by_cases hvs : v = ctx.s0
    · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;>
        simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hgt <;> omega
    · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;>
        simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hgt <;> omega
  have hsub : ctx.S v ⊆ (Finset.univ \ R) \ {c1, c2} := fun c hc =>
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hdisjR hc⟩, fun hm => by
      rcases mem_insert.mp hm with rfl | h2
      · exact hnotS1 hc
      · rw [mem_singleton.mp h2] at hc; exact hnotS2 hc⟩
  have hpair_sub : ({c1, c2} : Finset (Fin 6)) ⊆ Finset.univ \ R :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _, hc1⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hc2⟩))
  have hc := card_le_card hsub
  rw [opt.hS_card v, card_sdiff_of_subset hpair_sub, card_sdiff_of_subset (subset_univ R),
      card_univ, Fintype.card_fin, card_pair hne] at hc
  omega


private lemma hbb_need0_of_d3s0_3_kbo0 (ctx : H4Ctx) (hd3s0 : ctx.d3 ctx.s0 = 3) (hkbo0 : ctx.k_bo = 0) :
    (∀ v ∈ ctx.bstar ∪ ctx.bother, ctx.need v = 0) ∧ (∀ v : Fin 13, ctx.need v % 2 = 0) := by
  have hbb : ∀ v ∈ ctx.bstar ∪ ctx.bother, ctx.need v = 0 := by
    intro v hv
    rcases mem_union.mp hv with hbs | hbo
    · have hmax := ctx.hs0_max v hbs
      change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
        12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
      rw [if_pos hbs, if_pos ctx.hs0_mem, hd3s0] at hmax
      have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
      dsimp only [need, d2, base]
      by_cases hvs : v = ctx.s0 <;> by_cases hbo' : v ∈ ctx.bother <;> by_cases hsbo : ctx.s0 ∈ ctx.bother <;>
        simp only [hbs, hvs, hbo', hsbo, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, ↓reduceIte] at hmax ⊢ <;> omega
    · have hd3v : ctx.d3 v = 3 := by
        have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
        by_contra hne
        have hpos : 1 ≤ ctx.k_bo := card_pos.mpr ⟨v, mem_filter.mpr ⟨hbo, by omega⟩⟩
        omega
      dsimp only [need, d2, base]
      by_cases hbs : v ∈ ctx.bstar <;> by_cases hvs : v = ctx.s0 <;>
        simp only [hbs, hbo, hvs, hd3v, ne_eq, not_true_eq_false, not_false_eq_true,
          and_true, and_false, ↓reduceIte] <;> omega
  refine ⟨hbb, fun v => ?_⟩
  by_cases hmem : v ∈ ctx.bstar ∪ ctx.bother
  · rw [hbb v hmem]
  · have hnotbs : v ∉ ctx.bstar := fun h => hmem (mem_union_left _ h)
    have hnotbo : v ∉ ctx.bother := fun h => hmem (mem_union_right _ h)
    dsimp only [need, d2, base]
    simp only [hnotbs, hnotbo, false_and, ↓reduceIte]; omega


private lemma hR_ge2_of_load_ge5 (ctx : H4Ctx) (opt : H4Opt ctx)
    {c_hi : Fin 6} (hl5 : 5 ≤ ctx.load c_hi)
    (R : Finset (Fin 6)) (hhiR : c_hi ∈ R)
    (hR : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v) :
    2 ≤ R.card := by
  by_contra hlt
  have hR1 : R.card = 1 := by have := card_pos.mpr ⟨c_hi, hhiR⟩; omega
  have hReq : R = {c_hi} := by
    obtain ⟨x, hx⟩ := card_eq_one.mp hR1
    have : c_hi = x := mem_singleton.mp (hx ▸ hhiR); rw [hx, ← this]
  have hsub : ctx.A c_hi \ ctx.bstarNoS0 ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0 := by
    intro v hv
    obtain ⟨hvA, hvnb⟩ := mem_sdiff.mp hv
    have hvS : c_hi ∈ ctx.S v := (mem_filter.mp hvA).2
    have hpos := ctx.hneed_pos_of_mem_S opt hvS
    have hnf := ctx.hnot_forced_of_not_bstarNoS0 hvnb c_hi
    have hf_eq := ctx.hforbid_of_not_bstarNoS0 hvnb hpos
    have hcov : Finset.univ.erase c_hi ⊆ (ctx.S v).erase c_hi ∪ ctx.forbid1 v := fun c' hc' => by
      have hc'notR : c' ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hc').1
      rcases hR c_hi hhiR v hvS hnf c' hc'notR with hS | hF
      · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hc').1, hS⟩)
      · exact mem_union_right _ (hf_eq ▸ hF)
    have hc := (card_le_card hcov).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, card_erase_of_mem hvS, opt.hS_card v] at hc
    exact mem_filter.mpr ⟨mem_univ v, ctx.hneed_add_forbid1_ge6 v hpos (by omega)⟩
  have hcard_nb : 2 ≤ (ctx.A c_hi \ ctx.bstarNoS0).card := by
    have h1 : (ctx.bstarNoS0).card = 3 := by dsimp only [bstarNoS0]; rw [card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
    have h2 := card_sdiff_add_card_inter (ctx.A c_hi) ctx.bstarNoS0
    have h3 : (ctx.A c_hi ∩ ctx.bstarNoS0).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq h1)
    change _ = ctx.load c_hi at h2; omega
  have hle1 := (card_le_card hsub).trans ctx.hd3_eq0_le1
  omega


/-- Helper: `ctx.w (ctx.ord 5) = 3` ALWAYS! -/
private lemma hw_ord5_eq3 (ctx : H4Ctx) : ctx.w (ctx.ord 5) = 3 := by
  have hsm_ge2 : 2 ≤ ctx.small.card := by
    have h1 := ctx.hsmall_card; have h2 := ctx.hn3_hi
    have h3 : ctx.small.card = (Finset.univ.filter fun c : Fin 6 => (ctx.U c).card ≤ 4).card := rfl
    omega
  have hex3 : ∃ c : Fin 6, ctx.w c = 3 := by
    have h1 : 1 ≤ (ctx.small.erase ctx.c_bo).card := by
      have := card_erase_le (a := ctx.c_bo) (s := ctx.small)
      by_cases hm : ctx.c_bo ∈ ctx.small
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega
    obtain ⟨c, hc⟩ := card_pos.mp h1
    refine ⟨c, ?_⟩
    have hsm : ctx.w c ≤ 4 := (hsmall_iff ctx c).mp (mem_erase.mp hc).2
    rcases ctx.hw_other c (mem_erase.mp hc).1 with h | h <;> change ctx.w c = _ at h <;> omega
  obtain ⟨c3, hc3⟩ := hex3
  have hle : ctx.w (ctx.ord 5) ≤ ctx.w (ctx.ord (ctx.ord.symm c3)) := ctx.hord_w_anti (Fin.le_last _)
  rw [ctx.ord.apply_symm_apply] at hle
  rcases ctx.hw_cases (ctx.ord 5) with h | h | h | h <;> omega


set_option maxHeartbeats 800000 in
/-- Universal last-round load bound: `ctx.load (ctx.ord 5) ≤ 4`. -/
private lemma hload_last_le4 (ctx : H4Ctx) (opt : H4Opt ctx) : ctx.load (ctx.ord 5) ≤ 4 := by
  by_cases hn9 : ctx.n3 = 9
  · exact ctx.hload_le4_of_n9 opt.hS_card hn9 (ctx.ord 5)
  by_contra hgt; push Not at hgt
  let c5 := ctx.ord 5
  have hgt' : 5 ≤ ctx.load c5 := by change 5 ≤ ctx.load (ctx.ord 5); omega
  have hw5 : ctx.w c5 = 3 := ctx.hw_ord5_eq3
  have h5_sm : c5 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hL5 : 8 ≤ ctx.Lval c5 := by dsimp only [Lval]; omega
  -- Every c with w c = 3 has load c ≥ load c5 ≥ 5, hence Lval c ≥ 8!
  have hall3_ge5 : ∀ c : Fin 6, ctx.w c = 3 → 5 ≤ ctx.load c ∧ 8 ≤ ctx.Lval c := by
    intro c hw3
    have hle : ctx.load (ctx.ord 5) ≤ ctx.load (ctx.ord (ctx.ord.symm c)) :=
      ctx.hord_load_anti (Fin.le_last _) (by rw [ctx.ord.apply_symm_apply]; change ctx.w c = ctx.w c5; omega)
    rw [ctx.ord.apply_symm_apply] at hle
    exact ⟨by omega, by dsimp only [Lval]; omega⟩
  let S3 := Finset.univ.filter fun c : Fin 6 => ctx.w c = 3
  let Trest := Finset.univ \ S3
  have hS3_ge8 : ∀ c ∈ S3, 8 ≤ ctx.Lval c := fun c hc => (hall3_ge5 c (mem_filter.mp hc).2).2
  obtain ⟨R, h5R, hR_L, hR_big, hR_sm, hR_cut⟩ := opt.hcut_all c5
  -- Every c ∈ R ∩ Trest has Lval c ≥ 8 (since either c ∈ big or w c = 4 and hR_sm excludes load ≤ 3)!
  have hR_Trest_ge8 : ∀ c ∈ R ∩ Trest, 8 ≤ ctx.Lval c := by
    intro c hc
    have hcR := (mem_inter.mp hc).1
    have hcnot3 : ctx.w c ≠ 3 := fun h => (mem_sdiff.mp (mem_inter.mp hc).2).2 (mem_filter.mpr ⟨mem_univ c, h⟩)
    rcases ctx.hw_cases c with h3 | h4 | h6 | h7
    · exact absurd h3 hcnot3
    · have hge7 := hR_L c hcR
      by_contra hlt
      have heq1 : ctx.Lval c + 1 = ctx.Lval c5 := by omega
      have hld := hR_sm h5_sm c hcR (by rw [hsmall_iff]; omega) heq1
      dsimp only [Lval] at heq1; omega
    · exact hL5.trans (hR_big h5_sm c hcR (by rw [hbig_iff]; omega))
    · exact hL5.trans (hR_big h5_sm c hcR (by rw [hbig_iff]; omega))
  -- Split by (n3 = 8 vs n3 = 7) and (w c_bo = 7 vs w c_bo = 4)!
  have hn78 : ctx.n3 = 7 ∨ ctx.n3 = 8 := by have := ctx.hn3_lo; have := ctx.hn3_hi; omega
  have hS3_card : S3.card = 11 - ctx.n3 - (if ctx.w ctx.c_bo = 4 then 1 else 0) := by
    have hsm_c : ctx.small.card = 11 - ctx.n3 := ctx.hsmall_card
    by_cases hbo4 : ctx.w ctx.c_bo = 4
    · rw [if_pos hbo4]
      have heq : S3 = ctx.small.erase ctx.c_bo := by
        ext c; simp only [S3, small, mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · intro h3; exact ⟨fun h => by rw [h] at h3; omega, by omega⟩
        · rintro ⟨hne, hle4⟩; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
      rw [heq, card_erase_of_mem (by rw [hsmall_iff]; omega), hsm_c]
    · rw [if_neg hbo4, Nat.sub_zero]
      have hbo7 : ctx.w ctx.c_bo = 7 := by rcases ctx.hw_bo with h | h <;> change ctx.w _ = _ at h <;> omega
      have heq : S3 = ctx.small := by
        ext c; simp only [S3, small, mem_filter, mem_univ, true_and]
        constructor
        · intro h3; omega
        · intro hle4; have hne : c ≠ ctx.c_bo := fun h => by rw [h] at hle4; omega
          rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
      rw [heq, hsm_c]
  have hsum_L := ctx.hsum_L opt.hS_card
  have hsum_S3 : 8 * S3.card ≤ ∑ c ∈ S3, ctx.Lval c := by
    calc 8 * S3.card = ∑ _c ∈ S3, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ S3, ctx.Lval c := sum_le_sum hS3_ge8
  have hsum_w_Trest : ∑ c ∈ Trest, ctx.w c = 3 * ctx.n3 + 4 - 3 * S3.card := by
    have h1 : ∑ c ∈ S3, ctx.w c = 3 * S3.card := by
      calc ∑ c ∈ S3, ctx.w c = ∑ _c ∈ S3, 3 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
        _ = 3 * S3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsp : (∑ c ∈ Trest, ctx.w c) + ∑ c ∈ S3, ctx.w c = 3 * ctx.n3 + 4 := by
      rw [sum_sdiff (subset_univ S3)]; exact ctx.hsum_w
    omega
  have hsplit_L : ∑ c : Fin 6, ctx.Lval c = (∑ c ∈ S3, ctx.Lval c) +
      (∑ c ∈ Trest, ctx.load c) + ∑ c ∈ Trest, ctx.w c := by
    rw [add_assoc, ← sum_add_distrib, ← sum_sdiff (subset_univ S3), add_comm]; rfl
  rcases ctx.hw_bo with hbo4 | hbo7
  · -- Case w c_bo = 4 (so w 0 = 6, forbid1 = forbid0 for all v!)
    have hbo4' : ctx.w ctx.c_bo = 4 := hbo4
    have hw0_ne7 : ctx.w 0 ≠ 7 := by
      intro h7
      have h0bo : (0 : Fin 6) = ctx.c_bo := by
        by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
      rw [h0bo] at h7; omega
    have hTrest_load : ∑ c ∈ Trest, ctx.load c + ctx.k_bo ≤
        (if ctx.n3 = 7 then 4 else 3) + (if ctx.d3 ctx.s0 = 3 then 1 else 0) := by
      rw [if_pos hbo4'] at hS3_card
      rcases hn78 with hn7 | hn8
      · rw [hn7] at hS3_card hsum_w_Trest hsum_L ⊢; split_ifs at hsum_L ⊢ <;> omega
      · rw [hn8] at hS3_card hsum_w_Trest hsum_L ⊢; split_ifs at hsum_L ⊢ <;> omega
    have hbo_Trest : ctx.c_bo ∈ Trest := mem_sdiff.mpr ⟨mem_univ _, fun h => by have := (mem_filter.mp h).2; omega⟩
    have hbig_sub_Trest : ctx.big ⊆ Trest := fun c hc =>
      mem_sdiff.mpr ⟨mem_univ c, fun h => by have := (mem_filter.mp h).2; rw [hbig_iff] at hc; omega⟩
    have hTrest_eq : Trest = insert ctx.c_bo ctx.big := by
      ext c; simp only [Trest, S3, big, mem_sdiff, mem_univ, true_and, mem_filter, mem_insert]
      rcases ctx.hw_cases c with h3 | h4 | h6 | h7
      · simp [h3, show c ≠ ctx.c_bo from fun h => by rw [h] at h3; omega]
      · have : c = ctx.c_bo := by by_contra hne; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
        simp [this, hbo4']
      · simp [h6]
      · exfalso; have : c = ctx.c_bo := by by_contra hne; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
        rw [this] at h7; omega
    have hbo_not_big : ctx.c_bo ∉ ctx.big := fun h => by rw [hbig_iff] at h; omega
    have hbig_w6 : ∀ c ∈ ctx.big, ctx.w c = 6 := fun c hc => by
      have hne : c ≠ ctx.c_bo := fun h => hbo_not_big (h ▸ hc)
      rw [hbig_iff] at hc; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
    have hR_big_ge2 : ∀ c ∈ R ∩ ctx.big, 2 ≤ ctx.load c := fun c hc => by
      have h8 := hR_Trest_ge8 c (mem_inter.mpr ⟨(mem_inter.mp hc).1, hbig_sub_Trest (mem_inter.mp hc).2⟩)
      have h6 := hbig_w6 c (mem_inter.mp hc).2; dsimp only [Lval] at h8; omega
    -- Subcase A: c_bo ∉ R! Then load c_bo + k_bo ≥ load c5 ≥ 5!
    by_cases hboR : ctx.c_bo ∈ R
    · have hload_bo4 : 4 ≤ ctx.load ctx.c_bo := by
        have h8 := hR_Trest_ge8 ctx.c_bo (mem_inter.mpr ⟨hboR, hbo_Trest⟩); dsimp only [Lval] at h8; omega
      have hbig_load_sum : ∑ c ∈ ctx.big, ctx.load c + ctx.load ctx.c_bo = ∑ c ∈ Trest, ctx.load c := by
        rw [hTrest_eq, sum_insert hbo_not_big, add_comm]
      -- So ∑_{c ∈ big} load c ≤ 1 (if n3=7, d3 s0=3) or 0 (otherwise)!
      have hbig_sum_le1 : ∑ c ∈ ctx.big, ctx.load c ≤ 1 := by
        split_ifs at hTrest_load <;> omega
      -- Hence NO big color can be in R (each would need load ≥ 2)!
      have hbig_out : ∀ c ∈ ctx.big, c ∉ R := fun c hc hcR => by
        have h2 := hR_big_ge2 c (mem_inter.mpr ⟨hcR, hc⟩)
        have hle : ctx.load c ≤ ∑ x ∈ ctx.big, ctx.load x := single_le_sum (fun _ _ => Nat.zero_le _) hc
        omega
      have hbig_card : ctx.big.card = ctx.n3 - 5 := ctx.hbig_card
      -- Pick two distinct c1, c2 ∈ big (since |big| = n3 - 5 ≥ 2)!
      have h2big : 2 ≤ ctx.big.card := by have := ctx.hn3_lo; omega
      obtain ⟨c1, hc1b⟩ := card_pos.mp (by omega : 0 < ctx.big.card)
      obtain ⟨c2, hc2b'⟩ := card_pos.mp (by rw [card_erase_of_mem hc1b]; omega : 0 < (ctx.big.erase c1).card)
      have hc2ne : c2 ≠ c1 := (mem_erase.mp hc2b').1
      have hc2b : c2 ∈ ctx.big := (mem_erase.mp hc2b').2
      have hR2 : 2 ≤ R.card := by
        have hsub : ({c5, ctx.c_bo} : Finset (Fin 6)) ⊆ R := insert_subset h5R (singleton_subset_iff.mpr hboR)
        have hne5 : c5 ≠ ctx.c_bo := fun h => by rw [h] at hw5; omega
        have hc := card_le_card hsub; rw [card_pair hne5] at hc; exact hc
      by_cases hzero : ctx.load c1 = 0 ∧ ctx.load c2 = 0
      · have hle18 := ctx.hsum_load_le_of_two_zero_out opt R hR2 hR_cut (hbig_out c1 hc1b) (hbig_out c2 hc2b)
          hc2ne.symm hzero.1 hzero.2
        -- Wait: ∑ load = ∑ L - (3*n3 + 4) ≥ 8*S3.card + 4 + 4 + 6*big.card - (3*n3 + 4) = 5*S3.card + 4!
        have hlb : 5 * S3.card + 4 ≤ ∑ c : Fin 6, ctx.load c := by
          have h1 : 5 * S3.card ≤ ∑ c ∈ S3, ctx.load c := by
            calc 5 * S3.card = ∑ _c ∈ S3, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ c ∈ S3, ctx.load c := sum_le_sum fun c hc => (hall3_ge5 c (mem_filter.mp hc).2).1
          have hsp : ∑ c : Fin 6, ctx.load c = (∑ c ∈ S3, ctx.load c) + ∑ c ∈ Trest, ctx.load c := by
            rw [← sum_sdiff (subset_univ S3), add_comm]
          omega
        rw [if_pos hbo4'] at hS3_card
        rcases hn78 with hn7 | hn8
        · -- n3 = 7: S3.card = 3, hlb ≥ 19, while k_bo = 0 (since load c_bo ≥ 4 and hTrest_load ≤ 4 + 1)!
          -- Wait: if k_bo = 0 then hle18 ≤ 18 < 19! If k_bo = 1 then d3 s0 = 3 and load c_bo = 4, ∑ load = 19, wait hsum_need!
          have hk0 : ctx.k_bo = 0 := by
            by_cases hd3 : ctx.d3 ctx.s0 = 3
            · -- d3 s0 = 3, k_bo ≥ 1 ⇒ ∑ load = 19 - k_bo + 1 = 20 - k_bo; wait hTrest_load gives 4 + k_bo ≤ 5, so k_bo ≤ 1!
              -- If k_bo = 1: ∑_{big} load = 0, ALL 5 of A c5 (since d3 s0 = 3, A c5 ∩ bstarNoS0 = ∅!) are in U c1 ∩ U c2,
              -- AND U c_bo = bother, wait ∑_v need v = 19 AND every v ∈ A c5 (5 vertices) has need ≤ 2, wait:
              -- since hzero holds, ∀ v, need v ≤ 2, AND 4 - k_bo = 3 of bother have need = 0, AND ALL 4 of bstar have need = 0 (d3 s0 = 3)!
              by_contra hkpos
              have hle_all2 : ∀ v : Fin 13, ctx.need v ≤ 2 := by
                have := hle18 -- re-prove directly using bstar + bother!
                apply ctx.hneed_le2_all_of_not_bstarNoS0
                intro v hvnb; by_contra hgt2; push Not at hgt2
                have hnS1 : c1 ∉ ctx.S v := fun h => by have h1 : 1 ≤ ctx.load c1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
                have hnS2 : c2 ∉ ctx.S v := fun h => by have h1 : 1 ≤ ctx.load c2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega
                have hdisjR : Disjoint (ctx.S v) R := disjoint_left.mpr fun c hcS hcR => by
                  have hf_eq : ctx.forbid v = ctx.forbid0 v := by
                    rw [ctx.hforbid_of_not_bstarNoS0 hvnb (by omega)]; dsimp only [forbid1]; rw [if_neg (fun h => by omega)]
                  have h1U : c1 ∈ ctx.forbid0 v := (hR_cut c hcR v hcS (ctx.hnot_forced_of_not_bstarNoS0 hvnb c) c1 (hbig_out c1 hc1b)).elim (fun h => absurd h hnS1) (fun h => hf_eq ▸ h)
                  have h2U : c2 ∈ ctx.forbid0 v := (hR_cut c hcR v hcS (ctx.hnot_forced_of_not_bstarNoS0 hvnb c) c2 (hbig_out c2 hc2b)).elim (fun h => absurd h hnS2) (fun h => hf_eq ▸ h)
                  have hu2 : 2 ≤ ctx.uCnt v := by
                    have hc := card_le_card (insert_subset h1U (singleton_subset_iff.mpr h2U)); rw [card_pair hc2ne.symm] at hc; exact hc
                  have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base] at hgt2
                  by_cases hvs : v = ctx.s0
                  · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;> simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hgt2 <;> omega
                  · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hgt2 <;> omega
                have hsub : ctx.S v ⊆ (Finset.univ \ R) \ {c1, c2} := fun c hc =>
                  mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hdisjR hc⟩, fun hm => by
                    rcases mem_insert.mp hm with rfl | h2; exact hnS1 hc; rw [mem_singleton.mp h2] at hc; exact hnS2 hc⟩
                have hc := card_le_card hsub
                rw [opt.hS_card v, card_sdiff_of_subset (insert_subset (mem_sdiff.mpr ⟨mem_univ _, hbig_out c1 hc1b⟩)
                    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hbig_out c2 hc2b⟩))),
                    card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, card_pair hc2ne.symm] at hc; omega
              have hbs0 : ∀ v ∈ ctx.bstar, ctx.need v = 0 := fun v hv => by
                have hmax := ctx.hs0_max v hv
                change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
                  12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
                rw [if_pos hv, if_pos ctx.hs0_mem, hd3] at hmax
                have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; dsimp only [need, d2, base]
                by_cases hvs : v = ctx.s0 <;> by_cases h1 : v ∈ ctx.bother <;> by_cases h2 : ctx.s0 ∈ ctx.bother <;>
                  simp only [hv, hvs, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax ⊢ <;> omega
              have hsum18 : ∑ c : Fin 6, ctx.load c ≤ 18 := by
                rw [ctx.hsum_load_eq_sum_need opt.hS_card]
                have hsp : ∑ v : Fin 13, ctx.need v = (∑ v ∈ ctx.bstar, ctx.need v) + ∑ v ∈ Finset.univ \ ctx.bstar, ctx.need v := by
                  rw [← sum_sdiff (subset_univ ctx.bstar), add_comm]
                have h0 : ∑ v ∈ ctx.bstar, ctx.need v = 0 := sum_eq_zero hbs0
                have hr : ∑ v ∈ Finset.univ \ ctx.bstar, ctx.need v ≤ 18 := by
                  calc ∑ v ∈ Finset.univ \ ctx.bstar, ctx.need v ≤ ∑ _v ∈ Finset.univ \ ctx.bstar, 2 := sum_le_sum fun v _ => hle_all2 v
                    _ = 2 * (13 - 4) := by rw [sum_const, smul_eq_mul, mul_comm, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ctx.hbstar4]
                    _ = 18 := by norm_num
                omega
              omega
            · rw [if_neg hd3] at hTrest_load; rw [if_pos hn7] at hTrest_load; omega
          omega
        · -- n3 = 8: |big| = 3, hTrest_load ≤ 3 + 1 = 4, load c_bo ≥ 4 ⇒ d3 s0 = 3, k_bo = 0, load c_bo = 4,
          -- ∑_{big} load = 0, so ALL 3 big colors have load = 0!
          -- Wait: if n3 = 8 and d3 s0 = 3 and k_bo = 0, then S3.card = 2, hlb = 5*2 + 4 = 14, ∑ load = 14!
          -- Every v ∈ A c5 (5 vertices, ALL in V_rem since bstar ∪ bother has need = 0!) is in U c1 ∩ U c2 ∩ U c3 (3 big colors!),
          -- giving uCnt v ≥ 3 ⇒ need v = 0, CONTRADICTION!
          have hd3 : ctx.d3 ctx.s0 = 3 := by by_contra hne; rw [if_neg (show ctx.n3 ≠ 7 by omega), if_neg hne] at hTrest_load; omega
          have hk0 : ctx.k_bo = 0 := by rw [if_neg (show ctx.n3 ≠ 7 by omega), if_pos hd3] at hTrest_load; omega
          have hbig0 : ∀ c ∈ ctx.big, ctx.load c = 0 := fun c hc => by
            have hle : ctx.load c ≤ ∑ x ∈ ctx.big, ctx.load x := single_le_sum (fun _ _ => Nat.zero_le _) hc
            rw [if_neg (show ctx.n3 ≠ 7 by omega), if_pos hd3] at hTrest_load; omega
          obtain ⟨v0, hv0A⟩ := card_pos.mp (by change 0 < ctx.load c5; omega : 0 < (ctx.A c5).card)
          have hv0S : c5 ∈ ctx.S v0 := (mem_filter.mp hv0A).2
          have hv0_pos := ctx.hneed_pos_of_mem_S opt hv0S
          have hv0_notbb : v0 ∉ ctx.bstar ∪ ctx.bother := fun h => by
            have := (ctx.hbb_need0_of_d3s0_3_kbo0 hd3 hk0).1 v0 h; omega
          have hv0_nb : v0 ∉ ctx.bstarNoS0 := fun h => hv0_notbb (mem_union_left _ (mem_erase.mp h).2)
          have hbig_sub_f0 : ctx.big ⊆ ctx.forbid0 v0 := fun c hc => by
            have hnS : c ∉ ctx.S v0 := fun h => by
              have h1 : 1 ≤ ctx.load c := card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ _, h⟩⟩
              have := hbig0 c hc; omega
            rcases hR_cut c5 h5R v0 hv0S (ctx.hnot_forced_of_not_bstarNoS0 hv0_nb c5) c (hbig_out c hc) with hS | hF
            · exact absurd hS hnS
            · rw [ctx.hforbid_of_not_bstarNoS0 hv0_nb hv0_pos] at hF
              dsimp only [forbid1] at hF; rw [if_neg (fun h => hw0_ne7 h.2)] at hF; exact hF
          have hu3 : 3 ≤ ctx.uCnt v0 := by
            have hc := card_le_card hbig_sub_f0; rw [hbig_card, hn8] at hc; exact hc
          have hu := ctx.hd3_eq_uCnt v0; dsimp only [need, d2, base] at hv0_pos
          have hnb1 : v0 ∉ ctx.bstar := fun h => hv0_notbb (mem_union_left _ h)
          have hnb2 : v0 ∉ ctx.bother := fun h => hv0_notbb (mem_union_right _ h)
          simp only [hnb1, hnb2, false_and, ↓reduceIte] at hu hv0_pos; omega
      · -- Not both c1, c2 have load 0 ⇒ n3 = 7, d3 s0 = 3, k_bo = 0, load c_bo = 4, ∑_{big} load = 1!
        have hn7 : ctx.n3 = 7 := by
          rcases hn78 with h | h; exact h
          exfalso; have hsum0 : ∑ c ∈ ctx.big, ctx.load c = 0 := by
            rw [if_neg (show ctx.n3 ≠ 7 by omega)] at hTrest_load; split_ifs at hTrest_load <;> omega
          have h1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc1b; omega
          have h2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc2b; omega
          exact hzero ⟨h1, h2⟩
        have hd3 : ctx.d3 ctx.s0 = 3 := by
          by_contra hne; rw [if_pos hn7, if_neg hne] at hTrest_load
          have h1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc1b; omega
          have h2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc2b; omega
          exact hzero ⟨h1, h2⟩
        have hk0 : ctx.k_bo = 0 := by
          by_contra hk; rw [if_pos hn7, if_pos hd3] at hTrest_load
          have h1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc1b; omega
          have h2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc2b; omega
          exact hzero ⟨h1, h2⟩
        -- So n3 = 7, d3 s0 = 3, k_bo = 0, ∑ load = 20, load c1 + load c2 = 1!
        -- Thus ALL 5 vertices of A c5 are outside bstar ∪ bother (|V_rem| ≤ 6), and at least 4 of them are in U c1 ∩ U c2 (need ≤ 2),
        -- and ALL 5 of them are in U c_zero (need ≤ 4), plus at most 1 remaining vertex in V_rem (need ≤ 6):
        -- ∑ need ≤ 4*2 + 1*4 + 1*6 = 18 < 20!
        have hbb0 := (ctx.hbb_need0_of_d3s0_3_kbo0 hd3 hk0).1
        have hsum20 : ∑ v : Fin 13, ctx.need v = 20 := by
          have := ctx.hsum_need; rw [hn7, hk0, if_pos hd3] at this; omega
        have hc12_sum : ctx.load c1 + ctx.load c2 ≤ 1 := by
          have hsub : ({c1, c2} : Finset (Fin 6)) ⊆ ctx.big := insert_subset hc1b (singleton_subset_iff.mpr hc2b)
          have hs := sum_le_sum_of_subset_of_nonneg (f := ctx.load) hsub (fun _ _ _ => Nat.zero_le _)
          rw [sum_pair hc2ne.symm] at hs; omega
        -- Every v ∈ A c5 has c1 ∈ S v ∨ v ∈ U c1 AND c2 ∈ S v ∨ v ∈ U c2!
        have hA5_cut : ∀ v ∈ ctx.A c5, (c1 ∈ ctx.S v ∨ v ∈ ctx.U c1) ∧ (c2 ∈ ctx.S v ∨ v ∈ ctx.U c2) := by
          intro v hvA
          have hvS : c5 ∈ ctx.S v := (mem_filter.mp hvA).2
          have hpos := ctx.hneed_pos_of_mem_S opt hvS
          have hnb : v ∉ ctx.bstarNoS0 := fun h => by
            have := hbb0 v (mem_union_left _ (mem_erase.mp h).2); omega
          have hf0 : ctx.forbid v = ctx.forbid0 v := by
            rw [ctx.hforbid_of_not_bstarNoS0 hnb hpos]; dsimp only [forbid1]; rw [if_neg (fun h => hw0_ne7 h.2)]
          constructor
          · rcases hR_cut c5 h5R v hvS (ctx.hnot_forced_of_not_bstarNoS0 hnb c5) c1 (hbig_out c1 hc1b) with hS | hF
            · exact Or.inl hS
            · have hf : c1 ∈ ctx.forbid0 v := hf0 ▸ hF; exact Or.inr (mem_filter.mp hf).2
          · rcases hR_cut c5 h5R v hvS (ctx.hnot_forced_of_not_bstarNoS0 hnb c5) c2 (hbig_out c2 hc2b) with hS | hF
            · exact Or.inl hS
            · have hf : c2 ∈ ctx.forbid0 v := hf0 ▸ hF; exact Or.inr (mem_filter.mp hf).2
        -- Let B_both = (A c5) \ (A c1 ∪ A c2): card ≥ 5 - 1 = 4, every v ∈ B_both has need v ≤ 2!
        let B_both := ctx.A c5 \ (ctx.A c1 ∪ ctx.A c2)
        have hBb_ge4 : 4 ≤ B_both.card := by
          have h1 := card_sdiff_add_card_inter (ctx.A c5) (ctx.A c1 ∪ ctx.A c2)
          have h2 : (ctx.A c5 ∩ (ctx.A c1 ∪ ctx.A c2)).card ≤ 1 :=
            (card_le_card inter_subset_right).trans ((card_union_le _ _).trans hc12_sum)
          change B_both.card + (ctx.A c5 ∩ (ctx.A c1 ∪ ctx.A c2)).card = ctx.load c5 at h1; omega
        have hBb_le2 : ∀ v ∈ B_both, ctx.need v ≤ 2 := fun v hv => by
          obtain ⟨hv5, hvnot⟩ := mem_sdiff.mp hv
          have hc := hA5_cut v hv5
          have hvU1 : v ∈ ctx.U c1 := hc.1.resolve_left (fun h => hvnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
          have hvU2 : v ∈ ctx.U c2 := hc.2.resolve_left (fun h => hvnot (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
          have hu2 : 2 ≤ ctx.uCnt v := by
            have hsub : ({c1, c2} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hvU1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvU2⟩))
            have hcd := card_le_card hsub; rw [card_pair hc2ne.symm] at hcd; exact hcd
          have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base]
          by_cases hvs : v = ctx.s0
          · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;> simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu ⊢ <;> omega
          · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu ⊢ <;> omega
        have hA5_le4 : ∀ v ∈ ctx.A c5, ctx.need v ≤ 4 := fun v hv => by
          have hc := hA5_cut v hv
          have hu1 : 1 ≤ ctx.uCnt v := by
            rcases (show ctx.load c1 = 0 ∨ ctx.load c2 = 0 by omega) with hz | hz
            · have hvU : v ∈ ctx.U c1 := hc.1.resolve_left (fun h => by have h1 : 1 ≤ ctx.load c1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega)
              exact card_pos.mpr ⟨c1, mem_filter.mpr ⟨mem_univ _, hvU⟩⟩
            · have hvU : v ∈ ctx.U c2 := hc.2.resolve_left (fun h => by have h1 : 1 ≤ ctx.load c2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega)
              exact card_pos.mpr ⟨c2, mem_filter.mpr ⟨mem_univ _, hvU⟩⟩
          have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base]
          by_cases hvs : v = ctx.s0
          · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;> simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu ⊢ <;> omega
          · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu ⊢ <;> omega
        -- Sum need over (bstar ∪ bother), B_both, A c5 \ B_both, and V_rem \ A c5!
        let Vrem := Finset.univ \ (ctx.bstar ∪ ctx.bother)
        have hVrem_le6 : Vrem.card ≤ 6 := by
          have hbb7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
            have := card_union_add_card_inter ctx.bstar ctx.bother
            have := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
            have := ctx.hbstar4; have := ctx.hbother4; omega
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
        have hA5_sub_Vrem : ctx.A c5 ⊆ Vrem := fun v hv =>
          mem_sdiff.mpr ⟨mem_univ v, fun h => by have := hbb0 v h; have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv).2; omega⟩
        have hsum_Vrem : ∑ v : Fin 13, ctx.need v = ∑ v ∈ Vrem, ctx.need v := by
          rw [← sum_sdiff (subset_univ (ctx.bstar ∪ ctx.bother)), sum_eq_zero hbb0, add_zero]
        have hsum_A5 : ∑ v ∈ ctx.A c5, ctx.need v ≤ 2 * B_both.card + 4 * (ctx.A c5 \ B_both).card := by
          have hspA : (∑ v ∈ ctx.A c5 \ B_both, ctx.need v) + ∑ v ∈ B_both, ctx.need v = ∑ v ∈ ctx.A c5, ctx.need v :=
            sum_sdiff (sdiff_subset : B_both ⊆ ctx.A c5)
          have h1 : ∑ v ∈ B_both, ctx.need v ≤ 2 * B_both.card :=
            (sum_le_sum hBb_le2).trans (by rw [sum_const, smul_eq_mul, mul_comm])
          have h2 : ∑ v ∈ ctx.A c5 \ B_both, ctx.need v ≤ 4 * (ctx.A c5 \ B_both).card :=
            (sum_le_sum fun v hv => hA5_le4 v (mem_sdiff.mp hv).1).trans (by rw [sum_const, smul_eq_mul, mul_comm])
          linarith
        have hsum_rest : ∑ v ∈ Vrem \ ctx.A c5, ctx.need v ≤ 6 * (Vrem \ ctx.A c5).card :=
          (sum_le_sum fun v _ => by
            have h1 : ctx.need v = (ctx.S v).card := (opt.hS_card v).symm
            have h2 : (ctx.S v).card ≤ 6 := (card_le_univ (ctx.S v)).trans (by simp)
            exact h1.le.trans h2).trans
            (by rw [sum_const, smul_eq_mul, mul_comm])
        rw [hsum_Vrem, ← sum_sdiff hA5_sub_Vrem] at hsum20
        have hc1 : (ctx.A c5 \ B_both).card + B_both.card = ctx.load c5 := by
          have := card_sdiff_add_card_eq_card (sdiff_subset : B_both ⊆ ctx.A c5)
          exact this
        have hc2 : (Vrem \ ctx.A c5).card + ctx.load c5 = Vrem.card :=
          card_sdiff_add_card_eq_card hA5_sub_Vrem
        omega
    · -- Subcase B: c_bo ∉ R! Then load c_bo + k_bo ≥ load c5 ≥ 5!
      have hbo_lb : 5 ≤ ctx.load ctx.c_bo + ctx.k_bo :=
        hgt'.trans (ctx.hload_ge_sub_kbo_of_cut_bo opt R hR_cut h5R hboR hbo4')
      have hbig_sum_eq : ∑ c ∈ ctx.big, ctx.load c + ctx.load ctx.c_bo = ∑ c ∈ Trest, ctx.load c := by
        rw [hTrest_eq, sum_insert hbo_not_big, add_comm]
      -- Wait: hTrest_load says ∑_{big} load + load c_bo + k_bo ≤ (4 or 3) + (1 if d3 s0 = 3 else 0)!
      -- Since load c_bo + k_bo ≥ 5, THIS IMMEDIATELY FORCES n3 = 7, d3 s0 = 3, ∑_{big} load = 0, load c_bo + k_bo = 5!
      have hn7 : ctx.n3 = 7 := by rcases hn78 with h | h; exact h; split_ifs at hTrest_load <;> omega
      have hd3 : ctx.d3 ctx.s0 = 3 := by by_contra hne; rw [if_pos hn7, if_neg hne] at hTrest_load; omega
      have hbig_sum0 : ∑ c ∈ ctx.big, ctx.load c = 0 := by rw [if_pos hn7, if_pos hd3] at hTrest_load; omega
      have hbig_out : ∀ c ∈ ctx.big, c ∉ R := fun c hc hcR => by
        have h2 := hR_big_ge2 c (mem_inter.mpr ⟨hcR, hc⟩)
        have hle := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc; omega
      have hbig_card : ctx.big.card = 2 := by have h1 : ctx.big.card = ctx.n3 - 5 := ctx.hbig_card; omega
      obtain ⟨c1, hc1b⟩ := card_pos.mp (by omega : 0 < ctx.big.card)
      obtain ⟨c2, hc2b'⟩ := card_pos.mp (by rw [card_erase_of_mem hc1b]; omega : 0 < (ctx.big.erase c1).card)
      have hc2ne : c2 ≠ c1 := (mem_erase.mp hc2b').1
      have hc2b : c2 ∈ ctx.big := (mem_erase.mp hc2b').2
      have hl1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc1b; omega
      have hl2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hc2b; omega
      -- Every v ∈ A c5 is outside bstar (since d3 s0 = 3 ⇒ bstar has need 0!) AND in U c1 ∩ U c2!
      -- Therefore v ∉ U c_bo = bother (otherwise uCnt v ≥ 3 ⇒ d3 v ≥ 3 ⇒ need v = 0)!
      have hbs0 : ∀ v ∈ ctx.bstar, ctx.need v = 0 := fun v hv => by
        have hmax := ctx.hs0_max v hv
        change 12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0) - 5 ≤
          12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0) - 5 at hmax
        rw [if_pos hv, if_pos ctx.hs0_mem, hd3] at hmax
        have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; dsimp only [need, d2, base]
        by_cases hvs : v = ctx.s0 <;> by_cases h1 : v ∈ ctx.bother <;> by_cases h2 : ctx.s0 ∈ ctx.bother <;>
          simp only [hv, hvs, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ↓reduceIte] at hmax ⊢ <;> omega
      have hA5_sub_Abo : ctx.A c5 ⊆ ctx.A ctx.c_bo := by
        intro v hvA
        have hvS : c5 ∈ ctx.S v := (mem_filter.mp hvA).2
        have hpos := ctx.hneed_pos_of_mem_S opt hvS
        have hnb : v ∉ ctx.bstarNoS0 := fun h => by have := hbs0 v (mem_erase.mp h).2; omega
        have hf0 : ctx.forbid v = ctx.forbid0 v := by
          rw [ctx.hforbid_of_not_bstarNoS0 hnb hpos]; dsimp only [forbid1]; rw [if_neg (fun h => hw0_ne7 h.2)]
        have hvU1 : v ∈ ctx.U c1 := (hR_cut c5 h5R v hvS (ctx.hnot_forced_of_not_bstarNoS0 hnb c5) c1 (hbig_out c1 hc1b)).elim
          (fun h => by have h1 : 1 ≤ ctx.load c1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega)
          (fun h => by have hf : c1 ∈ ctx.forbid0 v := hf0 ▸ h; exact (mem_filter.mp hf).2)
        have hvU2 : v ∈ ctx.U c2 := (hR_cut c5 h5R v hvS (ctx.hnot_forced_of_not_bstarNoS0 hnb c5) c2 (hbig_out c2 hc2b)).elim
          (fun h => by have h1 : 1 ≤ ctx.load c2 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, h⟩⟩; omega)
          (fun h => by have hf : c2 ∈ ctx.forbid0 v := hf0 ▸ h; exact (mem_filter.mp hf).2)
        have hvnotbo : v ∉ ctx.U ctx.c_bo := fun hvUbo => by
          have hsub : ({c1, c2, ctx.c_bo} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hvU1⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ _, hvU2⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvUbo⟩)))
          have hne1 : c1 ≠ ctx.c_bo := fun h => hbo_not_big (h ▸ hc1b)
          have hne2 : c2 ≠ ctx.c_bo := fun h => hbo_not_big (h ▸ hc2b)
          have hcd := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hc2ne.symm, hne1]), card_pair hne2] at hcd
          change 3 ≤ ctx.uCnt v at hcd
          have hu := ctx.hd3_eq_uCnt v; dsimp only [need, d2, base] at hpos
          by_cases hvs : v = ctx.s0
          · subst hvs; by_cases hbo : ctx.s0 ∈ ctx.bother <;> simp only [ctx.hs0_mem, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hu hpos <;> omega
          · by_cases hbs : v ∈ ctx.bstar <;> by_cases hbo : v ∈ ctx.bother <;> simp only [hbs, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hu hpos <;> omega
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut h5R hboR (by rw [hsmall_iff]; omega) v hvS with hS | hU
        · exact mem_filter.mpr ⟨mem_univ v, hS⟩
        · exact absurd hU hvnotbo
      have hload_bo5 : 5 ≤ ctx.load ctx.c_bo := hgt'.trans (card_le_card hA5_sub_Abo)
      have hk0 : ctx.k_bo = 0 := by rw [if_pos hn7, if_pos hd3] at hTrest_load; omega
      have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt hgt' R h5R hR_cut
      have hle18 := ctx.hsum_load_le_of_two_zero_out opt R hR2 hR_cut (hbig_out c1 hc1b) (hbig_out c2 hc2b)
        hc2ne.symm hl1 hl2
      have hsum20 : ∑ c : Fin 6, ctx.load c = 20 := by
        rw [ctx.hsum_load_eq_sum_need opt.hS_card]; have := ctx.hsum_need; rw [hn7, hk0, if_pos hd3] at this; omega
      omega
  · -- Case w c_bo = 7!
    have hbo7' : ctx.w ctx.c_bo = 7 := hbo7
    rw [if_neg (show ctx.w ctx.c_bo ≠ 4 by omega), Nat.sub_zero] at hS3_card
    rcases hn78 with hn7 | hn8
    · -- n3 = 7 [7,6,3,3,3,3]: S3.card = 4, 8*4 + 13 = 45!
      -- Forces ∑ L = 45, d3 s0 = 3, k_bo = 0, load c = 0 for BOTH c ∈ big = Trest!
      rw [hn7] at hS3_card hsum_w_Trest hsum_L
      have hd3 : ctx.d3 ctx.s0 = 3 := by by_contra hne; rw [if_neg hne] at hsum_L; omega
      have hk0 : ctx.k_bo = 0 := by rw [if_pos hd3] at hsum_L; omega
      have hTrest0 : ∑ c ∈ Trest, ctx.load c = 0 := by rw [if_pos hd3, hk0] at hsum_L; omega
      have hTrest_eq : Trest = ctx.big := by
        ext c; simp only [Trest, S3, big, mem_sdiff, mem_univ, true_and, mem_filter]
        rcases ctx.hw_cases c with h3 | h4 | h6 | h7
        · simp [h3]
        · have : c = ctx.c_bo := by by_contra hne; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
          rw [this] at h4; omega
        · simp [h6]
        · simp [h7]
      have hbig_out : ∀ c ∈ ctx.big, c ∉ R := fun c hc hcR => by
        have h8 := hR_Trest_ge8 c (mem_inter.mpr ⟨hcR, hTrest_eq ▸ hc⟩)
        have hl0 : ctx.load c = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) (hTrest_eq ▸ hc); omega
        have hw7 : ctx.w c ≤ 7 := by rcases ctx.hw_cases c with h | h | h | h <;> omega
        dsimp only [Lval] at h8; omega
      have hbig_card : ctx.big.card = 2 := by have h1 : ctx.big.card = ctx.n3 - 5 := ctx.hbig_card; omega
      obtain ⟨c1, hc1b⟩ := card_pos.mp (by omega : 0 < ctx.big.card)
      obtain ⟨c2, hc2b'⟩ := card_pos.mp (by rw [card_erase_of_mem hc1b]; omega : 0 < (ctx.big.erase c1).card)
      have hc2ne : c2 ≠ c1 := (mem_erase.mp hc2b').1
      have hc2b : c2 ∈ ctx.big := (mem_erase.mp hc2b').2
      have hl1 : ctx.load c1 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) (hTrest_eq ▸ hc1b); omega
      have hl2 : ctx.load c2 = 0 := by have := single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) (hTrest_eq ▸ hc2b); omega
      have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt hgt' R h5R hR_cut
      have hle18 := ctx.hsum_load_le_of_two_zero_out opt R hR2 hR_cut (hbig_out c1 hc1b) (hbig_out c2 hc2b)
        hc2ne.symm hl1 hl2
      have hsum20 : ∑ c : Fin 6, ctx.load c = 20 := by
        rw [ctx.hsum_load_eq_sum_need opt.hS_card]; have := ctx.hsum_need; rw [hn7, hk0, if_pos hd3] at this; omega
      omega
    · -- n3 = 8 [7,6,6,3,3,3]: S3.card = 3, 8*3 + 19 = 43 > 42! INSTANT CONTRADICTION!
      rw [hn8] at hS3_card hsum_w_Trest hsum_L
      split_ifs at hsum_L <;> omega


/-- Deficit sum for `n3 = 7`: `∑ v, (3 - d3 v) = 10`. -/
private lemma hsum_def_n7 (ctx : H4Ctx) (hn7 : ctx.n3 = 7) :
    ∑ v : Fin 13, (3 - ctx.d3 v) = 10 := by
  have hd3 := ctx.hsum_d3; rw [hn7] at hd3
  have hle : ∀ v ∈ (Finset.univ : Finset (Fin 13)), ctx.d3 v ≤ 3 := fun v _ => ctx.hdeg v
  have hadd : (∑ v : Fin 13, (3 - ctx.d3 v)) + ∑ v : Fin 13, ctx.d3 v = ∑ _v : Fin 13, (3 : ℕ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel (hle v (mem_univ v))
  rw [hd3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd; omega


/-- Total load bounds for `n3 = 7`: `∑ load ≤ 20`, and `∑ load + k_bo = 19 + [d3 s0 = 3]`. -/
private lemma hsum_load_n7 (ctx : H4Ctx) (opt : H4Opt ctx) (hn7 : ctx.n3 = 7) :
    (∑ c : Fin 6, ctx.load c) + ctx.k_bo = 19 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) ∧
    (∑ c : Fin 6, ctx.load c ≤ 20) ∧
    (ctx.d3 ctx.s0 ≤ 2 → ∑ c : Fin 6, ctx.load c ≤ 19) := by
  have h1 := ctx.hsum_need
  rw [← ctx.hsum_load_eq_sum_need opt.hS_card, hn7] at h1
  refine ⟨by omega, ?_, ?_⟩
  · split_ifs at h1 <;> omega
  · intro h2; rw [if_neg (by omega)] at h1; omega


/-- Any vertex with `1 ≤ need v` has `d3 v ≤ 2`. -/
private lemma hd3_le2_of_need_pos (ctx : H4Ctx) {v : Fin 13} (hpos : 1 ≤ ctx.need v) : ctx.d3 v ≤ 2 := by
  by_contra h; push Not at h
  have hd3 : ctx.d3 v = 3 := by have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
  dsimp only [need, d2, base] at hpos; rw [hd3] at hpos
  by_cases h3 : v = ctx.s0
  · subst h3; by_cases h1 : ctx.s0 ∈ ctx.bstar <;> by_cases h2 : ctx.s0 ∈ ctx.bother <;> simp_all
  · by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v ∈ ctx.bother <;> simp_all


/-- If `d3 s0 = 3`, then every vertex in `bstar` has `need v = 0`. -/
private lemma hneed0_of_d3s0_3 (ctx : H4Ctx) (hd3 : ctx.d3 ctx.s0 = 3) :
    ∀ v ∈ ctx.bstar, ctx.need v = 0 := fun v hv => by
  have hmax := ctx.hs0_max v hv
  dsimp only at hmax
  change (12 - 2 * ctx.d3 v - (if v ∈ ctx.bstar then 1 else 0) - (if v ∈ ctx.bother then 1 else 0)) - 5 ≤
    (12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0)) - 5 at hmax
  have hs0 : (12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) -
      (if ctx.s0 ∈ ctx.bother then 1 else 0)) - 5 = 0 := by
    rw [hd3, if_pos ctx.hs0_mem]; split_ifs <;> omega
  rw [hs0, if_pos hv] at hmax
  dsimp only [need, d2, base]; rw [if_pos hv]; split_ifs at hmax ⊢ <;> omega


/-- If `v ∉ bother`, then `need v` has exact value `6 - 2 * d3 v` (or `5 - 2 * d3 v` when `v = s0`). -/
private lemma hneed_parity_not_bother (ctx : H4Ctx) {v : Fin 13} (hnb : v ∉ ctx.bother) :
    (v = ctx.s0 → ctx.need v = 5 - 2 * ctx.d3 v) ∧
    (v ≠ ctx.s0 → ctx.need v = 6 - 2 * ctx.d3 v) := by
  constructor
  · intro h; subst h; dsimp only [need, d2, base]
    rw [if_pos ctx.hs0_mem, if_neg hnb, if_neg (by simp)]; omega
  · intro h; dsimp only [need, d2, base]
    by_cases hbs : v ∈ ctx.bstar
    · rw [if_pos hbs, if_neg hnb, if_pos ⟨hbs, h⟩]; omega
    · rw [if_neg hbs, if_neg hnb, if_neg (by tauto)]; omega


/-- If `v ∈ bstar` and `1 ≤ uCnt v`, then `2 ≤ d3 v`, `need s0 ≤ 1`, and `∀ u ∈ bstarNoS0, need u ≤ 2`. -/
private lemma hneed_le2_of_uCnt_s0_pos (ctx : H4Ctx) (hu : 1 ≤ ctx.uCnt ctx.s0) :
    2 ≤ ctx.d3 ctx.s0 ∧ ctx.need ctx.s0 ≤ 1 ∧ ∀ u ∈ ctx.bstarNoS0, ctx.need u ≤ 2 := by
  have hd : ctx.d3 ctx.s0 = 1 + ctx.uCnt ctx.s0 := by
    have := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at this; exact this
  have hd2 : 2 ≤ ctx.d3 ctx.s0 := by omega
  have hns0 : ctx.need ctx.s0 ≤ 1 := by
    dsimp only [need, d2, base]; rw [if_pos ctx.hs0_mem]; split_ifs <;> omega
  refine ⟨hd2, hns0, fun u hu_mem => ?_⟩
  have hubs : u ∈ ctx.bstar := (mem_erase.mp hu_mem).2
  have hune : u ≠ ctx.s0 := (mem_erase.mp hu_mem).1
  have hmax := ctx.hs0_max u hubs
  dsimp only at hmax
  change (12 - 2 * ctx.d3 u - (if u ∈ ctx.bstar then 1 else 0) - (if u ∈ ctx.bother then 1 else 0)) - 5 ≤
    (12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) - (if ctx.s0 ∈ ctx.bother then 1 else 0)) - 5 at hmax
  dsimp only [need, d2, base]
  simp only [hubs, hune, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
  have hs0_ub : (12 - 2 * ctx.d3 ctx.s0 - (if ctx.s0 ∈ ctx.bstar then 1 else 0) -
      (if ctx.s0 ∈ ctx.bother then 1 else 0)) - 5 ≤ 2 := by
    rw [if_pos ctx.hs0_mem]; split_ifs <;> omega
  rw [if_pos hubs] at hmax
  by_cases hbo : u ∈ ctx.bother
  · rw [if_pos hbo] at hmax ⊢; omega
  · rw [if_neg hbo] at hmax ⊢; omega


/-- For `n3 = 7` (`small.card = 4`), every `v ∈ bstarNoS0` with `1 ≤ need v` has `need v ≤ (smFree v).card`,
    so `big ⊆ forbid v` and `forced v = ∅`. -/
private lemma hbig_sub_forbid_n7 (ctx : H4Ctx) (hn7 : ctx.n3 = 7) :
    (∀ v ∈ ctx.bstarNoS0, 1 ≤ ctx.need v → ctx.need v ≤ (ctx.smFree v).card ∧ ctx.big ⊆ ctx.forbid v) ∧
    (∀ v : Fin 13, ctx.forced v = ∅) ∧
    (∀ opt : H4Opt ctx, ∀ b ∈ ctx.big, ∀ v ∈ ctx.A b, v ∉ ctx.bstarNoS0) := by
  have hsm4 : ctx.small.card = 4 := by have := ctx.hsmall_card; rw [hn7] at this; exact this
  have hmain : ∀ v ∈ ctx.bstarNoS0, 1 ≤ ctx.need v → ctx.need v ≤ (ctx.smFree v).card ∧ ctx.big ⊆ ctx.forbid v := by
    intro v hvb0 hpos
    have hvbs : v ∈ ctx.bstar := (mem_erase.mp hvb0).2
    have hvne : v ≠ ctx.s0 := (mem_erase.mp hvb0).1
    have hdu : ctx.d3 v = 1 + ctx.uCnt v := by
      have := ctx.hd3_eq_uCnt v; rw [if_pos hvbs] at this; exact this
    have hsm_sub : ctx.small ∩ ctx.forbid1 v ⊆ ctx.forbid0 v := fun x hx => by
      have hxsm := (mem_inter.mp hx).1; have hxf := (mem_inter.mp hx).2
      dsimp only [forbid1] at hxf; split_ifs at hxf with h0
      · rcases mem_insert.mp hxf with rfl | h0'
        · rw [hsmall_iff] at hxsm; omega
        · exact h0'
      · exact hxf
    have hint_le : (ctx.small ∩ ctx.forbid1 v).card ≤ ctx.uCnt v := card_le_card hsm_sub
    have hsp := card_sdiff_add_card_inter ctx.small (ctx.forbid1 v)
    change (ctx.smFree v).card + (ctx.small ∩ ctx.forbid1 v).card = ctx.small.card at hsp
    have hneed_le : ctx.need v ≤ 4 - ctx.uCnt v := by
      dsimp only [need, d2, base]
      simp only [hvbs, hvne, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
      by_cases hbo : v ∈ ctx.bother
      · rw [if_pos hbo]; omega
      · rw [if_neg hbo]; omega
    have hle : ctx.need v ≤ (ctx.smFree v).card := by omega
    refine ⟨hle, fun b hb => ?_⟩
    dsimp only [forbid]; rw [if_neg (by omega), if_pos ⟨hvb0, hle⟩]
    exact mem_union_right _ hb
  refine ⟨hmain, fun v => ?_, fun opt b hb v hv hvb0 => ?_⟩
  · dsimp only [forced]
    by_cases h0 : ctx.need v = 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      by_cases hvb0 : v ∈ ctx.bstarNoS0
      · have hle := (hmain v hvb0 (by omega)).1
        rw [if_neg (by omega)]
      · rw [if_neg (by tauto)]
  · have hvS := (mem_filter.mp hv).2
    have hpos := ctx.hneed_pos_of_mem_S opt hvS
    exact disjoint_left.mp (opt.hS_disj v) hvS ((hmain v hvb0 hpos).2 hb)


/-- Every color `b` with `w b = 6` has `U b = A1 ∪ A2` for two distinct 3-blocks `A1, A2 ∈ L3`. -/
private lemma hU_w6_fiber_card2 (ctx : H4Ctx) {b : Fin 6} (hwb6 : ctx.w b = 6) :
    ∃ A1 A2 : ↑ctx.L3, A1 ≠ A2 ∧ ctx.c3 A1 = b.castSucc ∧ ctx.c3 A2 = b.castSucc ∧
      A1.1.card = 3 ∧ A2.1.card = 3 ∧ ctx.U b = A1.1 ∪ A2.1 := by
  let F : Finset ↑ctx.L3 := Finset.univ.filter fun A : ↑ctx.L3 => ctx.c3 A = b.castSucc
  have hUb_eq : ctx.U b = F.biUnion fun A => A.1 := by
    ext v; simp only [ctx.hU_mem b v, mem_biUnion, F, mem_filter, mem_univ, true_and]
  have hdisj : Set.PairwiseDisjoint (F : Set ↑ctx.L3) (fun A => A.1) := by
    intro A hA B hB hAB
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne
    exact ctx.hc3 A B hAB (nonempty_iff_ne_empty.mpr hne)
      ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hnbstar_F : ∀ A ∈ F, A.1 ≠ ctx.bstar := fun A hA h => by
    have h6 := (ctx.hc6 A).mpr h; rw [(mem_filter.mp hA).2] at h6
    have hv := congrArg Fin.val h6; have h6v : (6 : Fin 7).val = 6 := rfl
    simp only [Fin.val_castSucc, h6v] at hv; omega
  have hmemL : ∀ X : ↑ctx.L3, X.1 ∈ ctx.L ∧ 3 ≤ X.1.card := fun X =>
    (fun s (hs : s ∈ ctx.L3) => mem_filter.mp (ctx.hL3_def ▸ hs)) X.1 X.2
  have hcard_F := congrArg Finset.card hUb_eq
  rw [card_biUnion hdisj] at hcard_F
  have hA_card3 : ∀ A ∈ F, A.1.card = 3 := fun A hA => by
    have hnbother : A.1 ≠ ctx.bother := fun hbo => by
      have hrest3 : ∀ B ∈ F.erase A, B.1.card = 3 := fun B hB => by
        have hBF := (mem_erase.mp hB).2
        have hBne : B.1 ≠ ctx.bother := fun h => (mem_erase.mp hB).1 (Subtype.ext (h.trans hbo.symm))
        have hge := (hmemL B).2
        have hle := ctx.hb3 B.1 (hmemL B).1 (hnbstar_F B hBF) hBne
        omega
      rw [← add_sum_erase F (fun X : ↑ctx.L3 => X.1.card) hA, hbo, ctx.hbother4,
          sum_congr rfl hrest3, sum_const, smul_eq_mul] at hcard_F
      change ctx.w b = _ at hcard_F; omega
    have hge := (hmemL A).2
    have hle := ctx.hb3 A.1 (hmemL A).1 (hnbstar_F A hA) hnbother
    omega
  have hF_card2 : F.card = 2 := by
    rw [sum_congr rfl hA_card3, sum_const, smul_eq_mul] at hcard_F
    change ctx.w b = _ at hcard_F; omega
  obtain ⟨A1, hA1, A2, hA2, h12⟩ := one_lt_card.mp (by omega : 1 < F.card)
  have hF_eq : F = {A1, A2} :=
    (eq_of_subset_of_card_le (insert_subset hA1 (singleton_subset_iff.mpr hA2)) (by rw [card_pair h12, hF_card2])).symm
  refine ⟨A1, A2, h12, (mem_filter.mp hA1).2, (mem_filter.mp hA2).2, hA_card3 A1 hA1, hA_card3 A2 hA2, ?_⟩
  rw [hUb_eq, hF_eq, biUnion_insert, singleton_biUnion]


/-- A `w = 3` color `s` and a `w = 6` color `b` intersect in at most 2 vertices. -/
private lemma hU_inter_w3_w6_le2 (ctx : H4Ctx) {s b : Fin 6} (hws3 : ctx.w s = 3) (hwb6 : ctx.w b = 6) :
    (ctx.U s ∩ ctx.U b).card ≤ 2 := by
  obtain ⟨B1, B2, _, hB1c, hB2c, _, _, hUb⟩ := ctx.hU_w6_fiber_card2 hwb6
  have hmemL : ∀ X : ↑ctx.L3, X.1 ∈ ctx.L := fun X =>
    ((fun t (ht : t ∈ ctx.L3) => (mem_filter.mp (ctx.hL3_def ▸ ht) : t ∈ ctx.L ∧ 3 ≤ t.card).1) X.1 X.2)
  have hsb : s ≠ b := fun h => by rw [h] at hws3; omega
  have hUs_in : ctx.U s ∈ ctx.L ∧ ∃ A : ↑ctx.L3, A.1 = ctx.U s ∧ ctx.c3 A = s.castSucc := by
    have hpos : 0 < (ctx.U s).card := by change 0 < ctx.w s; omega
    obtain ⟨v0, hv0⟩ := card_pos.mp hpos
    obtain ⟨A, hAc, hv0A⟩ := (ctx.hU_mem s v0).mp hv0
    have hsub : A.1 ⊆ ctx.U s := fun x hx => (ctx.hU_mem s x).mpr ⟨A, hAc, hx⟩
    have hA_ge3 : 3 ≤ A.1.card :=
      ((fun t (ht : t ∈ ctx.L3) => (mem_filter.mp (ctx.hL3_def ▸ ht) : t ∈ ctx.L ∧ 3 ≤ t.card).2) A.1 A.2)
    have hAeq : A.1 = ctx.U s := eq_of_subset_of_card_le hsub (by change ctx.w s ≤ A.1.card; omega)
    exact ⟨hAeq ▸ hmemL A, A, hAeq, hAc⟩
  obtain ⟨hUsL, A, hAeq, hAc⟩ := hUs_in
  have hpair : ∀ B : ↑ctx.L3, ctx.c3 B = b.castSucc → (ctx.U s ∩ B.1).card ≤ 1 := fun B hBc =>
    ctx.hlin (ctx.U s) hUsL B.1 (hmemL B)
      (fun h => hsb (Fin.castSucc_injective 6 (hAc.symm.trans ((congrArg ctx.c3 (Subtype.ext (hAeq.trans h))).trans hBc))))
  rw [hUb, inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add (hpair B1 hB1c) (hpair B2 hB2c))


/-- If `w 0 = 7`, then `U 0 \ bother` has size `3`. -/
private lemma hU0_sdiff_bother_card3 (ctx : H4Ctx) (hw07 : ctx.w 0 = 7) :
    (ctx.U 0 \ ctx.bother).card = 3 := by
  have h0bo : (0 : Fin 6) = ctx.c_bo := by
    by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
  have hsub : ctx.bother ⊆ ctx.U 0 := h0bo.symm ▸ ctx.hbo_sub
  have hsp := card_sdiff_add_card_eq_card hsub
  rw [ctx.hbother4] at hsp; change _ + 4 = ctx.w 0 at hsp; omega


/-- Pointwise cut bound for `n3 = 7` on any `v ∉ bstarNoS0` with `S v ∩ R` nonempty. -/
private lemma hpt_cut_nb0_n7 (ctx : H4Ctx) (opt : H4Opt ctx) (hn7 : ctx.n3 = 7)
    (R : Finset (Fin 6))
    (hR_cut : ∀ x ∈ R, ∀ v : Fin 13, x ∈ ctx.S v → x ∉ ctx.forced v → ∀ y ∉ R, y ∈ ctx.S v ∨ y ∈ ctx.forbid v)
    (v : Fin 13) (hvnb0 : v ∉ ctx.bstarNoS0) (c : Fin 6) (hcS : c ∈ ctx.S v) (hcR : c ∈ R) :
    (ctx.S v ∩ R).card + ctx.d3 v + (6 - R.card) ≤
      6 + (if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R ∧ ctx.need v ≤ 2 then 1 else 0) := by
  have hpos := ctx.hneed_pos_of_mem_S opt hcS
  have hnf : c ∉ ctx.forced v := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 v]; simp
  have hfb : ctx.forbid v = ctx.forbid1 v := ctx.hforbid_of_not_bstarNoS0 hvnb0 hpos
  let outSafe : Finset (Fin 6) :=
    if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R ∧ ctx.need v ≤ 2 then (Finset.univ \ R).erase 0 else Finset.univ \ R
  have hcov : outSafe ⊆ (ctx.S v \ R) ∪ ctx.forbid0 v := fun y hy => by
    have hy_notR : y ∉ R := by
      dsimp only [outSafe] at hy; split_ifs at hy
      · exact (mem_sdiff.mp (mem_erase.mp hy).2).2
      · exact (mem_sdiff.mp hy).2
    rcases hR_cut c hcR v hcS hnf y hy_notR with hS | hF
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hy_notR⟩)
    · refine mem_union_right _ ?_
      rw [hfb] at hF; dsimp only [forbid1] at hF
      split_ifs at hF with h0
      · rcases mem_insert.mp hF with rfl | hf0
        · exfalso; dsimp only [outSafe] at hy
          rw [if_pos ⟨h0.2, hy_notR, h0.1⟩] at hy
          exact (mem_erase.mp hy).1 rfl
        · exact hf0
      · exact hF
  have hcard_out : (6 - R.card) - (if ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R ∧ ctx.need v ≤ 2 then 1 else 0) ≤ outSafe.card := by
    have hsd : (Finset.univ \ R).card = 6 - R.card := by
      rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
    dsimp only [outSafe]; split_ifs with h
    · rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, h.2.1⟩), hsd]
    · rw [hsd]; omega
  have hle_un := (card_le_card hcov).trans (card_union_le _ _)
  have hsp := card_sdiff_add_card_inter (ctx.S v) R
  rw [opt.hS_card v] at hsp
  have hsum_nu : ctx.need v + ctx.uCnt v + ctx.d3 v ≤ 6 := by
    have hu := ctx.hd3_eq_uCnt v
    dsimp only [need, d2, base] at hpos ⊢
    by_cases hvs : v = ctx.s0
    · subst hvs; by_cases h1 : ctx.s0 ∈ ctx.bstar <;> by_cases h2 : ctx.s0 ∈ ctx.bother <;> simp_all <;> omega
    · by_cases h1 : v ∈ ctx.bstar <;> by_cases h2 : v ∈ ctx.bother <;> simp_all <;> omega
  change outSafe.card ≤ (ctx.S v \ R).card + ctx.uCnt v at hle_un
  omega


/-- Pointwise cut bound for `n3 = 7` on any `v ∈ bstarNoS0` with `S v ∩ R` nonempty:
    - if `(R ∩ small).card = 1`: `(S v ∩ R).card + 1 ≤ 3 - d3 v` (i.e., `d3 v = 1`, `m v = 1`);
    - if `(R ∩ small).card = 2`: `(S v ∩ R).card ≤ 3 - d3 v`;
    - if `(R ∩ small).card = 3`: `(S v ∩ R).card ≤ (3 - d3 v) + 1`. -/
private lemma hpt_cut_b0_n7 (ctx : H4Ctx) (opt : H4Opt ctx) (hn7 : ctx.n3 = 7)
    (R : Finset (Fin 6))
    (hR_cut : ∀ x ∈ R, ∀ v : Fin 13, x ∈ ctx.S v → x ∉ ctx.forced v → ∀ y ∉ R, y ∈ ctx.S v ∨ y ∈ ctx.forbid v)
    (v : Fin 13) (hvb0 : v ∈ ctx.bstarNoS0) (c : Fin 6) (hcS : c ∈ ctx.S v) (hcR : c ∈ R) :
    (ctx.S v ∩ R).card + ctx.d3 v + (4 - (R ∩ ctx.small).card) ≤ 5 := by
  have hsm4 : ctx.small.card = 4 := by have := ctx.hsmall_card; rw [hn7] at this; exact this
  have hpos := ctx.hneed_pos_of_mem_S opt hcS
  have hnf : c ∉ ctx.forced v := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 v]; simp
  have hS_sub_sm : ctx.S v ⊆ ctx.small := fun x hx =>
    (ctx.hsmall_or_big x).resolve_right fun hxb =>
      disjoint_left.mp (opt.hS_disj v) hx (((ctx.hbig_sub_forbid_n7 hn7).1 v hvb0 hpos).2 hxb)
  have hcov : ctx.small \ R ⊆ (ctx.S v \ R) ∪ ctx.forbid0 v := fun y hy => by
    have hysm := (mem_sdiff.mp hy).1; have hy_notR := (mem_sdiff.mp hy).2
    rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hy_notR hysm v hcS with hS | hU
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hy_notR⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hU⟩)
  have hcard_sm : (ctx.small \ R).card = 4 - (R ∩ ctx.small).card := by
    have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm, hsm4] at this; omega
  have hle_un := (card_le_card hcov).trans (card_union_le _ _)
  rw [hcard_sm] at hle_un
  have hsp := card_sdiff_add_card_inter (ctx.S v) R
  rw [opt.hS_card v] at hsp
  have hdu : ctx.d3 v = 1 + ctx.uCnt v := by
    have := ctx.hd3_eq_uCnt v; rw [if_pos (mem_erase.mp hvb0).2] at this; exact this
  have hsum_nu : ctx.need v + ctx.uCnt v + ctx.d3 v ≤ 5 := by
    have hvbs : v ∈ ctx.bstar := (mem_erase.mp hvb0).2
    have hvne : v ≠ ctx.s0 := (mem_erase.mp hvb0).1
    dsimp only [need, d2, base] at hpos ⊢
    simp only [hvbs, hvne, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hpos ⊢
    by_cases hbo : v ∈ ctx.bother
    · rw [if_pos hbo] at hpos ⊢; omega
    · rw [if_neg hbo] at hpos ⊢; omega
  change 4 - (R ∩ ctx.small).card ≤ (ctx.S v \ R).card + ctx.uCnt v at hle_un
  omega


/-- Sharp `n3 = 7` cut-sum bound:
    1. If `R.card ≤ 3`, `(w 0 = 7 → 0 ∈ R)`, and `(R ∩ small).card ≤ 2`, then `∑_{x ∈ R} load x ≤ 10`.
    2. If `R.card = 2`, `(w 0 = 7 → 0 ∈ R)`, and `(R ∩ small).card ≤ 2`, then
       `∑_{x ∈ R} load x + (Finset.univ.filter fun v => (ctx.S v ∩ R).Nonempty ∧ (v ∉ ctx.bstarNoS0 ∨ (R ∩ ctx.small).card = 1)).card ≤ 10`.
    3. If `R.card ≤ 3`, `(w 0 = 7 → 0 ∈ R)`, and `(R ∩ small).card = 3`, then `∑_{x ∈ R} load x ≤ 13`.
    4. If `R.card = 2` and `(R ∩ small).card ≤ 2` (even when `w 0 = 7` and `0 ∉ R`), then `∑_{x ∈ R} load x ≤ 10`. -/
private lemma hsum_R_load_le_n7 (ctx : H4Ctx) (opt : H4Opt ctx) (hn7 : ctx.n3 = 7)
    (R : Finset (Fin 6))
    (hR_cut : ∀ x ∈ R, ∀ v : Fin 13, x ∈ ctx.S v → x ∉ ctx.forced v → ∀ y ∉ R, y ∈ ctx.S v ∨ y ∈ ctx.forbid v) :
    (R.card ≤ 3 → (ctx.w 0 = 7 → (0 : Fin 6) ∈ R) → (R ∩ ctx.small).card ≤ 2 →
      ∑ x ∈ R, ctx.load x ≤ 10) ∧
    (R.card = 2 → (ctx.w 0 = 7 → (0 : Fin 6) ∈ R) → (R ∩ ctx.small).card ≤ 2 →
      (∑ x ∈ R, ctx.load x) +
        (Finset.univ.filter fun v : Fin 13 => (ctx.S v ∩ R).Nonempty ∧
          (v ∉ ctx.bstarNoS0 ∨ (R ∩ ctx.small).card = 1)).card ≤ 10) ∧
    (R.card ≤ 3 → (ctx.w 0 = 7 → (0 : Fin 6) ∈ R) → (R ∩ ctx.small).card = 3 →
      ∑ x ∈ R, ctx.load x ≤ 13) ∧
    (R.card = 2 → (R ∩ ctx.small).card ≤ 2 → ∑ x ∈ R, ctx.load x ≤ 10) := by
  have hsum_eq : ∑ x ∈ R, ctx.load x = ∑ v : Fin 13, (ctx.S v ∩ R).card := by
    calc ∑ x ∈ R, ctx.load x = ∑ x ∈ R, ∑ v : Fin 13, if x ∈ ctx.S v then 1 else 0 :=
          sum_congr rfl fun x _ => by rw [load, card_filter]
      _ = ∑ v : Fin 13, ∑ x ∈ R, if x ∈ ctx.S v then 1 else 0 := sum_comm
      _ = ∑ v : Fin 13, (ctx.S v ∩ R).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext x; simp [mem_filter, mem_inter, and_comm]
  have hdef10 := ctx.hsum_def_n7 hn7
  have hb0_card : ctx.bstarNoS0.card = 3 := by
    rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hR3 h0in hRsm2
    have hpt : ∀ v : Fin 13, (ctx.S v ∩ R).card ≤ 3 - ctx.d3 v := fun v => by
      by_cases hne : (ctx.S v ∩ R).Nonempty
      · obtain ⟨c, hc⟩ := hne
        by_cases hvb0 : v ∈ ctx.bstarNoS0
        · have := ctx.hpt_cut_b0_n7 opt hn7 R hR_cut v hvb0 c (mem_inter.mp hc).1 (mem_inter.mp hc).2
          have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
        · have h1 := ctx.hpt_cut_nb0_n7 opt hn7 R hR_cut v hvb0 c (mem_inter.mp hc).1 (mem_inter.mp hc).2
          have hif : ¬ (ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R ∧ ctx.need v ≤ 2) := fun ⟨h7, hn0, _⟩ => hn0 (h0in h7)
          rw [if_neg hif] at h1; have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    rw [hsum_eq]; exact (sum_le_sum fun v _ => hpt v).trans (le_of_eq hdef10)
  · intro hR2 h0in hRsm2
    let P : Fin 13 → Prop := fun v => (ctx.S v ∩ R).Nonempty ∧ (v ∉ ctx.bstarNoS0 ∨ (R ∩ ctx.small).card = 1)
    have hpt : ∀ v : Fin 13, (ctx.S v ∩ R).card + (if P v then 1 else 0) ≤ 3 - ctx.d3 v := fun v => by
      by_cases hne : (ctx.S v ∩ R).Nonempty
      · obtain ⟨c, hc⟩ := hne
        by_cases hvb0 : v ∈ ctx.bstarNoS0
        · have h1 := ctx.hpt_cut_b0_n7 opt hn7 R hR_cut v hvb0 c (mem_inter.mp hc).1 (mem_inter.mp hc).2
          have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this
          by_cases hP : P v
          · rw [if_pos hP]; have hr1 : (R ∩ ctx.small).card = 1 := hP.2.resolve_left (not_not.mpr hvb0); omega
          · rw [if_neg hP]; omega
        · have h1 := ctx.hpt_cut_nb0_n7 opt hn7 R hR_cut v hvb0 c (mem_inter.mp hc).1 (mem_inter.mp hc).2
          have hif : ¬ (ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R ∧ ctx.need v ≤ 2) := fun ⟨h7, hn0, _⟩ => hn0 (h0in h7)
          rw [if_neg hif] at h1; have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this
          rw [if_pos ⟨⟨c, hc⟩, Or.inl hvb0⟩]; omega
      · rw [if_neg (fun h => hne h.1), not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    have hs := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => hpt v
    rw [sum_add_distrib, ← hsum_eq, ← card_filter, hdef10] at hs; exact hs
  · intro hR3 h0in hRsm3
    have hpt : ∀ v : Fin 13, (ctx.S v ∩ R).card ≤ (3 - ctx.d3 v) + (if v ∈ ctx.bstarNoS0 then 1 else 0) := fun v => by
      by_cases hne : (ctx.S v ∩ R).Nonempty
      · obtain ⟨c, hc⟩ := hne
        by_cases hvb0 : v ∈ ctx.bstarNoS0
        · have h1 := ctx.hpt_cut_b0_n7 opt hn7 R hR_cut v hvb0 c (mem_inter.mp hc).1 (mem_inter.mp hc).2
          rw [if_pos hvb0]; have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
        · have h1 := ctx.hpt_cut_nb0_n7 opt hn7 R hR_cut v hvb0 c (mem_inter.mp hc).1 (mem_inter.mp hc).2
          have hif : ¬ (ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R ∧ ctx.need v ≤ 2) := fun ⟨h7, hn0, _⟩ => hn0 (h0in h7)
          rw [if_neg hif] at h1; rw [if_neg hvb0]; have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    have hs := sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin 13))) => hpt v
    rw [sum_add_distrib, ← hsum_eq, hdef10] at hs
    have hb : ∑ v : Fin 13, (if v ∈ ctx.bstarNoS0 then 1 else 0) = 3 := by
      rw [← card_filter]; convert hb0_card using 2; ext v; simp
    omega
  · intro hR2 hRsm2
    have hpt : ∀ v : Fin 13, (ctx.S v ∩ R).card ≤ 3 - ctx.d3 v := fun v => by
      by_cases hne : (ctx.S v ∩ R).Nonempty
      · obtain ⟨c, hc⟩ := hne
        by_cases hvb0 : v ∈ ctx.bstarNoS0
        · have := ctx.hpt_cut_b0_n7 opt hn7 R hR_cut v hvb0 c (mem_inter.mp hc).1 (mem_inter.mp hc).2
          have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; omega
        · have h1 := ctx.hpt_cut_nb0_n7 opt hn7 R hR_cut v hvb0 c (mem_inter.mp hc).1 (mem_inter.mp hc).2
          have := ctx.hdeg v; change ctx.d3 v ≤ 3 at this; split_ifs at h1 <;> omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    rw [hsum_eq]; exact (sum_le_sum fun v _ => hpt v).trans (le_of_eq hdef10)


set_option maxHeartbeats 1200000 in
/-- Universal `w = 3` load bound for `n3 = 7`: every `c` with `w c = 3` has `load c ≤ 5`. -/
private lemma hload_u3_le5_n7 (ctx : H4Ctx) (opt : H4Opt ctx) (hn7 : ctx.n3 = 7)
    (c : Fin 6) (hw3 : ctx.w c = 3) : ctx.load c ≤ 5 := by
  by_contra hgt; push Not at hgt
  have hc_sm : c ∈ ctx.small := by rw [hsmall_iff]; omega
  have hsm4 : ctx.small.card = 4 := by have := ctx.hsmall_card; rw [hn7] at this; exact this
  have hbig2 : ctx.big.card = 2 := by have := ctx.hbig_card; rw [hn7] at this; exact this
  have hsum20 := (ctx.hsum_load_n7 opt hn7).2.1
  have hsum19 := (ctx.hsum_load_n7 opt hn7).2.2
  have hsum_eq_kbo := (ctx.hsum_load_n7 opt hn7).1
  obtain ⟨R, hcR, hR_L, hR_sb, hR_ss, hR_cut⟩ := opt.hcut_all c
  have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt (by omega) R hcR hR_cut
  have hR_in_load : ∀ x ∈ R, (x ∈ ctx.small → 5 ≤ ctx.load x) ∧
      (ctx.w x = 6 → 3 ≤ ctx.load x) ∧ (ctx.w x = 7 → 2 ≤ ctx.load x) := fun x hx => by
    refine ⟨fun hxs => ?_, fun h6 => ?_, fun h7 => ?_⟩
    · have hL := hR_L x hx; dsimp only [Lval] at hL
      have hxs' := hxs; rw [hsmall_iff] at hxs'
      rcases ctx.hw_cases x with h | h | h | h
      · omega
      · by_cases hgap : ctx.load x + ctx.w x + 1 = ctx.load c + ctx.w c
        · have := hR_ss hc_sm x hx hxs hgap; omega
        · omega
      · omega
      · omega
    · have hxb : x ∈ ctx.big := by rw [hbig_iff]; omega
      have hL := hR_sb hc_sm x hx hxb; dsimp only [Lval] at hL; omega
    · have hxb : x ∈ ctx.big := by rw [hbig_iff]; omega
      have hL := hR_sb hc_sm x hx hxb; dsimp only [Lval] at hL; omega
  have hsum_Rsm_exact : ctx.load c + 5 * ((R ∩ ctx.small).card - 1) ≤ ∑ x ∈ R ∩ ctx.small, ctx.load x := by
    have hc_in : c ∈ R ∩ ctx.small := mem_inter.mpr ⟨hcR, hc_sm⟩
    rw [← add_sum_erase _ _ hc_in]
    have hrest : 5 * ((R ∩ ctx.small).erase c).card ≤ ∑ x ∈ (R ∩ ctx.small).erase c, ctx.load x := by
      calc 5 * ((R ∩ ctx.small).erase c).card = ∑ _x ∈ (R ∩ ctx.small).erase c, 5 := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ (R ∩ ctx.small).erase c, ctx.load x := sum_le_sum fun x hx =>
            (hR_in_load x (mem_inter.mp (mem_erase.mp hx).2).1).1 (mem_inter.mp (mem_erase.mp hx).2).2
    have hce := card_erase_of_mem hc_in
    have hpos : 1 ≤ (R ∩ ctx.small).card := card_pos.mpr ⟨c, hc_in⟩
    omega
  have hsum_Rsm : 1 + 5 * (R ∩ ctx.small).card ≤ ∑ x ∈ R ∩ ctx.small, ctx.load x := by
    have hpos : 1 ≤ (R ∩ ctx.small).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hcR, hc_sm⟩⟩
    omega
  have hload_out_sm : ∀ s ∈ ctx.small \ R, ctx.load c - ctx.w s ≤ ctx.load s := fun s hs => by
    have hsub : ctx.A c ⊆ ctx.A s ∪ ctx.U s := fun v hv => by
      rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1 v (mem_filter.mp hv).2 with hS | hU
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
      · exact mem_union_right _ hU
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    change ctx.load c ≤ ctx.load s + ctx.w s at hc; omega
  have hRsm_le4 : (R ∩ ctx.small).card ≤ 4 := (card_le_card inter_subset_right).trans (le_of_eq hsm4)
  have hRsm_ge1 : 1 ≤ (R ∩ ctx.small).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hcR, hc_sm⟩⟩
  have hRbig_le2 : (R ∩ ctx.big).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hbig2)
  have hR_split : R.card = (R ∩ ctx.small).card + (R ∩ ctx.big).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 =>
      disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
    congr 1; ext x; simp only [mem_union, mem_inter]
    constructor
    · intro hx; rcases ctx.hsmall_or_big x with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hsum_R_split : ∑ x ∈ R, ctx.load x = (∑ x ∈ R ∩ ctx.small, ctx.load x) + ∑ x ∈ R ∩ ctx.big, ctx.load x := by
    rw [← sum_union (disjoint_left.mpr fun x h1 h2 =>
      disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
    congr 1; ext x; simp only [mem_union, mem_inter]
    constructor
    · intro hx; rcases ctx.hsmall_or_big x with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  -- Case 1: (R ∩ small).card = 4 => ∑_small load ≥ 21 > 20!
  by_cases hr4 : (R ∩ ctx.small).card = 4
  · have hle : ∑ x ∈ R ∩ ctx.small, ctx.load x ≤ ∑ x : Fin 6, ctx.load x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    omega
  -- Case 2: (R ∩ small).card = 3 => small \ R = {s_out}, ∑_{R ∩ small} load ≥ 16, load s_out ≥ 6 - w s_out ≥ 2
  by_cases hr3 : (R ∩ ctx.small).card = 3
  · obtain ⟨s_out, hs_out⟩ := card_pos.mp (by
      have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega : 0 < (ctx.small \ R).card)
    have hsout_sm := (mem_sdiff.mp hs_out).1; have hsout_notR := (mem_sdiff.mp hs_out).2
    have hlsout_ge : 6 - ctx.w s_out ≤ ctx.load s_out := by have := hload_out_sm s_out hs_out; omega
    have hdisj_s : Disjoint R {s_out} := disjoint_singleton_right.mpr hsout_notR
    have hsum_Rs : (∑ x ∈ R, ctx.load x) + ctx.load s_out ≤ 20 := by
      have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s_out = ∑ x ∈ R ∪ {s_out}, ctx.load x := by
        rw [sum_union hdisj_s, sum_singleton]
      exact h1 ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
    by_cases hrb_pos : 1 ≤ (R ∩ ctx.big).card
    · obtain ⟨b1, hb1⟩ := card_pos.mp hrb_pos
      have hb1R := (mem_inter.mp hb1).1; have hb1b := (mem_inter.mp hb1).2
      have hlb1_le : ctx.load b1 ≤ ∑ x ∈ R ∩ ctx.big, ctx.load x :=
        single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hb1
      rw [hbig_iff] at hb1b; rw [hsmall_iff] at hsout_sm
      rcases ctx.hw_cases b1 with h | h | h | h
      · omega
      · omega
      · have := (hR_in_load b1 hb1R).2.1 h; omega
      · have h1bo : b1 = ctx.c_bo := by
          by_contra hne; rcases ctx.hw_other b1 hne with h' | h' <;> change ctx.w b1 = _ at h' <;> omega
        have hsout_ne : s_out ≠ ctx.c_bo := fun e => by rw [e, ← h1bo] at hsout_sm; omega
        have hsout3 : ctx.w s_out = 3 := by rcases ctx.hw_other s_out hsout_ne with h' | h' <;> change ctx.w s_out = _ at h' <;> omega
        have := (hR_in_load b1 hb1R).2.2 h; omega
    · -- r_sm = 3, r_big = 0 => R ⊆ small, R.card = 3
      have hrb0 : (R ∩ ctx.big).card = 0 := by omega
      have hR3 : R.card = 3 := by omega
      by_cases hw07 : ctx.w 0 = 7
      · -- W76: all small colors have w = 3, load s_out ≥ 3, ∑_R load ≥ 16 => load 0 + load 1 ≤ 1!
        have h0bo : (0 : Fin 6) = ctx.c_bo := by
          by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
        have hsout3 : ctx.w s_out = 3 := by
          have hne : s_out ≠ ctx.c_bo := fun e => by rw [e, ← h0bo, hsmall_iff] at hsout_sm; omega
          rw [hsmall_iff] at hsout_sm; rcases ctx.hw_other s_out hne with h | h <;> change ctx.w s_out = _ at h <;> omega
        have h0_big : (0 : Fin 6) ∈ ctx.big := by rw [hbig_iff]; omega
        obtain ⟨b1, hb1⟩ := card_pos.mp (by rw [card_erase_of_mem h0_big, hbig2]; omega : 0 < (ctx.big.erase 0).card)
        have hb1_ne0 := (mem_erase.mp hb1).1; have hb1_big := (mem_erase.mp hb1).2
        have hb1_w6 : ctx.w b1 = 6 := by
          rw [hbig_iff] at hb1_big; rcases ctx.hw_other b1 (fun e => hb1_ne0 (e.trans h0bo.symm)) with h | h <;> change ctx.w b1 = _ at h <;> omega
        have h0_notR : (0 : Fin 6) ∉ R := fun h => by
          have := card_pos.mpr ⟨0, mem_inter.mpr ⟨h, h0_big⟩⟩; omega
        have hb1_notR : b1 ∉ R := fun h => by
          have := card_pos.mpr ⟨b1, mem_inter.mpr ⟨h, hb1_big⟩⟩; omega
        have hR_sub_sm : R ⊆ ctx.small := fun x hx =>
          (ctx.hsmall_or_big x).resolve_right fun hxb => by
            have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hxb⟩⟩; omega
        have hsm_eq_R : ctx.small = insert s_out R := by
          refine (eq_of_subset_of_card_le (insert_subset hsout_sm hR_sub_sm) ?_).symm
          rw [card_insert_of_notMem hsout_notR, hR3, hsm4]
        have hbig_eq : ctx.big = {0, b1} := by
          refine (eq_of_subset_of_card_le (insert_subset h0_big (singleton_subset_iff.mpr hb1_big)) ?_).symm
          rw [card_pair hb1_ne0.symm, hbig2]
        have hsum_all : ∑ x : Fin 6, ctx.load x = (∑ x ∈ R, ctx.load x) + ctx.load s_out + ctx.load 0 + ctx.load b1 := by
          have h1 : ∑ x : Fin 6, ctx.load x = (∑ x ∈ ctx.small, ctx.load x) + ∑ x ∈ ctx.big, ctx.load x := by
            rw [← sum_union ctx.hdisj_sm_big]; congr 1; ext x; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big x
          rw [h1, hsm_eq_R, sum_insert hsout_notR, hbig_eq, sum_pair hb1_ne0.symm]; omega
        have hAc_sub_out : ctx.A c ⊆ ctx.A s_out ∪ ctx.U s_out := fun v hv => by
          rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsout_notR hsout_sm v (mem_filter.mp hv).2 with hS | hU
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
          · exact mem_union_right _ hU
        -- Notice load b1 = 0 OR (∑_all = 20, d3 s0 = 3, k_bo = 0, load s_out = 3, load c = 6)
        have hAc_nb0_sub_Ab1U : ctx.A c \ ctx.bstarNoS0 ⊆ ctx.A b1 ∪ ctx.U b1 := fun v hv => by
          have hvAc := (mem_sdiff.mp hv).1; have hvnb0 := (mem_sdiff.mp hv).2
          have hvSc := (mem_filter.mp hvAc).2
          have hnf : c ∉ ctx.forced v := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 v]; simp
          rcases hR_cut c hcR v hvSc hnf b1 hb1_notR with hS | hF
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
          · rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (ctx.hneed_pos_of_mem_S opt hvSc)] at hF
            dsimp only [forbid1] at hF; split_ifs at hF
            · rcases mem_insert.mp hF with h0' | hf0
              · exact absurd h0' hb1_ne0
              · exact mem_union_right _ (mem_filter.mp hf0).2
            · exact mem_union_right _ (mem_filter.mp hF).2
        by_cases hd3s0 : ctx.d3 ctx.s0 = 3
        · -- d3 s0 = 3 => need = 0 on all of bstar; also k_bo ≤ 1.
          have hAc_disj_bs : Disjoint (ctx.A c) ctx.bstar := disjoint_left.mpr fun v hv1 hv2 => by
            have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv1).2
            have := ctx.hneed0_of_d3s0_3 hd3s0 v hv2; omega
          have hAc_sdiff_b0 : ctx.A c \ ctx.bstarNoS0 = ctx.A c :=
            sdiff_eq_left.mpr (disjoint_of_subset_right (erase_subset _ _) hAc_disj_bs)
          -- If load s_out = 3 and load b1 = 0: A c = A s_out ∪ U s_out (size 6), U s_out ⊆ A c ⊆ U b1 => |U s_out ∩ U b1| ≥ 3 > 2!
          by_cases hlb1_0 : ctx.load b1 = 0
          · have hAc_sub_Ub1 : ctx.A c ⊆ ctx.U b1 := fun v hv => by
              have h1 := hAc_nb0_sub_Ab1U (hAc_sdiff_b0.symm ▸ hv)
              rcases mem_union.mp h1 with hA | hU
              · exfalso; have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨v, hA⟩; omega
              · exact hU
            have hUs_le2 := ctx.hU_inter_w3_w6_le2 hsout3 hb1_w6
            have hAc_cap_Us : (ctx.A c ∩ ctx.U s_out).card ≤ 2 :=
              (card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).2, hAc_sub_Ub1 (mem_inter.mp hv).1⟩).trans hUs_le2
            have hAc_sub2 : ctx.A c ⊆ ctx.A s_out ∪ (ctx.A c ∩ ctx.U s_out) := fun v hv => by
              rcases mem_union.mp (hAc_sub_out hv) with hA | hU
              · exact mem_union_left _ hA
              · exact mem_union_right _ (mem_inter.mpr ⟨hv, hU⟩)
            have hc6 := (card_le_card hAc_sub2).trans (card_union_le _ _)
            change ctx.load c ≤ ctx.load s_out + _ at hc6
            -- So load s_out ≥ 4 => ∑_R load + load s_out ≥ 16 + 4 = 20 => k_bo = 0, load c = 6, load s_out = 4, load 0 = 0!
            have hkbo0 : ctx.k_bo = 0 := by rw [if_pos hd3s0] at hsum_eq_kbo; omega
            have hbb0 := ctx.hbb_need0_of_d3s0_3_kbo0 hd3s0 hkbo0
            -- All 6 verts of A c are disjoint from bstar ∪ bother (size ≥ 7), so A c ⊆ univ \ (bstar ∪ bother) (size ≤ 6)!
            have hAc_disj_bo : Disjoint (ctx.A c) ctx.bother := disjoint_left.mpr fun v hv1 hv2 => by
              have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv1).2; have := hbb0.1 v (mem_union_right _ hv2); omega
            -- And ∑_{v ∈ A c} |S v| ≤ ∑_{v ∈ A c} need v; wait: every v ∈ A c has v ∈ U b1 so d3 v ≥ 1 => need v ≤ 4!
            -- Even simpler: |A c| = 6 and |U b1| = 6 and A c ⊆ U b1 => A c = U b1, AND |A s_out| = 4, |A c ∩ U s_out| = 2,
            -- and every v ∈ A c ∩ U s_out (2 verts!) is in U s_out ∩ U b1 so d3 v ≥ 2 => need v ≤ 2!
            -- Wait: A c = Fin 13 \ (bstar ∪ bother) has size 6, so ALL active vertices are in A c!
            -- Thus ∑_{v ∈ A c} need v = 20, while 2 verts of A c have need ≤ 2 and 4 verts have need ≤ 4 => sum ≤ 2*2 + 4*4 = 20,
            -- WAIT: all 4 other verts must have need = 4, so d3 = 1, so S v = small (all 4 small colors!),
            -- wait: those 4 verts are NOT in U 0, NOT in U s_out, and have need = 4, so 0 ∉ forbid1 v = forbid0 v!
            -- Since load 0 = 0 and 0 ∉ R, by hR_cut EVERY v ∈ A c \ U s_out (4 verts!) has 0 ∈ forbid0 v => v ∈ U 0 \ bother (size 3)!!
            have hlc6 : ctx.load c = 6 := by omega
            have hlsout4 : ctx.load s_out = 4 := by omega
            have hl0_0 : ctx.load 0 = 0 := by omega
            have h4_sub_U0 : ctx.A c \ ctx.U s_out ⊆ ctx.U 0 \ ctx.bother := fun v hv => by
              have hvAc := (mem_sdiff.mp hv).1; have hvnU := (mem_sdiff.mp hv).2
              have hvSc := (mem_filter.mp hvAc).2
              have hvnb0 : v ∉ ctx.bstarNoS0 := fun h => disjoint_left.mp hAc_disj_bs hvAc (mem_erase.mp h).2
              have hvnb : v ∉ ctx.bother := fun h => disjoint_left.mp hAc_disj_bo hvAc h
              have hA_eq : ctx.A c = Finset.univ \ (ctx.bstar ∪ ctx.bother) := by
                have hsub : ctx.A c ⊆ Finset.univ \ (ctx.bstar ∪ ctx.bother) := fun x hx =>
                  mem_sdiff.mpr ⟨mem_univ _, fun hu => by
                    rcases mem_union.mp hu with h1 | h2
                    · exact disjoint_left.mp hAc_disj_bs hx h1
                    · exact disjoint_left.mp hAc_disj_bo hx h2⟩
                have hbb_ge7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
                  have h1 := card_union_add_card_inter ctx.bstar ctx.bother
                  have h2 := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
                  rw [ctx.hbstar4, ctx.hbother4] at h1; omega
                have hsd_le6 : (Finset.univ \ (ctx.bstar ∪ ctx.bother)).card ≤ 6 := by
                  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
                exact eq_of_subset_of_card_le hsub (by change _ ≤ ctx.load c; omega)
              have hneed_ge3 : 3 ≤ ctx.need v := by
                -- Since ∑_{x ∈ A c} need x = 20 and every x ∈ A c has need x ≤ 4 (since x ∈ U b1 => d3 x ≥ 1),
                -- and every x ∈ A c ∩ U s_out (size 2) has d3 x ≥ 2 => need x ≤ 2, every x ∈ A c \ U s_out has need x = 4!
                have hsum_Ac : ∑ x ∈ ctx.A c, ctx.need x = 20 := by
                  have h1 : ∑ x : Fin 13, ctx.need x = 20 := by
                    rw [← ctx.hsum_load_eq_sum_need opt.hS_card]; omega
                  rw [← h1]; refine (sum_subset (subset_univ _) fun x _ hxn => ?_)
                  by_contra hne0
                  have hpos : 1 ≤ ctx.need x := by omega
                  have hx_not_bb : x ∉ ctx.bstar ∪ ctx.bother := fun hu => by
                    have := hbb0.1 x hu; omega
                  exact hxn (hA_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hx_not_bb⟩)
                have hneed_le4 : ∀ x ∈ ctx.A c, ctx.need x ≤ 4 := fun x hx => by
                  have hxUb1 := hAc_sub_Ub1 hx
                  have hu1 : 1 ≤ ctx.uCnt x := card_pos.mpr ⟨b1, mem_filter.mpr ⟨mem_univ _, hxUb1⟩⟩
                  have hd1 : 1 ≤ ctx.d3 x := by have := ctx.hd3_eq_uCnt x; omega
                  have hnb' : x ∉ ctx.bother := fun h => disjoint_left.mp hAc_disj_bo hx h
                  have hne' : x ≠ ctx.s0 := fun h => disjoint_left.mp hAc_disj_bs hx (h ▸ ctx.hs0_mem)
                  have := (ctx.hneed_parity_not_bother hnb').2 hne'; omega
                have hneed_le2_cap : ∀ x ∈ ctx.A c ∩ ctx.U s_out, ctx.need x ≤ 2 := fun x hx => by
                  have hxAc := (mem_inter.mp hx).1; have hxUs := (mem_inter.mp hx).2
                  have hxUb1 := hAc_sub_Ub1 hxAc
                  have hne_sb : s_out ≠ b1 := fun e => by rw [e] at hsout3; omega
                  have hu2 : 2 ≤ ctx.uCnt x := by
                    have hsub2 : ({s_out, b1} : Finset (Fin 6)) ⊆ ctx.forbid0 x :=
                      insert_subset (mem_filter.mpr ⟨mem_univ _, hxUs⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hxUb1⟩))
                    have hc := card_le_card hsub2; rw [card_pair hne_sb] at hc; exact hc
                  have hd2 : 2 ≤ ctx.d3 x := by have := ctx.hd3_eq_uCnt x; omega
                  have hnb' : x ∉ ctx.bother := fun h => disjoint_left.mp hAc_disj_bo hxAc h
                  have hne' : x ≠ ctx.s0 := fun h => disjoint_left.mp hAc_disj_bs hxAc (h ▸ ctx.hs0_mem)
                  have := (ctx.hneed_parity_not_bother hnb').2 hne'; omega
                by_contra hlt; push Not at hlt
                have hsp' : ∑ x ∈ ctx.A c, ctx.need x =
                    (∑ x ∈ ctx.A c ∩ ctx.U s_out, ctx.need x) + ctx.need v +
                    ∑ x ∈ (ctx.A c \ ctx.U s_out).erase v, ctx.need x := by
                  rw [← sum_inter_add_sum_sdiff (ctx.A c) (ctx.U s_out) ctx.need,
                      ← add_sum_erase _ _ hv]; omega
                have hs1 : ∑ x ∈ ctx.A c ∩ ctx.U s_out, ctx.need x ≤ 2 * (ctx.A c ∩ ctx.U s_out).card := by
                  calc _ ≤ ∑ _x ∈ ctx.A c ∩ ctx.U s_out, 2 := sum_le_sum hneed_le2_cap
                    _ = 2 * (ctx.A c ∩ ctx.U s_out).card := by rw [sum_const, smul_eq_mul, mul_comm]
                have hs2 : ∑ x ∈ (ctx.A c \ ctx.U s_out).erase v, ctx.need x ≤
                    4 * ((ctx.A c \ ctx.U s_out).erase v).card := by
                  calc _ ≤ ∑ _x ∈ (ctx.A c \ ctx.U s_out).erase v, 4 :=
                        sum_le_sum fun x hx => hneed_le4 x (mem_sdiff.mp (mem_erase.mp hx).2).1
                    _ = 4 * ((ctx.A c \ ctx.U s_out).erase v).card := by rw [sum_const, smul_eq_mul, mul_comm]
                have hcard_sp := card_sdiff_add_card_inter (ctx.A c) (ctx.U s_out)
                have hce := card_erase_of_mem hv
                have hv_pos : 1 ≤ (ctx.A c \ ctx.U s_out).card := card_pos.mpr ⟨v, hv⟩
                change _ + _ = ctx.load c at hcard_sp; omega
              have hnf : c ∉ ctx.forced v := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 v]; simp
              rcases hR_cut c hcR v hvSc hnf 0 h0_notR with hS0 | hF0
              · exfalso; have : 1 ≤ ctx.load 0 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hS0⟩⟩; omega
              · rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (by omega)] at hF0
                dsimp only [forbid1] at hF0; rw [if_neg (by omega)] at hF0
                exact mem_sdiff.mpr ⟨(mem_filter.mp hF0).2, hvnb⟩
            have h4_ge : 4 ≤ (ctx.A c \ ctx.U s_out).card := by
              have := card_sdiff_add_card_inter (ctx.A c) (ctx.U s_out)
              change _ + _ = ctx.load c at this; omega
            have hc3 := (card_le_card h4_sub_U0).trans (le_of_eq (ctx.hU0_sdiff_bother_card3 hw07))
            omega
          · -- d3 s0 = 3 and load b1 ≥ 1 => load b1 = 1, load 0 = 0, load s_out = 3, ∑_R load = 16, k_bo = 0!
            have hlb1_1 : ctx.load b1 = 1 := by omega
            have hlsout3 : ctx.load s_out = 3 := by omega
            have hlc6 : ctx.load c = 6 := by omega
            have hkbo0 : ctx.k_bo = 0 := by rw [if_pos hd3s0] at hsum_eq_kbo; omega
            -- |A s_out ∪ U s_out| = 3 + 3 = 6 = |A c| => A c = A s_out ∪ U s_out => U s_out ⊆ A c!
            have hdisj_AU := ctx.hdisj_A_U opt s_out
            have hAU_card : (ctx.A s_out ∪ ctx.U s_out).card = 6 := by
              rw [card_union_of_disjoint hdisj_AU]; change ctx.load s_out + ctx.w s_out = 6; omega
            have hAc_eq : ctx.A c = ctx.A s_out ∪ ctx.U s_out :=
              eq_of_subset_of_card_le hAc_sub_out (by change _ ≤ ctx.load c; omega)
            have hUs_sub_Ac : ctx.U s_out ⊆ ctx.A c := hAc_eq ▸ subset_union_right
            -- U s_out (size 3) ⊆ A c ⊆ A b1 ∪ U b1, with |A b1| = 1 and |U s_out ∩ U b1| ≤ 2 =>
            -- |U s_out ∩ A b1| = 1 and |U s_out ∩ U b1| = 2!
            -- Actually check A c ⊆ Fin 13 \ (bstar ∪ bother) (size ≤ 6) => A c = Fin 13 \ (bstar ∪ bother) (all active verts!).
            -- Every v ∈ U s_out ∩ U b1 (2 verts) has d3 v ≥ 2 => need v ≤ 2!
            -- Every v ∈ A c \ A b1 \ U s_out (size 3? No, A c \ U s_out = A s_out has size 3) is in U b1 (since A b1 ⊆ U s_out!),
            -- wait: A b1 ⊆ U s_out => A s_out ⊆ U b1, so |A c ∩ U b1| ≥ |U s_out ∩ U b1| + |A s_out| = 2 + 3 = 5,
            -- and every v ∈ A c has d3 v ≥ 1 (either in U s_out or in U b1!) => need v ≤ 4!
            -- Wait: if 2 verts in U s_out ∩ U b1 have need ≤ 2, and 4 verts have need ≤ 4 => sum ≤ 2*2 + 4*4 = 20!
            -- Equality forces ALL 3 verts of A s_out AND the 1 vert of U s_out ∩ A b1 to have need = 4 (d3 = 1)!
            -- In particular, ALL 4 of those verts have need = 4 (so 0 ∉ forbid1 v = forbid0 v!), and load 0 = 0,
            -- so by hR_cut ALL 4 of those verts are in U 0 \ bother (size 3) => 4 ≤ 3 CONTRADICTION!!
            have hUs_sub_Ab1U : ctx.U s_out ⊆ ctx.A b1 ∪ ctx.U b1 := fun v hv =>
              hAc_nb0_sub_Ab1U (hAc_sdiff_b0.symm ▸ hUs_sub_Ac hv)
            have hUs_le2 := ctx.hU_inter_w3_w6_le2 hsout3 hb1_w6
            have hUs_cap_Ab1 : 1 ≤ (ctx.U s_out ∩ ctx.A b1).card := by
              have hsub : ctx.U s_out ⊆ (ctx.U s_out ∩ ctx.A b1) ∪ (ctx.U s_out ∩ ctx.U b1) := fun v hv => by
                rcases mem_union.mp (hUs_sub_Ab1U hv) with h1 | h2
                · exact mem_union_left _ (mem_inter.mpr ⟨hv, h1⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨hv, h2⟩)
              have hc := (card_le_card hsub).trans (card_union_le _ _)
              change ctx.w s_out ≤ _ at hc; omega
            have hAb1_sub_Us : ctx.A b1 ⊆ ctx.U s_out := by
              have heq : ctx.U s_out ∩ ctx.A b1 = ctx.A b1 :=
                eq_of_subset_of_card_le inter_subset_right (by change ctx.load b1 ≤ _; omega)
              exact heq.symm ▸ inter_subset_left
            have hAs_sub_Ub1 : ctx.A s_out ⊆ ctx.U b1 := fun v hv => by
              have h1 := hAc_nb0_sub_Ab1U (hAc_sdiff_b0.symm ▸ hAc_eq.symm ▸ mem_union_left _ hv)
              exact (mem_union.mp h1).resolve_left fun hAb1 => disjoint_left.mp hdisj_AU hv (hAb1_sub_Us hAb1)
            have hbb0 := ctx.hbb_need0_of_d3s0_3_kbo0 hd3s0 hkbo0
            have hAc_disj_bo : Disjoint (ctx.A c) ctx.bother := disjoint_left.mpr fun v hv1 hv2 => by
              have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv1).2; have := hbb0.1 v (mem_union_right _ hv2); omega
            have hA_eq : ctx.A c = Finset.univ \ (ctx.bstar ∪ ctx.bother) := by
              have hsub : ctx.A c ⊆ Finset.univ \ (ctx.bstar ∪ ctx.bother) := fun x hx =>
                mem_sdiff.mpr ⟨mem_univ _, fun hu => by
                  rcases mem_union.mp hu with h1 | h2
                  · exact disjoint_left.mp hAc_disj_bs hx h1
                  · exact disjoint_left.mp hAc_disj_bo hx h2⟩
              have hbb_ge7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
                have h1 := card_union_add_card_inter ctx.bstar ctx.bother
                have h2 := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
                rw [ctx.hbstar4, ctx.hbother4] at h1; omega
              have hsd_le6 : (Finset.univ \ (ctx.bstar ∪ ctx.bother)).card ≤ 6 := by
                rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
              exact eq_of_subset_of_card_le hsub (by change _ ≤ ctx.load c; omega)
            have hUs_cap_Ub1_ge2 : 2 ≤ (ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1)).card := by
              have hsub : ctx.U s_out ⊆ (ctx.U s_out ∩ ctx.A b1) ∪ (ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1)) := fun x hx => by
                rcases mem_union.mp (hUs_sub_Ab1U hx) with h1 | h2
                · exact mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩)
                · exact mem_union_right _ (mem_inter.mpr ⟨hUs_sub_Ac hx, mem_inter.mpr ⟨hx, h2⟩⟩)
              have hc := (card_le_card hsub).trans (card_union_le _ _)
              have hle1 : (ctx.U s_out ∩ ctx.A b1).card ≤ 1 := (card_le_card inter_subset_right).trans (by change ctx.load b1 ≤ 1; omega)
              change ctx.w s_out ≤ _ at hc; omega
            have hT_sub_U0 : ctx.A c \ (ctx.U s_out ∩ ctx.U b1) ⊆ ctx.U 0 \ ctx.bother := fun v hv => by
              have hvAc := (mem_sdiff.mp hv).1
              have hvSc := (mem_filter.mp hvAc).2
              have hvnb0 : v ∉ ctx.bstarNoS0 := fun h => disjoint_left.mp hAc_disj_bs hvAc (mem_erase.mp h).2
              have hvnb : v ∉ ctx.bother := fun h => disjoint_left.mp hAc_disj_bo hvAc h
              have hneed_ge3 : 3 ≤ ctx.need v := by
                have hsum_Ac : ∑ x ∈ ctx.A c, ctx.need x = 20 := by
                  have h1 : ∑ x : Fin 13, ctx.need x = 20 := by rw [← ctx.hsum_load_eq_sum_need opt.hS_card]; omega
                  rw [← h1]; refine sum_subset (subset_univ _) fun x _ hxn => ?_
                  by_contra hne0
                  have hx_not_bb : x ∉ ctx.bstar ∪ ctx.bother := fun hu => by
                    have := hbb0.1 x hu; omega
                  exact hxn (hA_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hx_not_bb⟩)
                have hneed_le4 : ∀ x ∈ ctx.A c, ctx.need x ≤ 4 := fun x hx => by
                  have hu1 : 1 ≤ ctx.uCnt x := by
                    rcases mem_union.mp (hAc_eq ▸ hx) with hAs | hUs
                    · exact card_pos.mpr ⟨b1, mem_filter.mpr ⟨mem_univ _, hAs_sub_Ub1 hAs⟩⟩
                    · exact card_pos.mpr ⟨s_out, mem_filter.mpr ⟨mem_univ _, hUs⟩⟩
                  have hd1 : 1 ≤ ctx.d3 x := by have := ctx.hd3_eq_uCnt x; omega
                  have hnb' : x ∉ ctx.bother := fun h => disjoint_left.mp hAc_disj_bo hx h
                  have hne' : x ≠ ctx.s0 := fun h => disjoint_left.mp hAc_disj_bs hx (h ▸ ctx.hs0_mem)
                  have := (ctx.hneed_parity_not_bother hnb').2 hne'; omega
                have hneed_le2_cap : ∀ x ∈ ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1), ctx.need x ≤ 2 := fun x hx => by
                  have hxAc := (mem_inter.mp hx).1
                  have hxUs := (mem_inter.mp (mem_inter.mp hx).2).1
                  have hxUb1 := (mem_inter.mp (mem_inter.mp hx).2).2
                  have hne_sb : s_out ≠ b1 := fun e => by rw [e] at hsout3; omega
                  have hu2 : 2 ≤ ctx.uCnt x := by
                    have hsub2 : ({s_out, b1} : Finset (Fin 6)) ⊆ ctx.forbid0 x :=
                      insert_subset (mem_filter.mpr ⟨mem_univ _, hxUs⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hxUb1⟩))
                    have hc := card_le_card hsub2; rw [card_pair hne_sb] at hc; exact hc
                  have hd2 : 2 ≤ ctx.d3 x := by have := ctx.hd3_eq_uCnt x; omega
                  have hnb' : x ∉ ctx.bother := fun h => disjoint_left.mp hAc_disj_bo hxAc h
                  have hne' : x ≠ ctx.s0 := fun h => disjoint_left.mp hAc_disj_bs hxAc (h ▸ ctx.hs0_mem)
                  have := (ctx.hneed_parity_not_bother hnb').2 hne'; omega
                by_contra hlt; push Not at hlt
                have hsp' : ∑ x ∈ ctx.A c, ctx.need x =
                    (∑ x ∈ ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1), ctx.need x) + ctx.need v +
                    ∑ x ∈ (ctx.A c \ (ctx.U s_out ∩ ctx.U b1)).erase v, ctx.need x := by
                  rw [← sum_inter_add_sum_sdiff (ctx.A c) (ctx.U s_out ∩ ctx.U b1) ctx.need,
                      ← add_sum_erase _ _ hv]; omega
                have hs1 : ∑ x ∈ ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1), ctx.need x ≤
                    2 * (ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1)).card := by
                  calc _ ≤ ∑ _x ∈ ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1), 2 := sum_le_sum hneed_le2_cap
                    _ = 2 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
                have hs2 : ∑ x ∈ (ctx.A c \ (ctx.U s_out ∩ ctx.U b1)).erase v, ctx.need x ≤
                    4 * ((ctx.A c \ (ctx.U s_out ∩ ctx.U b1)).erase v).card := by
                  calc _ ≤ ∑ _x ∈ (ctx.A c \ (ctx.U s_out ∩ ctx.U b1)).erase v, 4 :=
                        sum_le_sum fun x hx => hneed_le4 x (mem_sdiff.mp (mem_erase.mp hx).2).1
                    _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
                have hcard_sp := card_sdiff_add_card_inter (ctx.A c) (ctx.U s_out ∩ ctx.U b1)
                have hce := card_erase_of_mem hv
                have hv_pos : 1 ≤ (ctx.A c \ (ctx.U s_out ∩ ctx.U b1)).card := card_pos.mpr ⟨v, hv⟩
                have hcap_le2 : (ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1)).card ≤ 2 :=
                  (card_le_card inter_subset_right).trans hUs_le2
                change _ + _ = ctx.load c at hcard_sp; omega
              have hnf : c ∉ ctx.forced v := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 v]; simp
              rcases hR_cut c hcR v hvSc hnf 0 h0_notR with hS0 | hF0
              · exfalso; have : 1 ≤ ctx.load 0 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hS0⟩⟩; omega
              · rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (by omega)] at hF0
                dsimp only [forbid1] at hF0; rw [if_neg (by omega)] at hF0
                exact mem_sdiff.mpr ⟨(mem_filter.mp hF0).2, hvnb⟩
            have hT_ge4 : 4 ≤ (ctx.A c \ (ctx.U s_out ∩ ctx.U b1)).card := by
              have h1 := card_sdiff_add_card_inter (ctx.A c) (ctx.U s_out ∩ ctx.U b1)
              have h2 : (ctx.A c ∩ (ctx.U s_out ∩ ctx.U b1)).card ≤ 2 :=
                (card_le_card inter_subset_right).trans hUs_le2
              change _ + _ = ctx.load c at h1; omega
            have hc3 := (card_le_card hT_sub_U0).trans (le_of_eq (ctx.hU0_sdiff_bother_card3 hw07))
            omega
        · -- d3 s0 ≤ 2 => ∑_all load ≤ 19 => ∑_R load = 16, load s_out = 3, load 0 = 0, load b1 = 0, k_bo = 0!
          have hd3s0_2 : ctx.d3 ctx.s0 ≤ 2 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
          have hsum_le19 := hsum19 hd3s0_2
          have hlsout3 : ctx.load s_out = 3 := by omega
          have hl0_0 : ctx.load 0 = 0 := by omega
          have hlb1_0 : ctx.load b1 = 0 := by omega
          have hlc6 : ctx.load c = 6 := by omega
          have hkbo0 : ctx.k_bo = 0 := by rw [if_neg hd3s0] at hsum_eq_kbo; omega
          have hAc_eq : ctx.A c = ctx.A s_out ∪ ctx.U s_out := by
            have hAU_card : (ctx.A s_out ∪ ctx.U s_out).card = 6 := by
              rw [card_union_of_disjoint (ctx.hdisj_A_U opt s_out)]; change ctx.load s_out + ctx.w s_out = 6; omega
            exact eq_of_subset_of_card_le hAc_sub_out (by change _ ≤ ctx.load c; omega)
          have hUs_sub_Ac : ctx.U s_out ⊆ ctx.A c := hAc_eq ▸ subset_union_right
          have hAc_nb0_sub_Ub1 : ctx.A c \ ctx.bstarNoS0 ⊆ ctx.U b1 := fun v hv => by
            rcases mem_union.mp (hAc_nb0_sub_Ab1U hv) with hA | hU
            · exfalso; have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨v, hA⟩; omega
            · exact hU
          -- Every v in any A x (x ∈ R) with v ∉ bstarNoS0 is in U b1!
          -- In particular, s0 has need s0 ≥ 1 (since d3 s0 ≤ 2 and k_bo = 0 => s0 ∉ bother),
          -- so S s0 ⊆ small; since |S s0| ≥ 1 and load 0 = load b1 = 0:
          -- If d3 s0 = 1: need s0 = 3, uCnt s0 = 0, s0 ∉ U b1, and |S s0 ∩ R| ≥ 2 (since small \ R = {s_out}),
          -- so s0 ∈ A x for some x ∈ R => b1 ∈ S s0 ∨ s0 ∈ U b1, CONTRADICTION!
          have hd3s0_eq2 : ctx.d3 ctx.s0 = 2 := by
            by_contra hne2
            have hd3s0_1 : ctx.d3 ctx.s0 = 1 := by
              have h1 : 1 ≤ ctx.d3 ctx.s0 := card_pos.mpr ⟨ctx.bstar, mem_filter.mpr ⟨ctx.hL3_def.symm ▸ mem_filter.mpr ⟨ctx.hbstarL, by rw [ctx.hbstar4]; omega⟩, ctx.hs0_mem⟩⟩
              omega
            have hu0 : ctx.uCnt ctx.s0 = 0 := by have := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at this; omega
            have hs0_nb : ctx.s0 ∉ ctx.bother := fun h => by
              have h0m : (0 : Fin 6) ∈ ctx.forbid0 ctx.s0 := mem_filter.mpr ⟨mem_univ _, h0bo.symm ▸ ctx.hbo_sub h⟩
              have : 1 ≤ ctx.uCnt ctx.s0 := card_pos.mpr ⟨0, h0m⟩; omega
            have hns0 : ctx.need ctx.s0 = 3 := by rw [(ctx.hneed_parity_not_bother hs0_nb).1 rfl, hd3s0_1]
            have hSs0_sub_sm : ctx.S ctx.s0 ⊆ ctx.small := fun x hx =>
              (ctx.hsmall_or_big x).resolve_right fun hxb => by
                rw [hbig_eq] at hxb; rcases mem_insert.mp hxb with rfl | h'
                · have : 1 ≤ ctx.load 0 := card_pos.mpr ⟨ctx.s0, mem_filter.mpr ⟨mem_univ _, hx⟩⟩; omega
                · rw [mem_singleton.mp h'] at hx
                  have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨ctx.s0, mem_filter.mpr ⟨mem_univ _, hx⟩⟩; omega
            obtain ⟨x, hx⟩ := card_pos.mp (by
              have h1 : (ctx.S ctx.s0 \ {s_out}).card ≥ 2 := by
                have := card_sdiff_add_card_inter (ctx.S ctx.s0) {s_out}
                have h2 : (ctx.S ctx.s0 ∩ {s_out}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
                rw [opt.hS_card ctx.s0, hns0] at this; omega
              omega : 0 < (ctx.S ctx.s0 \ {s_out}).card)
            have hxS := (mem_sdiff.mp hx).1; have hxne : x ≠ s_out := fun e => (mem_sdiff.mp hx).2 (mem_singleton.mpr e)
            have hxR : x ∈ R := by
              have hsm := hSs0_sub_sm hxS; rw [hsm_eq_R] at hsm; exact (mem_insert.mp hsm).resolve_left hxne
            have hnf : x ∉ ctx.forced ctx.s0 := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 ctx.s0]; simp
            have hs0_nb0 : ctx.s0 ∉ ctx.bstarNoS0 := fun h => (mem_erase.mp h).1 rfl
            rcases hR_cut x hxR ctx.s0 hxS hnf b1 hb1_notR with hS | hF
            · have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨ctx.s0, mem_filter.mpr ⟨mem_univ _, hS⟩⟩; omega
            · rw [ctx.hforbid_of_not_bstarNoS0 hs0_nb0 (by omega)] at hF
              dsimp only [forbid1] at hF; rw [if_neg (by omega)] at hF
              have : 1 ≤ ctx.uCnt ctx.s0 := card_pos.mpr ⟨b1, hF⟩; omega
          -- Since d3 s0 = 2, uCnt s0 = 1 => need s0 ≤ 1 AND ∀ u ∈ bstarNoS0, need u ≤ 2!
          have hu_s0 : 1 ≤ ctx.uCnt ctx.s0 := by have := ctx.hd3_eq_uCnt ctx.s0; rw [if_pos ctx.hs0_mem] at this; omega
          have hb0_le2 := (ctx.hneed_le2_of_uCnt_s0_pos hu_s0).2.2
          -- Wait: every x ∈ R has A x ⊆ A s_out ∪ U s_out = A c (size 6)!
          -- So ALL 19 units of ∑ load live on A c (size 6)!!
          have hAx_sub_Ac : ∀ x ∈ R, ctx.A x ⊆ ctx.A c := fun x hxR v hv => by
            rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hxR hsout_notR hsout_sm v (mem_filter.mp hv).2 with hS | hU
            · exact hAc_eq.symm ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact hAc_eq.symm ▸ mem_union_right _ hU
          have hsum_Ac : 19 ≤ ∑ v ∈ ctx.A c, ctx.need v := by
            have h1 : ∑ x : Fin 6, ctx.load x = 19 := by omega
            have h2 : ∑ x : Fin 6, ctx.load x = ∑ v : Fin 13, (ctx.S v).card := by
              rw [ctx.hsum_load_eq_sum_need opt.hS_card]; exact sum_congr rfl fun v _ => (opt.hS_card v).symm
            have hsub_all : ∀ v : Fin 13, 1 ≤ ctx.need v → v ∈ ctx.A c := fun v hpos => by
              obtain ⟨x, hxS⟩ := card_pos.mp (by rw [opt.hS_card v]; omega : 0 < (ctx.S v).card)
              have hxsm : x ∈ ctx.small := (ctx.hsmall_or_big x).resolve_right fun hxb => by
                rw [hbig_eq] at hxb; rcases mem_insert.mp hxb with rfl | h'
                · have : 1 ≤ ctx.load 0 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩; omega
                · rw [mem_singleton.mp h'] at hxS
                  have : 1 ≤ ctx.load b1 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hxS⟩⟩; omega
              rw [hsm_eq_R] at hxsm; rcases mem_insert.mp hxsm with rfl | hxR
              · exact hAc_eq.symm ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxS⟩)
              · exact hAx_sub_Ac x hxR (mem_filter.mpr ⟨mem_univ _, hxS⟩)
            have heq_sum : ∑ v : Fin 13, ctx.need v = ∑ v ∈ ctx.A c, ctx.need v :=
              (sum_subset (subset_univ _) fun v _ hvn => by
                by_contra hne0; exact hvn (hsub_all v (by omega))).symm
            rw [← ctx.hsum_load_eq_sum_need opt.hS_card] at heq_sum; omega
          -- On A c (6 verts): every v ∈ A c ∩ bstarNoS0 (≤ 3 verts) has need v ≤ 2;
          -- every v ∈ (A c \ bstarNoS0) ∩ U s_out (≥ 2 verts, since |U s_out| = 3 and |bstar ∩ U s_out| ≤ 1!) is in U s_out ∩ U b1 => d3 v ≥ 2 => need v ≤ 2;
          -- and every remaining v ∈ (A c \ bstarNoS0) \ U s_out (≤ 6 - 3 - 2? Wait: at most 4 - 2? Let's bound cleanly!)
          have hneed_le4_nb0 : ∀ v ∈ ctx.A c \ ctx.bstarNoS0, ctx.need v ≤ 4 := fun v hv => by
            have hvUb1 := hAc_nb0_sub_Ub1 hv
            have hu1 : 1 ≤ ctx.uCnt v := card_pos.mpr ⟨b1, mem_filter.mpr ⟨mem_univ _, hvUb1⟩⟩
            have hd1 : 1 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
            have hnb : v ∉ ctx.bother := fun h => by
              have hd2 := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp (mem_sdiff.mp hv).1).2)
              have : 1 ≤ ctx.k_bo := card_pos.mpr ⟨v, mem_filter.mpr ⟨h, hd2⟩⟩; omega
            by_cases hvs : v = ctx.s0
            · have := (ctx.hneed_parity_not_bother hnb).1 hvs; omega
            · have := (ctx.hneed_parity_not_bother hnb).2 hvs; omega
          have hneed_le2_cap : ∀ v ∈ (ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out, ctx.need v ≤ 2 := fun v hv => by
            have hv1 := (mem_inter.mp hv).1; have hvUs := (mem_inter.mp hv).2
            have hvUb1 := hAc_nb0_sub_Ub1 hv1
            have hne_sb : s_out ≠ b1 := fun e => by rw [e] at hsout3; omega
            have hu2 : 2 ≤ ctx.uCnt v := by
              have hsub2 : ({s_out, b1} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, hvUs⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvUb1⟩))
              have hc := card_le_card hsub2; rw [card_pair hne_sb] at hc; exact hc
            have hd2 : 2 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
            have hnb : v ∉ ctx.bother := fun h => by
              have hd2' := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt (mem_filter.mp (mem_sdiff.mp hv1).1).2)
              have : 1 ≤ ctx.k_bo := card_pos.mpr ⟨v, mem_filter.mpr ⟨h, hd2'⟩⟩; omega
            by_cases hvs : v = ctx.s0
            · have := (ctx.hneed_parity_not_bother hnb).1 hvs; omega
            · have := (ctx.hneed_parity_not_bother hnb).2 hvs; omega
          have hcap_ge2 : 2 ≤ ((ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out).card := by
            have hsub1 : ctx.U s_out \ ctx.bstarNoS0 ⊆ (ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out := fun v hv =>
              mem_inter.mpr ⟨mem_sdiff.mpr ⟨hUs_sub_Ac (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩, (mem_sdiff.mp hv).1⟩
            have hle1 : (ctx.U s_out ∩ ctx.bstarNoS0).card ≤ 1 :=
              (card_le_card fun v hv => mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hv).2).2, (mem_inter.mp hv).1⟩).trans (ctx.hbstar_lin hsout_sm)
            have hsp2 := card_sdiff_add_card_inter (ctx.U s_out) ctx.bstarNoS0
            change _ + _ = ctx.w s_out at hsp2
            have hc := card_le_card hsub1; omega
          -- Split A c into: (A c ∩ bstarNoS0) + ((A c \ bstarNoS0) ∩ U s_out) + ((A c \ bstarNoS0) \ U s_out)!
          -- Wait: |A c \ bstarNoS0| ≥ 3, |((A c \ bstarNoS0) ∩ U s_out)| ≥ 2, and |(A c \ bstarNoS0) \ U s_out| ≤ |A s_out| = 3!
          -- Better: A c ∩ bstarNoS0 has size k ≤ 3 (each need ≤ 2);
          -- (A c \ bstarNoS0) ∩ U s_out has size m ≥ 2 (each need ≤ 2);
          -- remaining 6 - k - m verts have need ≤ 4!
          -- Sum ≤ 2*(k + m) + 4*(6 - k - m) = 24 - 2*(k + m)!
          -- Wait: k + m = |A c ∩ bstarNoS0| + |(A c \ bstarNoS0) ∩ U s_out|!
          -- Since |A c \ bstarNoS0| = 6 - k ≤ 6, wait: if k = 0 and m = 2: 24 - 4 = 20? NO: |U s_out| = 3, so if k = 0 then m = 3 (24 - 6 = 18 < 19!)!
          -- ALWAYS: k + m = |A c ∩ bstarNoS0| + |(A c \ bstarNoS0) ∩ U s_out| = |(A c ∩ bstarNoS0) ∪ (A c ∩ U s_out)| ≥ |U s_out| = 3!!
          -- Wait: 24 - 2*3 = 18 < 19!! ALWAYS!!
          have hkm_ge3 : 3 ≤ (ctx.A c ∩ ctx.bstarNoS0).card + ((ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out).card := by
            have hsub : ctx.U s_out ⊆ (ctx.A c ∩ ctx.bstarNoS0) ∪ ((ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out) := fun v hv => by
              by_cases hvb0 : v ∈ ctx.bstarNoS0
              · exact mem_union_left _ (mem_inter.mpr ⟨hUs_sub_Ac hv, hvb0⟩)
              · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hUs_sub_Ac hv, hvb0⟩, hv⟩)
            have hc := (card_le_card hsub).trans (card_union_le _ _)
            change ctx.w s_out ≤ _ at hc; omega
          have hsum_ub : ∑ v ∈ ctx.A c, ctx.need v ≤
              2 * (ctx.A c ∩ ctx.bstarNoS0).card +
              2 * ((ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out).card +
              4 * ((ctx.A c \ ctx.bstarNoS0) \ ctx.U s_out).card := by
            rw [← sum_inter_add_sum_sdiff (ctx.A c) ctx.bstarNoS0 ctx.need,
                ← sum_inter_add_sum_sdiff (ctx.A c \ ctx.bstarNoS0) (ctx.U s_out) ctx.need]
            have h1 : ∑ v ∈ ctx.A c ∩ ctx.bstarNoS0, ctx.need v ≤ 2 * (ctx.A c ∩ ctx.bstarNoS0).card := by
              calc _ ≤ ∑ _v ∈ ctx.A c ∩ ctx.bstarNoS0, 2 := sum_le_sum fun v hv => hb0_le2 v (mem_inter.mp hv).2
                _ = 2 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
            have h2 : ∑ v ∈ (ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out, ctx.need v ≤
                2 * ((ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out).card := by
              calc _ ≤ ∑ _v ∈ (ctx.A c \ ctx.bstarNoS0) ∩ ctx.U s_out, 2 := sum_le_sum hneed_le2_cap
                _ = 2 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
            have h3 : ∑ v ∈ (ctx.A c \ ctx.bstarNoS0) \ ctx.U s_out, ctx.need v ≤
                4 * ((ctx.A c \ ctx.bstarNoS0) \ ctx.U s_out).card := by
              calc _ ≤ ∑ _v ∈ (ctx.A c \ ctx.bstarNoS0) \ ctx.U s_out, 4 :=
                    sum_le_sum fun v hv => hneed_le4_nb0 v (mem_sdiff.mp hv).1
                _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
            omega
          have hcard1 := card_sdiff_add_card_inter (ctx.A c) ctx.bstarNoS0
          have hcard2 := card_sdiff_add_card_inter (ctx.A c \ ctx.bstarNoS0) (ctx.U s_out)
          change _ + _ = ctx.load c at hcard1
          omega
      · -- W66: w 0 ≠ 7 => hsum_R_load_le_n7 gives ∑_R load ≤ 13 < 16!
        have h13 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).2.2.1 (le_of_eq hR3) (fun h => absurd h hw07) hr3
        omega
  -- Case 3: (R ∩ small).card = 2 => ∑_{R ∩ small} load ≥ 11, |small \ R| = 2
  by_cases hr2 : (R ∩ ctx.small).card = 2
  · have hout2 : (ctx.small \ R).card = 2 := by
      have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
    obtain ⟨s_a, hsa, s_b, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < (ctx.small \ R).card)
    have hlsa := hload_out_sm s_a hsa; have hlsb := hload_out_sm s_b hsb
    have hsa_sm := (mem_sdiff.mp hsa).1; have hsa_notR := (mem_sdiff.mp hsa).2
    have hsb_sm := (mem_sdiff.mp hsb).1; have hsb_notR := (mem_sdiff.mp hsb).2
    by_cases hrb0 : (R ∩ ctx.big).card = 0
    · have h10 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).2.2.2 (by omega) (by omega)
      omega
    by_cases hrb2 : (R ∩ ctx.big).card = 2
    · -- R ∩ big = big (load sum ≥ 5), ∑_{R ∩ small} ≥ 11, load s_a + load s_b ≥ 5 => ≥ 21 > 20!
      have hbig_sub : ctx.big ⊆ R := by
        have heq : R ∩ ctx.big = ctx.big := eq_of_subset_of_card_le inter_subset_right (by omega)
        intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).1
      obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < ctx.big.card)
      have hbig_eq : ctx.big = {b1, b2} :=
        (eq_of_subset_of_card_le (insert_subset hb1 (singleton_subset_iff.mpr hb2)) (by rw [card_pair hb12, hbig2])).symm
      have hsum_big_ge5 : 5 ≤ ∑ x ∈ R ∩ ctx.big, ctx.load x := by
        have heq : R ∩ ctx.big = {b1, b2} := by
          rw [← hbig_eq]; exact eq_of_subset_of_card_le inter_subset_right (by omega)
        rw [heq, sum_pair hb12]
        have hb1' := hb1; have hb2' := hb2; rw [hbig_iff] at hb1' hb2'
        rcases ctx.hw_cases b1 with h1 | h1 | h1 | h1
        · omega
        · omega
        · have := (hR_in_load b1 (hbig_sub hb1)).2.1 h1
          rcases ctx.hw_cases b2 with h2 | h2 | h2 | h2
          · omega
          · omega
          · have := (hR_in_load b2 (hbig_sub hb2)).2.1 h2; omega
          · have := (hR_in_load b2 (hbig_sub hb2)).2.2 h2; omega
        · have h1bo : b1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b1 hne with h' | h' <;> change ctx.w b1 = _ at h' <;> omega
          have h26 : ctx.w b2 = 6 := by rcases ctx.hw_other b2 (fun e => hb12 (h1bo.trans e.symm)) with h' | h' <;> change ctx.w b2 = _ at h' <;> omega
          have := (hR_in_load b1 (hbig_sub hb1)).2.2 h1; have := (hR_in_load b2 (hbig_sub hb2)).2.1 h26; omega
      have hwab : ctx.w s_a + ctx.w s_b ≤ 7 := by
        rw [hsmall_iff] at hsa_sm hsb_sm
        by_cases ha : s_a = ctx.c_bo
        · have hb3 : ctx.w s_b = 3 := by rcases ctx.hw_other s_b (fun e => hsab (ha.trans e.symm)) with h' | h' <;> change ctx.w s_b = _ at h' <;> omega
          omega
        · have ha3 : ctx.w s_a = 3 := by rcases ctx.hw_other s_a ha with h' | h' <;> change ctx.w s_a = _ at h' <;> omega
          omega
      have hdisj_ab : Disjoint R {s_a, s_b} := disjoint_right.mpr fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'; exact hsa_notR; rw [mem_singleton.mp hx']; exact hsb_notR
      have htot : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b ≤ 20 := by
        have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b = ∑ x ∈ R ∪ {s_a, s_b}, ctx.load x := by
          rw [sum_union hdisj_ab, sum_pair hsab]; omega
        exact h1 ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
      omega
    · -- r_sm = 2, r_big = 1 => R.card = 3
      have hrb1 : (R ∩ ctx.big).card = 1 := by omega
      have hR3 : R.card = 3 := by omega
      by_cases h0in : ctx.w 0 = 7 → (0 : Fin 6) ∈ R
      · have h10 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).1 (le_of_eq hR3) h0in (by omega)
        omega
      · push Not at h0in
        obtain ⟨hw07, h0_notR⟩ := h0in
        have h0bo : (0 : Fin 6) = ctx.c_bo := by
          by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
        have hsa3 : ctx.w s_a = 3 := by
          have hne : s_a ≠ ctx.c_bo := fun e => by rw [e, ← h0bo, hsmall_iff] at hsa_sm; omega
          rw [hsmall_iff] at hsa_sm; rcases ctx.hw_other s_a hne with h | h <;> change ctx.w s_a = _ at h <;> omega
        have hsb3 : ctx.w s_b = 3 := by
          have hne : s_b ≠ ctx.c_bo := fun e => by rw [e, ← h0bo, hsmall_iff] at hsb_sm; omega
          rw [hsmall_iff] at hsb_sm; rcases ctx.hw_other s_b hne with h | h <;> change ctx.w s_b = _ at h <;> omega
        obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < (R ∩ ctx.big).card)
        have hb1R := (mem_inter.mp hb1).1; have hb1_big := (mem_inter.mp hb1).2
        have hb1_ne0 : b1 ≠ 0 := fun e => h0_notR (e ▸ hb1R)
        have hb1_w6 : ctx.w b1 = 6 := by
          rw [hbig_iff] at hb1_big; rcases ctx.hw_other b1 (fun e => hb1_ne0 (e.trans h0bo.symm)) with h | h <;> change ctx.w b1 = _ at h <;> omega
        have hlb1_3 := (hR_in_load b1 hb1R).2.1 hb1_w6
        have hsum_big_ge3 : 3 ≤ ∑ x ∈ R ∩ ctx.big, ctx.load x :=
          (le_of_eq rfl).trans (hlb1_3.trans (single_le_sum (f := ctx.load) (fun _ _ => Nat.zero_le _) hb1))
        -- ∑_R load ≥ 14, load s_a ≥ 3, load s_b ≥ 3 => 14 + 3 + 3 = 20!
        have hdisj_ab : Disjoint R {s_a, s_b} := disjoint_right.mpr fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'; exact hsa_notR; rw [mem_singleton.mp hx']; exact hsb_notR
        have hdisj_0 : Disjoint (R ∪ {s_a, s_b}) {0} := disjoint_singleton_right.mpr fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact h0_notR h1
          · rcases mem_insert.mp h2 with h' | h'
            · rw [← h'] at hsa3; omega
            · rw [← mem_singleton.mp h'] at hsb3; omega
        have htot : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b + ctx.load 0 ≤ 20 := by
          have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b + ctx.load 0 =
              ∑ x ∈ (R ∪ {s_a, s_b}) ∪ {0}, ctx.load x := by
            rw [sum_union hdisj_0, sum_union hdisj_ab, sum_pair hsab, sum_singleton]; omega
          exact h1 ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
        have hd3s0 : ctx.d3 ctx.s0 = 3 := by
          by_contra hne3
          have h19 := hsum19 (by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega)
          have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b + ctx.load 0 ≤ ∑ x : Fin 6, ctx.load x := by
            have heq : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b + ctx.load 0 =
                ∑ x ∈ (R ∪ {s_a, s_b}) ∪ {0}, ctx.load x := by
              rw [sum_union hdisj_0, sum_union hdisj_ab, sum_pair hsab, sum_singleton]; omega
            exact heq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          omega
        have hkbo0 : ctx.k_bo = 0 := by
          have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b + ctx.load 0 ≤ ∑ x : Fin 6, ctx.load x := by
            have heq : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b + ctx.load 0 =
                ∑ x ∈ (R ∪ {s_a, s_b}) ∪ {0}, ctx.load x := by
              rw [sum_union hdisj_0, sum_union hdisj_ab, sum_pair hsab, sum_singleton]; omega
            exact heq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          rw [if_pos hd3s0] at hsum_eq_kbo; omega
        have hl0_0 : ctx.load 0 = 0 := by omega
        have hlc6 : ctx.load c = 6 := by omega
        have hbb0 := ctx.hbb_need0_of_d3s0_3_kbo0 hd3s0 hkbo0
        have hAc_disj_bs : Disjoint (ctx.A c) ctx.bstar := disjoint_left.mpr fun v hv1 hv2 => by
          have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv1).2; have := hbb0.1 v (mem_union_left _ hv2); omega
        have hAc_disj_bo : Disjoint (ctx.A c) ctx.bother := disjoint_left.mpr fun v hv1 hv2 => by
          have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv1).2; have := hbb0.1 v (mem_union_right _ hv2); omega
        have hA_eq : ctx.A c = Finset.univ \ (ctx.bstar ∪ ctx.bother) := by
          have hsub : ctx.A c ⊆ Finset.univ \ (ctx.bstar ∪ ctx.bother) := fun x hx =>
            mem_sdiff.mpr ⟨mem_univ _, fun hu => by
              rcases mem_union.mp hu with h1 | h2
              · exact disjoint_left.mp hAc_disj_bs hx h1
              · exact disjoint_left.mp hAc_disj_bo hx h2⟩
          have hbb_ge7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
            have h1 := card_union_add_card_inter ctx.bstar ctx.bother
            have h2 := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
            rw [ctx.hbstar4, ctx.hbother4] at h1; omega
          have hsd_le6 : (Finset.univ \ (ctx.bstar ∪ ctx.bother)).card ≤ 6 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          exact eq_of_subset_of_card_le hsub (by change _ ≤ ctx.load c; omega)
        -- Every v ∈ A c with need v ≥ 3 must be in U 0 \ bother (size 3!), and every v ∈ A c ∩ U 0 has d3 v ≥ 1 => need v ≤ 4!
        -- So at most 3 verts of A c have need ≤ 4 (and ≥ 3), the other ≥ 3 verts have need ≤ 2 => sum ≤ 3*4 + 3*2 = 18 < 20!
        have hge3_sub_U0 : (ctx.A c).filter (fun v : Fin 13 => 3 ≤ ctx.need v) ⊆ ctx.U 0 \ ctx.bother := fun v hv => by
          have hvAc := (mem_filter.mp hv).1; have hnd3 := (mem_filter.mp hv).2
          have hvSc := (mem_filter.mp hvAc).2
          have hvnb0 : v ∉ ctx.bstarNoS0 := fun h => disjoint_left.mp hAc_disj_bs hvAc (mem_erase.mp h).2
          have hvnb : v ∉ ctx.bother := fun h => disjoint_left.mp hAc_disj_bo hvAc h
          have hnf : c ∉ ctx.forced v := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 v]; simp
          rcases hR_cut c hcR v hvSc hnf 0 h0_notR with hS0 | hF0
          · exfalso; have : 1 ≤ ctx.load 0 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hS0⟩⟩; omega
          · rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (by omega)] at hF0
            dsimp only [forbid1] at hF0; rw [if_neg (by omega)] at hF0
            exact mem_sdiff.mpr ⟨(mem_filter.mp hF0).2, hvnb⟩
        have hge3_le3 : ((ctx.A c).filter fun v : Fin 13 => 3 ≤ ctx.need v).card ≤ 3 :=
          (card_le_card hge3_sub_U0).trans (le_of_eq (ctx.hU0_sdiff_bother_card3 hw07))
        have hge3_need4 : ∀ v ∈ (ctx.A c).filter fun v : Fin 13 => 3 ≤ ctx.need v, ctx.need v ≤ 4 := fun v hv => by
          have hvU0 := (mem_sdiff.mp (hge3_sub_U0 hv)).1
          have hu1 : 1 ≤ ctx.uCnt v := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, hvU0⟩⟩
          have hd1 : 1 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
          have hvAc := (mem_filter.mp hv).1
          have hnb' : v ∉ ctx.bother := fun h => disjoint_left.mp hAc_disj_bo hvAc h
          have hne' : v ≠ ctx.s0 := fun h => disjoint_left.mp hAc_disj_bs hvAc (h ▸ ctx.hs0_mem)
          have := (ctx.hneed_parity_not_bother hnb').2 hne'; omega
        have hsum_Ac : ∑ x ∈ ctx.A c, ctx.need x = 20 := by
          have h1 : ∑ x : Fin 13, ctx.need x = 20 := by
            rw [← ctx.hsum_load_eq_sum_need opt.hS_card]
            have hge20 : 20 ≤ ∑ x : Fin 6, ctx.load x := by
              have heq : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b + ctx.load 0 =
                  ∑ x ∈ (R ∪ {s_a, s_b}) ∪ {0}, ctx.load x := by
                rw [sum_union hdisj_0, sum_union hdisj_ab, sum_pair hsab, sum_singleton]; omega
              have hle := heq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) (f := ctx.load) fun _ _ _ => Nat.zero_le _
              omega
            omega
          rw [← h1]; refine sum_subset (subset_univ _) fun x _ hxn => ?_
          by_contra hne0
          have hx_not_bb : x ∉ ctx.bstar ∪ ctx.bother := fun hu => by
            have := hbb0.1 x hu; omega
          exact hxn (hA_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hx_not_bb⟩)
        have hsp_sum := sum_filter_add_sum_filter_not (ctx.A c) (fun v : Fin 13 => 3 ≤ ctx.need v) ctx.need
        have hs1 : ∑ v ∈ (ctx.A c).filter fun v : Fin 13 => 3 ≤ ctx.need v, ctx.need v ≤
            4 * ((ctx.A c).filter fun v : Fin 13 => 3 ≤ ctx.need v).card := by
          calc _ ≤ ∑ _v ∈ (ctx.A c).filter fun v : Fin 13 => 3 ≤ ctx.need v, 4 := sum_le_sum hge3_need4
            _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have hs2 : ∑ v ∈ (ctx.A c).filter fun v : Fin 13 => ¬ (3 ≤ ctx.need v), ctx.need v ≤
            2 * ((ctx.A c).filter fun v : Fin 13 => ¬ (3 ≤ ctx.need v)).card := by
          calc _ ≤ ∑ _v ∈ (ctx.A c).filter fun v : Fin 13 => ¬ (3 ≤ ctx.need v), 2 :=
                sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
            _ = 2 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have hcard_f := card_filter_add_card_filter_not (s := ctx.A c) (p := fun v : Fin 13 => 3 ≤ ctx.need v)
        change _ + _ = ctx.load c at hcard_f; omega
  -- Case 4: (R ∩ small).card = 1 => R ∩ small = {c}, (R ∩ big).card ∈ {1, 2}
  · have hr1 : (R ∩ ctx.small).card = 1 := by omega
    by_cases hrb2 : (R ∩ ctx.big).card = 2
    · have hbig_sub : ctx.big ⊆ R := by
        have heq : R ∩ ctx.big = ctx.big := eq_of_subset_of_card_le inter_subset_right (by omega)
        intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).1
      have h0in : ctx.w 0 = 7 → (0 : Fin 6) ∈ R := fun h7 => hbig_sub (by rw [hbig_iff]; omega)
      have h10 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).1 (by omega) h0in (by omega)
      obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by omega : 1 < ctx.big.card)
      have hbig_eq : R ∩ ctx.big = {b1, b2} := by
        have h1 : ctx.big = {b1, b2} :=
          (eq_of_subset_of_card_le (insert_subset hb1 (singleton_subset_iff.mpr hb2)) (by rw [card_pair hb12, hbig2])).symm
        rw [← h1]; exact eq_of_subset_of_card_le inter_subset_right (by omega)
      have hsum_big_ge5 : 5 ≤ ∑ x ∈ R ∩ ctx.big, ctx.load x := by
        rw [hbig_eq, sum_pair hb12]
        have hb1' := hb1; have hb2' := hb2; rw [hbig_iff] at hb1' hb2'
        rcases ctx.hw_cases b1 with h1 | h1 | h1 | h1
        · omega
        · omega
        · have := (hR_in_load b1 (hbig_sub hb1)).2.1 h1
          rcases ctx.hw_cases b2 with h2 | h2 | h2 | h2
          · omega
          · omega
          · have := (hR_in_load b2 (hbig_sub hb2)).2.1 h2; omega
          · have := (hR_in_load b2 (hbig_sub hb2)).2.2 h2; omega
        · have h1bo : b1 = ctx.c_bo := by by_contra hne; rcases ctx.hw_other b1 hne with h' | h' <;> change ctx.w b1 = _ at h' <;> omega
          have h26 : ctx.w b2 = 6 := by rcases ctx.hw_other b2 (fun e => hb12 (h1bo.trans e.symm)) with h' | h' <;> change ctx.w b2 = _ at h' <;> omega
          have := (hR_in_load b1 (hbig_sub hb1)).2.2 h1; have := (hR_in_load b2 (hbig_sub hb2)).2.1 h26; omega
      omega
    · -- r_sm = 1, r_big = 1 => R = {c, b1}, R.card = 2!
      have hrb1 : (R ∩ ctx.big).card = 1 := by omega
      have hR2_eq : R.card = 2 := by omega
      obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < (R ∩ ctx.big).card)
      have hb1R := (mem_inter.mp hb1).1; have hb1_big := (mem_inter.mp hb1).2
      have hcb1 : c ≠ b1 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hc_sm) hb1_big
      have hR_eq : R = {c, b1} :=
        (eq_of_subset_of_card_le (insert_subset hcR (singleton_subset_iff.mpr hb1R)) (by rw [card_pair hcb1, hR2_eq])).symm
      have hlb1_ge2 : 2 ≤ ctx.load b1 := by
        rw [hbig_iff] at hb1_big; rcases ctx.hw_cases b1 with h | h | h | h
        · omega
        · omega
        · have := (hR_in_load b1 hb1R).2.1 h; omega
        · exact (hR_in_load b1 hb1R).2.2 h
      by_cases h0in : ctx.w 0 = 7 → (0 : Fin 6) ∈ R
      · have h10 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).2.1 hR2_eq h0in (by omega)
        have hAc_sub_P : ctx.A c ⊆ Finset.univ.filter fun v : Fin 13 =>
            (ctx.S v ∩ R).Nonempty ∧ (v ∉ ctx.bstarNoS0 ∨ (R ∩ ctx.small).card = 1) := fun v hv =>
          mem_filter.mpr ⟨mem_univ _, ⟨c, mem_inter.mpr ⟨(mem_filter.mp hv).2, hcR⟩⟩, Or.inr hr1⟩
        have hP_ge6 : 6 ≤ (Finset.univ.filter fun v : Fin 13 =>
            (ctx.S v ∩ R).Nonempty ∧ (v ∉ ctx.bstarNoS0 ∨ (R ∩ ctx.small).card = 1)).card :=
          (by omega : 6 ≤ ctx.load c).trans (card_le_card hAc_sub_P)
        have hsumR_eq : ∑ x ∈ R, ctx.load x = ctx.load c + ctx.load b1 := by rw [hR_eq, sum_pair hcb1]
        omega
      · -- W76, 0 ∉ R => b1 ≠ 0, w b1 = 6, load b1 ≥ 3, |small \ R| = 3 (all w = 3)!
        push Not at h0in; obtain ⟨hw07, h0_notR⟩ := h0in
        have h0bo : (0 : Fin 6) = ctx.c_bo := by
          by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
        have hb1_ne0 : b1 ≠ 0 := fun e => h0_notR (e ▸ hb1R)
        have hb1_w6 : ctx.w b1 = 6 := by
          rw [hbig_iff] at hb1_big; rcases ctx.hw_other b1 (fun e => hb1_ne0 (e.trans h0bo.symm)) with h | h <;> change ctx.w b1 = _ at h <;> omega
        have hlb1_3 := (hR_in_load b1 hb1R).2.1 hb1_w6
        -- Every v ∈ A c ∩ A b1 has d3 v = 0 (at most 1 vert!), so |A c ∪ A b1| ≥ 8!
        have hint_sub_d0 : ctx.A c ∩ ctx.A b1 ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0 := fun v hv => by
          have hvAc := (mem_inter.mp hv).1; have hvAb1 := (mem_inter.mp hv).2
          have hvSc := (mem_filter.mp hvAc).2; have hvSb1 := (mem_filter.mp hvAb1).2
          have hvnb0 : v ∉ ctx.bstarNoS0 := (ctx.hbig_sub_forbid_n7 hn7).2.2 opt b1 hb1_big v hvAb1
          have hm2 : 2 ≤ (ctx.S v ∩ R).card := by
            have hsub : ({c, b1} : Finset (Fin 6)) ⊆ ctx.S v ∩ R :=
              insert_subset (mem_inter.mpr ⟨hvSc, hcR⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvSb1, hb1R⟩))
            have hc := card_le_card hsub; rw [card_pair hcb1] at hc; exact hc
          have hneed_ge3 : 3 ≤ ctx.need v := by
            by_contra hle2; push Not at hle2
            have hS_eq : ctx.S v = {c, b1} := (eq_of_subset_of_card_le
              (insert_subset hvSc (singleton_subset_iff.mpr hvSb1)) (by rw [opt.hS_card v, card_pair hcb1]; omega)).symm
            have hsm_out_sub : ctx.small \ R ⊆ ctx.forbid0 v := fun s hs => by
              have hnotS : s ∉ ctx.S v := fun h => by
                rw [hS_eq] at h; rcases mem_insert.mp h with rfl | h'
                · exact (mem_sdiff.mp hs).2 hcR
                · rw [mem_singleton.mp h'] at hs; exact (mem_sdiff.mp hs).2 hb1R
              exact mem_filter.mpr ⟨mem_univ _, (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1 v hvSc).resolve_left hnotS⟩
            have hu3 : 3 ≤ ctx.uCnt v := by
              have h3 : (ctx.small \ R).card = 3 := by have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
              exact h3 ▸ card_le_card hsm_out_sub
            have hd3 : 3 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
            have := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hvSc); omega
          have h1 := ctx.hpt_cut_nb0_n7 opt hn7 R hR_cut v hvnb0 c hvSc hcR
          rw [if_neg (by omega), hR2_eq] at h1
          exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        have hint_le1 : (ctx.A c ∩ ctx.A b1).card ≤ 1 := (card_le_card hint_sub_d0).trans ctx.hd3_eq0_le1
        have hun_ge8 : 8 ≤ (ctx.A c ∪ ctx.A b1).card := by
          have := card_union_add_card_inter (ctx.A c) (ctx.A b1)
          change _ + _ = ctx.load c + ctx.load b1 at this; omega
        have hout_ge5 : ∀ s ∈ ctx.small \ R, 5 ≤ ctx.load s := fun s hs => by
          have hssm := (mem_sdiff.mp hs).1; have hs_notR := (mem_sdiff.mp hs).2
          have hs3 : ctx.w s = 3 := by
            have hne : s ≠ ctx.c_bo := fun e => by rw [e, ← h0bo, hsmall_iff] at hssm; omega
            rw [hsmall_iff] at hssm; rcases ctx.hw_other s hne with h' | h' <;> change ctx.w s = _ at h' <;> omega
          have hsub : ctx.A c ∪ ctx.A b1 ⊆ ctx.A s ∪ ctx.U s := fun v hv => by
            rcases mem_union.mp hv with hv1 | hv2
            · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hs_notR hssm v (mem_filter.mp hv1).2 with hS | hU
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
              · exact mem_union_right _ hU
            · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hb1R hs_notR hssm v (mem_filter.mp hv2).2 with hS | hU
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
              · exact mem_union_right _ hU
          have hc := (card_le_card hsub).trans (card_union_le _ _)
          change _ ≤ ctx.load s + ctx.w s at hc; omega
        have hsum_out : 15 ≤ ∑ s ∈ ctx.small \ R, ctx.load s := by
          have h3 : (ctx.small \ R).card = 3 := by have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
          calc 15 = 5 * (ctx.small \ R).card := by rw [h3]
            _ = ∑ _s ∈ ctx.small \ R, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ s ∈ ctx.small \ R, ctx.load s := sum_le_sum hout_ge5
        have htot : (∑ x ∈ R, ctx.load x) + ∑ s ∈ ctx.small \ R, ctx.load s ≤ 20 := by
          rw [← sum_union disjoint_sdiff_self_right]
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
        have hsumR_eq : ∑ x ∈ R, ctx.load x = ctx.load c + ctx.load b1 := by rw [hR_eq, sum_pair hcb1]
        omega


set_option maxHeartbeats 1200000 in
/-- Universal `w = 4` load bound for `n3 = 7`: if `w c_bo = 4`, then `load c_bo ≤ 4`. -/
private lemma hload_u4_le4_n7 (ctx : H4Ctx) (opt : H4Opt ctx) (hn7 : ctx.n3 = 7)
    (hwbo4 : ctx.w ctx.c_bo = 4) : ctx.load ctx.c_bo ≤ 4 := by
  by_contra hgt; push Not at hgt
  have hbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  have hsm4 : ctx.small.card = 4 := by have := ctx.hsmall_card; rw [hn7] at this; exact this
  have hbig2 : ctx.big.card = 2 := by have := ctx.hbig_card; rw [hn7] at this; exact this
  have hw0_ne7 : ctx.w 0 ≠ 7 := fun h7 => by
    have h0bo : (0 : Fin 6) = ctx.c_bo := by
      by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
    rw [h0bo] at h7; omega
  have hsum20 := (ctx.hsum_load_n7 opt hn7).2.1
  have hsum19 := (ctx.hsum_load_n7 opt hn7).2.2
  have hsum_eq_kbo := (ctx.hsum_load_n7 opt hn7).1
  obtain ⟨R, hboR, hR_L, hR_sb, _, hR_cut⟩ := opt.hcut_all ctx.c_bo
  have hR2 : 2 ≤ R.card := ctx.hR_ge2_of_load_ge5 opt (by omega) R hboR hR_cut
  have hord5_notR : ctx.ord 5 ∉ R := fun h5R => by
    have hw5 := ctx.hw_ord5_eq3; have hl5 := ctx.hload_last_le4 opt
    have hL := hR_L (ctx.ord 5) h5R; dsimp only [Lval] at hL; omega
  have hord5_sm : ctx.ord 5 ∈ ctx.small := by rw [hsmall_iff, ctx.hw_ord5_eq3]; omega
  have hR_in_load : ∀ x ∈ R, (x ∈ ctx.small → 5 ≤ ctx.load x) ∧ (x ∈ ctx.big → 3 ≤ ctx.load x) := fun x hx => by
    constructor
    · intro hxs; by_cases hbo : x = ctx.c_bo
      · rw [hbo]; omega
      · have hxs' := hxs; rw [hsmall_iff] at hxs'
        have hw3 : ctx.w x = 3 := by rcases ctx.hw_other x hbo with h | h <;> change ctx.w x = _ at h <;> omega
        have hL := hR_L x hx; dsimp only [Lval] at hL; omega
    · intro hxb
      have hne : x ≠ ctx.c_bo := fun h => by rw [h, hbig_iff] at hxb; omega
      have hxb' := hxb; rw [hbig_iff] at hxb'
      have hw6 : ctx.w x = 6 := by rcases ctx.hw_other x hne with h | h <;> change ctx.w x = _ at h <;> omega
      have hL := hR_sb hbo_sm x hx hxb; dsimp only [Lval] at hL; omega
  have hRsm_le3 : (R ∩ ctx.small).card ≤ 3 := by
    have hsub : R ∩ ctx.small ⊆ ctx.small.erase (ctx.ord 5) := fun x hx =>
      mem_erase.mpr ⟨fun e => hord5_notR (e ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hord5_sm, hsm4])
  have hRsm_ge1 : 1 ≤ (R ∩ ctx.small).card := card_pos.mpr ⟨ctx.c_bo, mem_inter.mpr ⟨hboR, hbo_sm⟩⟩
  have hRbig_le2 : (R ∩ ctx.big).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hbig2)
  have hR_split : R.card = (R ∩ ctx.small).card + (R ∩ ctx.big).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 =>
      disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
    congr 1; ext x; simp only [mem_union, mem_inter]
    constructor
    · intro hx; rcases ctx.hsmall_or_big x with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hsum_R_lb : 5 * (R ∩ ctx.small).card + 3 * (R ∩ ctx.big).card ≤ ∑ x ∈ R, ctx.load x := by
    have hsp : ∑ x ∈ R, ctx.load x = (∑ x ∈ R ∩ ctx.small, ctx.load x) + ∑ x ∈ R ∩ ctx.big, ctx.load x := by
      rw [← sum_union (disjoint_left.mpr fun x h1 h2 =>
        disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
      congr 1; ext x; simp only [mem_union, mem_inter]
      constructor
      · intro hx; rcases ctx.hsmall_or_big x with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have h1 : ctx.load ctx.c_bo + 5 * ((R ∩ ctx.small).card - 1) ≤ ∑ x ∈ R ∩ ctx.small, ctx.load x := by
      have hbo_in : ctx.c_bo ∈ R ∩ ctx.small := mem_inter.mpr ⟨hboR, hbo_sm⟩
      rw [← add_sum_erase _ _ hbo_in]
      have hrest : 5 * ((R ∩ ctx.small).erase ctx.c_bo).card ≤ ∑ x ∈ (R ∩ ctx.small).erase ctx.c_bo, ctx.load x := by
        calc _ = ∑ _x ∈ (R ∩ ctx.small).erase ctx.c_bo, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun x hx => (hR_in_load x (mem_inter.mp (mem_erase.mp hx).2).1).1 (mem_inter.mp (mem_erase.mp hx).2).2
      have hce := card_erase_of_mem hbo_in
      omega
    have h2 : 3 * (R ∩ ctx.big).card ≤ ∑ x ∈ R ∩ ctx.big, ctx.load x := by
      calc _ = ∑ _x ∈ R ∩ ctx.big, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => (hR_in_load x (mem_inter.mp hx).1).2 (mem_inter.mp hx).2
    omega
  have hsum_R_exact : ctx.load ctx.c_bo + 5 * ((R ∩ ctx.small).card - 1) + 3 * (R ∩ ctx.big).card ≤ ∑ x ∈ R, ctx.load x := by
    have hsp : ∑ x ∈ R, ctx.load x = (∑ x ∈ R ∩ ctx.small, ctx.load x) + ∑ x ∈ R ∩ ctx.big, ctx.load x := by
      rw [← sum_union (disjoint_left.mpr fun x h1 h2 =>
        disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h1).2 (mem_inter.mp h2).2)]
      congr 1; ext x; simp only [mem_union, mem_inter]
      constructor
      · intro hx; rcases ctx.hsmall_or_big x with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have h1 : ctx.load ctx.c_bo + 5 * ((R ∩ ctx.small).card - 1) ≤ ∑ x ∈ R ∩ ctx.small, ctx.load x := by
      have hbo_in : ctx.c_bo ∈ R ∩ ctx.small := mem_inter.mpr ⟨hboR, hbo_sm⟩
      rw [← add_sum_erase _ _ hbo_in]
      have hrest : 5 * ((R ∩ ctx.small).erase ctx.c_bo).card ≤ ∑ x ∈ (R ∩ ctx.small).erase ctx.c_bo, ctx.load x := by
        calc _ = ∑ _x ∈ (R ∩ ctx.small).erase ctx.c_bo, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun x hx => (hR_in_load x (mem_inter.mp (mem_erase.mp hx).2).1).1 (mem_inter.mp (mem_erase.mp hx).2).2
      have hce := card_erase_of_mem hbo_in
      omega
    have h2 : 3 * (R ∩ ctx.big).card ≤ ∑ x ∈ R ∩ ctx.big, ctx.load x := by
      calc _ = ∑ _x ∈ R ∩ ctx.big, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => (hR_in_load x (mem_inter.mp hx).1).2 (mem_inter.mp hx).2
    omega
  -- If R.card ≤ 3:
  by_cases hR3 : R.card ≤ 3
  · by_cases hr3 : (R ∩ ctx.small).card = 3
    · have h13 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).2.2.1 hR3 (fun h => absurd h hw0_ne7) hr3
      omega
    · by_cases hR2_eq : R.card = 2
      · have h10 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).2.1 hR2_eq (fun h => absurd h hw0_ne7) (by omega)
        have hnb0_sub : ctx.A ctx.c_bo \ ctx.bstarNoS0 ⊆ Finset.univ.filter fun v : Fin 13 =>
            (ctx.S v ∩ R).Nonempty ∧ (v ∉ ctx.bstarNoS0 ∨ (R ∩ ctx.small).card = 1) := fun v hv =>
          mem_filter.mpr ⟨mem_univ _, ⟨ctx.c_bo, mem_inter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).2, hboR⟩⟩,
            Or.inl (mem_sdiff.mp hv).2⟩
        have hnb0_ge2 : 2 ≤ (ctx.A ctx.c_bo \ ctx.bstarNoS0).card := by
          have h1 := card_sdiff_add_card_inter (ctx.A ctx.c_bo) ctx.bstarNoS0
          have h2 : (ctx.A ctx.c_bo ∩ ctx.bstarNoS0).card ≤ 3 :=
            (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
          change _ + _ = ctx.load ctx.c_bo at h1; omega
        have hP_ge2 := hnb0_ge2.trans (card_le_card hnb0_sub)
        -- If r_sm = 1, r_big = 1: P contains ALL of A c_bo (≥ 5)!
        by_cases hr1 : (R ∩ ctx.small).card = 1
        · have hA_sub : ctx.A ctx.c_bo ⊆ Finset.univ.filter fun v : Fin 13 =>
              (ctx.S v ∩ R).Nonempty ∧ (v ∉ ctx.bstarNoS0 ∨ (R ∩ ctx.small).card = 1) := fun v hv =>
            mem_filter.mpr ⟨mem_univ _, ⟨ctx.c_bo, mem_inter.mpr ⟨(mem_filter.mp hv).2, hboR⟩⟩, Or.inr hr1⟩
          have hP_ge5 := (by omega : 5 ≤ ctx.load ctx.c_bo).trans (card_le_card hA_sub)
          omega
        · omega
      · have h10 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).1 hR3 (fun h => absurd h hw0_ne7) (by omega)
        omega
  -- Now R.card ≥ 4! Only 3 cases: (r_sm=3, r_big=2), (r_sm=3, r_big=1), (r_sm=2, r_big=2)
  · by_cases hr3 : (R ∩ ctx.small).card = 3
    · by_cases hrb2 : (R ∩ ctx.big).card = 2
      · have hle : ∑ x ∈ R, ctx.load x ≤ 20 :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
        omega
      · -- r_sm = 3, r_big = 1 => Rᶜ = {ord 5, b_out}, ∑_R load ≥ 18, load (ord 5) ≥ 2 => 18 + 2 = 20!
        have hrb1 : (R ∩ ctx.big).card = 1 := by omega
        obtain ⟨b_out, hbout⟩ := card_pos.mp (by
          have := card_sdiff_add_card_inter ctx.big R; rw [inter_comm] at this; omega : 0 < (ctx.big \ R).card)
        have hbout_big := (mem_sdiff.mp hbout).1; have hbout_notR := (mem_sdiff.mp hbout).2
        have hbout_w6 : ctx.w b_out = 6 := by
          have hne : b_out ≠ ctx.c_bo := fun h => by rw [h, hbig_iff] at hbout_big; omega
          rw [hbig_iff] at hbout_big; rcases ctx.hw_other b_out hne with h | h <;> change ctx.w b_out = _ at h <;> omega
        let s5 := ctx.ord 5
        have hs5_w3 : ctx.w s5 = 3 := ctx.hw_ord5_eq3
        have hAbo_sub_s5 : ctx.A ctx.c_bo ⊆ ctx.A s5 ∪ ctx.U s5 := fun v hv => by
          rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hord5_notR hord5_sm v (mem_filter.mp hv).2 with hS | hU
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
          · exact mem_union_right _ hU
        have hls5_ge2 : 2 ≤ ctx.load s5 := by
          have hc := (card_le_card hAbo_sub_s5).trans (card_union_le _ _)
          change ctx.load ctx.c_bo ≤ ctx.load s5 + ctx.w s5 at hc; omega
        have hdisj_out : Disjoint R {s5, b_out} := disjoint_right.mpr fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'; exact hord5_notR; rw [mem_singleton.mp hx']; exact hbout_notR
        have hs5_ne_bo : s5 ≠ b_out := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hord5_sm) hbout_big
        have hsum_all : (∑ x ∈ R, ctx.load x) + ctx.load s5 + ctx.load b_out ≤ 20 := by
          have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s5 + ctx.load b_out = ∑ x ∈ R ∪ {s5, b_out}, ctx.load x := by
            rw [sum_union hdisj_out, sum_pair hs5_ne_bo]; omega
          exact h1 ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
        have hd3s0 : ctx.d3 ctx.s0 = 3 := by
          by_contra hne3
          have h19 := hsum19 (by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega)
          have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s5 + ctx.load b_out ≤ ∑ x : Fin 6, ctx.load x := by
            have heq : (∑ x ∈ R, ctx.load x) + ctx.load s5 + ctx.load b_out = ∑ x ∈ R ∪ {s5, b_out}, ctx.load x := by
              rw [sum_union hdisj_out, sum_pair hs5_ne_bo]; omega
            exact heq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          omega
        have hkbo0 : ctx.k_bo = 0 := by
          have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s5 + ctx.load b_out ≤ ∑ x : Fin 6, ctx.load x := by
            have heq : (∑ x ∈ R, ctx.load x) + ctx.load s5 + ctx.load b_out = ∑ x ∈ R ∪ {s5, b_out}, ctx.load x := by
              rw [sum_union hdisj_out, sum_pair hs5_ne_bo]; omega
            exact heq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          rw [if_pos hd3s0] at hsum_eq_kbo; omega
        have hls5_2 : ctx.load s5 = 2 := by omega
        have hlbout_0 : ctx.load b_out = 0 := by omega
        have hlbo_5 : ctx.load ctx.c_bo = 5 := by omega
        -- A c_bo = A s5 ∪ U s5 (size 5); pick b1 ∈ R ∩ big (load b1 = 3): A b1 ⊆ A s5 ∪ U s5 = A c_bo!
        -- Every v ∈ A b1 (3 verts) has need ≤ 4 (since v ∈ U b_out => d3 v ≥ 1!),
        -- and all 3 colors in R ∩ small have A x = A c_bo (since A x ⊆ A s5 ∪ U s5 of size 5 and |A x| ≥ 5)!
        -- So every v ∈ A b1 ∩ A s5 has c_bo, s1, s2, b1, s5 ∈ S v => need v ≥ 5 => d3 v = 0, contradicting v ∈ U b_out!
        -- Therefore A b1 ⊆ U s5, AND A b1 ⊆ U b_out => 3 ≤ |U s5 ∩ U b_out| ≤ 2!
        have hAbo_eq : ctx.A ctx.c_bo = ctx.A s5 ∪ ctx.U s5 := by
          have hc : (ctx.A s5 ∪ ctx.U s5).card = 5 := by
            rw [card_union_of_disjoint (ctx.hdisj_A_U opt s5)]; change ctx.load s5 + ctx.w s5 = 5; omega
          exact eq_of_subset_of_card_le hAbo_sub_s5 (by change _ ≤ ctx.load ctx.c_bo; omega)
        obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < (R ∩ ctx.big).card)
        have hb1R := (mem_inter.mp hb1).1; have hb1_big := (mem_inter.mp hb1).2
        have hlb1_3 := (hR_in_load b1 hb1R).2 hb1_big
        have hAb1_sub_Abo : ctx.A b1 ⊆ ctx.A ctx.c_bo := fun v hv => by
          rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hb1R hord5_notR hord5_sm v (mem_filter.mp hv).2 with hS | hU
          · exact hAbo_eq.symm ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
          · exact hAbo_eq.symm ▸ mem_union_right _ hU
        have hAx_eq : ∀ s ∈ R ∩ ctx.small, ctx.A s = ctx.A ctx.c_bo := fun s hs => by
          have hsR := (mem_inter.mp hs).1; have hssm := (mem_inter.mp hs).2
          have hsub : ctx.A s ⊆ ctx.A ctx.c_bo := fun v hv => by
            rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hsR hord5_notR hord5_sm v (mem_filter.mp hv).2 with hS | hU
            · exact hAbo_eq.symm ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact hAbo_eq.symm ▸ mem_union_right _ hU
          have h5 := (hR_in_load s hsR).1 hssm
          exact eq_of_subset_of_card_le hsub (by change ctx.load ctx.c_bo ≤ ctx.load s; omega)
        have hAb1_sub_inter : ctx.A b1 ⊆ ctx.U s5 ∩ ctx.U b_out := fun v hv => by
          have hvSb1 := (mem_filter.mp hv).2
          have hvnb0 : v ∉ ctx.bstarNoS0 := (ctx.hbig_sub_forbid_n7 hn7).2.2 opt b1 hb1_big v hv
          have hnf : b1 ∉ ctx.forced v := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 v]; simp
          have hvUbo : v ∈ ctx.U b_out := by
            rcases hR_cut b1 hb1R v hvSb1 hnf b_out hbout_notR with hS | hF
            · exfalso; have : 1 ≤ ctx.load b_out := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hS⟩⟩; omega
            · rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (ctx.hneed_pos_of_mem_S opt hvSb1)] at hF
              dsimp only [forbid1] at hF; rw [if_neg (by tauto)] at hF; exact (mem_filter.mp hF).2
          have hvUs5 : v ∈ ctx.U s5 := by
            rcases mem_union.mp (hAbo_eq ▸ hAb1_sub_Abo hv) with hvAs5 | hvUs
            · exfalso
              have hvSs5 := (mem_filter.mp hvAs5).2
              have hsub5 : insert s5 (insert b1 (R ∩ ctx.small)) ⊆ ctx.S v :=
                insert_subset hvSs5 (insert_subset hvSb1 fun s hs => by
                  have hvAs : v ∈ ctx.A s := (hAx_eq s hs).symm ▸ hAb1_sub_Abo hv
                  exact (mem_filter.mp hvAs).2)
              have hb1_not_Rsm : b1 ∉ R ∩ ctx.small := fun h => disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h).2 hb1_big
              have hs5_not_ins : s5 ∉ insert b1 (R ∩ ctx.small) := fun h => by
                rcases mem_insert.mp h with rfl | h'
                · exact disjoint_left.mp ctx.hdisj_sm_big hord5_sm hb1_big
                · exact hord5_notR (mem_inter.mp h').1
              have hc5 := card_le_card hsub5
              rw [card_insert_of_notMem hs5_not_ins, card_insert_of_notMem hb1_not_Rsm, hr3, opt.hS_card v] at hc5
              have hu1 : 1 ≤ ctx.uCnt v := card_pos.mpr ⟨b_out, mem_filter.mpr ⟨mem_univ _, hvUbo⟩⟩
              have hd1 : 1 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
              have hbb0 := ctx.hbb_need0_of_d3s0_3_kbo0 hd3s0 hkbo0
              have hvnb : v ∉ ctx.bother := fun h => by have := hbb0.1 v (mem_union_right _ h); omega
              have hvne : v ≠ ctx.s0 := fun h => by have := hbb0.1 v (mem_union_left _ (h ▸ ctx.hs0_mem)); omega
              have := (ctx.hneed_parity_not_bother hvnb).2 hvne; omega
            · exact hvUs
          exact mem_inter.mpr ⟨hvUs5, hvUbo⟩
        have hc3 := (card_le_card hAb1_sub_inter).trans (ctx.hU_inter_w3_w6_le2 hs5_w3 hbout_w6)
        change ctx.load b1 ≤ 2 at hc3; omega
    · -- r_sm = 2, r_big = 2 => Rᶜ = {s_a, s_b} (both w = 3!), ∑_R load ≥ 16, load s_a ≥ 2, load s_b ≥ 2 => 20!
      have hr2 : (R ∩ ctx.small).card = 2 := by omega
      have hrb2 : (R ∩ ctx.big).card = 2 := by omega
      have hout2 : (ctx.small \ R).card = 2 := by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
      obtain ⟨s_a, hsa, s_b, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < (ctx.small \ R).card)
      have hsa_sm := (mem_sdiff.mp hsa).1; have hsa_notR := (mem_sdiff.mp hsa).2
      have hsb_sm := (mem_sdiff.mp hsb).1; have hsb_notR := (mem_sdiff.mp hsb).2
      have hsa3 : ctx.w s_a = 3 := by
        have hne : s_a ≠ ctx.c_bo := fun h => hsa_notR (h ▸ hboR)
        rw [hsmall_iff] at hsa_sm; rcases ctx.hw_other s_a hne with h | h <;> change ctx.w s_a = _ at h <;> omega
      have hsb3 : ctx.w s_b = 3 := by
        have hne : s_b ≠ ctx.c_bo := fun h => hsb_notR (h ▸ hboR)
        rw [hsmall_iff] at hsb_sm; rcases ctx.hw_other s_b hne with h | h <;> change ctx.w s_b = _ at h <;> omega
      have hAbo_sub_a : ctx.A ctx.c_bo ⊆ ctx.A s_a ∪ ctx.U s_a := fun v hv => by
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hsa_notR hsa_sm v (mem_filter.mp hv).2 with hS | hU
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
        · exact mem_union_right _ hU
      have hAbo_sub_b : ctx.A ctx.c_bo ⊆ ctx.A s_b ∪ ctx.U s_b := fun v hv => by
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hboR hsb_notR hsb_sm v (mem_filter.mp hv).2 with hS | hU
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
        · exact mem_union_right _ hU
      have hlsa_ge2 : 2 ≤ ctx.load s_a := by
        have hc := (card_le_card hAbo_sub_a).trans (card_union_le _ _)
        change ctx.load ctx.c_bo ≤ ctx.load s_a + ctx.w s_a at hc; omega
      have hlsb_ge2 : 2 ≤ ctx.load s_b := by
        have hc := (card_le_card hAbo_sub_b).trans (card_union_le _ _)
        change ctx.load ctx.c_bo ≤ ctx.load s_b + ctx.w s_b at hc; omega
      have hdisj_ab : Disjoint R {s_a, s_b} := disjoint_right.mpr fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'; exact hsa_notR; rw [mem_singleton.mp hx']; exact hsb_notR
      have htot : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b ≤ 20 := by
        have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b = ∑ x ∈ R ∪ {s_a, s_b}, ctx.load x := by
          rw [sum_union hdisj_ab, sum_pair hsab]; omega
        exact h1 ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
      have hd3s0 : ctx.d3 ctx.s0 = 3 := by
        by_contra hne3
        have h19 := hsum19 (by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega)
        have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b ≤ ∑ x : Fin 6, ctx.load x := by
          have heq : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b = ∑ x ∈ R ∪ {s_a, s_b}, ctx.load x := by
            rw [sum_union hdisj_ab, sum_pair hsab]; omega
          exact heq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        omega
      have hkbo0 : ctx.k_bo = 0 := by
        have h1 : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b ≤ ∑ x : Fin 6, ctx.load x := by
          have heq : (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b = ∑ x ∈ R ∪ {s_a, s_b}, ctx.load x := by
            rw [sum_union hdisj_ab, sum_pair hsab]; omega
          exact heq ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        rw [if_pos hd3s0] at hsum_eq_kbo; omega
      have hlsa_2 : ctx.load s_a = 2 := by omega
      have hlsb_2 : ctx.load s_b = 2 := by omega
      have hlbo_5 : ctx.load ctx.c_bo = 5 := by omega
      have hAbo_eq_a : ctx.A ctx.c_bo = ctx.A s_a ∪ ctx.U s_a := by
        have hc : (ctx.A s_a ∪ ctx.U s_a).card = 5 := by
          rw [card_union_of_disjoint (ctx.hdisj_A_U opt s_a)]; change ctx.load s_a + ctx.w s_a = 5; omega
        exact eq_of_subset_of_card_le hAbo_sub_a (by change _ ≤ ctx.load ctx.c_bo; omega)
      have hAbo_eq_b : ctx.A ctx.c_bo = ctx.A s_b ∪ ctx.U s_b := by
        have hc : (ctx.A s_b ∪ ctx.U s_b).card = 5 := by
          rw [card_union_of_disjoint (ctx.hdisj_A_U opt s_b)]; change ctx.load s_b + ctx.w s_b = 5; omega
        exact eq_of_subset_of_card_le hAbo_sub_b (by change _ ≤ ctx.load ctx.c_bo; omega)
      -- Every x ∈ R has A x ⊆ A s_a ∪ U s_a = A c_bo, AND A s_a, A s_b ⊆ A c_bo!
      -- So ALL 20 units of ∑ load live on A c_bo (5 verts)!
      -- Wait: U s_a (3) and U s_b (3) are both ⊆ A c_bo (5), with |U s_a ∩ U s_b| ≤ 1 =>
      -- |U s_a ∪ U s_b| = 5 (so A c_bo = U s_a ∪ U s_b!) and |U s_a ∩ U s_b| = 1!
      -- Every v ∈ A c_bo has d3 v ≥ 1 (need ≤ 4), and the 1 vert in U s_a ∩ U s_b has d3 v ≥ 2 (need ≤ 2) =>
      -- ∑_{v ∈ A c_bo} need v ≤ 4*4 + 2 = 18 < 20!
      have hUa_sub : ctx.U s_a ⊆ ctx.A ctx.c_bo := hAbo_eq_a ▸ subset_union_right
      have hUb_sub : ctx.U s_b ⊆ ctx.A ctx.c_bo := hAbo_eq_b ▸ subset_union_right
      have hcap_le1 := ctx.hsmall_lin hsa_sm hsb_sm hsab
      have hcap_ge1 : 1 ≤ (ctx.U s_a ∩ ctx.U s_b).card := by
        have h1 := card_union_add_card_inter (ctx.U s_a) (ctx.U s_b)
        have h2 := card_le_card (union_subset hUa_sub hUb_sub)
        change _ + _ = ctx.w s_a + ctx.w s_b at h1; change _ ≤ ctx.load ctx.c_bo at h2; omega
      have hAbo_eq_U : ctx.A ctx.c_bo = ctx.U s_a ∪ ctx.U s_b := by
        have h1 := card_union_add_card_inter (ctx.U s_a) (ctx.U s_b)
        change _ + _ = ctx.w s_a + ctx.w s_b at h1
        exact (eq_of_subset_of_card_le (union_subset hUa_sub hUb_sub) (by change ctx.load ctx.c_bo ≤ _; omega)).symm
      have hbb0 := ctx.hbb_need0_of_d3s0_3_kbo0 hd3s0 hkbo0
      have hAbo_disj_bs : Disjoint (ctx.A ctx.c_bo) ctx.bstar := disjoint_left.mpr fun v hv1 hv2 => by
        have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv1).2; have := hbb0.1 v (mem_union_left _ hv2); omega
      have hAbo_disj_bo : Disjoint (ctx.A ctx.c_bo) ctx.bother := disjoint_left.mpr fun v hv1 hv2 => by
        have := ctx.hneed_pos_of_mem_S opt (mem_filter.mp hv1).2; have := hbb0.1 v (mem_union_right _ hv2); omega
      have hsum_Abo : 20 ≤ ∑ v ∈ ctx.A ctx.c_bo, ctx.need v := by
        have huniv : Finset.univ = R ∪ {s_a, s_b} := by
          refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
          rw [card_union_of_disjoint hdisj_ab, card_pair hsab, card_univ, Fintype.card_fin]; omega
        have hsum_eq20 : ∑ x : Fin 6, ctx.load x = 20 := by
          have : ∑ x : Fin 6, ctx.load x = (∑ x ∈ R, ctx.load x) + ctx.load s_a + ctx.load s_b := by
            rw [huniv, sum_union hdisj_ab, sum_pair hsab]; omega
          omega
        have hall_in : ∀ v : Fin 13, 1 ≤ ctx.need v → v ∈ ctx.A ctx.c_bo := fun v hpos => by
          obtain ⟨x, hxS⟩ := card_pos.mp (by rw [opt.hS_card v]; omega : 0 < (ctx.S v).card)
          have hx' : x ∈ R ∪ {s_a, s_b} := huniv ▸ mem_univ x
          rcases mem_union.mp hx' with hxR | hxab
          · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hxR hsa_notR hsa_sm v hxS with hS | hU
            · exact hAbo_eq_a.symm ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact hAbo_eq_a.symm ▸ mem_union_right _ hU
          · rcases mem_insert.mp hxab with rfl | hxb
            · exact hAbo_eq_a.symm ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxS⟩)
            · rw [mem_singleton.mp hxb] at hxS
              exact hAbo_eq_b.symm ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxS⟩)
        have heq := (sum_subset (subset_univ _) (f := ctx.need) fun v _ hvn => by
          by_contra hne0; exact hvn (hall_in v (by omega))).symm
        rw [← ctx.hsum_load_eq_sum_need opt.hS_card] at heq; omega
      have hneed_le4 : ∀ v ∈ ctx.A ctx.c_bo, ctx.need v ≤ 4 := fun v hv => by
        have hu1 : 1 ≤ ctx.uCnt v := by
          rcases mem_union.mp (hAbo_eq_U ▸ hv) with h1 | h2
          · exact card_pos.mpr ⟨s_a, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
          · exact card_pos.mpr ⟨s_b, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
        have hd1 : 1 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
        have hnb' : v ∉ ctx.bother := fun h => disjoint_left.mp hAbo_disj_bo hv h
        have hne' : v ≠ ctx.s0 := fun h => disjoint_left.mp hAbo_disj_bs hv (h ▸ ctx.hs0_mem)
        have := (ctx.hneed_parity_not_bother hnb').2 hne'; omega
      have hneed_le2_cap : ∀ v ∈ ctx.U s_a ∩ ctx.U s_b, ctx.need v ≤ 2 := fun v hv => by
        have hu2 : 2 ≤ ctx.uCnt v := by
          have hsub : ({s_a, s_b} : Finset (Fin 6)) ⊆ ctx.forbid0 v :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hv).1⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hv).2⟩))
          have hc := card_le_card hsub; rw [card_pair hsab] at hc; exact hc
        have hd2 : 2 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
        have hvA := hUa_sub (mem_inter.mp hv).1
        have hnb' : v ∉ ctx.bother := fun h => disjoint_left.mp hAbo_disj_bo hvA h
        have hne' : v ≠ ctx.s0 := fun h => disjoint_left.mp hAbo_disj_bs hvA (h ▸ ctx.hs0_mem)
        have := (ctx.hneed_parity_not_bother hnb').2 hne'; omega
      have hcap_sub : ctx.U s_a ∩ ctx.U s_b ⊆ ctx.A ctx.c_bo := inter_subset_left.trans hUa_sub
      have hsp := sum_sdiff hcap_sub (f := ctx.need)
      have hs1 : ∑ v ∈ ctx.U s_a ∩ ctx.U s_b, ctx.need v ≤ 2 * (ctx.U s_a ∩ ctx.U s_b).card := by
        calc _ ≤ ∑ _v ∈ ctx.U s_a ∩ ctx.U s_b, 2 := sum_le_sum hneed_le2_cap
          _ = 2 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
      have hs2 : ∑ v ∈ ctx.A ctx.c_bo \ (ctx.U s_a ∩ ctx.U s_b), ctx.need v ≤
          4 * (ctx.A ctx.c_bo \ (ctx.U s_a ∩ ctx.U s_b)).card := by
        calc _ ≤ ∑ _v ∈ ctx.A ctx.c_bo \ (ctx.U s_a ∩ ctx.U s_b), 4 :=
              sum_le_sum fun v hv => hneed_le4 v (mem_sdiff.mp hv).1
          _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
      have hc_sp := card_sdiff_add_card_eq_card hcap_sub
      change _ + _ = ctx.load ctx.c_bo at hc_sp; omega


/-- Universal `w = 6` load bound for `n3 = 7`: every `b` with `w b = 6` has `load b ≤ 3`. -/
private lemma hload_u6_le3_n7 (ctx : H4Ctx) (opt : H4Opt ctx) (hn7 : ctx.n3 = 7)
    (b : Fin 6) (hwb6 : ctx.w b = 6) : ctx.load b ≤ 3 := by
  by_contra hgt; push Not at hgt
  have hb_big : b ∈ ctx.big := by rw [hbig_iff]; omega
  have hbig2 : ctx.big.card = 2 := by have := ctx.hbig_card; rw [hn7] at this; exact this
  obtain ⟨R, hbR, hR_L, _, _, hR_cut⟩ := opt.hcut_all b
  have hR_sub_big : R ⊆ ctx.big := fun x hx => by
    have hL := hR_L x hx; dsimp only [Lval] at hL
    rcases ctx.hw_cases x with h | h | h | h
    · have := ctx.hload_u3_le5_n7 opt hn7 x h; omega
    · have hbo : x = ctx.c_bo := by by_contra hne; rcases ctx.hw_other x hne with h' | h' <;> change ctx.w x = _ at h' <;> omega
      rw [hbo] at hL h; have := ctx.hload_u4_le4_n7 opt hn7 h; omega
    · rw [hbig_iff]; omega
    · rw [hbig_iff]; omega
  have hRsm0 : (R ∩ ctx.small).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; exact disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp hx).2 (hR_sub_big (mem_inter.mp hx).1)
  by_cases hR1 : R.card = 1
  · have hAb_sub_d0 : ctx.A b ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0 := fun v hv => by
      have hvSb := (mem_filter.mp hv).2
      have hvnb0 : v ∉ ctx.bstarNoS0 := (ctx.hbig_sub_forbid_n7 hn7).2.2 opt b hb_big v hv
      have hneed_ge3 : 3 ≤ ctx.need v := by
        by_contra hle2; push Not at hle2
        have hsm_sub : ctx.small ⊆ ctx.S v ∪ ctx.forbid0 v := fun s hs => by
          have hs_notR : s ∉ R := fun h => disjoint_left.mp ctx.hdisj_sm_big hs (hR_sub_big h)
          rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hbR hs_notR hs v hvSb with hS | hU
          · exact mem_union_left _ hS
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hU⟩)
        have hsm4 : ctx.small.card = 4 := by have := ctx.hsmall_card; rw [hn7] at this; exact this
        have hS_sm_le1 : (ctx.S v ∩ ctx.small).card ≤ 1 := by
          have hsub : ctx.S v ∩ ctx.small ⊆ (ctx.S v).erase b := fun s hs =>
            mem_erase.mpr ⟨fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ (mem_inter.mp hs).2) hb_big, (mem_inter.mp hs).1⟩
          have hc := card_le_card hsub; rw [card_erase_of_mem hvSb, opt.hS_card v] at hc; omega
        have hcov2 : ctx.small ⊆ (ctx.S v ∩ ctx.small) ∪ ctx.forbid0 v := fun s hs => by
          rcases mem_union.mp (hsm_sub hs) with hS | hF
          · exact mem_union_left _ (mem_inter.mpr ⟨hS, hs⟩)
          · exact mem_union_right _ hF
        have hu3 : 3 ≤ ctx.uCnt v := by
          have hc := (card_le_card hcov2).trans (card_union_le _ _); rw [hsm4] at hc; change 4 ≤ _ + ctx.uCnt v at hc; omega
        have hd3 : 3 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
        have := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S opt hvSb); omega
      have h1 := ctx.hpt_cut_nb0_n7 opt hn7 R hR_cut v hvnb0 b hvSb hbR
      rw [if_neg (by omega), hR1] at h1
      have hm1 : 1 ≤ (ctx.S v ∩ R).card := card_pos.mpr ⟨b, mem_inter.mpr ⟨hvSb, hbR⟩⟩
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hc4 := (card_le_card hAb_sub_d0).trans ctx.hd3_eq0_le1
    change ctx.load b ≤ 1 at hc4; omega
  · have hR2 : R.card = 2 := by
      have hle2 : R.card ≤ 2 := (card_le_card hR_sub_big).trans (le_of_eq hbig2)
      have hge1 : 1 ≤ R.card := card_pos.mpr ⟨b, hbR⟩; omega
    have hR_eq_big : R = ctx.big := eq_of_subset_of_card_le hR_sub_big (by omega)
    have h0in : ctx.w 0 = 7 → (0 : Fin 6) ∈ R := fun h7 => hR_eq_big.symm ▸ (by rw [hbig_iff]; omega)
    have h10 := (ctx.hsum_R_load_le_n7 opt hn7 R hR_cut).2.1 hR2 h0in (by omega)
    obtain ⟨b', hb'⟩ := card_pos.mp (by rw [card_erase_of_mem hbR, hR2]; omega : 0 < (R.erase b).card)
    have hb'ne := (mem_erase.mp hb').1; have hb'R := (mem_erase.mp hb').2
    have hb'_big := hR_sub_big hb'R
    have hR_eq : R = {b, b'} :=
      (eq_of_subset_of_card_le (insert_subset hbR (singleton_subset_iff.mpr hb'R)) (by rw [card_pair hb'ne.symm, hR2])).symm
    have hP_sub : ctx.A b ∪ ctx.A b' ⊆ Finset.univ.filter fun v : Fin 13 =>
        (ctx.S v ∩ R).Nonempty ∧ (v ∉ ctx.bstarNoS0 ∨ (R ∩ ctx.small).card = 1) := fun v hv => by
      rcases mem_union.mp hv with h1 | h2
      · exact mem_filter.mpr ⟨mem_univ _, ⟨b, mem_inter.mpr ⟨(mem_filter.mp h1).2, hbR⟩⟩,
          Or.inl ((ctx.hbig_sub_forbid_n7 hn7).2.2 opt b hb_big v h1)⟩
      · exact mem_filter.mpr ⟨mem_univ _, ⟨b', mem_inter.mpr ⟨(mem_filter.mp h2).2, hb'R⟩⟩,
          Or.inl ((ctx.hbig_sub_forbid_n7 hn7).2.2 opt b' hb'_big v h2)⟩
    have hun_le := card_le_card hP_sub
    have hL' := hR_L b' hb'R; dsimp only [Lval] at hL'
    have hsumR_eq : ∑ x ∈ R, ctx.load x = ctx.load b + ctx.load b' := by rw [hR_eq, sum_pair hb'ne.symm]
    have hAb_le_un : ctx.load b ≤ (ctx.A b ∪ ctx.A b').card := card_le_card subset_union_left
    rw [hbig_iff] at hb'_big
    rcases ctx.hw_cases b' with h | h | h | h
    · omega
    · omega
    · omega
    · -- w b' = 7 => load b' ≥ 2, load b = 4, load b' = 2, |A b ∪ A b'| = 4 => |A b ∩ A b'| = 2, both d3 = 0!
      have hcap_ge2 : 2 ≤ (ctx.A b ∩ ctx.A b').card := by
        have := card_union_add_card_inter (ctx.A b) (ctx.A b')
        change _ + _ = ctx.load b + ctx.load b' at this; omega
      have hcap_sub_d0 : ctx.A b ∩ ctx.A b' ⊆ Finset.univ.filter fun v : Fin 13 => ctx.d3 v = 0 := fun v hv => by
        have hvAb := (mem_inter.mp hv).1; have hvAb' := (mem_inter.mp hv).2
        have hvnb0 := (ctx.hbig_sub_forbid_n7 hn7).2.2 opt b hb_big v hvAb
        have hm2 : 2 ≤ (ctx.S v ∩ R).card := by
          have hsub : ({b, b'} : Finset (Fin 6)) ⊆ ctx.S v ∩ R :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp hvAb).2, hbR⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hvAb').2, hb'R⟩))
          have hc := card_le_card hsub; rw [card_pair hb'ne.symm] at hc; exact hc
        have h1 := ctx.hpt_cut_nb0_n7 opt hn7 R hR_cut v hvnb0 b (mem_filter.mp hvAb).2 hbR
        have hif : ¬ (ctx.w 0 = 7 ∧ (0 : Fin 6) ∉ R ∧ ctx.need v ≤ 2) := fun ⟨h7, hn0, _⟩ => hn0 (h0in h7)
        rw [if_neg hif, hR2] at h1
        exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hc2 := (card_le_card hcap_sub_d0).trans ctx.hd3_eq0_le1
      omega


/-- `ValidCap` predicate for `n3 = 7` schedules: valid, respects all four load caps,
    and has at least one `w = 3` color with `load ≤ 4`. -/
private def ValidCapN7 (ctx : H4Ctx) (S' : Fin 13 → Finset (Fin 6)) : Prop :=
  (∀ v, (S' v).card = ctx.need v) ∧
  (∀ v, ctx.forced v ⊆ S' v) ∧
  (∀ v, Disjoint (S' v) (ctx.forbid v)) ∧
  (∀ c : Fin 6, (Finset.univ.filter fun v : Fin 13 => c ∈ S' v).card + ctx.w c ≤ if ctx.w c = 7 then 10 else if ctx.w c = 6 then 9 else 8) ∧
  (∃ c : Fin 6, ctx.w c = 3 ∧ (Finset.univ.filter fun v : Fin 13 => c ∈ S' v).card ≤ 4)


/-- Total load on `w3` colors `Ew3val` (placed between `E6` and `E7` so `c_bo` is preferred over `w3` on ties). -/
private def Ew3val (ctx : H4Ctx) (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
  ∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card


/-- Pairwise non-`bstarNoS0` overlap energy `E8` on `w3` colors. -/
private def E8val (ctx : H4Ctx) (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
  ∑ c1 ∈ ctx.w3, ∑ c2 ∈ ctx.w3.erase c1,
    (Finset.univ.filter fun v : Fin 13 => c1 ∈ S' v ∧ c2 ∈ S' v ∧ v ∉ ctx.bstarNoS0).card ^ 2


/-- Optimality bundle for `n3 = 7` (`ValidCapN7` + global `E1` + `(E4, E5, E6, Ew3, E7, E8)` without `E2`). -/
private structure H4OptN7 (ctx : H4Ctx) where
  hS_card : ∀ v : Fin 13, (ctx.S v).card = ctx.need v
  hS_forced : ∀ v : Fin 13, ctx.forced v ⊆ ctx.S v
  hS_disj : ∀ v : Fin 13, Disjoint (ctx.S v) (ctx.forbid v)
  hcap : ∀ c : Fin 6, ctx.Lval c ≤ if ctx.w c = 7 then 10 else if ctx.w c = 6 then 9 else 8
  hlast4 : ∃ c : Fin 6, ctx.w c = 3 ∧ ctx.load c ≤ 4
  hminE1 : ∀ S' : Fin 13 → Finset (Fin 6),
    ((∀ v, (S' v).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx.forbid v))) →
    ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2 ≤
    ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2
  hminE4 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2 ≤
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2
  hminE5 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2 ≤
    ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2
  hminE6 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) →
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2 ≤
    ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2
  hminEw3 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2) →
    ctx.Ew3val ctx.S ≤ ctx.Ew3val S'
  hminE7 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2) →
    ctx.Ew3val S' = ctx.Ew3val ctx.S →
    ∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)).card ^ 2 ≤
    ∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)).card ^ 2
  hminE8 : ∀ S' : Fin 13 → Finset (Fin 6), ctx.ValidCapN7 S' →
    (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx.w c) ^ 2 =
     ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x).card + ctx.w c) ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
      ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) →
    (∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx.small).card ≤ 1).card ^ 2 =
     ∑ c ∈ ctx.big, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) →
    (∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.small).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.small, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.small).card ≤ 1)).card ^ 2) →
    ctx.Ew3val S' = ctx.Ew3val ctx.S →
    (∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx.bstarNoS0 ∨ (S' x ∩ ctx.w3).card ≤ 1)).card ^ 2 =
     ∑ c ∈ ctx.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (x ∈ ctx.bstarNoS0 ∨ (ctx.S x ∩ ctx.w3).card ≤ 1)).card ^ 2) →
    ctx.E8val ctx.S ≤ ctx.E8val S'
  hcut_E1 : ∀ c_hi : Fin 6, ∃ R : Finset (Fin 6),
    c_hi ∈ R ∧
    (∀ c ∈ R, ctx.Lval c_hi - 1 ≤ ctx.Lval c) ∧
    (∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)


/-- Basic load & structural consequences of `H4OptN7`. -/
private lemma hload_u3_le5_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (c : Fin 6) (hw : ctx.w c = 3) :
    ctx.load c ≤ 5 := by
  have h := opt.hcap c; rw [if_neg (by omega), if_neg (by omega)] at h; dsimp only [Lval] at h; omega


private lemma hload_u4_le4_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (c : Fin 6) (hw : ctx.w c = 4) :
    ctx.load c ≤ 4 := by
  have h := opt.hcap c; rw [if_neg (by omega), if_neg (by omega)] at h; dsimp only [Lval] at h; omega


private lemma hload_u6_le3_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (c : Fin 6) (hw : ctx.w c = 6) :
    ctx.load c ≤ 3 := by
  have h := opt.hcap c; rw [if_neg (by omega), if_pos hw] at h; dsimp only [Lval] at h; omega


private lemma hload_last_le4_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) : ctx.load (ctx.ord 5) ≤ 4 := by
  obtain ⟨c, hwc, hlc⟩ := opt.hlast4
  have hle : ctx.load (ctx.ord 5) ≤ ctx.load (ctx.ord (ctx.ord.symm c)) :=
    ctx.hord_load_anti (show ctx.ord.symm c ≤ 5 from Fin.le_last _)
      (by rw [ctx.ord.apply_symm_apply, hwc, ctx.hw_ord5_eq3])
  rw [ctx.ord.apply_symm_apply] at hle; omega


private lemma hsum_load_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7) :
    (∑ c : Fin 6, ctx.load c) + ctx.k_bo = 19 + (if ctx.d3 ctx.s0 = 3 then 1 else 0) ∧
    (∑ c : Fin 6, ctx.load c ≤ 20) ∧
    (ctx.d3 ctx.s0 ≤ 2 → ∑ c : Fin 6, ctx.load c ≤ 19) := by
  have h1 := ctx.hsum_need
  rw [← ctx.hsum_load_eq_sum_need opt.hS_card, hn7] at h1
  refine ⟨by omega, ?_, ?_⟩
  · split_ifs at h1 <;> omega
  · intro h2; rw [if_neg (by omega)] at h1; omega


private lemma hneed_pos_of_mem_S_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) {v : Fin 13} {c : Fin 6}
    (hc : c ∈ ctx.S v) : 1 ≤ ctx.need v := by
  rw [← opt.hS_card v]; exact card_pos.mpr ⟨c, hc⟩


private lemma hbig_not_b0_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (b : Fin 6) (hb : b ∈ ctx.big) (v : Fin 13) (hv : v ∈ ctx.A b) : v ∉ ctx.bstarNoS0 := fun hvb0 =>
  disjoint_left.mp (opt.hS_disj v) (mem_filter.mp hv).2
    (((ctx.hbig_sub_forbid_n7 hn7).1 v hvb0 (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv).2)).2 hb)


private lemma hforbid0_sub_forbid_n7 (ctx : H4Ctx) (v : Fin 13) : ctx.forbid0 v ⊆ ctx.forbid v := by
  intro c hc; dsimp only [forbid]
  split_ifs with h0 h1
  · exact mem_univ c
  · apply mem_union_left; dsimp only [forbid1]; split_ifs; exact mem_insert_of_mem hc; exact hc
  · dsimp only [forbid1]; split_ifs; exact mem_insert_of_mem hc; exact hc


private lemma hdisj_A_U_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (c : Fin 6) : Disjoint (ctx.A c) (ctx.U c) :=
  disjoint_left.mpr fun v hvA hvU =>
    disjoint_left.mp (opt.hS_disj v) (mem_filter.mp hvA).2
      (ctx.hforbid0_sub_forbid_n7 v (mem_filter.mpr ⟨mem_univ c, hvU⟩))


private lemma hpt_cut_nb0_optN7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (R : Finset (Fin 6))
    (hR_cut : ∀ c ∈ R, ∀ v : Fin 13, c ∈ ctx.S v → c ∉ ctx.forced v →
      ∀ c' ∉ R, c' ∈ ctx.S v ∨ c' ∈ ctx.forbid v)
    (v : Fin 13) (hvnb0 : v ∉ ctx.bstarNoS0) (c0 : Fin 6) (hc0S : c0 ∈ ctx.S v) (hc0R : c0 ∈ R) :
    (ctx.S v ∩ R).card + ctx.d3 v + (6 - R.card) ≤
      6 + (if (ctx.need v ≤ 2 ∧ ctx.w 0 = 7) ∧ (0 : Fin 6) ∉ R then 1 else 0) +
      (if v = ctx.s0 then 1 else 0) := by
  have hforb_eq : ctx.forbid v = ctx.forbid1 v :=
    ctx.hforbid_of_not_bstarNoS0 hvnb0 (ctx.hneed_pos_of_mem_S_optN7 opt hc0S)
  have hc0_nf : c0 ∉ ctx.forced v := by rw [(ctx.hbig_sub_forbid_n7 hn7).2.1 v]; simp
  have hcov : Finset.univ \ R ⊆ (ctx.S v \ R) ∪ (ctx.forbid1 v \ R) := fun c' hc' => by
    have hc'nR := (mem_sdiff.mp hc').2
    rcases hR_cut c0 hc0R v hc0S hc0_nf c' hc'nR with hS | hF
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hS, hc'nR⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hforb_eq ▸ hF, hc'nR⟩)
  have hcard_cov : 6 - R.card ≤ (ctx.S v \ R).card + (ctx.forbid1 v \ R).card := by
    have h1 := (card_le_card hcov).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin] at h1; exact h1
  have hSv_split : (ctx.S v \ R).card + (ctx.S v ∩ R).card = ctx.need v := by
    rw [card_sdiff_add_card_inter, opt.hS_card v]
  have hf1_le : (ctx.forbid1 v \ R).card ≤
      ctx.uCnt v + (if (ctx.need v ≤ 2 ∧ ctx.w 0 = 7) ∧ (0 : Fin 6) ∉ R then 1 else 0) := by
    dsimp only [forbid1]
    by_cases hcond : ctx.need v ≤ 2 ∧ ctx.w 0 = 7
    · rw [if_pos hcond]
      by_cases h0R : (0 : Fin 6) ∉ R
      · rw [if_pos ⟨hcond, h0R⟩]
        exact (card_le_card sdiff_subset).trans (card_insert_le _ _)
      · rw [if_neg (by tauto)]
        have h0in : (0 : Fin 6) ∈ R := by tauto
        have hsub : insert (0 : Fin 6) (ctx.forbid0 v) \ R ⊆ ctx.forbid0 v := fun x hx => by
          rcases mem_insert.mp (mem_sdiff.mp hx).1 with rfl | hf0
          · exact absurd h0in (mem_sdiff.mp hx).2
          · exact hf0
        exact (card_le_card hsub).trans (by change ctx.uCnt v ≤ _; omega)
    · rw [if_neg hcond, if_neg (by tauto)]
      exact (card_le_card sdiff_subset).trans (by change ctx.uCnt v ≤ _; omega)
  have hu_eq := ctx.hd3_eq_uCnt v
  have hnd_d3 : ctx.need v + 2 * ctx.d3 v ≤ 6 := by
    have hd := ctx.hdeg v; change ctx.d3 v ≤ 3 at hd
    dsimp only [need, d2, base]
    by_cases hvs : v = ctx.s0
    · subst hvs; by_cases ha : ctx.s0 ∈ ctx.bstar <;> by_cases hb : ctx.s0 ∈ ctx.bother <;> simp_all <;> omega
    · by_cases ha : v ∈ ctx.bstar <;> by_cases hb : v ∈ ctx.bother <;> simp_all <;> omega
  have hnd_u : ctx.need v + ctx.uCnt v ≤ 6 := by
    have hdisj := disjoint_of_subset_right (ctx.hforbid0_sub_forbid_n7 v) (opt.hS_disj v)
    have h1 := card_union_of_disjoint hdisj
    have h2 : (ctx.S v ∪ ctx.forbid0 v).card ≤ 6 := (card_le_univ _).trans (by simp)
    rw [opt.hS_card v] at h1; change ctx.need v + ctx.uCnt v ≤ 6; omega
  have hvs_bstar : v ∈ ctx.bstar → v = ctx.s0 := fun hb => by
    by_contra hne; exact hvnb0 (mem_erase.mpr ⟨hne, hb⟩)
  by_cases hvs : v = ctx.s0
  · subst hvs; rw [if_pos ctx.hs0_mem] at hu_eq; rw [if_pos rfl]; omega
  · have hnb : v ∉ ctx.bstar := fun hb => hvs (hvs_bstar hb)
    rw [if_neg hnb] at hu_eq; rw [if_neg hvs]; omega


set_option maxHeartbeats 1200000 in
/-- Construct `ctx'` and `H4OptN7 ctx'` from an `n3 = 7` `H4Ctx` and `H4Opt ctx`
    by minimizing `(E1, E4, E5, E6, E7, E8)` over `ValidCapN7`. -/
private lemma exists_opt_n7 (ctx0 : H4Ctx) (opt0 : H4Opt ctx0) (hn7 : ctx0.n3 = 7) (hw66 : ctx0.w ctx0.c_bo = 4) :
    ∃ (ctx : H4Ctx), Nonempty (H4OptN7 ctx) ∧
      ctx.L = ctx0.L ∧ ctx.L3 = ctx0.L3 ∧ ctx.n3 = 7 ∧ ctx.w ctx.c_bo = 4 := by
  have hS0_validCap : ctx0.ValidCapN7 ctx0.S := by
    refine ⟨opt0.hS_card, opt0.hS_forced, opt0.hS_disj, fun c => ?_, ?_⟩
    · rcases ctx0.hw_cases c with h3 | h4 | h6 | h7
      · rw [if_neg (by omega), if_neg (by omega)]
        have := ctx0.hload_u3_le5_n7 opt0 hn7 c h3; change ctx0.load c + ctx0.w c ≤ 8; omega
      · rw [if_neg (by omega), if_neg (by omega)]
        have hbo : c = ctx0.c_bo := by by_contra hne; rcases ctx0.hw_other c hne with h' | h' <;> change ctx0.w c = _ at h' <;> omega
        have h4' : ctx0.w ctx0.c_bo = 4 := hbo ▸ h4
        have := ctx0.hload_u4_le4_n7 opt0 hn7 h4'
        rw [hbo]; change ctx0.load ctx0.c_bo + ctx0.w ctx0.c_bo ≤ 8; omega
      · rw [if_neg (by omega), if_pos h6]
        have := ctx0.hload_u6_le3_n7 opt0 hn7 c h6; change ctx0.load c + ctx0.w c ≤ 9; omega
      · rw [if_pos h7]
        have h3 : ctx0.load c ≤ 3 := by
          have hcbo : c = ctx0.c_bo := by by_contra hne; rcases ctx0.hw_other c hne with h' | h' <;> change ctx0.w c = _ at h' <;> omega
          -- Note: for n3 = 7, load c ≤ 3 directly from hcut_all c + hW12:
          by_contra hgt; push Not at hgt
          obtain ⟨R, hcR, hR_L, _, _, hR_cut⟩ := opt0.hcut_all c
          have hL0 : 11 ≤ ctx0.Lval c := by dsimp only [Lval]; omega
          have hReq : R = {c} := by
            ext x; simp only [mem_singleton]; constructor
            · intro hxR; by_contra hne
              have hLx := hR_L x hxR
              have hwx_le6 : ctx0.w x ≤ 6 := by rcases ctx0.hw_other x (hcbo ▸ hne) with h' | h' <;> change ctx0.w x = _ at h' <;> omega
              rcases ctx0.hw_cases x with hx3 | hx4 | hx6 | hx7
              · have := ctx0.hload_u3_le5_n7 opt0 hn7 x hx3; dsimp only [Lval] at hLx; omega
              · have hxbo : x = ctx0.c_bo := by by_contra h'; rcases ctx0.hw_other x h' with h1 | h1 <;> change ctx0.w x = _ at h1 <;> omega
                exact hne (hxbo.trans hcbo.symm)
              · have := ctx0.hload_u6_le3_n7 opt0 hn7 x hx6; dsimp only [Lval] at hLx; omega
              · omega
            · rintro rfl; exact hcR
          have hsub0 : ctx0.A c ⊆ Finset.univ.filter fun v : Fin 13 => ctx0.d3 v = 0 := fun v hv => by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hvSc := (mem_filter.mp hv).2
            have hvnb0 := (ctx0.hbig_sub_forbid_n7 hn7).2.2 opt0 c (by rw [hbig_iff]; omega) v hv
            have hnf : c ∉ ctx0.forced v := by rw [(ctx0.hbig_sub_forbid_n7 hn7).2.1 v]; simp
            have hfeq : ctx0.forbid v = ctx0.forbid0 v := by
              rw [ctx0.hforbid_of_not_bstarNoS0 hvnb0 (ctx0.hneed_pos_of_mem_S opt0 hvSc)]
              dsimp only [forbid1]
              have hc0 : c = 0 := by
                have hle : ctx0.w c ≤ ctx0.w 0 := ctx0.hw_anti 0 c (Fin.zero_le c)
                have hw0 : ctx0.w 0 = 7 := by rcases ctx0.hw_cases 0 with h | h | h | h <;> omega
                have h0bo : (0 : Fin 6) = ctx0.c_bo := by by_contra h'; rcases ctx0.hw_other 0 h' with h1 | h1 <;> change ctx0.w 0 = _ at h1 <;> omega
                exact hcbo.trans h0bo.symm
              by_cases h2 : ctx0.need v ≤ 2 ∧ ctx0.w 0 = 7
              · exfalso
                have h0F : (0 : Fin 6) ∈ ctx0.forbid v := by
                  rw [ctx0.hforbid_of_not_bstarNoS0 hvnb0 (ctx0.hneed_pos_of_mem_S opt0 hvSc)]
                  dsimp only [forbid1]; rw [if_pos h2]; exact mem_insert_self _ _
                exact disjoint_left.mp (opt0.hS_disj v) (hc0 ▸ hvSc) h0F
              · rw [if_neg h2]
            have hcov : Finset.univ.erase c ⊆ (ctx0.S v).erase c ∪ ctx0.forbid0 v := fun x hx => by
              have hxnR : x ∉ R := by rw [hReq, mem_singleton]; exact (mem_erase.mp hx).1
              rcases hR_cut c hcR v hvSc hnf x hxnR with hS | hF
              · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hx).1, hS⟩)
              · exact mem_union_right _ (hfeq ▸ hF)
            have h5 : 5 ≤ (ctx0.need v - 1) + ctx0.uCnt v := by
              have hc := (card_le_card hcov).trans (card_union_le _ _)
              rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin, card_erase_of_mem hvSc, opt0.hS_card v] at hc
              exact hc
            have hu := ctx0.hd3_eq_uCnt v
            have hnd_d3 : ctx0.need v + 2 * ctx0.d3 v ≤ 6 := by
              have hd := ctx0.hdeg v; change ctx0.d3 v ≤ 3 at hd
              dsimp only [need, d2, base]
              by_cases hvs : v = ctx0.s0
              · subst hvs; by_cases ha : ctx0.s0 ∈ ctx0.bstar <;> by_cases hb : ctx0.s0 ∈ ctx0.bother <;> simp_all <;> omega
              · by_cases ha : v ∈ ctx0.bstar <;> by_cases hb : v ∈ ctx0.bother <;> simp_all <;> omega
            have hpos := ctx0.hneed_pos_of_mem_S opt0 hvSc
            by_cases hvs : v ∈ ctx0.bstar
            · have hvs0 : v = ctx0.s0 := by by_contra hne; exact hvnb0 (mem_erase.mpr ⟨hne, hvs⟩)
              rw [if_pos hvs] at hu; omega
            · rw [if_neg hvs] at hu; omega
          have h0_le1 : (Finset.univ.filter fun v : Fin 13 => ctx0.d3 v = 0).card ≤ 1 := by
            have hW := ctx0.hW12
            have hcomp : (Finset.univ.filter fun v : Fin 13 => ctx0.d3 v = 0) ⊆
                Finset.univ \ (Finset.univ.filter fun v : Fin 13 => ∃ b ∈ ctx0.L3, v ∈ b) := fun v hv => by
              refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
              obtain ⟨b, hbL3, hvb⟩ := (mem_filter.mp h).2
              have hpos : 1 ≤ ctx0.d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩
              have h0 := (mem_filter.mp hv).2; omega
            have hc := card_le_card hcomp
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hc; omega
          have hc := (card_le_card hsub0).trans h0_le1; change ctx0.load c ≤ 1 at hc; omega
        change ctx0.load c + ctx0.w c ≤ 10; omega
    · exact ⟨ctx0.ord 5, ctx0.hw_ord5_eq3, ctx0.hload_last_le4 opt0⟩
  let E1 (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
    ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + ctx0.w c) ^ 2
  let E4 (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
    ∑ c ∈ ctx0.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
      ((x ∈ ctx0.bstarNoS0 ∧ ctx0.need x ≤ 2) ∨ Disjoint (S' x) ctx0.small)).card ^ 2
  let E5 (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
    ∑ c ∈ ctx0.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx0.small).card ≤ 1).card ^ 2
  let E6 (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
    ∑ c ∈ ctx0.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx0.bstarNoS0 ∨ (S' x ∩ ctx0.small).card ≤ 1)).card ^ 2
  let Ew3 (S' : Fin 13 → Finset (Fin 6)) : ℕ := ctx0.Ew3val S'
  let E7 (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
    ∑ c ∈ ctx0.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx0.bstarNoS0 ∨ (S' x ∩ ctx0.w3).card ≤ 1)).card ^ 2
  let E8 (S' : Fin 13 → Finset (Fin 6)) : ℕ := ctx0.E8val S'
  have hEw3_lt : ∀ S', Ew3 S' < 100 := fun S' => by
    have h1 : ∀ c ∈ ctx0.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ≤ 13 := fun c _ =>
      (card_le_univ _).trans (by simp)
    have hw6 : ctx0.w3.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul]); dsimp only [Ew3, Ew3val]; nlinarith
  have hE8_lt : ∀ S', E8 S' < 6000 := fun S' => by
    dsimp only [E8, E8val]
    have h1 : ∀ c1 ∈ ctx0.w3, ∑ c2 ∈ ctx0.w3.erase c1,
        (Finset.univ.filter fun v : Fin 13 => c1 ∈ S' v ∧ c2 ∈ S' v ∧ v ∉ ctx0.bstarNoS0).card ^ 2 ≤ 6 * 169 := fun c1 _ => by
      have h2 : ∀ c2 ∈ ctx0.w3.erase c1,
          (Finset.univ.filter fun v : Fin 13 => c1 ∈ S' v ∧ c2 ∈ S' v ∧ v ∉ ctx0.bstarNoS0).card ^ 2 ≤ 169 := fun c2 _ => by
        have hle : (Finset.univ.filter fun v : Fin 13 => c1 ∈ S' v ∧ c2 ∈ S' v ∧ v ∉ ctx0.bstarNoS0).card ≤ 13 :=
          (card_le_univ _).trans (by simp)
        nlinarith
      have hs := (sum_le_sum h2).trans (by rw [sum_const, smul_eq_mul])
      have hle6 : (ctx0.w3.erase c1).card ≤ 6 := (card_le_univ _).trans (by simp)
      nlinarith
    have hw6 : ctx0.w3.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul])
    -- Actually w3.card ≤ 4 for n3 = 7, so ≤ 4 * 3 * 169 = 2028 < 6000!
    have hw4 : ctx0.w3.card ≤ 4 := by
      have hsub : ctx0.w3 ⊆ ctx0.small := fun c hc => by rw [hsmall_iff]; have := (mem_filter.mp hc).2; omega
      have hsm4 : ctx0.small.card = 4 := by have := ctx0.hsmall_card; rw [hn7] at this; exact this
      exact (card_le_card hsub).trans (le_of_eq hsm4)
    nlinarith
  have hE7_lt : ∀ S', E7 S' < 1100 := fun S' => by
    have h1 : ∀ c ∈ ctx0.w3, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx0.bstarNoS0 ∨ (S' x ∩ ctx0.w3).card ≤ 1)).card ^ 2 ≤ 169 := fun c _ => by
      have hle : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx0.bstarNoS0 ∨ (S' x ∩ ctx0.w3).card ≤ 1)).card ≤ 13 := (card_le_univ _).trans (by simp)
      nlinarith
    have hw6 : ctx0.w3.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul]); dsimp only [E7]; nlinarith
  have hE6_lt : ∀ S', E6 S' < 1100 := fun S' => by
    have h1 : ∀ c ∈ ctx0.small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx0.bstarNoS0 ∨ (S' x ∩ ctx0.small).card ≤ 1)).card ^ 2 ≤ 169 := fun c _ => by
      have hle : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (x ∈ ctx0.bstarNoS0 ∨ (S' x ∩ ctx0.small).card ≤ 1)).card ≤ 13 := (card_le_univ _).trans (by simp)
      nlinarith
    have hw6 : ctx0.small.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul]); dsimp only [E6]; nlinarith
  have hE5_lt : ∀ S', E5 S' < 1100 := fun S' => by
    have h1 : ∀ c ∈ ctx0.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx0.small).card ≤ 1).card ^ 2 ≤ 169 := fun c _ => by
      have hle : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ ctx0.small).card ≤ 1).card ≤ 13 := (card_le_univ _).trans (by simp)
      nlinarith
    have hw6 : ctx0.big.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul]); dsimp only [E5]; nlinarith
  have hE4_lt : ∀ S', E4 S' < 1100 := fun S' => by
    have h1 : ∀ c ∈ ctx0.big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ ctx0.bstarNoS0 ∧ ctx0.need x ≤ 2) ∨ Disjoint (S' x) ctx0.small)).card ^ 2 ≤ 169 := fun c _ => by
      have hle : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
          ((x ∈ ctx0.bstarNoS0 ∧ ctx0.need x ≤ 2) ∨ Disjoint (S' x) ctx0.small)).card ≤ 13 := (card_le_univ _).trans (by simp)
      nlinarith
    have hw6 : ctx0.big.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul]); dsimp only [E4]; nlinarith
  let M7 : ℕ := 6000
  let Mw3 : ℕ := 1100 * M7
  let M6 : ℕ := 100 * Mw3
  let M5 : ℕ := 1100 * M6
  let M4 : ℕ := 1100 * M5
  let M1 : ℕ := 1100 * M4
  let key (S' : Fin 13 → Finset (Fin 6)) : ℕ :=
    M1 * E1 S' + M4 * E4 S' + M5 * E5 S' + M6 * E6 S' + Mw3 * Ew3 S' + M7 * E7 S' + E8 S'
  let P (e : ℕ) : Prop := ∃ S' : Fin 13 → Finset (Fin 6), ctx0.ValidCapN7 S' ∧ key S' = e
  have hPex : ∃ e, P e := ⟨key ctx0.S, ctx0.S, hS0_validCap, rfl⟩
  obtain ⟨S, hS_vc, hS_key⟩ := Nat.find_spec hPex
  have hkey_le : ∀ S', ctx0.ValidCapN7 S' → key S ≤ key S' := fun S' hV => by
    rw [hS_key]; exact Nat.find_min' hPex ⟨S', hV, rfl⟩
  have hE1_vc : ∀ S', ctx0.ValidCapN7 S' → E1 S ≤ E1 S' := fun S' hV => by
    have hk := hkey_le S' hV; dsimp only [key, M1, M4, M5, M6, Mw3, M7] at hk
    have := hE4_lt S; have := hE5_lt S; have := hE6_lt S; have := hEw3_lt S; have := hE7_lt S; have := hE8_lt S
    have := hE4_lt S'; have := hE5_lt S'; have := hE6_lt S'; have := hEw3_lt S'; have := hE7_lt S'; have := hE8_lt S'
    linarith
  have hminE1_glob : ∀ S', ((∀ v, (S' v).card = ctx0.need v) ∧ (∀ v, ctx0.forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (ctx0.forbid v))) →
      E1 S ≤ E1 S' := fun S' hV => (hE1_vc ctx0.S hS0_validCap).trans (opt0.hminE1 S' hV)
  have hminE4 : ∀ S', ctx0.ValidCapN7 S' → E1 S' = E1 S → E4 S ≤ E4 S' := fun S' hV h1 => by
    have hk := hkey_le S' hV; dsimp only [key, M1, M4, M5, M6, Mw3, M7] at hk; rw [h1] at hk
    have := hE5_lt S; have := hE6_lt S; have := hEw3_lt S; have := hE7_lt S; have := hE8_lt S
    have := hE5_lt S'; have := hE6_lt S'; have := hEw3_lt S'; have := hE7_lt S'; have := hE8_lt S'; linarith
  have hminE5 : ∀ S', ctx0.ValidCapN7 S' → E1 S' = E1 S → E4 S' = E4 S → E5 S ≤ E5 S' := fun S' hV h1 h4 => by
    have hk := hkey_le S' hV; dsimp only [key, M1, M4, M5, M6, Mw3, M7] at hk; rw [h1, h4] at hk
    have := hE6_lt S; have := hEw3_lt S; have := hE7_lt S; have := hE8_lt S
    have := hE6_lt S'; have := hEw3_lt S'; have := hE7_lt S'; have := hE8_lt S'; linarith
  have hminE6 : ∀ S', ctx0.ValidCapN7 S' → E1 S' = E1 S → E4 S' = E4 S → E5 S' = E5 S → E6 S ≤ E6 S' := fun S' hV h1 h4 h5 => by
    have hk := hkey_le S' hV; dsimp only [key, M1, M4, M5, M6, Mw3, M7] at hk; rw [h1, h4, h5] at hk
    have := hEw3_lt S; have := hE7_lt S; have := hE8_lt S; have := hEw3_lt S'; have := hE7_lt S'; have := hE8_lt S'; linarith
  have hminEw3 : ∀ S', ctx0.ValidCapN7 S' → E1 S' = E1 S → E4 S' = E4 S → E5 S' = E5 S → E6 S' = E6 S → Ew3 S ≤ Ew3 S' := fun S' hV h1 h4 h5 h6 => by
    have hk := hkey_le S' hV; dsimp only [key, M1, M4, M5, M6, Mw3, M7] at hk; rw [h1, h4, h5, h6] at hk
    have := hE7_lt S; have := hE8_lt S; have := hE7_lt S'; have := hE8_lt S'; linarith
  have hminE7 : ∀ S', ctx0.ValidCapN7 S' → E1 S' = E1 S → E4 S' = E4 S → E5 S' = E5 S → E6 S' = E6 S → Ew3 S' = Ew3 S → E7 S ≤ E7 S' := fun S' hV h1 h4 h5 h6 hw => by
    have hk := hkey_le S' hV; dsimp only [key, M1, M4, M5, M6, Mw3, M7] at hk; rw [h1, h4, h5, h6, hw] at hk
    have := hE8_lt S; have := hE8_lt S'; linarith
  have hminE8 : ∀ S', ctx0.ValidCapN7 S' → E1 S' = E1 S → E4 S' = E4 S → E5 S' = E5 S → E6 S' = E6 S → Ew3 S' = Ew3 S → E7 S' = E7 S → E8 S ≤ E8 S' := fun S' hV h1 h4 h5 h6 hw h7 => by
    have hk := hkey_le S' hV; dsimp only [key, M1, M4, M5, M6, Mw3, M7] at hk; rw [h1, h4, h5, h6, hw, h7] at hk; linarith
  -- Prove hcut_E1 from global hminE1_glob via exists_path_shift!
  let step (c1 c2 : Fin 6) : Prop :=
    ∃ v : Fin 13, c1 ∈ S v ∧ c1 ∉ ctx0.forced v ∧ c2 ∉ S v ∧ c2 ∉ ctx0.forbid v
  have hsplit_univ : ∀ (a b : Fin 6) (_ : a ≠ b) (f : Fin 6 → ℕ),
      ∑ c : Fin 6, f c = f a + f b + ∑ c ∈ (Finset.univ.erase a).erase b, f c := fun a b hab f => by
    rw [← add_sum_erase Finset.univ f (mem_univ a),
        ← add_sum_erase (Finset.univ.erase a) f (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]; omega
  have hcut_E1 : ∀ c_hi : Fin 6, ∃ R : Finset (Fin 6),
      c_hi ∈ R ∧
      (∀ c ∈ R, ((Finset.univ.filter fun v : Fin 13 => c_hi ∈ S v).card + ctx0.w c_hi) - 1 ≤
                ((Finset.univ.filter fun v : Fin 13 => c ∈ S v).card + ctx0.w c)) ∧
      (∀ c ∈ R, ∀ v : Fin 13, c ∈ S v → c ∉ ctx0.forced v →
        ∀ c' ∉ R, c' ∈ S v ∨ c' ∈ ctx0.forbid v) := fun c_hi => by
    let R : Finset (Fin 6) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
    refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, fun c hcR => ?_, fun c hcR v hvS hvnf c' hc'nR => ?_⟩
    · by_contra hlt; push Not at hlt
      have hne : c_hi ≠ c := fun h => by rw [h] at hlt; omega
      obtain ⟨S', h1, h2, h3, hpos_hi, hload_hi, hload_end, hload_other⟩ :=
        exists_path_shift ctx0.forbid ctx0.forced ctx0.need S hS_vc.1 hS_vc.2.1 hS_vc.2.2.1 c_hi c hne (mem_filter.mp hcR).2
      have hrest : ∑ x ∈ (Finset.univ.erase c_hi).erase c,
          ((Finset.univ.filter fun v : Fin 13 => x ∈ S' v).card + ctx0.w x) ^ 2 =
          ∑ x ∈ (Finset.univ.erase c_hi).erase c,
          ((Finset.univ.filter fun v : Fin 13 => x ∈ S v).card + ctx0.w x) ^ 2 :=
        sum_congr rfl fun x hx => by
          rw [hload_other x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
      have hgap2 : (Finset.univ.filter fun v : Fin 13 => c ∈ S v).card + ctx0.w c + 2 ≤
          (Finset.univ.filter fun v : Fin 13 => c_hi ∈ S v).card + ctx0.w c_hi := by omega
      have hsq : ((Finset.univ.filter fun v : Fin 13 => c_hi ∈ S v).card - 1 + ctx0.w c_hi) ^ 2 +
          ((Finset.univ.filter fun v : Fin 13 => c ∈ S v).card + 1 + ctx0.w c) ^ 2 <
          ((Finset.univ.filter fun v : Fin 13 => c_hi ∈ S v).card + ctx0.w c_hi) ^ 2 +
          ((Finset.univ.filter fun v : Fin 13 => c ∈ S v).card + ctx0.w c) ^ 2 := by
        zify [hpos_hi] at hgap2 ⊢; nlinarith
      have hE1_lt : E1 S' < E1 S := by
        dsimp only [E1]
        rw [hsplit_univ c_hi c hne, hsplit_univ c_hi c hne, hrest, hload_hi, hload_end]; omega
      have := hminE1_glob S' ⟨h1, h2, h3⟩; omega
    · by_contra hnot; push Not at hnot
      exact hc'nR (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨v, hvS, hvnf, hnot.1, hnot.2⟩⟩)
  obtain ⟨ord, hord_anti⟩ := exists_antitone_perm 6
    (fun c => 100 * (ctx0.U c).card + (Finset.univ.filter fun v : Fin 13 => c ∈ S v).card)
  let ctx : H4Ctx := {
    L := ctx0.L, L3 := ctx0.L3, hL3_def := ctx0.hL3_def, bstar := ctx0.bstar, bother := ctx0.bother,
    c3 := ctx0.c3, U := ctx0.U, n3 := ctx0.n3, c_bo := ctx0.c_bo, s0 := ctx0.s0, S := S, ord := ord,
    hsize := ctx0.hsize, hlin := ctx0.hlin, hcov := ctx0.hcov, hbstarL := ctx0.hbstarL,
    hbotherL := ctx0.hbotherL, hbbne := ctx0.hbbne, hbstar4 := ctx0.hbstar4, hbother4 := ctx0.hbother4,
    hb3 := ctx0.hb3, hdeg := ctx0.hdeg, hW12 := ctx0.hW12, hn3_lo := ctx0.hn3_lo, hn3_hi := ctx0.hn3_hi,
    hL3_card := ctx0.hL3_card, hc3 := ctx0.hc3, hc6 := ctx0.hc6, hU_mem := ctx0.hU_mem,
    hw_anti := ctx0.hw_anti, hbo_sub := ctx0.hbo_sub, hw_bo := ctx0.hw_bo, hw_other := ctx0.hw_other,
    hbo_eq_U := ctx0.hbo_eq_U, hsmall_mem_L3 := ctx0.hsmall_mem_L3, hsmall_ne_bstar := ctx0.hsmall_ne_bstar,
    hsmall_inj := ctx0.hsmall_inj, hsum_w := ctx0.hsum_w, hbig_card := ctx0.hbig_card,
    hsmall_card := ctx0.hsmall_card, hs0_mem := ctx0.hs0_mem, hs0_max := ctx0.hs0_max, hord_anti := hord_anti
  }
  exact ⟨ctx, ⟨⟨hS_vc.1, hS_vc.2.1, hS_vc.2.2.1, hS_vc.2.2.2.1, hS_vc.2.2.2.2,
    hminE1_glob, hminE4, hminE5, hminE6, hminEw3, hminE7, hminE8, hcut_E1⟩⟩, rfl, rfl, hn7, hw66⟩


set_option maxHeartbeats 800000 in
/-- 1-move lemma for `H4OptN7`: moving `v ∈ A c` (`c ∈ big`, `Lval c = 8`, `Disjoint (S v) small`)
    to `s ∈ small` (`Lval s ≤ 7`, `v ∉ U s`) strictly drops `E1` (if `Lval s ≤ 6`) or keeps `E1` equal
    and strictly drops `E4` (if `Lval s = 7` and `hlast4` is preserved). -/
private lemma move1_big_small_E4_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    {c s : Fin 6} (hc_big : c ∈ ctx.big) (hs_sm : s ∈ ctx.small)
    (hLc8 : ctx.Lval c = 8) (hLs7 : ctx.Lval s ≤ 7)
    (hkeep4 : ctx.w s = 4 ∨ ctx.load s ≤ 3 ∨ ∃ s' : Fin 6, s' ≠ s ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4)
    {v : Fin 13} (hvAc : v ∈ ctx.A c) (hvdj : Disjoint (ctx.S v) ctx.small) (hv_notUs : v ∉ ctx.U s) : False := by
  have hcs : c ≠ s := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs_sm) hc_big
  have hvSc := (mem_filter.mp hvAc).2
  have hvnb0 : v ∉ ctx.bstarNoS0 := ctx.hbig_not_b0_optN7 opt hn7 c hc_big v hvAc
  have hvs_notS : s ∉ ctx.S v := fun h => disjoint_left.mp hvdj h hs_sm
  have hvs_notF : s ∉ ctx.forbid v := by
    rw [ctx.hforbid_of_not_bstarNoS0 hvnb0 (ctx.hneed_pos_of_mem_S_optN7 opt hvSc)]
    dsimp only [forbid1]; split_ifs with h0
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
  have hE1_diff :
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 +
        (ctx.Lval c ^ 2 + ctx.Lval s ^ 2) =
      ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 +
        ((ctx.Lval c - 1) ^ 2 + (ctx.Lval s + 1) ^ 2) := by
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
    have h1 : ctx.load c - 1 + ctx.w c = ctx.Lval c - 1 := by dsimp only [Lval]; omega
    have h2 : ctx.load s + 1 + ctx.w s = ctx.Lval s + 1 := by dsimp only [Lval]; omega
    rw [h1, h2] at hsp1; change _ + (ctx.Lval c ^ 2 + ctx.Lval s ^ 2) = _ at hsp2; omega
  have hE1_le := opt.hminE1 S' hValid
  by_cases hLs6 : ctx.Lval s ≤ 6
  · have hstrict : (ctx.Lval c - 1) ^ 2 + (ctx.Lval s + 1) ^ 2 < ctx.Lval c ^ 2 + ctx.Lval s ^ 2 := by
      have : ctx.Lval c = 8 := hLc8; rw [this]; nlinarith
    omega
  · have hLs7' : ctx.Lval s = 7 := by omega
    have hE1_eq : ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ S' x).card + ctx.w y) ^ 2 =
        ∑ y : Fin 6, ((Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x).card + ctx.w y) ^ 2 := by
      have hsq : (ctx.Lval c - 1) ^ 2 + (ctx.Lval s + 1) ^ 2 = ctx.Lval c ^ 2 + ctx.Lval s ^ 2 := by
        rw [hLc8, hLs7']; norm_num
      omega
    have hVC : ctx.ValidCapN7 S' := by
      refine ⟨hValid.1, hValid.2.1, hValid.2.2, fun y => ?_, ?_⟩
      · by_cases hyc : y = c
        · rw [hyc, hload_c]; dsimp only [Lval] at hLc8; split_ifs <;> omega
        · by_cases hys : y = s
          · rw [hys, hload_s]; have hsm' := hs_sm; rw [hsmall_iff] at hsm'
            rw [if_neg (by omega), if_neg (by omega)]; dsimp only [Lval] at hLs7'; omega
          · rw [hload_other y hyc hys]; exact opt.hcap y
      · rcases hkeep4 with h4 | hle3 | ⟨s', hs'ne, hs'w3, hs'le4⟩
        · obtain ⟨s', hs'w3, hs'le4⟩ := opt.hlast4
          have hs'c : s' ≠ c := fun e => by have hb := hc_big; rw [hbig_iff] at hb; rw [e] at hs'w3; omega
          have hs's : s' ≠ s := fun e => by rw [e] at hs'w3; omega
          exact ⟨s', hs'w3, by rw [hload_other s' hs'c hs's]; exact hs'le4⟩
        · by_cases h4 : ctx.w s = 4
          · obtain ⟨s', hs'w3, hs'le4⟩ := opt.hlast4
            have hs'c : s' ≠ c := fun e => by have hb := hc_big; rw [hbig_iff] at hb; rw [e] at hs'w3; omega
            have hs's : s' ≠ s := fun e => by rw [e] at hs'w3; omega
            exact ⟨s', hs'w3, by rw [hload_other s' hs'c hs's]; exact hs'le4⟩
          · have hsw3 : ctx.w s = 3 := by
              have hsm' := hs_sm; rw [hsmall_iff] at hsm'
              rcases ctx.hw_cases s with h | h | h | h <;> omega
            exact ⟨s, hsw3, by rw [hload_s]; omega⟩
        · have hs'c : s' ≠ c := fun e => by have hb := hc_big; rw [hbig_iff] at hb; rw [e] at hs'w3; omega
          exact ⟨s', hs'w3, by rw [hload_other s' hs'c hs'ne]; exact hs'le4⟩
    have hE4_le := opt.hminE4 S' hVC hE1_eq
    let badS (y : Fin 6) : Finset (Fin 13) :=
      Finset.univ.filter fun x : Fin 13 => y ∈ ctx.S x ∧ ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)
    let badS' (y : Fin 6) : Finset (Fin 13) :=
      Finset.univ.filter fun x : Fin 13 => y ∈ S' x ∧ ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (S' x) ctx.small)
    have hv_not_badS' : ∀ y, v ∉ badS' y := fun y h => by
      rcases (mem_filter.mp h).2.2 with ⟨h1, _⟩ | hdj
      · exact hvnb0 h1
      · exact disjoint_left.mp hdj (hS'_v.symm ▸ mem_insert_self s _) hs_sm
    have hsub_all : ∀ y ∈ ctx.big, badS' y ⊆ badS y := fun y _ x hx => by
      have hxv : x ≠ v := fun e => hv_not_badS' y (e ▸ hx)
      simpa only [badS', badS, mem_filter, mem_univ, true_and, hS'_other x hxv] using hx
    have hsub_c : badS' c ⊆ (badS c).erase v := fun x hx =>
      mem_erase.mpr ⟨fun e => hv_not_badS' c (e ▸ hx), hsub_all c hc_big hx⟩
    have hv_in_badc : v ∈ badS c := mem_filter.mpr ⟨mem_univ _, hvSc, Or.inr hvdj⟩
    have hlt_c : (badS' c).card ^ 2 < (badS c).card ^ 2 := by
      have h1 : (badS' c).card ≤ (badS c).card - 1 := by
        have := card_le_card hsub_c; rwa [card_erase_of_mem hv_in_badc] at this
      have hpos : 1 ≤ (badS c).card := card_pos.mpr ⟨v, hv_in_badc⟩
      have hlt : (badS' c).card < (badS c).card := by omega
      nlinarith
    have hlt_sum : ∑ y ∈ ctx.big, (badS' y).card ^ 2 < ∑ y ∈ ctx.big, (badS y).card ^ 2 :=
      sum_lt_sum (fun y hy => Nat.pow_le_pow_left (card_le_card (hsub_all y hy)) 2) ⟨c, hc_big, hlt_c⟩
    change ∑ y ∈ ctx.big, (badS y).card ^ 2 ≤ ∑ y ∈ ctx.big, (badS' y).card ^ 2 at hE4_le; omega


set_option maxHeartbeats 800000 in
/-- 1-move lemma for `H4OptN7` between small colors (`c_bo → s`, `w c_bo = 4, load c_bo = 4`, `w s = 3, load s = 4`):
    keeps `E1, E4, E5` equal and strictly drops `E6` when `smLowCnt s ≤ 2` and `smLowCnt c_bo = 4`
    (provided another `w = 3` color `s' ≠ s` has `load s' ≤ 4`). -/
private lemma move1_small_E6_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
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
  have hE6_le := opt.hminE6 S' hVC hE1_eq hE4_eq hE5_eq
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
private lemma swap_small_E6_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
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
  have hE6_le := opt.hminE6 S' hVC hE1_eq hE4_eq hE5_eq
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


set_option maxHeartbeats 1200000 in
/-- Staircase for `w = 6` under `H4OptN7` (`n3 = 7`). -/
private lemma hstair_w6_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (idx : Fin 6) (hw6 : ctx.w (ctx.ord idx) = 6) (b : ℕ) :
    ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  let c := ctx.ord idx
  have hwc6 : ctx.w c = 6 := hw6
  have hc_big : c ∈ ctx.big := by rw [hbig_iff]; omega
  have hload_le3 : ctx.load c ≤ 3 := ctx.hload_u6_le3_optN7 opt c hwc6
  have hAc_nb0 : ∀ v ∈ ctx.A c, v ∉ ctx.bstarNoS0 := ctx.hbig_not_b0_optN7 opt hn7 c hc_big
  have hscore_eq : ∀ v ∈ ctx.A c, ctx.score idx v = 1 + ctx.fut idx v := fun v hv => by
    dsimp only [score, base]; rw [hw6, if_neg (fun ⟨h1, h2⟩ => hAc_nb0 v hv (mem_erase.mpr ⟨h2, h1⟩))]; omega
  by_cases hb0 : b = 0
  · subst hb0
    have hemp : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 0) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hv hsc; rw [hscore_eq v hv] at hsc; omega
    rw [hemp]; simp
  by_cases hb3 : 3 ≤ b
  · exact (card_filter_le _ _).trans (by change ctx.load c ≤ b; omega)
  have hsm4 : ctx.small.card = 4 := by have := ctx.hsmall_card; rw [hn7] at this; exact this
  have hbig2 : ctx.big.card = 2 := by have := ctx.hbig_card; rw [hn7] at this; exact this
  have hsum20 := (ctx.hsum_load_optN7 opt hn7).2.1
  have hsum19 := (ctx.hsum_load_optN7 opt hn7).2.2
  have hsum_eq_kbo := (ctx.hsum_load_optN7 opt hn7).1
  have hsm_le_fut : ∀ v ∈ ctx.A c, (ctx.S v ∩ ctx.small).card ≤ ctx.fut idx v := fun v hv => by
    have hsub : ctx.S v ∩ ctx.small ⊆ (Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v).image ctx.ord := fun s hs => by
      have hss := (mem_inter.mp hs).1; have hssm := (mem_inter.mp hs).2
      refine mem_image.mpr ⟨ctx.ord.symm s, mem_filter.mpr ⟨mem_univ _, ?_, by rw [Equiv.apply_symm_apply]; exact hss⟩, Equiv.apply_symm_apply _ _⟩
      by_contra hle; push Not at hle
      have hanti := ctx.hord_anti (ctx.ord.symm s) idx hle
      rw [Equiv.apply_symm_apply] at hanti
      have hws : ctx.w s ≤ 4 := by rw [hsmall_iff] at hssm; exact hssm
      have hls : (Finset.univ.filter fun v : Fin 13 => s ∈ ctx.S v).card ≤ 13 := (card_le_univ _).trans (by simp)
      change 100 * ctx.w c + _ ≤ 100 * ctx.w s + _ at hanti; omega
    exact (card_le_card hsub).trans card_image_le
  obtain ⟨b', hb'_er⟩ := card_pos.mp (by rw [card_erase_of_mem hc_big, hbig2]; omega : 0 < (ctx.big.erase c).card)
  have hcb' : c ≠ b' := (mem_erase.mp hb'_er).1.symm
  have hb'_big : b' ∈ ctx.big := (mem_erase.mp hb'_er).2
  have hbig_eq : ctx.big = {c, b'} :=
    (eq_of_subset_of_card_le (insert_subset hc_big (singleton_subset_iff.mpr hb'_big))
      (by rw [card_pair hcb', hbig2])).symm
  by_cases hb2 : b = 2
  · -- Case b = 2: load c = 3 (Lval c = 9), EVERY v ∈ A c has (S v ∩ small).card ≤ 1!
    subst hb2
    by_contra hgt; push Not at hgt
    change 2 < ((ctx.A c).filter fun v : Fin 13 => ctx.score idx v ≤ 2).card at hgt
    have hlc3 : ctx.load c = 3 := by
      have hle := card_filter_le (ctx.A c) (fun v => ctx.score idx v ≤ 2); change _ ≤ ctx.load c at hle; omega
    have hF2_eq : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 2) = ctx.A c :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change ctx.load c ≤ _; omega)
    have hAc_sm_le1 : ∀ v ∈ ctx.A c, (ctx.S v ∩ ctx.small).card ≤ 1 := fun v hv => by
      have hvF : v ∈ (ctx.A c).filter fun x : Fin 13 => ctx.score idx x ≤ 2 := hF2_eq.symm ▸ hv
      have hsc := (mem_filter.mp hvF).2; rw [hscore_eq v hv] at hsc; have := hsm_le_fut v hv; omega
    obtain ⟨R, hcR, hR_L, hR_cut⟩ := opt.hcut_E1 c
    have hord5_notR : ctx.ord 5 ∉ R := fun h5R => by
      have hw5 := ctx.hw_ord5_eq3; have hl5 := ctx.hload_last_le4_optN7 opt
      have hL := hR_L (ctx.ord 5) h5R; dsimp only [Lval] at hL; omega
    have hord5_sm : ctx.ord 5 ∈ ctx.small := by rw [hsmall_iff, ctx.hw_ord5_eq3]; omega
    have hR_sm_load : ∀ s ∈ R ∩ ctx.small, (ctx.w s = 3 → ctx.load s = 5) ∧ (ctx.w s = 4 → ctx.load s = 4) := fun s hs => by
      have hL := hR_L s (mem_inter.mp hs).1; dsimp only [Lval] at hL
      refine ⟨fun h3 => ?_, fun h4 => ?_⟩
      · have := ctx.hload_u3_le5_optN7 opt s h3; omega
      · have := ctx.hload_u4_le4_optN7 opt s h4; omega
    have hRsm_le3 : (R ∩ ctx.small).card ≤ 3 := by
      have hsub : R ∩ ctx.small ⊆ ctx.small.erase (ctx.ord 5) := fun x hx =>
        mem_erase.mpr ⟨fun e => hord5_notR (e ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hord5_sm, hsm4])
    -- r_sm = 0
    by_cases hr0 : (R ∩ ctx.small).card = 0
    · obtain ⟨v, hv⟩ := card_pos.mp (by change 0 < ctx.load c; omega : 0 < (ctx.A c).card)
      have hvSc := (mem_filter.mp hv).2
      have hcov : ctx.small ⊆ (ctx.S v ∩ ctx.small) ∪ ctx.forbid0 v := fun s hs => by
        have hs_notR : s ∉ R := fun h => by have := card_pos.mpr ⟨s, mem_inter.mpr ⟨h, hs⟩⟩; omega
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hs_notR hs v hvSc with hS | hU
        · exact mem_union_left _ (mem_inter.mpr ⟨hS, hs⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hU⟩)
      have hc := (card_le_card hcov).trans (card_union_le _ _); rw [hsm4] at hc
      have hle1 := hAc_sm_le1 v hv
      have hu3 : 3 ≤ ctx.uCnt v := by change 4 ≤ _ + ctx.uCnt v at hc; omega
      have hd3 : 3 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
      have := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt hvSc); omega
    -- r_sm = 3
    by_cases hr3 : (R ∩ ctx.small).card = 3
    · let s5 := ctx.ord 5
      have hs5_w3 : ctx.w s5 = 3 := ctx.hw_ord5_eq3
      have hsum_Rsm_ge14 : 14 ≤ ∑ s ∈ R ∩ ctx.small, ctx.load s := by
        have hle1 : ∀ s ∈ R ∩ ctx.small, (if s = ctx.c_bo then 4 else 5) ≤ ctx.load s := fun s hs => by
          by_cases hbo : s = ctx.c_bo
          · rw [if_pos hbo]; have hsm := (mem_inter.mp hs).2; rw [hsmall_iff] at hsm
            rcases ctx.hw_cases s with h | h | h | h
            · have := (hR_sm_load s hs).1 h; omega
            · have := (hR_sm_load s hs).2 h; omega
            · omega
            · omega
          · rw [if_neg hbo]; have hsm := (mem_inter.mp hs).2; rw [hsmall_iff] at hsm
            have h3 : ctx.w s = 3 := by rcases ctx.hw_other s hbo with h | h <;> change ctx.w s = _ at h <;> omega
            have := (hR_sm_load s hs).1 h3; omega
        have hs1 := sum_le_sum hle1
        have hs2 : 14 ≤ ∑ s ∈ R ∩ ctx.small, (if s = ctx.c_bo then 4 else 5) := by
          by_cases hbo : ctx.c_bo ∈ R ∩ ctx.small
          · rw [← add_sum_erase _ _ hbo, if_pos rfl]
            have h2 : ∑ s ∈ (R ∩ ctx.small).erase ctx.c_bo, (if s = ctx.c_bo then 4 else 5) = 10 := by
              calc _ = ∑ _s ∈ (R ∩ ctx.small).erase ctx.c_bo, 5 := sum_congr rfl fun s hs => if_neg (mem_erase.mp hs).1
                _ = 10 := by rw [sum_const, card_erase_of_mem hbo, hr3, smul_eq_mul]
            omega
          · calc 14 ≤ 15 := by omega
              _ = ∑ _s ∈ R ∩ ctx.small, 5 := by rw [sum_const, hr3, smul_eq_mul]
              _ = ∑ s ∈ R ∩ ctx.small, (if s = ctx.c_bo then 4 else 5) := sum_congr rfl fun s hs => (if_neg (fun e : s = ctx.c_bo => hbo (e ▸ hs))).symm
        omega
      have hsum_all_le : (∑ s ∈ R ∩ ctx.small, ctx.load s) + ctx.load s5 + ctx.load c ≤ 20 := by
        have hd1 : Disjoint (R ∩ ctx.small) {s5} := disjoint_singleton_right.mpr (fun h => hord5_notR (mem_inter.mp h).1)
        have hd2 : Disjoint ((R ∩ ctx.small) ∪ {s5}) {c} := disjoint_singleton_right.mpr fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h1).2 hc_big
          · exact disjoint_left.mp ctx.hdisj_sm_big (mem_singleton.mp h2 ▸ hord5_sm) hc_big
        have h1 : (∑ s ∈ R ∩ ctx.small, ctx.load s) + ctx.load s5 + ctx.load c =
            ∑ x ∈ ((R ∩ ctx.small) ∪ {s5}) ∪ {c}, ctx.load x := by
          rw [sum_union hd2, sum_union hd1, sum_singleton, sum_singleton]
        exact h1 ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
      have hls5_le3 : ctx.load s5 ≤ 3 := by omega
      have h1_lt : 1 < ((R ∩ ctx.small).erase ctx.c_bo).card := by
        by_cases hbo : ctx.c_bo ∈ R ∩ ctx.small
        · rw [card_erase_of_mem hbo, hr3]; omega
        · rw [erase_eq_of_notMem hbo, hr3]; omega
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp h1_lt
      have hs1_in := (mem_erase.mp hs1).2; have hs2_in := (mem_erase.mp hs2).2
      have hs1_w3 : ctx.w s1 = 3 := by
        have hsm := (mem_inter.mp hs1_in).2; rw [hsmall_iff] at hsm
        rcases ctx.hw_other s1 (mem_erase.mp hs1).1 with h | h <;> change ctx.w s1 = _ at h <;> omega
      have hs2_w3 : ctx.w s2 = 3 := by
        have hsm := (mem_inter.mp hs2_in).2; rw [hsmall_iff] at hsm
        rcases ctx.hw_other s2 (mem_erase.mp hs2).1 with h | h <;> change ctx.w s2 = _ at h <;> omega
      have hls1_5 := (hR_sm_load s1 hs1_in).1 hs1_w3
      have hls2_5 := (hR_sm_load s2 hs2_in).1 hs2_w3
      let W := ctx.A s5 ∪ ctx.U s5
      have hW_le6 : W.card ≤ 6 := by
        have h1 := card_union_le (ctx.A s5) (ctx.U s5); change W.card ≤ ctx.load s5 + ctx.w s5 at h1; omega
      have hsub_W : ∀ x ∈ R, ctx.A x ⊆ W := fun x hxR v hv => by
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hxR hord5_notR hord5_sm v (mem_filter.mp hv).2 with hS | hU
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
        · exact mem_union_right _ hU
      have h12_ge4 : 4 ≤ (ctx.A s1 ∩ ctx.A s2).card := by
        have h1 := card_union_add_card_inter (ctx.A s1) (ctx.A s2)
        have h2 := (card_le_card (union_subset (hsub_W s1 (mem_inter.mp hs1_in).1) (hsub_W s2 (mem_inter.mp hs2_in).1))).trans hW_le6
        change _ + _ = ctx.load s1 + ctx.load s2 at h1; omega
      have h12c_ge1 : 1 ≤ (ctx.A c ∩ (ctx.A s1 ∩ ctx.A s2)).card := by
        have h1 := card_union_add_card_inter (ctx.A c) (ctx.A s1 ∩ ctx.A s2)
        have h2 : (ctx.A c ∪ (ctx.A s1 ∩ ctx.A s2)).card ≤ 6 :=
          (card_le_card (union_subset (hsub_W c hcR) (inter_subset_left.trans (hsub_W s1 (mem_inter.mp hs1_in).1)))).trans hW_le6
        change _ + _ = ctx.load c + _ at h1; omega
      obtain ⟨v, hv⟩ := card_pos.mp h12c_ge1
      have hvAc := (mem_inter.mp hv).1
      have hsub2 : ({s1, s2} : Finset (Fin 6)) ⊆ ctx.S v ∩ ctx.small :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp (mem_inter.mp hv).2).1).2, (mem_inter.mp hs1_in).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp (mem_inter.mp hv).2).2).2, (mem_inter.mp hs2_in).2⟩))
      have hc2 := card_le_card hsub2; rw [card_pair hs12] at hc2
      have := hAc_sm_le1 v hvAc; omega
    -- r_sm = 2
    by_cases hr2 : (R ∩ ctx.small).card = 2
    · obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < (R ∩ ctx.small).card)
      have hs1R := (mem_inter.mp hs1).1; have hs1sm := (mem_inter.mp hs1).2
      have hs2R := (mem_inter.mp hs2).1; have hs2sm := (mem_inter.mp hs2).2
      have hRsm_eq : R ∩ ctx.small = {s1, s2} :=
        (eq_of_subset_of_card_le (insert_subset hs1 (singleton_subset_iff.mpr hs2)) (by rw [card_pair hs12, hr2])).symm
      have hout2 : (ctx.small \ R).card = 2 := by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
      obtain ⟨s_a, hsa, s_b, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < (ctx.small \ R).card)
      have hsa_sm := (mem_sdiff.mp hsa).1; have hsa_notR := (mem_sdiff.mp hsa).2
      have hsb_sm := (mem_sdiff.mp hsb).1; have hsb_notR := (mem_sdiff.mp hsb).2
      have hex_w3 : ∃ s0 ∈ ({s1, s2} : Finset (Fin 6)), ctx.w s0 = 3 := by
        by_cases h1 : s1 = ctx.c_bo
        · refine ⟨s2, mem_insert_of_mem (mem_singleton_self _), ?_⟩
          have hsm := hs2sm; rw [hsmall_iff] at hsm
          rcases ctx.hw_other s2 (fun e => hs12 (h1.trans e.symm)) with h | h <;> change ctx.w s2 = _ at h <;> omega
        · refine ⟨s1, mem_insert_self _ _, ?_⟩
          have hsm := hs1sm; rw [hsmall_iff] at hsm
          rcases ctx.hw_other s1 h1 with h | h <;> change ctx.w s1 = _ at h <;> omega
      obtain ⟨s0, hs0_mem, hs0_w3⟩ := hex_w3
      have hs0_in : s0 ∈ R ∩ ctx.small := hRsm_eq.symm ▸ hs0_mem
      have hs0R := (mem_inter.mp hs0_in).1; have hs0sm := (mem_inter.mp hs0_in).2
      have hls0_5 := (hR_sm_load s0 hs0_in).1 hs0_w3
      have hcap_sub : ctx.A c ∩ ctx.A s0 ⊆ ctx.U s_a ∩ ctx.U s_b := fun v hv => by
        have hvAc := (mem_inter.mp hv).1; have hvAs0 := (mem_inter.mp hv).2
        have hvSc := (mem_filter.mp hvAc).2; have hvSs0 := (mem_filter.mp hvAs0).2
        have hnot_out : ∀ s ∈ ctx.small \ R, s ∉ ctx.S v := fun s hs hsS => by
          have hne : s ≠ s0 := fun e => (mem_sdiff.mp hs).2 (e ▸ hs0R)
          have hsub2 : ({s, s0} : Finset (Fin 6)) ⊆ ctx.S v ∩ ctx.small :=
            insert_subset (mem_inter.mpr ⟨hsS, (mem_sdiff.mp hs).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvSs0, hs0sm⟩))
          have hc := card_le_card hsub2; rw [card_pair hne] at hc; have := hAc_sm_le1 v hvAc; omega
        exact mem_inter.mpr ⟨
          (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsa_notR hsa_sm v hvSc).resolve_left (hnot_out s_a hsa),
          (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsb_notR hsb_sm v hvSc).resolve_left (hnot_out s_b hsb)⟩
      have hcap_le1 := (card_le_card hcap_sub).trans (ctx.hsmall_lin hsa_sm hsb_sm hsab)
      have hun_ge7 : 7 ≤ (ctx.A c ∪ ctx.A s0).card := by
        have := card_union_add_card_inter (ctx.A c) (ctx.A s0); change _ + _ = ctx.load c + ctx.load s0 at this; omega
      have hout_lb : ∀ s ∈ ctx.small \ R, 7 - ctx.w s ≤ ctx.load s := fun s hs => by
        have hsub : ctx.A c ∪ ctx.A s0 ⊆ ctx.A s ∪ ctx.U s := fun v hv => by
          rcases mem_union.mp hv with h1 | h2
          · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1 v (mem_filter.mp h1).2 with hS | hU
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact mem_union_right _ hU
          · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hs0R (mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1 v (mem_filter.mp h2).2 with hS | hU
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact mem_union_right _ hU
        have hc := (card_le_card hsub).trans (card_union_le _ _); change _ ≤ ctx.load s + ctx.w s at hc; omega
      have hlsa := hout_lb s_a hsa; have hlsb := hout_lb s_b hsb
      have hsum_sm_ge17 : 17 ≤ ctx.load s1 + ctx.load s2 + ctx.load s_a + ctx.load s_b := by
        have h1 : 9 ≤ ctx.load s1 + ctx.load s2 ∧ (ctx.load s1 + ctx.load s2 = 9 → ctx.c_bo ∈ ({s1, s2} : Finset (Fin 6))) := by
          have hs1' := hs1sm; have hs2' := hs2sm; rw [hsmall_iff] at hs1' hs2'
          by_cases h1bo : s1 = ctx.c_bo
          · have h2w3 : ctx.w s2 = 3 := by rcases ctx.hw_other s2 (fun e => hs12 (h1bo.trans e.symm)) with h | h <;> change ctx.w s2 = _ at h <;> omega
            have hl2 := (hR_sm_load s2 hs2).1 h2w3
            rcases ctx.hw_cases s1 with h | h | h | h
            · have := (hR_sm_load s1 hs1).1 h; omega
            · have := (hR_sm_load s1 hs1).2 h; exact ⟨by omega, fun _ => h1bo ▸ mem_insert_self s1 {s2}⟩
            · omega
            · omega
          · have h1w3 : ctx.w s1 = 3 := by rcases ctx.hw_other s1 h1bo with h | h <;> change ctx.w s1 = _ at h <;> omega
            have hl1 := (hR_sm_load s1 hs1).1 h1w3
            by_cases h2bo : s2 = ctx.c_bo
            · rcases ctx.hw_cases s2 with h | h | h | h
              · have := (hR_sm_load s2 hs2).1 h; omega
              · have := (hR_sm_load s2 hs2).2 h; exact ⟨by omega, fun _ => h2bo ▸ mem_insert_of_mem (mem_singleton_self s2)⟩
              · omega
              · omega
            · have h2w3 : ctx.w s2 = 3 := by rcases ctx.hw_other s2 h2bo with h | h <;> change ctx.w s2 = _ at h <;> omega
              have hl2 := (hR_sm_load s2 hs2).1 h2w3; omega
        have hwab : ctx.w s_a + ctx.w s_b ≤ 7 ∧ (ctx.c_bo ∈ ({s1, s2} : Finset (Fin 6)) → ctx.w s_a = 3 ∧ ctx.w s_b = 3) := by
          have ha' := hsa_sm; have hb' := hsb_sm; rw [hsmall_iff] at ha' hb'
          refine ⟨?_, fun hbo => ?_⟩
          · by_cases ha : s_a = ctx.c_bo
            · have hb3 : ctx.w s_b = 3 := by rcases ctx.hw_other s_b (fun e => hsab (ha.trans e.symm)) with h | h <;> change ctx.w s_b = _ at h <;> omega
              omega
            · have ha3 : ctx.w s_a = 3 := by rcases ctx.hw_other s_a ha with h | h <;> change ctx.w s_a = _ at h <;> omega
              omega
          · have hboR : ctx.c_bo ∈ R := (mem_inter.mp (hRsm_eq.symm ▸ hbo)).1
            have ha3 : ctx.w s_a = 3 := by rcases ctx.hw_other s_a (fun e => hsa_notR (e ▸ hboR)) with h | h <;> change ctx.w s_a = _ at h <;> omega
            have hb3 : ctx.w s_b = 3 := by rcases ctx.hw_other s_b (fun e => hsb_notR (e ▸ hboR)) with h | h <;> change ctx.w s_b = _ at h <;> omega
            exact ⟨ha3, hb3⟩
        by_cases h9 : ctx.load s1 + ctx.load s2 = 9
        · have := hwab.2 (h1.2 h9); omega
        · omega
      have hsm_eq : ctx.small = {s1, s2, s_a, s_b} := by
        have hsdiff_eq : ctx.small \ R = {s_a, s_b} :=
          (eq_of_subset_of_card_le (insert_subset hsa (singleton_subset_iff.mpr hsb)) (by rw [card_pair hsab, hout2])).symm
        ext x; simp only [mem_insert, mem_singleton]
        constructor
        · intro hx; by_cases hxR : x ∈ R
          · have h1 : x ∈ ({s1, s2} : Finset (Fin 6)) := hRsm_eq ▸ mem_inter.mpr ⟨hxR, hx⟩
            simp only [mem_insert, mem_singleton] at h1; tauto
          · have h2 : x ∈ ({s_a, s_b} : Finset (Fin 6)) := hsdiff_eq ▸ mem_sdiff.mpr ⟨hx, hxR⟩
            simp only [mem_insert, mem_singleton] at h2; tauto
        · rintro (rfl | rfl | rfl | rfl) <;> assumption
      have hsum_sm_eq : ∑ x ∈ ctx.small, ctx.load x = ctx.load s1 + ctx.load s2 + ctx.load s_a + ctx.load s_b := by
        have hne1a : s1 ≠ s_a := fun e => hsa_notR (e ▸ hs1R)
        have hne1b : s1 ≠ s_b := fun e => hsb_notR (e ▸ hs1R)
        have hne2a : s2 ≠ s_a := fun e => hsa_notR (e ▸ hs2R)
        have hne2b : s2 ≠ s_b := fun e => hsb_notR (e ▸ hs2R)
        rw [hsm_eq, sum_insert (by simp [hs12, hne1a, hne1b]), sum_insert (by simp [hne2a, hne2b]), sum_pair hsab]; omega
      have hsum_all_ge20 : 20 ≤ ∑ x : Fin 6, ctx.load x := by
        have h1 : (∑ x ∈ ctx.small, ctx.load x) + ctx.load c ≤ ∑ x : Fin 6, ctx.load x := by
          have hd : Disjoint ctx.small {c} := disjoint_singleton_right.mpr (fun h => disjoint_left.mp ctx.hdisj_sm_big h hc_big)
          rw [← sum_singleton (f := ctx.load), ← sum_union hd]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        omega
      have hd3s0 : ctx.d3 ctx.s0 = 3 := by
        by_contra hne3; have := hsum19 (by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega); omega
      have hkbo0 : ctx.k_bo = 0 := by rw [if_pos hd3s0] at hsum_eq_kbo; omega
      have hbb0 := ctx.hbb_need0_of_d3s0_3_kbo0 hd3s0 hkbo0
      have hun_sub : ctx.A c ∪ ctx.A s0 ⊆ Finset.univ \ (ctx.bstar ∪ ctx.bother) := fun v hv =>
        mem_sdiff.mpr ⟨mem_univ _, fun hbb => by
          have h0 := hbb0.1 v hbb
          rcases mem_union.mp hv with h1 | h2
          · have := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp h1).2; omega
          · have := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp h2).2; omega⟩
      have hbb_ge7 : 7 ≤ (ctx.bstar ∪ ctx.bother).card := by
        have h1 := card_union_add_card_inter ctx.bstar ctx.bother
        have h2 := ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
        rw [ctx.hbstar4, ctx.hbother4] at h1; omega
      have hsd_le6 : (Finset.univ \ (ctx.bstar ∪ ctx.bother)).card ≤ 6 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      have hc7 := (card_le_card hun_sub).trans hsd_le6; omega
    -- r_sm = 1
    · have hr1 : (R ∩ ctx.small).card = 1 := by omega
      obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (R ∩ ctx.small).card)
      have hs1R := (mem_inter.mp hs1).1; have hs1sm := (mem_inter.mp hs1).2
      have hout3 : (ctx.small \ R).card = 3 := by
        have := card_sdiff_add_card_inter ctx.small R; rw [inter_comm] at this; omega
      have hdj_cs1 : Disjoint (ctx.A c) (ctx.A s1) := disjoint_left.mpr fun v hvAc hvAs1 => by
        have hvSc := (mem_filter.mp hvAc).2; have hvSs1 := (mem_filter.mp hvAs1).2
        have hout_sub_f0 : ctx.small \ R ⊆ ctx.forbid0 v := fun s hs => by
          have hnotS : s ∉ ctx.S v := fun hsS => by
            have hne : s ≠ s1 := fun e => (mem_sdiff.mp hs).2 (e ▸ hs1R)
            have hsub2 : ({s, s1} : Finset (Fin 6)) ⊆ ctx.S v ∩ ctx.small :=
              insert_subset (mem_inter.mpr ⟨hsS, (mem_sdiff.mp hs).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvSs1, hs1sm⟩))
            have hc := card_le_card hsub2; rw [card_pair hne] at hc; have := hAc_sm_le1 v hvAc; omega
          exact mem_filter.mpr ⟨mem_univ _, (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1 v hvSc).resolve_left hnotS⟩
        have hu3 : 3 ≤ ctx.uCnt v := hout3 ▸ card_le_card hout_sub_f0
        have hd3 : 3 ≤ ctx.d3 v := by have := ctx.hd3_eq_uCnt v; omega
        have := ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt hvSc); omega
      have hun_eq : (ctx.A c ∪ ctx.A s1).card = 3 + ctx.load s1 := by
        rw [card_union_of_disjoint hdj_cs1]; change ctx.load c + ctx.load s1 = _; omega
      have hout_lb : ∀ s ∈ ctx.small \ R, 3 + ctx.load s1 - ctx.w s ≤ ctx.load s := fun s hs => by
        have hsub : ctx.A c ∪ ctx.A s1 ⊆ ctx.A s ∪ ctx.U s := fun v hv => by
          rcases mem_union.mp hv with h1 | h2
          · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1 v (mem_filter.mp h1).2 with hS | hU
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact mem_union_right _ hU
          · rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hs1R (mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1 v (mem_filter.mp h2).2 with hS | hU
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
            · exact mem_union_right _ hU
        have hc := (card_le_card hsub).trans (card_union_le _ _); rw [hun_eq] at hc; change _ ≤ ctx.load s + ctx.w s at hc; omega
      have hs1' := hs1sm; rw [hsmall_iff] at hs1'
      rcases ctx.hw_cases s1 with h13 | h14 | h16 | h17
      · have hls1_5 := (hR_sm_load s1 hs1).1 h13
        have hsum_out : 14 ≤ ∑ s ∈ ctx.small \ R, ctx.load s := by
          have h1 : ∀ s ∈ ctx.small \ R, (if s = ctx.c_bo then 4 else 5) ≤ ctx.load s := fun s hs => by
            have hlb := hout_lb s hs; have hsm := (mem_sdiff.mp hs).1; rw [hsmall_iff] at hsm
            by_cases hbo : s = ctx.c_bo
            · rw [if_pos hbo]; omega
            · rw [if_neg hbo]; have h3 : ctx.w s = 3 := by rcases ctx.hw_other s hbo with h | h <;> change ctx.w s = _ at h <;> omega
              omega
          have hs_le := sum_le_sum h1
          have hs2 : 14 ≤ ∑ s ∈ ctx.small \ R, (if s = ctx.c_bo then 4 else 5) := by
            by_cases hbo : ctx.c_bo ∈ ctx.small \ R
            · rw [← add_sum_erase _ _ hbo, if_pos rfl]
              have h2 : ∑ s ∈ (ctx.small \ R).erase ctx.c_bo, (if s = ctx.c_bo then 4 else 5) = 10 := by
                calc _ = ∑ _s ∈ (ctx.small \ R).erase ctx.c_bo, 5 := sum_congr rfl fun s hs => if_neg (mem_erase.mp hs).1
                  _ = 10 := by rw [sum_const, card_erase_of_mem hbo, hout3, smul_eq_mul]
              omega
            · calc 14 ≤ 15 := by omega
                _ = ∑ _s ∈ ctx.small \ R, 5 := by rw [sum_const, hout3, smul_eq_mul]
                _ = ∑ s ∈ ctx.small \ R, (if s = ctx.c_bo then 4 else 5) := sum_congr rfl fun s hs => (if_neg (fun e : s = ctx.c_bo => hbo (e ▸ hs))).symm
          omega
        have htot : (∑ s ∈ ctx.small \ R, ctx.load s) + ctx.load s1 + ctx.load c ≤ 20 := by
          have hd1 : Disjoint (ctx.small \ R) {s1} := disjoint_singleton_right.mpr (fun h => (mem_sdiff.mp h).2 hs1R)
          have hd2 : Disjoint ((ctx.small \ R) ∪ {s1}) {c} := disjoint_singleton_right.mpr fun h => by
            rcases mem_union.mp h with h1 | h2
            · exact disjoint_left.mp ctx.hdisj_sm_big (mem_sdiff.mp h1).1 hc_big
            · exact disjoint_left.mp ctx.hdisj_sm_big (mem_singleton.mp h2 ▸ hs1sm) hc_big
          have heq : (∑ s ∈ ctx.small \ R, ctx.load s) + ctx.load s1 + ctx.load c =
              ∑ x ∈ ((ctx.small \ R) ∪ {s1}) ∪ {c}, ctx.load x := by
            rw [sum_union hd2, sum_union hd1, sum_singleton, sum_singleton]
          exact heq ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
        omega
      · have hs1_bo : s1 = ctx.c_bo := by
          by_contra hne; rcases ctx.hw_other s1 hne with h | h <;> change ctx.w s1 = _ at h <;> omega
        have hls1_4 := (hR_sm_load s1 hs1).2 h14
        have hw0_ne7 : ctx.w 0 ≠ 7 := fun h7 => by
          have h0bo : (0 : Fin 6) = ctx.c_bo := by by_contra hne; rcases ctx.hw_other 0 hne with h | h <;> change ctx.w 0 = _ at h <;> omega
          rw [← hs1_bo] at h0bo; rw [← h0bo] at h14; omega
        by_cases hb'R : b' ∈ R
        · have hb'w6 : ctx.w b' = 6 := by
            have hne : b' ≠ ctx.c_bo := fun e => disjoint_left.mp ctx.hdisj_sm_big (hs1_bo ▸ hs1sm) (e ▸ hb'_big)
            rw [hbig_iff] at hb'_big; rcases ctx.hw_other b' hne with h | h <;> change ctx.w b' = _ at h <;> omega
          have hLb' := hR_L b' hb'R; dsimp only [Lval] at hLb'
          have hsum_out : 12 ≤ ∑ s ∈ ctx.small \ R, ctx.load s := by
            calc 12 = ∑ _s ∈ ctx.small \ R, 4 := by rw [sum_const, hout3, smul_eq_mul]
              _ ≤ ∑ s ∈ ctx.small \ R, ctx.load s := sum_le_sum fun s hs => by
                  have h3 : ctx.w s = 3 := by
                    have hsm := (mem_sdiff.mp hs).1; rw [hsmall_iff] at hsm
                    rcases ctx.hw_other s (fun e => (mem_sdiff.mp hs).2 ((e.trans hs1_bo.symm) ▸ hs1R)) with h | h <;> change ctx.w s = _ at h <;> omega
                  have := hout_lb s hs; omega
          have hsum_all : (∑ s ∈ ctx.small \ R, ctx.load s) + ctx.load s1 + ctx.load c + ctx.load b' ≤ 20 := by
            have hd1 : Disjoint (ctx.small \ R) {s1} := disjoint_singleton_right.mpr (fun h => (mem_sdiff.mp h).2 hs1R)
            have hd2 : Disjoint ((ctx.small \ R) ∪ {s1}) {c, b'} := disjoint_right.mpr fun x hx => by
              have hxb : x ∈ ctx.big := hbig_eq.symm ▸ hx
              intro h; rcases mem_union.mp h with h1 | h2
              · exact disjoint_left.mp ctx.hdisj_sm_big (mem_sdiff.mp h1).1 hxb
              · exact disjoint_left.mp ctx.hdisj_sm_big (mem_singleton.mp h2 ▸ hs1sm) hxb
            have heq : (∑ s ∈ ctx.small \ R, ctx.load s) + ctx.load s1 + ctx.load c + ctx.load b' =
                ∑ x ∈ ((ctx.small \ R) ∪ {s1}) ∪ {c, b'}, ctx.load x := by
              rw [sum_union hd2, sum_union hd1, sum_singleton, sum_pair hcb']; omega
            exact heq ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
          omega
        · have hR2 : R.card = 2 := by
            have hR_sub : R ⊆ {c, s1} := fun x hx => by
              rcases ctx.hsmall_or_big x with hsm | hbb
              · have heq : R ∩ ctx.small = {s1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hs1) (by rw [card_singleton, hr1])).symm
                exact mem_insert_of_mem (heq ▸ mem_inter.mpr ⟨hx, hsm⟩)
              · rw [hbig_eq] at hbb; rcases mem_insert.mp hbb with rfl | h'
                · exact mem_insert_self _ _
                · exact absurd (mem_singleton.mp h' ▸ hx) hb'R
            have hcs1 : c ≠ s1 := fun e => disjoint_left.mp ctx.hdisj_sm_big (e ▸ hs1sm) hc_big
            have hge := card_le_card (insert_subset hcR (singleton_subset_iff.mpr hs1R))
            have hle := card_le_card hR_sub; rw [card_pair hcs1] at hge hle; omega
          obtain ⟨v, hv⟩ := card_pos.mp (by change 0 < ctx.load c; omega : 0 < (ctx.A c).card)
          have hvSc := (mem_filter.mp hv).2
          have h1 := ctx.hpt_cut_nb0_optN7 opt hn7 R hR_cut v (hAc_nb0 v hv) c hvSc hcR
          rw [if_neg (by tauto), hR2] at h1
          have hm1 : 1 ≤ (ctx.S v ∩ R).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hvSc, hcR⟩⟩
          have hcov : ctx.small \ R ⊆ (ctx.S v ∩ ctx.small) ∪ ctx.forbid0 v := fun s hs => by
            rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1 v hvSc with hS | hU
            · exact mem_union_left _ (mem_inter.mpr ⟨hS, (mem_sdiff.mp hs).1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hU⟩)
          have hc := (card_le_card hcov).trans (card_union_le _ _); rw [hout3] at hc
          have hle1 := hAc_sm_le1 v hv
          have hu2 : 2 ≤ ctx.uCnt v := by change 3 ≤ _ + ctx.uCnt v at hc; omega
          have hu_eq := ctx.hd3_eq_uCnt v
          by_cases hvs0 : v = ctx.s0
          · rw [if_pos hvs0] at h1; rw [hvs0, if_pos ctx.hs0_mem] at hu_eq; rw [← hvs0] at hu_eq; omega
          · rw [if_neg hvs0] at h1; omega
      · omega
      · omega
  · -- Case b = 1: v1 ≠ v2 in A c both have Disjoint (S v) small!
    have hb1 : b = 1 := by omega
    subst hb1
    by_contra hgt; push Not at hgt
    change 1 < ((ctx.A c).filter fun v : Fin 13 => ctx.score idx v ≤ 1).card at hgt
    obtain ⟨v1, hv1F, v2, hv2F, hv12⟩ := one_lt_card.mp hgt
    have hv1Ac := (mem_filter.mp hv1F).1; have hv1sc := (mem_filter.mp hv1F).2
    have hv2Ac := (mem_filter.mp hv2F).1; have hv2sc := (mem_filter.mp hv2F).2
    have hv1Sc := (mem_filter.mp hv1Ac).2; have hv2Sc := (mem_filter.mp hv2Ac).2
    have hv1dj : Disjoint (ctx.S v1) ctx.small := by
      have h0 : (ctx.S v1 ∩ ctx.small).card = 0 := by have := hscore_eq v1 hv1Ac; have := hsm_le_fut v1 hv1Ac; omega
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    have hv2dj : Disjoint (ctx.S v2) ctx.small := by
      have h0 : (ctx.S v2 ∩ ctx.small).card = 0 := by have := hscore_eq v2 hv2Ac; have := hsm_le_fut v2 hv2Ac; omega
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    have hload_ge2 : 2 ≤ ctx.load c := by
      have hc := card_le_card (insert_subset hv1Ac (singleton_subset_iff.mpr hv2Ac)); rw [card_pair hv12] at hc; exact hc
    obtain ⟨R, hcR, hR_L, hR_cut⟩ := opt.hcut_E1 c
    -- Subcase A: load c = 3 (Lval c = 9) => small \ R = {ord 5}, 14 + 3 + 4 = 21 > 20!
    by_cases hlc3 : ctx.load c = 3
    · let s5 := ctx.ord 5
      have hs5_w3 : ctx.w s5 = 3 := ctx.hw_ord5_eq3
      have hs5_sm : s5 ∈ ctx.small := by rw [hsmall_iff, hs5_w3]; omega
      have hs5_notR : s5 ∉ R := fun h5R => by
        have hl5 : ctx.load s5 ≤ 4 := ctx.hload_last_le4_optN7 opt
        have hL := hR_L s5 h5R; dsimp only [Lval] at hL; omega
      have hout_le1 : (ctx.small \ R).card ≤ 1 := by
        by_contra hge2; push Not at hge2
        obtain ⟨s_a, hsa, s_b, hsb, hsab⟩ := one_lt_card.mp hge2
        have hsa_sm := (mem_sdiff.mp hsa).1; have hsa_notR := (mem_sdiff.mp hsa).2
        have hsb_sm := (mem_sdiff.mp hsb).1; have hsb_notR := (mem_sdiff.mp hsb).2
        have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.U s_a ∩ ctx.U s_b :=
          insert_subset
            (mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsa_notR hsa_sm v1 hv1Sc).resolve_left (fun h => disjoint_left.mp hv1dj h hsa_sm),
                            (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsb_notR hsb_sm v1 hv1Sc).resolve_left (fun h => disjoint_left.mp hv1dj h hsb_sm)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsa_notR hsa_sm v2 hv2Sc).resolve_left (fun h => disjoint_left.mp hv2dj h hsa_sm),
                            (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hsb_notR hsb_sm v2 hv2Sc).resolve_left (fun h => disjoint_left.mp hv2dj h hsb_sm)⟩))
        have hc := (card_le_card hsub).trans (ctx.hsmall_lin hsa_sm hsb_sm hsab); rw [card_pair hv12] at hc; omega
      have hr3 : (R ∩ ctx.small).card = 3 := by
        have h1 := card_sdiff_add_card_inter ctx.small R; rw [inter_comm, hsm4] at h1
        have hpos : 1 ≤ (ctx.small \ R).card := card_pos.mpr ⟨s5, mem_sdiff.mpr ⟨hs5_sm, hs5_notR⟩⟩; omega
      have hR_sm_lb : ∀ s ∈ R ∩ ctx.small, (if s = ctx.c_bo then 4 else 5) ≤ ctx.load s := fun s hs => by
        have hL := hR_L s (mem_inter.mp hs).1; dsimp only [Lval] at hL
        have hsm := (mem_inter.mp hs).2; rw [hsmall_iff] at hsm
        by_cases hbo : s = ctx.c_bo
        · rw [if_pos hbo]; omega
        · rw [if_neg hbo]; have h3 : ctx.w s = 3 := by rcases ctx.hw_other s hbo with h | h <;> change ctx.w s = _ at h <;> omega
          omega
      have hsum_Rsm_ge14 : 14 ≤ ∑ s ∈ R ∩ ctx.small, ctx.load s := by
        have hs1 := sum_le_sum hR_sm_lb
        have hs2 : 14 ≤ ∑ s ∈ R ∩ ctx.small, (if s = ctx.c_bo then 4 else 5) := by
          by_cases hbo : ctx.c_bo ∈ R ∩ ctx.small
          · rw [← add_sum_erase _ _ hbo, if_pos rfl]
            have h2 : ∑ s ∈ (R ∩ ctx.small).erase ctx.c_bo, (if s = ctx.c_bo then 4 else 5) = 10 := by
              calc _ = ∑ _s ∈ (R ∩ ctx.small).erase ctx.c_bo, 5 := sum_congr rfl fun s hs => if_neg (mem_erase.mp hs).1
                _ = 10 := by rw [sum_const, card_erase_of_mem hbo, hr3, smul_eq_mul]
            omega
          · calc 14 ≤ 15 := by omega
              _ = ∑ _s ∈ R ∩ ctx.small, 5 := by rw [sum_const, hr3, smul_eq_mul]
              _ = ∑ s ∈ R ∩ ctx.small, (if s = ctx.c_bo then 4 else 5) := sum_congr rfl fun s hs => (if_neg (fun e : s = ctx.c_bo => hbo (e ▸ hs))).symm
        omega
      obtain ⟨s1, hs1⟩ := card_pos.mp (by
        by_cases hbo : ctx.c_bo ∈ R ∩ ctx.small
        · rw [card_erase_of_mem hbo, hr3]; omega
        · rw [erase_eq_of_notMem hbo, hr3]; omega : 0 < ((R ∩ ctx.small).erase ctx.c_bo).card)
      have hs1_in := (mem_erase.mp hs1).2; have hs1R := (mem_inter.mp hs1_in).1; have hs1sm := (mem_inter.mp hs1_in).2
      have hls1_5 : 5 ≤ ctx.load s1 := by have := hR_sm_lb s1 hs1_in; rw [if_neg (mem_erase.mp hs1).1] at this; exact this
      have hv1Us5 : v1 ∈ ctx.U s5 := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hs5_notR hs5_sm v1 hv1Sc).resolve_left (fun h => disjoint_left.mp hv1dj h hs5_sm)
      have hv2Us5 : v2 ∈ ctx.U s5 := (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hs5_notR hs5_sm v2 hv2Sc).resolve_left (fun h => disjoint_left.mp hv2dj h hs5_sm)
      have hAs1_sub : ctx.A s1 ⊆ ctx.A s5 ∪ (ctx.U s5 \ {v1, v2}) := fun v hv => by
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hs1R hs5_notR hs5_sm v (mem_filter.mp hv).2 with hS | hU
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
        · refine mem_union_right _ (mem_sdiff.mpr ⟨hU, fun h12 => ?_⟩)
          rcases mem_insert.mp h12 with rfl | h2'
          · exact disjoint_left.mp hv1dj (mem_filter.mp hv).2 hs1sm
          · exact disjoint_left.mp hv2dj (mem_singleton.mp h2' ▸ (mem_filter.mp hv).2) hs1sm
      have hsd_card : (ctx.U s5 \ {v1, v2}).card = 1 := by
        have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.U s5 := insert_subset hv1Us5 (singleton_subset_iff.mpr hv2Us5)
        have h1 := card_sdiff_add_card_eq_card hsub; rw [card_pair hv12] at h1; change _ + 2 = ctx.w s5 at h1; omega
      have hls5_ge4 : 4 ≤ ctx.load s5 := by
        have hc := (card_le_card hAs1_sub).trans (card_union_le _ _); rw [hsd_card] at hc; change ctx.load s1 ≤ ctx.load s5 + 1 at hc; omega
      have htot : (∑ s ∈ R ∩ ctx.small, ctx.load s) + ctx.load s5 + ctx.load c ≤ 20 := by
        have hd1 : Disjoint (R ∩ ctx.small) {s5} := disjoint_singleton_right.mpr (fun h => hs5_notR (mem_inter.mp h).1)
        have hd2 : Disjoint ((R ∩ ctx.small) ∪ {s5}) {c} := disjoint_singleton_right.mpr fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact disjoint_left.mp ctx.hdisj_sm_big (mem_inter.mp h1).2 hc_big
          · exact disjoint_left.mp ctx.hdisj_sm_big (mem_singleton.mp h2 ▸ hs5_sm) hc_big
        have heq : (∑ s ∈ R ∩ ctx.small, ctx.load s) + ctx.load s5 + ctx.load c =
            ∑ x ∈ ((R ∩ ctx.small) ∪ {s5}) ∪ {c}, ctx.load x := by
          rw [sum_union hd2, sum_union hd1, sum_singleton, sum_singleton]
        exact heq ▸ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _).trans hsum20
      omega
    -- Subcase B: load c = 2 (Lval c = 8), A c = {v1, v2}!
    -- Direct 1-move E4 kill under H4OptN7!
    · have hlc2 : ctx.load c = 2 := by omega
      have hLc8 : ctx.Lval c = 8 := by dsimp only [Lval]; omega
      let T_lo : Finset (Fin 6) := ctx.small.filter fun s => ctx.Lval s ≤ 7
      have hord5_sm : ctx.ord 5 ∈ ctx.small := by rw [hsmall_iff, ctx.hw_ord5_eq3]; omega
      have hord5_Tlo : ctx.ord 5 ∈ T_lo :=
        mem_filter.mpr ⟨hord5_sm, by dsimp only [Lval]; have := ctx.hw_ord5_eq3; have := ctx.hload_last_le4_optN7 opt; omega⟩
      have hTlo_in_U : ∀ s ∈ T_lo,
          (ctx.w s = 4 ∨ ctx.load s ≤ 3 ∨ ∃ s' : Fin 6, s' ≠ s ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4) →
          v1 ∈ ctx.U s ∧ v2 ∈ ctx.U s := fun s hs hkeep =>
        ⟨by by_contra h; exact ctx.move1_big_small_E4_n7 opt hn7 hc_big (mem_filter.mp hs).1 hLc8 (mem_filter.mp hs).2 hkeep hv1Ac hv1dj h,
         by by_contra h; exact ctx.move1_big_small_E4_n7 opt hn7 hc_big (mem_filter.mp hs).1 hLc8 (mem_filter.mp hs).2 hkeep hv2Ac hv2dj h⟩
      -- Helper: if some s ∈ T_lo has Lval s ≤ 6, then v1, v2 ∈ U s AND s ∉ R; any w=3 color s1 ∈ small \ T_lo
      -- has Lval s1 = 8 (load s1 = 5), and if s1 ∈ R then A s1 ⊆ A s ∪ (U s \ {v1, v2}) gives 7 ≤ Lval s!
      have hno_L6 : ∀ s ∈ T_lo, ∀ s1 ∈ ctx.small, ctx.w s1 = 3 → ctx.Lval s1 = 8 → 7 ≤ ctx.Lval s := fun s hs s1 hs1 h1w3 h1L8 => by
        by_contra hlt7; push Not at hlt7
        have hkeep : ctx.w s = 4 ∨ ctx.load s ≤ 3 ∨ ∃ s' : Fin 6, s' ≠ s ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4 := by
          have hsm' := (mem_filter.mp hs).1; rw [hsmall_iff] at hsm'
          rcases ctx.hw_cases s with h3 | h4 | h6 | h7
          · exact Or.inr (Or.inl (by dsimp only [Lval] at hlt7; omega))
          · exact Or.inl h4
          · omega
          · omega
        obtain ⟨hv1Us, hv2Us⟩ := hTlo_in_U s hs hkeep
        obtain ⟨R1, hs1R1, hR1_L, hR1_cut⟩ := opt.hcut_E1 s1
        have hs_notR1 : s ∉ R1 := fun h => by have := hR1_L s h; omega
        have hAs1_sub : ctx.A s1 ⊆ ctx.A s ∪ (ctx.U s \ {v1, v2}) := fun v hv => by
          rcases ctx.hcut_small opt.hS_forced opt.hS_disj R1 hR1_cut hs1R1 hs_notR1 (mem_filter.mp hs).1 v (mem_filter.mp hv).2 with hS | hU
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
          · refine mem_union_right _ (mem_sdiff.mpr ⟨hU, fun h12 => ?_⟩)
            rcases mem_insert.mp h12 with rfl | h2'
            · exact disjoint_left.mp hv1dj (mem_filter.mp hv).2 hs1
            · exact disjoint_left.mp hv2dj (mem_singleton.mp h2' ▸ (mem_filter.mp hv).2) hs1
        have hsd : (ctx.U s \ {v1, v2}).card = ctx.w s - 2 := by
          have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.U s := insert_subset hv1Us (singleton_subset_iff.mpr hv2Us)
          have h1 := card_sdiff_add_card_eq_card hsub; rw [card_pair hv12] at h1; change _ + 2 = ctx.w s at h1; omega
        have hc := (card_le_card hAs1_sub).trans (card_union_le _ _); rw [hsd] at hc
        have hws3 : 3 ≤ ctx.w s := by rcases ctx.hw_cases s with h | h | h | h <;> omega
        change ctx.load s1 ≤ ctx.load s + (ctx.w s - 2) at hc; dsimp only [Lval] at h1L8 hlt7; omega
      have htot_split : ∑ x : Fin 6, ctx.load x = (∑ s ∈ ctx.small, ctx.load s) + ctx.load c + ctx.load b' := by
        have h1 : ∑ x : Fin 6, ctx.load x = (∑ s ∈ ctx.small, ctx.load s) + ∑ x ∈ ctx.big, ctx.load x := by
          rw [← sum_union ctx.hdisj_sm_big]; congr 1; ext x; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big x
        rw [h1, hbig_eq, sum_pair hcb']; omega
      by_cases hT2 : 2 ≤ T_lo.card
      · -- At least 2 small colors have Lval ≤ 7:
        -- Cannot have 2 distinct colors satisfying hkeep (else {v1, v2} ⊆ U sa ∩ U sb, contradicting hsmall_lin)!
        -- So T_lo MUST be {s_w3 (load=4), c_bo (w=4)}, and the other 2 small colors are w=3 with load=5!
        obtain ⟨sa, hsa, sb, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < T_lo.card)
        have hnot_both_keep : ∀ x ∈ T_lo, ∀ y ∈ T_lo, x ≠ y →
            (ctx.w x = 4 ∨ ctx.load x ≤ 3 ∨ ∃ s' : Fin 6, s' ≠ x ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4) →
            (ctx.w y = 4 ∨ ctx.load y ≤ 3 ∨ ∃ s' : Fin 6, s' ≠ y ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4) → False :=
          fun x hx y hy hxy hkx hky => by
            obtain ⟨h1x, h2x⟩ := hTlo_in_U x hx hkx; obtain ⟨h1y, h2y⟩ := hTlo_in_U y hy hky
            have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.U x ∩ ctx.U y :=
              insert_subset (mem_inter.mpr ⟨h1x, h1y⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2x, h2y⟩))
            have hc := (card_le_card hsub).trans (ctx.hsmall_lin (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy)
            rw [card_pair hv12] at hc; omega
        have hkeep_iff : ∀ x ∈ T_lo,
            (ctx.w x = 4 ∨ ctx.load x ≤ 3 ∨ ∃ s' : Fin 6, s' ≠ x ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4) ∨
            (ctx.w x = 3 ∧ ctx.load x = 4 ∧ ∀ s' : Fin 6, s' ≠ x → ctx.w s' = 3 → 5 ≤ ctx.load s') := fun x hx => by
          by_cases hk : ctx.w x = 4 ∨ ctx.load x ≤ 3 ∨ ∃ s' : Fin 6, s' ≠ x ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4
          · exact Or.inl hk
          · push Not at hk; right
            have hsm' := (mem_filter.mp hx).1; rw [hsmall_iff] at hsm'
            have hwx3 : ctx.w x = 3 := by rcases ctx.hw_cases x with h | h | h | h <;> omega
            have hlx7 := (mem_filter.mp hx).2; dsimp only [Lval] at hlx7
            exact ⟨hwx3, by omega, fun s' hs'ne hs'w3 => by have := hk.2.2 s' hs'ne hs'w3; omega⟩
        -- Therefore at least ONE of {sa, sb} fails hkeep (unique w=3 with load=4, all other w=3 have load=5),
        -- so the OTHER MUST have w = 4 (= c_bo)!
        have hex_pair : ∃ s3 ∈ T_lo, ctx.c_bo ∈ T_lo ∧ ctx.w ctx.c_bo = 4 ∧ s3 ≠ ctx.c_bo ∧
            ctx.w s3 = 3 ∧ ctx.load s3 = 4 ∧ ∀ s' ∈ ctx.small, s' ≠ s3 → s' ≠ ctx.c_bo → ctx.w s' = 3 ∧ ctx.load s' = 5 := by
          have hhelper : ∀ x y : Fin 6, x ∈ T_lo → y ∈ T_lo → x ≠ y →
              (ctx.w x = 3 ∧ ctx.load x = 4 ∧ ∀ s' : Fin 6, s' ≠ x → ctx.w s' = 3 → 5 ≤ ctx.load s') →
              ∃ s3 ∈ T_lo, ctx.c_bo ∈ T_lo ∧ ctx.w ctx.c_bo = 4 ∧ s3 ≠ ctx.c_bo ∧
              ctx.w s3 = 3 ∧ ctx.load s3 = 4 ∧ ∀ s' ∈ ctx.small, s' ≠ s3 → s' ≠ ctx.c_bo → ctx.w s' = 3 ∧ ctx.load s' = 5 :=
            fun x y hx hy hxy ⟨hxw3, hxl4, hall5⟩ => by
              have hyw4 : ctx.w y = 4 := by
                have hsm' := (mem_filter.mp hy).1; rw [hsmall_iff] at hsm'
                rcases ctx.hw_cases y with h3 | h4 | h6 | h7
                · have := hall5 y hxy.symm h3; have hL := (mem_filter.mp hy).2; dsimp only [Lval] at hL; omega
                · exact h4
                · omega
                · omega
              have hybo : y = ctx.c_bo := by
                by_contra hne; rcases ctx.hw_other y hne with h | h <;> change ctx.w y = _ at h <;> omega
              subst hybo
              refine ⟨x, hx, hy, hyw4, hxy, hxw3, hxl4, fun s' hs'sm hs'x hs'bo => ?_⟩
              have hs'w3 : ctx.w s' = 3 := by
                rw [hsmall_iff] at hs'sm; rcases ctx.hw_other s' hs'bo with h | h <;> change ctx.w s' = _ at h <;> omega
              have hge5 := hall5 s' hs'x hs'w3; have hle5 := ctx.hload_u3_le5_optN7 opt s' hs'w3
              exact ⟨hs'w3, by omega⟩
          rcases hkeep_iff sa hsa with hka | hna
          · rcases hkeep_iff sb hsb with hkb | hnb
            · exact absurd (hnot_both_keep sa hsa sb hsb hsab hka hkb) id
            · exact hhelper sb sa hsb hsa hsab.symm hnb
          · exact hhelper sa sb hsa hsb hsab hna
        obtain ⟨s3, hs3T, hboT, hbow4, hs3bo, hs3w3, hs3l4, hrest5⟩ := hex_pair
        -- Pick s1 ∈ small \ {s3, c_bo} (there are 2 such colors, both w=3, load=5, Lval=8!)
        have hrem2 : (ctx.small \ {s3, ctx.c_bo}).card = 2 := by
          have hsub : ({s3, ctx.c_bo} : Finset (Fin 6)) ⊆ ctx.small :=
            insert_subset (mem_filter.mp hs3T).1 (singleton_subset_iff.mpr (mem_filter.mp hboT).1)
          have h1 := card_sdiff_add_card_eq_card hsub; rw [card_pair hs3bo, hsm4] at h1; omega
        obtain ⟨s1, hs1⟩ := card_pos.mp (by omega : 0 < (ctx.small \ {s3, ctx.c_bo}).card)
        have hs1sm := (mem_sdiff.mp hs1).1
        have hs1ne3 : s1 ≠ s3 := fun e => (mem_sdiff.mp hs1).2 (e ▸ mem_insert_self _ _)
        have hs1nebo : s1 ≠ ctx.c_bo := fun e => (mem_sdiff.mp hs1).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
        have hs1_5 := hrest5 s1 hs1sm hs1ne3 hs1nebo
        -- By hno_L6 on c_bo: 7 ≤ Lval c_bo => 3 ≤ load c_bo!
        have hLbo7 : 7 ≤ ctx.Lval ctx.c_bo := hno_L6 ctx.c_bo hboT s1 hs1sm hs1_5.1 (by dsimp only [Lval]; omega)
        -- By hTlo_in_U on c_bo (w c_bo = 4): v1, v2 ∈ U c_bo = bother!
        obtain ⟨hv1bo, hv2bo⟩ := hTlo_in_U ctx.c_bo hboT (Or.inl hbow4)
        rw [ctx.hbo_eq_U hbow4] at hv1bo hv2bo
        -- Both v1, v2 ∈ bother have need ≥ 1 => d3 ≤ 2 => 2 ≤ k_bo!
        have hkbo2 : 2 ≤ ctx.k_bo := by
          have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ ctx.bother.filter fun v => ctx.d3 v ≤ 2 :=
            insert_subset (mem_filter.mpr ⟨hv1bo, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt hv1Sc)⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv2bo, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt hv2Sc)⟩))
          have hc := card_le_card hsub; rw [card_pair hv12] at hc; exact hc
        -- ∑_{small} load ≥ 5 + 5 + 4 + 3 = 17 => 17 + 2 + 2 = 21 > 20!
        have hsum_sm17 : 17 ≤ ∑ s ∈ ctx.small, ctx.load s := by
          have hsub : ({s3, ctx.c_bo} : Finset (Fin 6)) ⊆ ctx.small :=
            insert_subset (mem_filter.mp hs3T).1 (singleton_subset_iff.mpr (mem_filter.mp hboT).1)
          rw [← sum_sdiff hsub, sum_pair hs3bo]
          have hrest_10 : 10 ≤ ∑ s ∈ ctx.small \ {s3, ctx.c_bo}, ctx.load s := by
            have h1 : ∑ _s ∈ ctx.small \ {s3, ctx.c_bo}, 5 = 10 := by rw [sum_const, hrem2, smul_eq_mul]
            have h2 : ∑ _s ∈ ctx.small \ {s3, ctx.c_bo}, 5 = ∑ s ∈ ctx.small \ {s3, ctx.c_bo}, ctx.load s :=
              sum_congr rfl fun s hs =>
                (hrest5 s (mem_sdiff.mp hs).1 (fun e => (mem_sdiff.mp hs).2 (e ▸ mem_insert_self _ _))
                  (fun e => (mem_sdiff.mp hs).2 (e ▸ mem_insert_of_mem (mem_singleton_self _)))).2.symm
            omega
          dsimp only [Lval] at hLbo7; omega
        have hd3_le1 : (if ctx.d3 ctx.s0 = 3 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      · -- T_lo = {ord 5}: all 3 other small colors have Lval = 8!
        have hTlo_eq : T_lo = {ctx.ord 5} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr hord5_Tlo) (by rw [card_singleton]; omega)).symm
        have hother_L8 : ∀ s ∈ ctx.small.erase (ctx.ord 5), ctx.Lval s = 8 := fun s hs => by
          have hns : s ∉ T_lo := by rw [hTlo_eq, mem_singleton]; exact (mem_erase.mp hs).1
          have hgt7 : 8 ≤ ctx.Lval s := by by_contra h; exact hns (mem_filter.mpr ⟨(mem_erase.mp hs).2, by omega⟩)
          have hsm' := (mem_erase.mp hs).2; rw [hsmall_iff] at hsm'
          have hle8 := opt.hcap s; rw [if_neg (by omega), if_neg (by omega)] at hle8; omega
        -- Pick s1 ∈ (small.erase (ord 5)).erase c_bo (size ≥ 2, so w s1 = 3, Lval s1 = 8)!
        have hex_s1 : ∃ s1 ∈ ctx.small.erase (ctx.ord 5), ctx.w s1 = 3 := by
          have hpos : 0 < ((ctx.small.erase (ctx.ord 5)).erase ctx.c_bo).card := by
            by_cases hbo : ctx.c_bo ∈ ctx.small.erase (ctx.ord 5)
            · rw [card_erase_of_mem hbo, card_erase_of_mem hord5_sm, hsm4]; omega
            · rw [erase_eq_of_notMem hbo, card_erase_of_mem hord5_sm, hsm4]; omega
          obtain ⟨s1, hs1⟩ := card_pos.mp hpos
          have hs1_in := (mem_erase.mp hs1).2
          have hs1_sm := (mem_erase.mp hs1_in).2; rw [hsmall_iff] at hs1_sm
          exact ⟨s1, hs1_in, by rcases ctx.hw_other s1 (mem_erase.mp hs1).1 with h | h <;> change ctx.w s1 = _ at h <;> omega⟩
        obtain ⟨s1, hs1_in, hs1_w3⟩ := hex_s1
        have hL5_ge7 : 7 ≤ ctx.Lval (ctx.ord 5) :=
          hno_L6 (ctx.ord 5) hord5_Tlo s1 (mem_erase.mp hs1_in).2 hs1_w3 (hother_L8 s1 hs1_in)
        have hl5_4 : ctx.load (ctx.ord 5) = 4 := by
          have := ctx.hw_ord5_eq3; have := ctx.hload_last_le4_optN7 opt; dsimp only [Lval] at hL5_ge7; omega
        -- Compute ∑_{small} load: 19 in W76, 18 in W66!
        have hother_lb : ∀ s ∈ ctx.small.erase (ctx.ord 5), (if s = ctx.c_bo ∧ ctx.w ctx.c_bo = 4 then 4 else 5) = ctx.load s := fun s hs => by
          have hL8 := hother_L8 s hs; dsimp only [Lval] at hL8
          by_cases hbo : s = ctx.c_bo ∧ ctx.w ctx.c_bo = 4
          · rw [if_pos hbo]; rw [hbo.1] at hL8 ⊢; rw [hbo.2] at hL8; omega
          · rw [if_neg hbo]
            have hsm' := (mem_erase.mp hs).2; rw [hsmall_iff] at hsm'
            have hw3 : ctx.w s = 3 := by
              rcases ctx.hw_cases s with h | h | h | h
              · exact h
              · exfalso
                have heq : s = ctx.c_bo := by by_contra hne; rcases ctx.hw_other s hne with h' | h' <;> change ctx.w s = _ at h' <;> omega
                exact hbo ⟨heq, heq ▸ h⟩
              · omega
              · omega
            omega
        have hsum_sm_ge18 : 18 ≤ ∑ s ∈ ctx.small, ctx.load s := by
          rw [← add_sum_erase ctx.small ctx.load hord5_sm, hl5_4]
          have hs_eq : ∑ s ∈ ctx.small.erase (ctx.ord 5), ctx.load s =
              ∑ s ∈ ctx.small.erase (ctx.ord 5), (if s = ctx.c_bo ∧ ctx.w ctx.c_bo = 4 then 4 else 5) :=
            sum_congr rfl fun s hs => (hother_lb s hs).symm
          rw [hs_eq]
          by_cases hbo : ctx.c_bo ∈ ctx.small.erase (ctx.ord 5) ∧ ctx.w ctx.c_bo = 4
          · rw [← add_sum_erase _ _ hbo.1, if_pos ⟨rfl, hbo.2⟩]
            have h2 : ∑ s ∈ (ctx.small.erase (ctx.ord 5)).erase ctx.c_bo,
                (if s = ctx.c_bo ∧ ctx.w ctx.c_bo = 4 then 4 else 5) = 10 := by
              calc _ = ∑ _s ∈ (ctx.small.erase (ctx.ord 5)).erase ctx.c_bo, 5 :=
                    sum_congr rfl fun s hs => if_neg (fun h => (mem_erase.mp hs).1 h.1)
                _ = 10 := by rw [sum_const, card_erase_of_mem hbo.1, card_erase_of_mem hord5_sm, hsm4, smul_eq_mul]
            omega
          · have h2 : ∑ s ∈ ctx.small.erase (ctx.ord 5),
                (if s = ctx.c_bo ∧ ctx.w ctx.c_bo = 4 then 4 else 5) = 15 := by
              calc _ = ∑ _s ∈ ctx.small.erase (ctx.ord 5), 5 :=
                    sum_congr rfl fun s hs => if_neg (fun h : s = ctx.c_bo ∧ ctx.w ctx.c_bo = 4 => hbo ⟨h.1 ▸ hs, h.2⟩)
                _ = 15 := by rw [sum_const, card_erase_of_mem hord5_sm, hsm4, smul_eq_mul]
            omega
        -- 18 + 2 = 20 forces d3 s0 = 3, k_bo = 0, load b' = 0!
        have hd3s0 : ctx.d3 ctx.s0 = 3 := by
          by_contra hne3; have := hsum19 (by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega); omega
        have hkbo0 : ctx.k_bo = 0 := by rw [if_pos hd3s0] at hsum_eq_kbo; omega
        have hlb'0 : ctx.load b' = 0 := by rw [if_pos hd3s0] at hsum_eq_kbo; omega
        -- Then S v1 = {c} => need v1 = 1, contradicting hbb_need0_of_d3s0_3_kbo0 (need = 0 on bstar ∪ bother, even elsewhere)!
        have hv1_notAb' : b' ∉ ctx.S v1 := fun h => by
          have : 1 ≤ ctx.load b' := card_pos.mpr ⟨v1, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
        have hSv1_sub : ctx.S v1 ⊆ {c} := fun x hx => by
          have hxb : x ∈ ctx.big := (ctx.hsmall_or_big x).resolve_left (fun h => disjoint_left.mp hv1dj hx h)
          rw [hbig_eq] at hxb; rcases mem_insert.mp hxb with rfl | h'
          · exact mem_singleton_self _
          · exact absurd (mem_singleton.mp h' ▸ hx) hv1_notAb'
        have hnd1 : ctx.need v1 = 1 := by
          have hle := card_le_card hSv1_sub; rw [opt.hS_card v1, card_singleton] at hle
          have hge := ctx.hneed_pos_of_mem_S_optN7 opt hv1Sc; omega
        have hbb0 := ctx.hbb_need0_of_d3s0_3_kbo0 hd3s0 hkbo0
        have heven := hbb0.2 v1; omega


set_option maxHeartbeats 1200000 in
/-- Staircase for `w = 4` (`c_bo`, `W66`) under `H4OptN7` (`n3 = 7`). -/
private lemma hstair_w4_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (idx : Fin 6) (hw4 : ctx.w (ctx.ord idx) = 4) (b : ℕ) :
    ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  let c := ctx.ord idx
  have hwc4 : ctx.w c = 4 := hw4
  have hc_bo : c = ctx.c_bo := by
    by_contra hne; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega
  have hc_sm : c ∈ ctx.small := by rw [hsmall_iff]; omega
  have hload_le4 : ctx.load c ≤ 4 := ctx.hload_u4_le4_optN7 opt c hwc4
  by_cases hb1 : b ≤ 1
  · have hemp : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ b) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro _ hsc; dsimp only [score, base] at hsc; rw [hw4] at hsc; split_ifs at hsc <;> omega
    rw [hemp]; simp
  by_cases hb4 : 4 ≤ b
  · exact (card_filter_le _ _).trans (by change ctx.load c ≤ b; omega)
  have hsm4 : ctx.small.card = 4 := by have := ctx.hsmall_card; rw [hn7] at this; exact this
  have hbig2 : ctx.big.card = 2 := by have := ctx.hbig_card; rw [hn7] at this; exact this
  have hUc_bo : ctx.U c = ctx.bother := hc_bo ▸ ctx.hbo_eq_U (hc_bo ▸ hwc4)
  have hAc_not_bo : ∀ v ∈ ctx.A c, v ∉ ctx.bother := fun v hv => by
    rw [← hUc_bo]; exact disjoint_left.mp (ctx.hdisj_A_U_optN7 opt c) hv
  -- Small = {c} ∪ w3, w3.card = 3, and every s ∈ w3 has ord.symm s > idx!
  have hw3_eq : ctx.w3 = ctx.small.erase c := by
    ext x; simp only [w3, mem_filter, mem_univ, true_and, mem_erase, hsmall_iff]
    constructor
    · intro h3; exact ⟨fun e => by rw [e] at h3; omega, by omega⟩
    · rintro ⟨hne, hle4⟩
      rcases ctx.hw_other x (hc_bo ▸ hne) with h | h <;> change ctx.w x = _ at h <;> omega
  have hw3_card : ctx.w3.card = 3 := by rw [hw3_eq, card_erase_of_mem hc_sm, hsm4]
  have hfut_eq_w3 : ∀ v : Fin 13, ctx.fut idx v = (ctx.S v ∩ ctx.w3).card := fun v => by
    have hbij : (Finset.univ.filter fun j : Fin 6 => idx < j ∧ ctx.ord j ∈ ctx.S v).image ctx.ord = ctx.S v ∩ ctx.w3 := by
      ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, w3]
      constructor
      · rintro ⟨j, ⟨hlt, hjS⟩, rfl⟩
        refine ⟨hjS, ?_⟩
        have hanti := ctx.hord_anti idx j (le_of_lt hlt)
        have hlj : (Finset.univ.filter fun v : Fin 13 => ctx.ord j ∈ ctx.S v).card ≤ 13 := (card_le_univ _).trans (by simp)
        have hlc : (Finset.univ.filter fun v : Fin 13 => ctx.ord idx ∈ ctx.S v).card ≤ 13 := (card_le_univ _).trans (by simp)
        change 100 * ctx.w (ctx.ord j) + _ ≤ 100 * ctx.w c + _ at hanti
        have hne : ctx.ord j ≠ c := fun e => (ne_of_lt hlt) (ctx.ord.injective e.symm)
        rcases ctx.hw_other (ctx.ord j) (hc_bo ▸ hne) with h | h <;> change ctx.w (ctx.ord j) = _ at h <;> omega
      · rintro ⟨hxS, hxw3⟩
        refine ⟨ctx.ord.symm x, ⟨?_, by rw [Equiv.apply_symm_apply]; exact hxS⟩, Equiv.apply_symm_apply _ _⟩
        by_contra hle; push Not at hle
        have hanti := ctx.hord_anti (ctx.ord.symm x) idx hle; rw [Equiv.apply_symm_apply] at hanti
        have hlc : (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v).card ≤ 13 := (card_le_univ _).trans (by simp)
        have hlx : (Finset.univ.filter fun v : Fin 13 => x ∈ ctx.S v).card ≤ 13 := (card_le_univ _).trans (by simp)
        change 100 * ctx.w c + _ ≤ 100 * ctx.w x + _ at hanti; omega
    rw [← hbij, card_image_of_injective _ ctx.ord.injective]; rfl
  by_cases hb2 : b = 2
  · -- Case b = 2: empty because v ∈ A c ∩ bstarNoS0 has v ∉ bother => need v even ≥ 2 => (S v ∩ w3).card ≥ 1 => score ≥ 3!
    subst hb2
    have hemp : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 2) = ∅ := by
      ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hvAc hsc
      dsimp only [score, base] at hsc; rw [hw4, hfut_eq_w3 v] at hsc
      by_cases hvb0 : v ∈ ctx.bstarNoS0
      · have hvnb := hAc_not_bo v hvAc
        have hnd_even := (ctx.hneed_parity_not_bother hvnb).2 (mem_erase.mp hvb0).1
        have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hvAc).2
        have hnd_ge2 : 2 ≤ ctx.need v := by omega
        have hSv_sub : ctx.S v ⊆ ctx.small := fun x hx =>
          (ctx.hsmall_or_big x).resolve_right (fun hbg =>
            disjoint_left.mp (opt.hS_disj v) hx (((ctx.hbig_sub_forbid_n7 hn7).1 v hvb0 hnd_pos).2 hbg))
        have hcard_w3 : (ctx.S v ∩ ctx.w3).card = ctx.need v - 1 := by
          have heq : ctx.S v ∩ ctx.w3 = (ctx.S v).erase c := by
            ext x; simp only [mem_inter, hw3_eq, mem_erase]
            exact ⟨fun ⟨hxS, hne, _⟩ => ⟨hne, hxS⟩, fun ⟨hne, hxS⟩ => ⟨hxS, hne, hSv_sub hxS⟩⟩
          rw [heq, card_erase_of_mem (mem_filter.mp hvAc).2, opt.hS_card v]
        rw [if_pos ⟨(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1⟩] at hsc; omega
      · rw [if_neg (fun ⟨h1, h2⟩ => hvb0 (mem_erase.mpr ⟨h2, h1⟩))] at hsc; omega
    rw [hemp]; simp
  · -- Case b = 3: load c = 4 (Lval c = 8), EVERY v ∈ A c has score idx v ≤ 3!
    have hb3 : b = 3 := by omega
    subst hb3
    by_contra hgt; push Not at hgt
    change 3 < ((ctx.A c).filter fun v : Fin 13 => ctx.score idx v ≤ 3).card at hgt
    have hlc4 : ctx.load c = 4 := by
      have hle := card_filter_le (ctx.A c) (fun v => ctx.score idx v ≤ 3); change _ ≤ ctx.load c at hle; omega
    have hLc8 : ctx.Lval c = 8 := by dsimp only [Lval]; omega
    have hF3_eq : (ctx.A c).filter (fun v : Fin 13 => ctx.score idx v ≤ 3) = ctx.A c :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change ctx.load c ≤ _; omega)
    have hAc_nb0_w3 : ∀ v ∈ ctx.A c, v ∉ ctx.bstarNoS0 → (ctx.S v ∩ ctx.w3).card = 0 := fun v hv hvnb0 => by
      have hsc := (mem_filter.mp (hF3_eq.symm ▸ hv)).2
      dsimp only [score, base] at hsc; rw [hw4, hfut_eq_w3 v, if_neg (fun ⟨h1, h2⟩ => hvnb0 (mem_erase.mpr ⟨h2, h1⟩))] at hsc; omega
    have hAc_b0_w3 : ∀ v ∈ ctx.A c, v ∈ ctx.bstarNoS0 → (ctx.S v ∩ ctx.w3).card = 1 := fun v hv hvb0 => by
      have hsc := (mem_filter.mp (hF3_eq.symm ▸ hv)).2
      dsimp only [score, base] at hsc; rw [hw4, hfut_eq_w3 v, if_pos ⟨(mem_erase.mp hvb0).2, (mem_erase.mp hvb0).1⟩] at hsc
      have hvnb := hAc_not_bo v hv
      have hnd_even := (ctx.hneed_parity_not_bother hvnb).2 (mem_erase.mp hvb0).1
      have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hv).2
      have hSv_sub : ctx.S v ⊆ ctx.small := fun x hx =>
        (ctx.hsmall_or_big x).resolve_right (fun hbg =>
          disjoint_left.mp (opt.hS_disj v) hx (((ctx.hbig_sub_forbid_n7 hn7).1 v hvb0 hnd_pos).2 hbg))
      have hcard_w3 : (ctx.S v ∩ ctx.w3).card = ctx.need v - 1 := by
        have heq : ctx.S v ∩ ctx.w3 = (ctx.S v).erase c := by
          ext x; simp only [mem_inter, hw3_eq, mem_erase]
          exact ⟨fun ⟨hxS, hne, _⟩ => ⟨hne, hxS⟩, fun ⟨hne, hxS⟩ => ⟨hxS, hne, hSv_sub hxS⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mp hv).2, opt.hS_card v]
      omega
    have hAc_smLow : ∀ v ∈ ctx.A c, v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1 := fun v hv => by
      by_cases hvb0 : v ∈ ctx.bstarNoS0
      · exact Or.inl hvb0
      · right
        have h0 := hAc_nb0_w3 v hv hvb0
        have hsub : ctx.S v ∩ ctx.small ⊆ {c} := fun x hx => by
          by_contra hne
          have hne' : x ≠ c := fun e => hne (mem_singleton.mpr e)
          have hxw3 : x ∈ ctx.w3 := hw3_eq.symm ▸ mem_erase.mpr ⟨hne', (mem_inter.mp hx).2⟩
          have : 1 ≤ (ctx.S v ∩ ctx.w3).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hxw3⟩⟩; omega
        exact (card_le_card hsub).trans (by simp)
    have hsmLow_c4 : ctx.smLowCnt c = 4 := by
      have heq : (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ (v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)) = ctx.A c := by
        ext v; simp only [mem_filter, mem_univ, true_and, A]
        exact ⟨fun h => h.1, fun h => ⟨h, hAc_smLow v (mem_filter.mpr ⟨mem_univ _, h⟩)⟩⟩
      change (Finset.univ.filter fun v : Fin 13 => c ∈ ctx.S v ∧ (v ∈ ctx.bstarNoS0 ∨ (ctx.S v ∩ ctx.small).card ≤ 1)).card = 4
      rw [heq]; exact hlc4
    have hAc_nb0_pos : 1 ≤ (ctx.A c \ ctx.bstarNoS0).card := by
      have h1 := card_sdiff_add_card_inter (ctx.A c) ctx.bstarNoS0
      have h2 : (ctx.A c ∩ ctx.bstarNoS0).card ≤ 3 :=
        (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
      change _ + _ = ctx.load c at h1; omega
    -- Helper: if TWO distinct s_a, s_b ∈ w3 both satisfy A c ⊆ A s ∪ U s, contradiction in 12 lines!
    have hno_two_cover : ∀ s_a ∈ ctx.w3, ∀ s_b ∈ ctx.w3, s_a ≠ s_b →
        ctx.A c ⊆ ctx.A s_a ∪ ctx.U s_a → ctx.A c ⊆ ctx.A s_b ∪ ctx.U s_b → False :=
      fun s_a hsa s_b hsb hsab hcov_a hcov_b => by
        have hsa_sm : s_a ∈ ctx.small := (mem_erase.mp (hw3_eq ▸ hsa)).2
        have hsb_sm : s_b ∈ ctx.small := (mem_erase.mp (hw3_eq ▸ hsb)).2
        have hnb0_sub : ctx.A c \ ctx.bstarNoS0 ⊆ ctx.U s_a ∩ ctx.U s_b := fun v hv => by
          have hvAc := (mem_sdiff.mp hv).1; have hvnb0 := (mem_sdiff.mp hv).2
          have h0 := hAc_nb0_w3 v hvAc hvnb0
          have hnot_a : v ∉ ctx.A s_a := fun h => by
            have : 1 ≤ (ctx.S v ∩ ctx.w3).card := card_pos.mpr ⟨s_a, mem_inter.mpr ⟨(mem_filter.mp h).2, hsa⟩⟩; omega
          have hnot_b : v ∉ ctx.A s_b := fun h => by
            have : 1 ≤ (ctx.S v ∩ ctx.w3).card := card_pos.mpr ⟨s_b, mem_inter.mpr ⟨(mem_filter.mp h).2, hsb⟩⟩; omega
          exact mem_inter.mpr ⟨(mem_union.mp (hcov_a hvAc)).resolve_left hnot_a, (mem_union.mp (hcov_b hvAc)).resolve_left hnot_b⟩
        have hnb0_le1 : (ctx.A c \ ctx.bstarNoS0).card ≤ 1 :=
          (card_le_card hnb0_sub).trans (ctx.hsmall_lin hsa_sm hsb_sm hsab)
        have hb0_sub_Ac : ctx.bstarNoS0 ⊆ ctx.A c := by
          have h1 := card_sdiff_add_card_inter (ctx.A c) ctx.bstarNoS0
          have h3 : (ctx.A c ∩ ctx.bstarNoS0).card = 3 := by
            have hle3 : (ctx.A c ∩ ctx.bstarNoS0).card ≤ 3 :=
              (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
            change _ + _ = ctx.load c at h1; omega
          have heq : ctx.A c ∩ ctx.bstarNoS0 = ctx.bstarNoS0 :=
            eq_of_subset_of_card_le inter_subset_right (by rw [h3, bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
          intro v hv; exact (mem_inter.mp (heq.symm ▸ hv)).1
        have hb0_sub_U : ctx.bstarNoS0 ⊆ (ctx.bstar ∩ ctx.U s_a) ∪ (ctx.bstar ∩ ctx.U s_b) := fun v hvb0 => by
          have hvAc := hb0_sub_Ac hvb0; have h1 := hAc_b0_w3 v hvAc hvb0
          by_cases hva : v ∈ ctx.A s_a
          · have hnb : v ∉ ctx.A s_b := fun hvb => by
              have hsub2 : ({s_a, s_b} : Finset (Fin 6)) ⊆ ctx.S v ∩ ctx.w3 :=
                insert_subset (mem_inter.mpr ⟨(mem_filter.mp hva).2, hsa⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hvb).2, hsb⟩))
              have hc := card_le_card hsub2; rw [card_pair hsab] at hc; omega
            exact mem_union_right _ (mem_inter.mpr ⟨(mem_erase.mp hvb0).2, (mem_union.mp (hcov_b hvAc)).resolve_left hnb⟩)
          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_erase.mp hvb0).2, (mem_union.mp (hcov_a hvAc)).resolve_left hva⟩)
        have hlin_a : (ctx.bstar ∩ ctx.U s_a).card ≤ 1 := by
          have ha4 : (ctx.U s_a).card ≤ 4 := by change ctx.w s_a ≤ 4; rw [← hsmall_iff]; exact hsa_sm
          have hL := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 s_a ha4)).1
          exact ctx.hlin ctx.bstar ctx.hbstarL (ctx.U s_a) hL (ctx.hsmall_ne_bstar s_a ha4).symm
        have hlin_b : (ctx.bstar ∩ ctx.U s_b).card ≤ 1 := by
          have hb4 : (ctx.U s_b).card ≤ 4 := by change ctx.w s_b ≤ 4; rw [← hsmall_iff]; exact hsb_sm
          have hL := (mem_filter.mp (ctx.hL3_def ▸ ctx.hsmall_mem_L3 s_b hb4)).1
          exact ctx.hlin ctx.bstar ctx.hbstarL (ctx.U s_b) hL (ctx.hsmall_ne_bstar s_b hb4).symm
        have hc := (card_le_card hb0_sub_U).trans (card_union_le _ _)
        rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4] at hc; omega
    obtain ⟨R, hcR, hR_L, hR_cut⟩ := opt.hcut_E1 c
    -- (w3 \ R).card ≤ 1 by hno_two_cover!
    have hout_le1 : (ctx.w3 \ R).card ≤ 1 := by
      by_contra hge2; push Not at hge2
      obtain ⟨sa, hsa, sb, hsb, hsab⟩ := one_lt_card.mp hge2
      have hcov : ∀ s ∈ ctx.w3 \ R, ctx.A c ⊆ ctx.A s ∪ ctx.U s := fun s hs v hv => by
        have hssm : s ∈ ctx.small := (mem_erase.mp (hw3_eq ▸ (mem_sdiff.mp hs).1)).2
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR (mem_sdiff.mp hs).2 hssm v (mem_filter.mp hv).2 with hS | hU
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
        · exact mem_union_right _ hU
      exact hno_two_cover sa (mem_sdiff.mp hsa).1 sb (mem_sdiff.mp hsb).1 hsab (hcov sa hsa) (hcov sb hsb)
    by_cases hex_le3 : ∃ s_out ∈ ctx.w3, ctx.load s_out ≤ 3
    · -- Case 1: some s_out ∈ w3 has load s_out ≤ 3 (Lval s_out ≤ 6 => s_out ∉ R)!
      -- Since (w3 \ R).card ≤ 1, w3 \ R = {s_out}, so the other two s1, s2 ∈ w3 are in R (load ≥ 4 each),
      -- and A c, A s1, A s2, A s_out ⊆ W := A s_out ∪ U s_out => 8 ≤ load s1 + load s2 ≤ 1 - k + 2*load s_out ≤ 6!
      obtain ⟨s_out, hsout_w3, hlsout_le3⟩ := hex_le3
      have hsout_w : ctx.w s_out = 3 := (mem_filter.mp hsout_w3).2
      have hsout_sm : s_out ∈ ctx.small := (mem_erase.mp (hw3_eq ▸ hsout_w3)).2
      have hsout_notR : s_out ∉ R := fun h => by have := hR_L s_out h; dsimp only [Lval] at this; omega
      have hw3_in_R : ∀ s ∈ ctx.w3.erase s_out, s ∈ R := fun s hs => by
        by_contra hsnotR
        have hsub2 : ({s, s_out} : Finset (Fin 6)) ⊆ ctx.w3 \ R :=
          insert_subset (mem_sdiff.mpr ⟨(mem_erase.mp hs).2, hsnotR⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hsout_w3, hsout_notR⟩))
        have hc := card_le_card hsub2; rw [card_pair (mem_erase.mp hs).1] at hc; omega
      have hw3_er2 : (ctx.w3.erase s_out).card = 2 := by rw [card_erase_of_mem hsout_w3, hw3_card]
      obtain ⟨s1, hs1, s2, hs2, hs12⟩ := one_lt_card.mp (by omega : 1 < (ctx.w3.erase s_out).card)
      have hs1_w3 := (mem_erase.mp hs1).2; have hs2_w3 := (mem_erase.mp hs2).2
      have hs1R := hw3_in_R s1 hs1; have hs2R := hw3_in_R s2 hs2
      have hls1_4 : 4 ≤ ctx.load s1 := by have h1 := hR_L s1 hs1R; have h2 := (mem_filter.mp hs1_w3).2; dsimp only [Lval] at h1; omega
      have hls2_4 : 4 ≤ ctx.load s2 := by have h1 := hR_L s2 hs2R; have h2 := (mem_filter.mp hs2_w3).2; dsimp only [Lval] at h1; omega
      let W := ctx.A s_out ∪ ctx.U s_out
      have hW_card : W.card = ctx.load s_out + 3 := by
        rw [card_union_of_disjoint (ctx.hdisj_A_U_optN7 opt s_out)]; change ctx.load s_out + ctx.w s_out = _; omega
      have hsub_W : ∀ x ∈ R, ctx.A x ⊆ W := fun x hxR v hv => by
        rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hxR hsout_notR hsout_sm v (mem_filter.mp hv).2 with hS | hU
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
        · exact mem_union_right _ hU
      have hAc_sub_W : ctx.A c ⊆ W := hsub_W c hcR
      have hsum_w3_eq : ∑ s ∈ ctx.w3, ctx.load s = ∑ u ∈ W, (ctx.S u ∩ ctx.w3).card := by
        have h1 : ∑ s ∈ ctx.w3, ctx.load s = ∑ u : Fin 13, (ctx.S u ∩ ctx.w3).card := by
          calc ∑ s ∈ ctx.w3, ctx.load s = ∑ s ∈ ctx.w3, ∑ u : Fin 13, if s ∈ ctx.S u then 1 else 0 :=
                sum_congr rfl fun s _ => by rw [load, card_filter]
            _ = ∑ u : Fin 13, ∑ s ∈ ctx.w3, if s ∈ ctx.S u then 1 else 0 := sum_comm
            _ = ∑ u : Fin 13, (ctx.S u ∩ ctx.w3).card := sum_congr rfl fun u _ => by
                rw [← card_filter]; congr 1; ext s; simp [mem_filter, mem_inter, and_comm]
        rw [h1, ← sum_sdiff (subset_univ W)]
        have hzero : ∀ u ∈ Finset.univ \ W, (ctx.S u ∩ ctx.w3).card = 0 := fun u hu => by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro s hs
          have hsw3 := (mem_inter.mp hs).2; have huS := (mem_inter.mp hs).1
          by_cases hso : s = s_out
          · subst hso; exact (mem_sdiff.mp hu).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, huS⟩))
          · exact (mem_sdiff.mp hu).2 (hsub_W s (hw3_in_R s (mem_erase.mpr ⟨hso, hsw3⟩)) (mem_filter.mpr ⟨mem_univ _, huS⟩))
        rw [sum_eq_zero hzero, zero_add]
      have hsum_w3_lb : ctx.load s1 + ctx.load s2 + ctx.load s_out ≤ ∑ s ∈ ctx.w3, ctx.load s := by
        have hsub3 : ({s1, s2, s_out} : Finset (Fin 6)) ⊆ ctx.w3 :=
          insert_subset hs1_w3 (insert_subset hs2_w3 (singleton_subset_iff.mpr hsout_w3))
        have heq3 : ctx.load s1 + ctx.load s2 + ctx.load s_out = ∑ s ∈ ({s1, s2, s_out} : Finset (Fin 6)), ctx.load s := by
          rw [sum_insert (by simp [hs12, (mem_erase.mp hs1).1]), sum_pair (mem_erase.mp hs2).1]; omega
        exact heq3 ▸ sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ => Nat.zero_le _
      -- Split W into (W \ A c), (A c \ bstarNoS0), and (A c ∩ bstarNoS0)!
      have hW_sum_ub : ∑ u ∈ W, (ctx.S u ∩ ctx.w3).card ≤
          3 * (W \ ctx.A c).card + (ctx.A c ∩ ctx.bstarNoS0).card := by
        rw [← sum_sdiff hAc_sub_W]
        have h1 : ∑ u ∈ W \ ctx.A c, (ctx.S u ∩ ctx.w3).card ≤ 3 * (W \ ctx.A c).card := by
          calc _ ≤ ∑ _u ∈ W \ ctx.A c, 3 := sum_le_sum fun u _ => (card_le_card inter_subset_right).trans (le_of_eq hw3_card)
            _ = 3 * (W \ ctx.A c).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ u ∈ ctx.A c, (ctx.S u ∩ ctx.w3).card = (ctx.A c ∩ ctx.bstarNoS0).card := by
          rw [← sum_sdiff (inter_subset_left (s₁ := ctx.A c) (s₂ := ctx.bstarNoS0))]
          have hz : ∑ u ∈ ctx.A c \ (ctx.A c ∩ ctx.bstarNoS0), (ctx.S u ∩ ctx.w3).card = 0 :=
            sum_eq_zero fun u hu => hAc_nb0_w3 u (mem_sdiff.mp hu).1 (fun hb => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨(mem_sdiff.mp hu).1, hb⟩))
          have ho : ∑ u ∈ ctx.A c ∩ ctx.bstarNoS0, (ctx.S u ∩ ctx.w3).card = (ctx.A c ∩ ctx.bstarNoS0).card := by
            calc _ = ∑ _u ∈ ctx.A c ∩ ctx.bstarNoS0, 1 := sum_congr rfl fun u hu => hAc_b0_w3 u (mem_inter.mp hu).1 (mem_inter.mp hu).2
              _ = (ctx.A c ∩ ctx.bstarNoS0).card := by rw [sum_const, smul_eq_mul, mul_one]
          omega
        omega
      have hWsd : (W \ ctx.A c).card + 4 = ctx.load s_out + 3 := by
        have := card_sdiff_add_card_eq_card hAc_sub_W; rw [hW_card] at this; change _ + ctx.load c = _ at this; omega
      have hb0_le3 : (ctx.A c ∩ ctx.bstarNoS0).card ≤ 3 :=
        (card_le_card inter_subset_right).trans (by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4])
      omega
    · -- Case 2: EVERY s ∈ w3 has 4 ≤ load s!
      push Not at hex_le3
      have hsum_sm_ge16 : 16 ≤ ∑ s ∈ ctx.small, ctx.load s := by
        rw [← add_sum_erase ctx.small ctx.load hc_sm, ← hw3_eq]
        have h12 : 12 ≤ ∑ s ∈ ctx.w3, ctx.load s := by
          calc 12 = ∑ _s ∈ ctx.w3, 4 := by rw [sum_const, hw3_card, smul_eq_mul]
            _ ≤ ∑ s ∈ ctx.w3, ctx.load s := sum_le_sum fun s hs => hex_le3 s hs
        omega
      have hsum_eq_kbo := (ctx.hsum_load_optN7 opt hn7).1
      have htot_split : ∑ x : Fin 6, ctx.load x = (∑ s ∈ ctx.small, ctx.load s) + ∑ b ∈ ctx.big, ctx.load b := by
        rw [← sum_union ctx.hdisj_sm_big]; congr 1; ext x; simp only [mem_univ, mem_union, true_iff]; exact ctx.hsmall_or_big x
      -- Step 2a: For every s ∈ w3 with smLowCnt s ≤ 2, A c ⊆ A s ∪ U s (by swap_small_E6_n7 + move1_small_E6_n7)!
      have hlo_cover : ∀ s ∈ ctx.w3, ctx.smLowCnt s ≤ 2 → ctx.A c ⊆ ctx.A s ∪ ctx.U s := fun s hsw3 hs_lo2 v hvAc => by
        by_contra hnot; rw [mem_union, not_or] at hnot
        have hvs_notS : s ∉ ctx.S v := fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hssm : s ∈ ctx.small := (mem_erase.mp (hw3_eq ▸ hsw3)).2
        have hcs : c ≠ s := (mem_erase.mp (hw3_eq ▸ hsw3)).1.symm
        have hsw : ctx.w s = 3 := (mem_filter.mp hsw3).2
        have hls_ge4 := hex_le3 s hsw3
        -- Every u ∈ A s with ¬ isSmLow u automatically has u ∉ A c (since every x ∈ A c has isSmLow x!),
        -- so by swap_small_E6_n7 every such u MUST lie in U c = bother (and have d3 u ≤ 2 => u ∈ B_act)!
        let Good := (ctx.A s).filter fun u : Fin 13 => ¬ (u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1)
        have hGood_sub_Bact : Good ⊆ ctx.bother.filter fun u => ctx.d3 u ≤ 2 := fun u hu => by
          have huAs := (mem_filter.mp hu).1; have hu_nlow := (mem_filter.mp hu).2
          push Not at hu_nlow
          have huc_notS : c ∉ ctx.S u := fun h => by
            rcases hAc_smLow u (mem_filter.mpr ⟨mem_univ _, h⟩) with h1 | h2
            · exact hu_nlow.1 h1
            · omega
          have hu_Uc : u ∈ ctx.U c := by
            by_contra hu_notUc
            exact ctx.swap_small_E6_n7 opt hn7 hc_sm hssm hcs hvAc hvs_notS hnot.2 (hAc_smLow v hvAc)
              huAs huc_notS hu_notUc ⟨hu_nlow.1, by omega⟩ (by omega)
          rw [hUc_bo] at hu_Uc
          exact mem_filter.mpr ⟨hu_Uc, ctx.hd3_le2_of_need_pos (ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp huAs).2)⟩
        have hGood_card : Good.card = ctx.load s - ctx.smLowCnt s := by
          have hsp := card_filter_add_card_filter_not (s := ctx.A s) (p := fun u : Fin 13 => u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1)
          have hsmL : ((ctx.A s).filter fun u : Fin 13 => u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1).card = ctx.smLowCnt s := by
            dsimp only [smLowCnt]; congr 1; ext u; simp [A, mem_filter]
          rw [hsmL] at hsp; change _ + Good.card = ctx.load s at hsp; omega
        have hkbo_ge : ctx.load s - ctx.smLowCnt s ≤ ctx.k_bo := by
          rw [← hGood_card]; exact card_le_card hGood_sub_Bact
        -- Also count big-load from A c \ (bstarNoS0 ∪ {s0}): each has need even ≥ 2 and S x ∩ w3 = ∅ => (S x ∩ big).Nonempty!
        have hbig_ge_Ac : (ctx.A c \ (ctx.bstarNoS0 ∪ {ctx.s0})).card ≤ ∑ b ∈ ctx.big, ctx.load b := by
          have hsum_big : ∑ b ∈ ctx.big, ctx.load b = ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card := by
            calc ∑ b ∈ ctx.big, ctx.load b = ∑ b ∈ ctx.big, ∑ u : Fin 13, if b ∈ ctx.S u then 1 else 0 :=
                  sum_congr rfl fun b _ => by rw [load, card_filter]
              _ = ∑ u : Fin 13, ∑ b ∈ ctx.big, if b ∈ ctx.S u then 1 else 0 := sum_comm
              _ = ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card := sum_congr rfl fun u _ => by
                  rw [← card_filter]; congr 1; ext b; simp [mem_filter, mem_inter, and_comm]
          rw [hsum_big]
          calc (ctx.A c \ (ctx.bstarNoS0 ∪ {ctx.s0})).card
              = ∑ _u ∈ ctx.A c \ (ctx.bstarNoS0 ∪ {ctx.s0}), 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ u ∈ ctx.A c \ (ctx.bstarNoS0 ∪ {ctx.s0}), (ctx.S u ∩ ctx.big).card := sum_le_sum fun u hu => by
                have huAc := (mem_sdiff.mp hu).1
                have hunb0 : u ∉ ctx.bstarNoS0 := fun h => (mem_sdiff.mp hu).2 (mem_union_left _ h)
                have huns0 : u ≠ ctx.s0 := fun h => (mem_sdiff.mp hu).2 (mem_union_right _ (mem_singleton.mpr h))
                have hnd_even := (ctx.hneed_parity_not_bother (hAc_not_bo u huAc)).2 huns0
                have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp huAc).2
                have hnd_ge2 : 2 ≤ ctx.need u := by omega
                have hsm_le1 : (ctx.S u ∩ ctx.small).card ≤ 1 := (hAc_smLow u huAc).resolve_left hunb0
                have hsp : (ctx.S u ∩ ctx.small).card + (ctx.S u ∩ ctx.big).card = ctx.need u := by
                  rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
                  have heq : (ctx.S u ∩ ctx.small) ∪ (ctx.S u ∩ ctx.big) = ctx.S u := by
                    ext x; simp only [mem_union, mem_inter]; exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
                      fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
                  rw [heq, opt.hS_card u]
                omega
            _ ≤ ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        -- If d3 s0 = 3: need = 0 on all of bstar => A c ∩ (bstarNoS0 ∪ {s0}) = ∅ => ∑ big ≥ 4, k_bo ≥ 2 => 16+4+2=22 > 20!
        by_cases hd3s0 : ctx.d3 ctx.s0 = 3
        · have hAc_dj_bs : Disjoint (ctx.A c) (ctx.bstarNoS0 ∪ {ctx.s0}) := disjoint_left.mpr fun u hu hbu => by
            have hbs : u ∈ ctx.bstar := by
              rcases mem_union.mp hbu with h1 | h2
              · exact (mem_erase.mp h1).2
              · rw [mem_singleton.mp h2]; exact ctx.hs0_mem
            have h0 := ctx.hneed0_of_d3s0_3 hd3s0 u hbs
            have hpos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp hu).2; omega
          have hsd4 : (ctx.A c \ (ctx.bstarNoS0 ∪ {ctx.s0})).card = 4 := by
            rw [sdiff_eq_self_of_disjoint hAc_dj_bs]; exact hlc4
          rw [if_pos hd3s0] at hsum_eq_kbo; omega
        · -- d3 s0 ≤ 2 => ∑_{small} load + ∑_{big} load + k_bo = 19, and k_bo ≥ load s - 2 ≥ 2!
          have hd3s0_le2 : ctx.d3 ctx.s0 ≤ 2 := by have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; omega
          rw [if_neg hd3s0] at hsum_eq_kbo
          -- If load s = 5: k_bo ≥ 3 => 16 + 0 + 3 = 19 forces ∑_small = 16, impossible since load s = 5 => ∑_small ≥ 17!
          have hls_eq4 : ctx.load s = 4 := by
            by_contra hne4
            have hls5 : ctx.load s = 5 := by have := ctx.hload_u3_le5_optN7 opt s hsw; omega
            have hsum_sm17 : 17 ≤ ∑ x ∈ ctx.small, ctx.load x := by
              rw [← add_sum_erase ctx.small ctx.load hc_sm, ← hw3_eq, ← add_sum_erase ctx.w3 ctx.load hsw3]
              have h8 : 8 ≤ ∑ x ∈ ctx.w3.erase s, ctx.load x := by
                calc 8 = ∑ _x ∈ ctx.w3.erase s, 4 := by rw [sum_const, card_erase_of_mem hsw3, hw3_card, smul_eq_mul]
                  _ ≤ ∑ x ∈ ctx.w3.erase s, ctx.load x := sum_le_sum fun x hx => hex_le3 x (mem_erase.mp hx).2
              omega
            omega
          -- So load s = 4 (Lval s = 7) and ∑_small ≤ 17!
          -- Hence at least ONE other s' ∈ w3.erase s ALSO has load s' = 4 (else ∑_small ≥ 4 + 4 + 5 + 5 = 18)!
          have hex_other4 : ∃ s' : Fin 6, s' ≠ s ∧ ctx.w s' = 3 ∧ ctx.load s' ≤ 4 := by
            by_contra hall5; push Not at hall5
            have h10 : 10 ≤ ∑ x ∈ ctx.w3.erase s, ctx.load x := by
              calc 10 = ∑ _x ∈ ctx.w3.erase s, 5 := by rw [sum_const, card_erase_of_mem hsw3, hw3_card, smul_eq_mul]
                _ ≤ ∑ x ∈ ctx.w3.erase s, ctx.load x := sum_le_sum fun x hx =>
                    hall5 x (mem_erase.mp hx).1 (mem_filter.mp (mem_erase.mp hx).2).2
            have h18 : 18 ≤ ∑ x ∈ ctx.small, ctx.load x := by
              rw [← add_sum_erase ctx.small ctx.load hc_sm, ← hw3_eq, ← add_sum_erase ctx.w3 ctx.load hsw3]; omega
            omega
          exact ctx.move1_small_E6_n7 opt hn7 hc_sm hssm hcs hLc8 (by dsimp only [Lval]; omega)
            (Or.inr (Or.inr hex_other4)) hvAc hvs_notS hnot.2 (hAc_smLow v hvAc) (by omega)
      -- Step 2b: Bound ∑_{s ∈ w3} smLowCnt s ≤ 6!
      have hsum_w3_smLow_le6 : ∑ s ∈ ctx.w3, ctx.smLowCnt s ≤ 6 := by
        -- Rewrite ∑_{s ∈ w3} smLowCnt s = ∑_{u : Fin 13} (if isSmLow u then (S u ∩ w3).card else 0)!
        have hrew : ∑ s ∈ ctx.w3, ctx.smLowCnt s =
            ∑ u : Fin 13, if (u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1) then (ctx.S u ∩ ctx.w3).card else 0 := by
          calc ∑ s ∈ ctx.w3, ctx.smLowCnt s
              = ∑ s ∈ ctx.w3, ∑ u : Fin 13, if s ∈ ctx.S u ∧ (u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1) then 1 else 0 :=
                sum_congr rfl fun s _ => by rw [smLowCnt, card_filter]
            _ = ∑ u : Fin 13, ∑ s ∈ ctx.w3, if s ∈ ctx.S u ∧ (u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1) then 1 else 0 := sum_comm
            _ = _ := sum_congr rfl fun u _ => by
                by_cases hlow : u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1
                · rw [if_pos hlow]
                  calc ∑ s ∈ ctx.w3, (if s ∈ ctx.S u ∧ (u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1) then 1 else 0)
                      = ∑ s ∈ ctx.w3, if s ∈ ctx.S u then 1 else 0 := sum_congr rfl fun s _ => by simp [hlow]
                    _ = (ctx.S u ∩ ctx.w3).card := by rw [← card_filter]; congr 1; ext s; simp [mem_filter, mem_inter, and_comm]
                · rw [if_neg hlow]; exact sum_eq_zero fun s _ => by simp [hlow]
        rw [hrew]
        -- Pointwise bound: for EVERY u : Fin 13,
        --   (if isSmLow u then (S u ∩ w3).card else 0) + (if u ∈ A c \ bstarNoS0 then 1 else 0)
        --   ≤ (if u ∈ bstarNoS0 then 2 else 0) + (if u ∈ bstarNoS0 ∩ A c then 0 else 0) ...
        -- Wait! Even cleaner direct pointwise inequality on EVERY u : Fin 13:
        --   f u := (if isSmLow u then (S u ∩ w3).card else 0)
        -- Compare f u to: (if u ∈ bstarNoS0 then 2 else 0) - (if u ∈ A c ∩ bstarNoS0 then 1 else 0)
        --               + (S u ∩ big).card + (if u ∈ bother ∧ d3 u ≤ 2 then 1 else 0) + (if u = s0 ∧ d3 s0 ≤ 2 then 1 else 0)
        --               - (if u ∈ A c \ bstarNoS0 then 1 else 0)!!
        -- Check ALL 5 cases of u : Fin 13!
        -- 1. u ∈ A c ∩ bstarNoS0: f u = 1; RHS_pos = 2 + 0 + 0 + 0, LHS_extra = 0, and we add +1 to LHS (Wait: rewrite with NO subtraction!)
        --    f u + (if u ∈ A c then 1 else 0) ≤
        --      (if u ∈ bstarNoS0 then 2 else 0) + (S u ∩ big).card + (if u ∈ bother ∧ d3 u ≤ 2 then 1 else 0) + (if u = s0 ∧ d3 s0 ≤ 2 then 1 else 0)!!
        -- CHECK THAT ONE LINE ON EVERY SINGLE VERTEX u : Fin 13!!
        -- (a) u ∈ A c ∩ bstarNoS0: f u = 1, [u ∈ A c] = 1 -> LHS = 2! RHS ≥ 2 (from bstarNoS0)! HOLDS!!
        -- (b) u ∈ bstarNoS0 \ A c:
        --     - u ∉ bother: need u even, S u ⊆ w3 (size ≤ 3) => need u ≤ 2 => f u ≤ 2, [u ∈ A c] = 0 -> LHS ≤ 2! RHS ≥ 2! HOLDS!!
        --     - u ∈ bother: need u ≤ 3 (and if need u ≥ 1 then d3 u ≤ 2 => [u ∈ bother ∧ d3 u ≤ 2] = 1!)
        --       So if need u = 0: LHS = 0 ≤ 2! If need u ≥ 1: LHS ≤ 3 ≤ 2 + 1 = RHS! HOLDS!!
        -- (c) u ∈ A c \ bstarNoS0: f u = 0 (since S u ∩ w3 = ∅!), [u ∈ A c] = 1 -> LHS = 1!
        --     - u = s0: need s0 ≥ 1 => d3 s0 ≤ 2 => [u = s0 ∧ d3 s0 ≤ 2] = 1 -> RHS ≥ 1! HOLDS!!
        --     - u ≠ s0: u ∉ bother (since u ∈ A c), so need u even ≥ 2, (S u ∩ small).card = 1 => (S u ∩ big).card ≥ 1 -> RHS ≥ 1! HOLDS!!
        -- (d) u ∉ bstarNoS0 ∪ A c: [u ∈ A c] = 0!
        --     - if ¬ isSmLow u or (S u ∩ w3).card = 0: LHS = 0 ≤ RHS! HOLDS!!
        --     - if isSmLow u and (S u ∩ w3).card ≥ 1: then (S u ∩ small).card = 1, so f u = 1!
        --       - u ∈ bother: need u ≥ 1 => d3 u ≤ 2 => [u ∈ bother ∧ d3 u ≤ 2] = 1 -> RHS ≥ 1! HOLDS!!
        --       - u = s0: need s0 ≥ 1 => d3 s0 ≤ 2 => [u = s0 ∧ d3 s0 ≤ 2] = 1 -> RHS ≥ 1! HOLDS!!
        --       - u ∉ bother ∧ u ≠ s0: need u even ≥ 2, (S u ∩ small).card = 1 => (S u ∩ big).card ≥ 1 -> RHS ≥ 1! HOLDS!!
        -- NOW SUM THAT ONE-LINE INEQUALITY OVER ALL u : Fin 13!!
        --   LHS = (∑_{w3} smLowCnt) + load c = (∑_{w3} smLowCnt) + 4!
        --   RHS = 2 * 3 + (∑_{big} load) + k_bo + [d3 s0 ≤ 2]
        --       = 6 + (19 + [d3 s0 = 3] - ∑_{small} load) + [d3 s0 ≤ 2]
        --       = 6 + 20 - ∑_{small} load ≤ 6 + 20 - 16 = 10!!
        --   SO (∑_{w3} smLowCnt) + 4 ≤ 10 => ∑_{w3} smLowCnt ≤ 6!!
        have hpt : ∀ u : Fin 13,
            (if (u ∈ ctx.bstarNoS0 ∨ (ctx.S u ∩ ctx.small).card ≤ 1) then (ctx.S u ∩ ctx.w3).card else 0) +
              (if u ∈ ctx.A c then 1 else 0) ≤
            (if u ∈ ctx.bstarNoS0 then 2 else 0) + (ctx.S u ∩ ctx.big).card +
              (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) +
              (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) := fun u => by
          by_cases hub0 : u ∈ ctx.bstarNoS0
          · rw [if_pos (Or.inl hub0), if_pos hub0]
            by_cases huAc : u ∈ ctx.A c
            · rw [if_pos huAc, hAc_b0_w3 u huAc hub0]; omega
            · rw [if_neg huAc]
              have hSu_sub : ctx.S u ⊆ ctx.small := fun x hx =>
                (ctx.hsmall_or_big x).resolve_right (fun hbg =>
                  disjoint_left.mp (opt.hS_disj u) hx (((ctx.hbig_sub_forbid_n7 hn7).1 u hub0 (ctx.hneed_pos_of_mem_S_optN7 opt hx)).2 hbg))
              have hSu_w3 : (ctx.S u ∩ ctx.w3).card = ctx.need u := by
                have heq : ctx.S u ∩ ctx.w3 = ctx.S u := by
                  ext x; simp only [mem_inter, hw3_eq, mem_erase]
                  exact ⟨fun h => h.1, fun hx => ⟨hx, fun e => huAc (mem_filter.mpr ⟨mem_univ _, e ▸ hx⟩), hSu_sub hx⟩⟩
                rw [heq, opt.hS_card u]
              have hle3 : (ctx.S u ∩ ctx.w3).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hw3_card)
              by_cases hubo : u ∈ ctx.bother
              · by_cases hnd0 : ctx.need u = 0
                · omega
                · have hd2 : ctx.d3 u ≤ 2 := ctx.hd3_le2_of_need_pos (by omega)
                  rw [if_pos ⟨hubo, hd2⟩]; omega
              · have heven := (ctx.hneed_parity_not_bother hubo).2 (mem_erase.mp hub0).1; omega
          · rw [if_neg hub0]
            by_cases huAc : u ∈ ctx.A c
            · rw [if_pos huAc]
              have h0 := hAc_nb0_w3 u huAc hub0
              have hsm1 : (ctx.S u ∩ ctx.small).card ≤ 1 := (hAc_smLow u huAc).resolve_left hub0
              rw [if_pos (Or.inr hsm1), h0]
              have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_filter.mp huAc).2
              by_cases hus0 : u = ctx.s0
              · subst hus0; rw [if_pos (show ctx.s0 = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 from ⟨rfl, ctx.hd3_le2_of_need_pos hnd_pos⟩)]; omega
              · have heven := (ctx.hneed_parity_not_bother (hAc_not_bo u huAc)).2 hus0
                have hsp : (ctx.S u ∩ ctx.small).card + (ctx.S u ∩ ctx.big).card = ctx.need u := by
                  rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
                  have heq : (ctx.S u ∩ ctx.small) ∪ (ctx.S u ∩ ctx.big) = ctx.S u := by
                    ext x; simp only [mem_union, mem_inter]; exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
                      fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
                  rw [heq, opt.hS_card u]
                omega
            · rw [if_neg huAc]
              by_cases hsm1 : (ctx.S u ∩ ctx.small).card ≤ 1
              · rw [if_pos (Or.inr hsm1)]
                by_cases hw3_0 : (ctx.S u ∩ ctx.w3).card = 0
                · rw [hw3_0]; omega
                · have hw3_1 : (ctx.S u ∩ ctx.w3).card = 1 := by
                    have hsub : ctx.S u ∩ ctx.w3 ⊆ ctx.S u ∩ ctx.small := fun x hx =>
                      mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_erase.mp (hw3_eq ▸ (mem_inter.mp hx).2)).2⟩
                    have hle := card_le_card hsub; omega
                  obtain ⟨s, hs⟩ := card_pos.mp (by omega : 0 < (ctx.S u ∩ ctx.w3).card)
                  have hnd_pos := ctx.hneed_pos_of_mem_S_optN7 opt (mem_inter.mp hs).1
                  rw [hw3_1]
                  by_cases hubo : u ∈ ctx.bother
                  · rw [if_pos ⟨hubo, ctx.hd3_le2_of_need_pos hnd_pos⟩]; omega
                  · by_cases hus0 : u = ctx.s0
                    · subst hus0; rw [if_pos (show ctx.s0 = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 from ⟨rfl, ctx.hd3_le2_of_need_pos hnd_pos⟩)]; omega
                    · have heven := (ctx.hneed_parity_not_bother hubo).2 hus0
                      have hsp : (ctx.S u ∩ ctx.small).card + (ctx.S u ∩ ctx.big).card = ctx.need u := by
                        rw [← card_union_of_disjoint (ctx.hdisj_sm_big.mono inter_subset_right inter_subset_right)]
                        have heq : (ctx.S u ∩ ctx.small) ∪ (ctx.S u ∩ ctx.big) = ctx.S u := by
                          ext x; simp only [mem_union, mem_inter]; exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
                            fun hx => (ctx.hsmall_or_big x).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
                        rw [heq, opt.hS_card u]
                      omega
              · rw [if_neg (by tauto)]; omega
        have hsum_pt := sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (Fin 13))) => hpt u
        simp only [sum_add_distrib] at hsum_pt
        have hAc_sum : ∑ u : Fin 13, (if u ∈ ctx.A c then 1 else 0) = 4 := by
          rw [← card_filter]; change (Finset.univ.filter fun u => u ∈ ctx.A c).card = 4
          have heq : Finset.univ.filter (fun u : Fin 13 => u ∈ ctx.A c) = ctx.A c := by ext u; simp
          rw [heq]; exact hlc4
        have hb0_sum : ∑ u : Fin 13, (if u ∈ ctx.bstarNoS0 then 2 else 0) = 6 := by
          rw [sum_ite, sum_const, sum_const_zero, add_zero, smul_eq_mul]
          have heq : Finset.univ.filter (fun u : Fin 13 => u ∈ ctx.bstarNoS0) = ctx.bstarNoS0 := by ext u; simp
          rw [heq, bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
        have hbig_sum : ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card = ∑ b ∈ ctx.big, ctx.load b := by
          calc ∑ u : Fin 13, (ctx.S u ∩ ctx.big).card
              = ∑ u : Fin 13, ∑ b ∈ ctx.big, if b ∈ ctx.S u then 1 else 0 :=
                sum_congr rfl fun u _ => by rw [← card_filter]; congr 1; ext b; simp [mem_filter, mem_inter, and_comm]
            _ = ∑ b ∈ ctx.big, ∑ u : Fin 13, if b ∈ ctx.S u then 1 else 0 := sum_comm
            _ = ∑ b ∈ ctx.big, ctx.load b := sum_congr rfl fun b _ => by rw [load, card_filter]
        have hkbo_sum : ∑ u : Fin 13, (if u ∈ ctx.bother ∧ ctx.d3 u ≤ 2 then 1 else 0) = ctx.k_bo := by
          rw [← card_filter]; dsimp only [k_bo]; congr 1; ext u; simp [mem_filter]
        have hs0_sum : ∑ u : Fin 13, (if u = ctx.s0 ∧ ctx.d3 ctx.s0 ≤ 2 then 1 else 0) =
            if ctx.d3 ctx.s0 ≤ 2 then 1 else 0 := by
          by_cases h2 : ctx.d3 ctx.s0 ≤ 2
          · rw [if_pos h2]; simp [h2]
          · rw [if_neg h2]; simp [h2]
        rw [hAc_sum, hb0_sum, hbig_sum, hkbo_sum, hs0_sum] at hsum_pt
        have hd3_cases : (if ctx.d3 ctx.s0 = 3 then 1 else 0) + (if ctx.d3 ctx.s0 ≤ 2 then 1 else 0) = 1 := by
          have := ctx.hdeg ctx.s0; change ctx.d3 ctx.s0 ≤ 3 at this; split_ifs <;> omega
        omega
      -- Step 2c: T_lo = w3.filter (smLowCnt ≤ 2): |T_lo| = 0 => 9 ≤ 6; |T_lo| = 1 => smLowCnt s0 = 0 => 4 ≤ 3; |T_lo| ≥ 2 => hno_two_cover!
      let T_lo := ctx.w3.filter fun s => ctx.smLowCnt s ≤ 2
      by_cases hT0 : T_lo.card = 0
      · have hge3 : ∀ s ∈ ctx.w3, 3 ≤ ctx.smLowCnt s := fun s hs => by
          by_contra hlt; have : 1 ≤ T_lo.card := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, by omega⟩⟩; omega
        have h9 : 9 ≤ ∑ s ∈ ctx.w3, ctx.smLowCnt s := by
          calc 9 = ∑ _s ∈ ctx.w3, 3 := by rw [sum_const, hw3_card, smul_eq_mul]
            _ ≤ ∑ s ∈ ctx.w3, ctx.smLowCnt s := sum_le_sum hge3
        omega
      by_cases hT1 : T_lo.card = 1
      · obtain ⟨s0, hs0T⟩ := card_pos.mp (by omega : 0 < T_lo.card)
        have hs0_w3 := (mem_filter.mp hs0T).1; have hs0_lo2 := (mem_filter.mp hs0T).2
        have hother3 : ∀ s ∈ ctx.w3.erase s0, 3 ≤ ctx.smLowCnt s := fun s hs => by
          by_contra hlt
          have hsub2 : ({s, s0} : Finset (Fin 6)) ⊆ T_lo :=
            insert_subset (mem_filter.mpr ⟨(mem_erase.mp hs).2, by omega⟩) (singleton_subset_iff.mpr hs0T)
          have hc := card_le_card hsub2; rw [card_pair (mem_erase.mp hs).1] at hc; omega
        have h6 : 6 ≤ ∑ s ∈ ctx.w3.erase s0, ctx.smLowCnt s := by
          calc 6 = ∑ _s ∈ ctx.w3.erase s0, 3 := by rw [sum_const, card_erase_of_mem hs0_w3, hw3_card, smul_eq_mul]
            _ ≤ ∑ s ∈ ctx.w3.erase s0, ctx.smLowCnt s := sum_le_sum hother3
        have hs0_zero : ctx.smLowCnt s0 = 0 := by
          rw [← add_sum_erase ctx.w3 ctx.smLowCnt hs0_w3] at hsum_w3_smLow_le6; omega
        have hcov := hlo_cover s0 hs0_w3 hs0_lo2
        have hsub_U : ctx.A c ⊆ ctx.U s0 := fun v hv => (mem_union.mp (hcov hv)).resolve_left fun hvAs0 => by
          have hpos : 1 ≤ ctx.smLowCnt s0 :=
            card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hvAs0).2, hAc_smLow v hv⟩⟩
          omega
        have hc := card_le_card hsub_U; have hw := (mem_filter.mp hs0_w3).2
        change ctx.load c ≤ ctx.w s0 at hc; omega
      · obtain ⟨sa, hsa, sb, hsb, hsab⟩ := one_lt_card.mp (by omega : 1 < T_lo.card)
        exact hno_two_cover sa (mem_filter.mp hsa).1 sb (mem_filter.mp hsb).1 hsab
          (hlo_cover sa (mem_filter.mp hsa).1 (mem_filter.mp hsa).2)
          (hlo_cover sb (mem_filter.mp hsb).1 (mem_filter.mp hsb).2)


/-- Helper: `c_bo` is the unique `w = 4` color in `W66`, and `w3 = small.erase c_bo`. -/
private lemma hw3_eq_small_erase_w66 (ctx : H4Ctx) (hw66 : ctx.w ctx.c_bo = 4) :
    ctx.w3 = ctx.small.erase ctx.c_bo := by
  ext c; simp only [w3, mem_filter, mem_univ, true_and, mem_erase, hsmall_iff]
  constructor
  · intro hw3; exact ⟨fun h => by rw [h] at hw3; omega, by omega⟩
  · rintro ⟨hne, hle4⟩; rcases ctx.hw_other c hne with h | h <;> change ctx.w c = _ at h <;> omega


/-- Linearity helper: for any `c ∈ w3`, `(U c ∩ bstar).card ≤ 1` and `(U c ∩ bother).card ≤ 1`
    and for distinct `c1, c2 ∈ w3`, `(U c1 ∩ U c2).card ≤ 1`. -/
private lemma hU_w3_inter_bstar_le1 (ctx : H4Ctx) {c : Fin 6} (hwc : ctx.w c = 3) :
    (ctx.U c ∩ ctx.bstar).card ≤ 1 := by
  rw [inter_comm]; exact ctx.hbstar_lin (by rw [hsmall_iff]; omega)


private lemma hU_w3_inter_bother_le1 (ctx : H4Ctx) {c : Fin 6} (hwc : ctx.w c = 3) :
    (ctx.U c ∩ ctx.bother).card ≤ 1 := by
  rw [inter_comm]; exact ctx.hbother_lin hwc


private lemma hU_w3_inter_w3_le1 (ctx : H4Ctx) {c1 c2 : Fin 6} (hw1 : ctx.w c1 = 3) (hw2 : ctx.w c2 = 3) (hne : c1 ≠ c2) :
    (ctx.U c1 ∩ ctx.U c2).card ≤ 1 :=
  ctx.hsmall_lin (by rw [hsmall_iff]; omega) (by rw [hsmall_iff]; omega) hne


/-- For any `w (ord idx) = 3`, the staircase bound `((A (ord idx)).filter (score idx ≤ b)).card ≤ b`
    holds automatically unless `b = 4`, `load (ord idx) = 5`, `idx < 5`, and EVERY `v ∈ A (ord idx)`
    has `score idx v ≤ 4`. -/
private lemma hstair_w3_reduce_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx)
    (idx : Fin 6) (hw3 : ctx.w (ctx.ord idx) = 3) (b : ℕ)
    (hmain : b = 4 → ctx.load (ctx.ord idx) = 5 → idx.1 < 5 →
      (∀ v ∈ ctx.A (ctx.ord idx), ctx.score idx v ≤ 4) → False) :
    ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b).card ≤ b := by
  have hlc5 := ctx.hload_u3_le5_optN7 opt (ctx.ord idx) hw3
  have hsc_ge3 : ∀ v : Fin 13, 3 ≤ ctx.score idx v := fun v => by
    dsimp only [score, base]; rw [hw3]; split_ifs <;> omega
  by_cases hb2 : b ≤ 2
  · have hemp : ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ b) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun v hv => by have := (mem_filter.mp hv).2; have := hsc_ge3 v; omega
    rw [hemp, card_empty]; omega
  by_cases hb3 : b = 3
  · subst hb3
    have hsub : ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ 3) ⊆ ctx.bstarNoS0 := fun v hv => by
      have hle := (mem_filter.mp hv).2; dsimp only [score, base] at hle; rw [hw3] at hle
      by_contra hnb0; rw [if_neg (by intro h; exact hnb0 (mem_erase.mpr ⟨h.2, h.1⟩))] at hle; omega
    have hc := card_le_card hsub; rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4] at hc; exact hc
  by_cases hb5 : 5 ≤ b
  · exact (card_filter_le _ _).trans (by change ctx.load (ctx.ord idx) ≤ b; omega)
  have hb4 : b = 4 := by omega
  subst hb4
  by_cases hlc4 : ctx.load (ctx.ord idx) ≤ 4
  · exact (card_filter_le _ _).trans hlc4
  have hlc5' : ctx.load (ctx.ord idx) = 5 := by omega
  have hidx5 : idx.1 < 5 := by
    by_contra hge
    have h5 : idx = 5 := Fin.ext (by have := idx.2; omega)
    have := ctx.hload_last_le4_optN7 opt; rw [h5] at hlc5'; omega
  by_contra hgt; push Not at hgt
  have hcard5 : ((ctx.A (ctx.ord idx)).filter fun v : Fin 13 => ctx.score idx v ≤ 4).card = 5 := by
    have hle := (card_filter_le (ctx.A (ctx.ord idx)) fun v : Fin 13 => ctx.score idx v ≤ 4).trans (le_of_eq hlc5')
    omega
  have hall : ∀ v ∈ ctx.A (ctx.ord idx), ctx.score idx v ≤ 4 := fun v hv => by
    have heq : (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 4) = ctx.A (ctx.ord idx) :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change ctx.load (ctx.ord idx) ≤ _; omega)
    have hv' : v ∈ (ctx.A (ctx.ord idx)).filter (fun v : Fin 13 => ctx.score idx v ≤ 4) := heq.symm ▸ hv
    exact (mem_filter.mp hv').2
  exact hmain rfl hlc5' hidx5 hall


/-- Consequence of `∀ v ∈ A (ord idx), score idx v ≤ 4` for `w (ord idx) = 3`:
    - for every `j > idx`, `A (ord idx) ∩ A (ord j) ⊆ bstarNoS0`;
    - for distinct `j1, j2 > idx`, `A (ord idx) ∩ A (ord j1) ∩ A (ord j2) = ∅`. -/
private lemma hscore4_w3_props (ctx : H4Ctx) (idx : Fin 6) (hw3 : ctx.w (ctx.ord idx) = 3)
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


/-- Case 1 (both `W76` and `W66`): `w (ord idx) = 3`, `load (ord idx) = 5`, `idx < 4`, `load (ord 5) ≤ 3`
    is impossible under `H4OptN7`. -/
private lemma hstair_w3_case1_lt4_le3_n7 (ctx : H4Ctx) (opt : H4OptN7 ctx) (hn7 : ctx.n3 = 7)
    (idx : Fin 6) (hw3 : ctx.w (ctx.ord idx) = 3) (hlc5 : ctx.load (ctx.ord idx) = 5)
    (hidx4 : idx.1 < 4) (hl5_le3 : ctx.load (ctx.ord 5) ≤ 3)
    (hall : ∀ v ∈ ctx.A (ctx.ord idx), ctx.score idx v ≤ 4) : False := by
  set c := ctx.ord idx; set s4 := ctx.ord 4; set s5 := ctx.ord 5
  have hlt4 : idx < 4 := Fin.mk_lt_mk.mpr hidx4
  have hlt5 : idx < 5 := Fin.mk_lt_mk.mpr (show idx.1 < 5 by omega)
  have hprops := ctx.hscore4_w3_props idx hw3 hall
  have hcs4 : ctx.A c ∩ ctx.A s4 ⊆ ctx.bstarNoS0 := hprops.1 4 hlt4
  have hcs5 : ctx.A c ∩ ctx.A s5 ⊆ ctx.bstarNoS0 := hprops.1 5 hlt5
  have hdj : Disjoint (ctx.A c ∩ ctx.A s4) (ctx.A s5) := hprops.2 4 5 hlt4 hlt5 (by decide)
  have hw5 : ctx.w s5 = 3 := ctx.hw_ord5_eq3
  have hw4 : ctx.w s4 = 3 := by
    have h1 := ctx.hord_w_anti (show idx ≤ 4 from le_of_lt hlt4)
    have h2 := ctx.hord_w_anti (show (4 : Fin 6) ≤ 5 by decide)
    change ctx.w s4 ≤ ctx.w c at h1; change ctx.w s5 ≤ ctx.w s4 at h2; omega
  have hs5_sm : s5 ∈ ctx.small := by rw [hsmall_iff]; omega
  have hs4_sm : s4 ∈ ctx.small := by rw [hsmall_iff]; omega
  obtain ⟨R, hcR, hR_L, hR_cut⟩ := opt.hcut_E1 c
  have hLc8 : ctx.Lval c = 8 := by dsimp only [Lval]; omega
  have hs5_notR : s5 ∉ R := fun h => by have := hR_L s5 h; dsimp only [Lval] at this; omega
  have hsub_W : ∀ x ∈ R, ctx.A x ⊆ ctx.A s5 ∪ ctx.U s5 := fun x hxR v hv => by
    rcases ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hxR hs5_notR hs5_sm v (mem_filter.mp hv).2 with hS | hU
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hS⟩)
    · exact mem_union_right _ hU
  have hW_le6 : (ctx.A s5 ∪ ctx.U s5).card ≤ 6 := by
    have h1 := card_union_le (ctx.A s5) (ctx.U s5); change _ ≤ ctx.load s5 + ctx.w s5 at h1; omega
  have hcs5_ge2 : 2 ≤ (ctx.A c ∩ ctx.A s5).card := by
    have h1 : ctx.A c \ ctx.A s5 ⊆ ctx.U s5 := fun v hv =>
      (mem_union.mp (hsub_W c hcR (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
    have h2 := card_le_card h1; change _ ≤ ctx.w s5 at h2
    have h3 := card_sdiff_add_card_inter (ctx.A c) (ctx.A s5); change _ + _ = ctx.load c at h3; omega
  have hb0_3 : ctx.bstarNoS0.card = 3 := by rw [bstarNoS0, card_erase_of_mem ctx.hs0_mem, ctx.hbstar4]
  by_cases hs4R : s4 ∈ R
  · have hls4_ge4 : 4 ≤ ctx.load s4 := by have := hR_L s4 hs4R; dsimp only [Lval] at this; omega
    have hcs4_ge3 : 3 ≤ (ctx.A c ∩ ctx.A s4).card := by
      have h1 := card_union_add_card_inter (ctx.A c) (ctx.A s4)
      have h2 := (card_le_card (union_subset (hsub_W c hcR) (hsub_W s4 hs4R))).trans hW_le6
      change _ + _ = ctx.load c + ctx.load s4 at h1; omega
    have hdj' : Disjoint (ctx.A c ∩ ctx.A s4) (ctx.A c ∩ ctx.A s5) := hdj.mono_right inter_subset_right
    have hsub := card_le_card (union_subset hcs4 hcs5)
    rw [card_union_of_disjoint hdj', hb0_3] at hsub; omega
  · have hcs4_ge2 : 2 ≤ (ctx.A c ∩ ctx.A s4).card := by
      have h1 : ctx.A c \ ctx.A s4 ⊆ ctx.U s4 := fun v hv =>
        (ctx.hcut_small opt.hS_forced opt.hS_disj R hR_cut hcR hs4R hs4_sm v (mem_filter.mp (mem_sdiff.mp hv).1).2).resolve_left
          (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
      have h2 := card_le_card h1; change _ ≤ ctx.w s4 at h2
      have h3 := card_sdiff_add_card_inter (ctx.A c) (ctx.A s4); change _ + _ = ctx.load c at h3; omega
    have hdj' : Disjoint (ctx.A c ∩ ctx.A s4) (ctx.A c ∩ ctx.A s5) := hdj.mono_right inter_subset_right
    have hsub := card_le_card (union_subset hcs4 hcs5)
    rw [card_union_of_disjoint hdj', hb0_3] at hsub; omega


/-- In `W66` (`n3 = 7`, `w c_bo = 4`): `ord 0, ord 1` are the two `w = 6` big colors,
    `ord 2 = c_bo` (`w = 4`), and `ord 3, ord 4, ord 5` are the three `w = 3` colors. -/
private lemma hw66_ord_profile (ctx : H4Ctx) (hn7 : ctx.n3 = 7) (hw66 : ctx.w ctx.c_bo = 4) :
    ctx.w (ctx.ord 0) = 6 ∧ ctx.w (ctx.ord 1) = 6 ∧ ctx.ord 2 = ctx.c_bo ∧
    ctx.w (ctx.ord 2) = 4 ∧ (∀ j : Fin 6, 3 ≤ j.1 → ctx.w (ctx.ord j) = 3) ∧
    ctx.big = {ctx.ord 0, ctx.ord 1} ∧
    ctx.w3 = {ctx.ord 3, ctx.ord 4, ctx.ord 5} ∧
    ctx.small = {ctx.c_bo, ctx.ord 3, ctx.ord 4, ctx.ord 5} := by
  have hbg2 : ctx.big.card = 2 := by have := ctx.hbig_card; rw [hn7] at this; exact this
  have hsm4 : ctx.small.card = 4 := by have := ctx.hsmall_card; rw [hn7] at this; exact this
  have hle6 : ∀ c : Fin 6, ctx.w c ≤ 6 := fun c => by
    by_cases hc : c = ctx.c_bo
    · rw [hc]; omega
    · rcases ctx.hw_other c hc with h | h <;> change ctx.w c = _ at h <;> omega
  have hord_bg : ∀ j : Fin 6, j.1 < 2 → ctx.ord j ∈ ctx.big := fun j hj => by
    by_contra hnot
    have hsm_j : ctx.ord j ∈ ctx.small := (ctx.hsmall_or_big _).resolve_right hnot
    have hsub : ctx.big ⊆ ({ctx.ord 0} : Finset (Fin 6)) := fun b hb => by
      have hlt := ctx.hord_big_lt_small (by rw [ctx.ord.apply_symm_apply]; exact hb) hsm_j
      have h0 : ctx.ord.symm b = 0 := Fin.ext (by have := hlt; omega)
      rw [mem_singleton, ← ctx.ord.apply_symm_apply b, h0]
    have hc := (card_le_card hsub).trans (by simp : ({ctx.ord 0} : Finset (Fin 6)).card ≤ 1)
    omega
  have hbg_eq : ctx.big = {ctx.ord 0, ctx.ord 1} := by
    have hsub : ({ctx.ord 0, ctx.ord 1} : Finset (Fin 6)) ⊆ ctx.big :=
      insert_subset (hord_bg 0 (by decide)) (singleton_subset_iff.mpr (hord_bg 1 (by decide)))
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair (ctx.ord.injective.ne (by decide)), hbg2])).symm
  have hw0 : ctx.w (ctx.ord 0) = 6 := by
    have hge : 6 ≤ ctx.w (ctx.ord 0) := (hbig_iff ctx _).mp (hord_bg 0 (by decide))
    have hle := hle6 (ctx.ord 0); omega
  have hw1 : ctx.w (ctx.ord 1) = 6 := by
    have hge : 6 ≤ ctx.w (ctx.ord 1) := (hbig_iff ctx _).mp (hord_bg 1 (by decide))
    have hle := hle6 (ctx.ord 1); omega
  have hcbo_sm : ctx.c_bo ∈ ctx.small := by rw [hsmall_iff]; omega
  have hcbo_idx_ge2 : 2 ≤ (ctx.ord.symm ctx.c_bo).1 := by
    by_contra hlt; push Not at hlt
    have hbg := hord_bg (ctx.ord.symm ctx.c_bo) hlt
    rw [ctx.ord.apply_symm_apply] at hbg
    exact disjoint_left.mp ctx.hdisj_sm_big hcbo_sm hbg
  have hw2_ge4 : 4 ≤ ctx.w (ctx.ord 2) := by
    have h := ctx.hord_w_anti (show (2 : Fin 6) ≤ ctx.ord.symm ctx.c_bo from Fin.mk_le_mk.mpr hcbo_idx_ge2)
    rw [ctx.ord.apply_symm_apply, hw66] at h; exact h
  have hord2_eq : ctx.ord 2 = ctx.c_bo := by
    by_contra hne
    rcases ctx.hw_other (ctx.ord 2) hne with h3 | h6
    · change ctx.w (ctx.ord 2) = 3 at h3; omega
    · have h2bg : ctx.ord 2 ∈ ctx.big := by rw [hbig_iff]; change 6 ≤ (ctx.U (ctx.ord 2)).card; omega
      rw [hbg_eq] at h2bg; simp only [mem_insert, mem_singleton] at h2bg
      rcases h2bg with h | h <;> exact absurd (ctx.ord.injective h) (by decide)
  have hw2 : ctx.w (ctx.ord 2) = 4 := hord2_eq ▸ hw66
  have hwj3 : ∀ j : Fin 6, 3 ≤ j.1 → ctx.w (ctx.ord j) = 3 := fun j hj => by
    have hnej : ctx.ord j ≠ ctx.c_bo := by
      rw [← hord2_eq]; exact ctx.ord.injective.ne (by intro h; have := congrArg Fin.val h; omega)
    have hnotbg : ctx.ord j ∉ ctx.big := by
      rw [hbg_eq]; simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ctx.ord.injective.ne (by intro h; have := congrArg Fin.val h; omega),
        ctx.ord.injective.ne (by intro h; have := congrArg Fin.val h; omega)⟩
    rw [hbig_iff] at hnotbg
    rcases ctx.hw_other (ctx.ord j) hnej with h | h <;> change ctx.w (ctx.ord j) = _ at h <;> omega
  have hsm_eq : ctx.small = {ctx.c_bo, ctx.ord 3, ctx.ord 4, ctx.ord 5} := by
    have hsub : ({ctx.c_bo, ctx.ord 3, ctx.ord 4, ctx.ord 5} : Finset (Fin 6)) ⊆ ctx.small := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hcbo_sm
      · rw [hsmall_iff]; have := hwj3 3 (by decide); omega
      · rw [hsmall_iff]; have := hwj3 4 (by decide); omega
      · rw [hsmall_iff]; have := hwj3 5 (by decide); omega
    have hc4 : ({ctx.c_bo, ctx.ord 3, ctx.ord 4, ctx.ord 5} : Finset (Fin 6)).card = 4 := by
      rw [← hord2_eq, card_insert_of_notMem (by simp [ctx.ord.injective.eq_iff]),
          card_insert_of_notMem (by simp [ctx.ord.injective.eq_iff]),
          card_pair (ctx.ord.injective.ne (by decide))]
    exact (eq_of_subset_of_card_le hsub (by rw [hc4, hsm4])).symm
  have hw3_eq : ctx.w3 = {ctx.ord 3, ctx.ord 4, ctx.ord 5} := by
    rw [ctx.hw3_eq_small_erase_w66 hw66, hsm_eq]
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    have h3ne : ctx.ord 3 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
    have h4ne : ctx.ord 4 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
    have h5ne : ctx.ord 5 ≠ ctx.c_bo := by rw [← hord2_eq]; exact ctx.ord.injective.ne (by decide)
    constructor
    · rintro ⟨hne, rfl | h⟩; exact absurd rfl hne; exact h
    · rintro (rfl | rfl | rfl) <;> simp [h3ne, h4ne, h5ne]
  exact ⟨hw0, hw1, hord2_eq, hw2, hwj3, hbg_eq, hw3_eq, hsm_eq⟩



private lemma hU_w6_inter_bother_le2 (ctx : H4Ctx) (hn7 : ctx.n3 = 7) {b : Fin 6} (hwb : ctx.w b = 6) :
    (ctx.U b ∩ ctx.bother).card ≤ 2 := by
  have hne : ∀ (X : ↑ctx.L3), X.1.card = 3 → (X.1 ∩ ctx.bother).card ≤ 1 := fun X hX3 =>
    ctx.hlin X.1 (mem_filter.mp (by rw [← ctx.hL3_def]; exact X.2)).1 ctx.bother ctx.hbotherL
      (fun h => by rw [h, ctx.hbother4] at hX3; omega)
  obtain ⟨A1, A2, _, _, _, hA1_3, hA2_3, hUeq⟩ := ctx.hU_w6_fiber_card2 hwb
  rw [hUeq, union_inter_distrib_right]
  exact (card_union_le _ _).trans (by have := hne A1 hA1_3; have := hne A2 hA2_3; omega)

end

end H4Ctx

end E19H42TwoFoursW66R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (b : Finset (Fin 13)) (U : Fin 6 → Finset (Fin 13)) (s0 : Fin 13) (S : Fin 13 → Finset (Fin 6)),
  let o := U 2; let w c := #(U c); let b0 := b.erase s0
  let ld (T : Fin 13 → Finset (Fin 6)) c := #(univ.filter fun v => c ∈ T v)
  let u v := univ.filter fun c => v ∈ U c; let d3 v := #(u v) + if v ∈ b then 1 else 0
  let d2 v := 12 - 2 * d3 v - (if v ∈ b then 1 else 0) - if v ∈ o then 1 else 0
  let nd v := d2 v - if v ∈ b0 then 5 else 6
  let sm : Finset (Fin 6) := {2, 3, 4, 5}; let w3 : Finset (Fin 6) := {3, 4, 5}; let bg : Finset (Fin 6) := {0, 1}
  let fb v := if nd v = 0 then univ else if v ∈ b0 ∧ nd v ≤ #(sm \ u v) then u v ∪ bg else u v
  let ok T := (∀ v, #(T v) = nd v) ∧ ∀ v, Disjoint (T v) (fb v)
  let vc T := ok T ∧ (∀ c, ld T c + w c ≤ if c ∈ bg then 9 else 8) ∧ ∃ c ∈ w3, ld T c ≤ 4
  let E1 T := ∑ c : Fin 6, (ld T c + w c) ^ 2; let Ew T := ∑ c ∈ w3, ld T c
  let lw T K := ∑ c ∈ K, #(univ.filter fun v => c ∈ T v ∧ (v ∈ b0 ∨ #(T v ∩ K) ≤ 1)) ^ 2
  let E8 T := ∑ i ∈ w3, ∑ j ∈ w3.erase i, #(univ.filter fun v => i ∈ T v ∧ j ∈ T v ∧ v ∉ b0) ^ 2
  let P T := vc T ∧ E1 T = E1 S ∧ (∀ v, T v ∩ bg = S v ∩ bg) ∧ ∀ v, #(T v ∩ sm) = #(S v ∩ sm)
  let Q T := P T ∧ lw T sm = lw S sm
  b.card = 4 → #o = 4 → (∀ i ∈ sm, #(b ∩ U i) ≤ 1) → s0 ∈ b → (∀ v, d3 v ≤ 3) → (∀ v ∈ b, d2 v - 5 ≤ d2 s0 - 5) →
  w 0 = 6 → w 1 = 6 → w 3 = 3 → w 4 = 3 → w 5 = 3 →
  (∀ i ∈ sm, ∀ j ∈ sm, i ≠ j → #(U i ∩ U j) ≤ 1) → (∀ i ∈ sm, ∀ j ∈ bg, #(U i ∩ U j) ≤ 2) →
  (∑ c : Fin 6, ld S c) + #(o.filter fun v => d3 v ≤ 2) = 19 + (if d3 s0 = 3 then 1 else 0) →
  ld S 1 ≤ ld S 0 → ld S 4 ≤ ld S 3 → ld S 5 ≤ ld S 4 → vc S →
  (∀ T, ok T → E1 S ≤ E1 T) → (∀ T, P T → lw S sm ≤ lw T sm) → (∀ T, Q T → Ew S ≤ Ew T) →
  (∀ T, Q T → Ew T = Ew S → lw S w3 ≤ lw T w3) → (∀ T, Q T → Ew T = Ew S → lw T w3 = lw S w3 → E8 S ≤ E8 T) →
  ld S 3 = 5 → ld S 5 = 4 → (∀ v, (3 : Fin 6) ∈ S v → (if v ∈ b0 then 3 else 4) + #(univ.filter fun j : Fin 6 => 3 < j ∧ j ∈ S v) ≤ 4) → False

def H2 : Prop :=
  ∀ (b : Finset (Fin 13)) (U : Fin 6 → Finset (Fin 13)) (s0 : Fin 13) (S : Fin 13 → Finset (Fin 6)),
  let o := U 2; let w c := #(U c); let b0 := b.erase s0
  let ld (T : Fin 13 → Finset (Fin 6)) c := #(univ.filter fun v => c ∈ T v)
  let u v := univ.filter fun c => v ∈ U c; let d3 v := #(u v) + if v ∈ b then 1 else 0
  let d2 v := 12 - 2 * d3 v - (if v ∈ b then 1 else 0) - if v ∈ o then 1 else 0
  let nd v := d2 v - if v ∈ b0 then 5 else 6
  let sm : Finset (Fin 6) := {2, 3, 4, 5}; let w3 : Finset (Fin 6) := {3, 4, 5}; let bg : Finset (Fin 6) := {0, 1}
  let fb v := if nd v = 0 then univ else if v ∈ b0 ∧ nd v ≤ #(sm \ u v) then u v ∪ bg else u v
  let ok T := (∀ v, #(T v) = nd v) ∧ ∀ v, Disjoint (T v) (fb v)
  let vc T := ok T ∧ (∀ c, ld T c + w c ≤ if c ∈ bg then 9 else 8) ∧ ∃ c ∈ w3, ld T c ≤ 4
  let E1 T := ∑ c : Fin 6, (ld T c + w c) ^ 2; let Ew T := ∑ c ∈ w3, ld T c
  let lw T K := ∑ c ∈ K, #(univ.filter fun v => c ∈ T v ∧ (v ∈ b0 ∨ #(T v ∩ K) ≤ 1)) ^ 2
  let E8 T := ∑ i ∈ w3, ∑ j ∈ w3.erase i, #(univ.filter fun v => i ∈ T v ∧ j ∈ T v ∧ v ∉ b0) ^ 2
  let P T := vc T ∧ E1 T = E1 S ∧ (∀ v, T v ∩ bg = S v ∩ bg) ∧ ∀ v, #(T v ∩ sm) = #(S v ∩ sm)
  let Q T := P T ∧ lw T sm = lw S sm
  b.card = 4 → #o = 4 → (∀ i ∈ sm, #(b ∩ U i) ≤ 1) → s0 ∈ b → (∀ v, d3 v ≤ 3) → (∀ v ∈ b, d2 v - 5 ≤ d2 s0 - 5) →
  w 0 = 6 → w 1 = 6 → w 3 = 3 → w 4 = 3 → w 5 = 3 →
  (∀ i ∈ sm, ∀ j ∈ sm, i ≠ j → #(U i ∩ U j) ≤ 1) → (∀ i ∈ sm, ∀ j ∈ bg, #(U i ∩ U j) ≤ 2) →
  (∑ c : Fin 6, ld S c) + #(o.filter fun v => d3 v ≤ 2) = 19 + (if d3 s0 = 3 then 1 else 0) →
  ld S 1 ≤ ld S 0 → ld S 4 ≤ ld S 3 → ld S 5 ≤ ld S 4 → vc S →
  (∀ T, ok T → E1 S ≤ E1 T) → (∀ T, P T → lw S sm ≤ lw T sm) → (∀ T, Q T → Ew S ≤ Ew T) →
  (∀ T, Q T → Ew T = Ew S → lw S w3 ≤ lw T w3) → (∀ T, Q T → Ew T = Ew S → lw T w3 = lw S w3 → E8 S ≤ E8 T) →
  ld S 3 = 5 → ld S 4 = 5 → ld S 5 ≤ 4 → (∀ v, (3 : Fin 6) ∈ S v → (5 : Fin 6) ∈ S v → v ∈ b0) → (∀ v, (4 : Fin 6) ∈ S v → (5 : Fin 6) ∈ S v → v ∈ b0) → False

section

set_option maxHeartbeats 800000 in
private lemma w66_call_sorted (ctx : E19H42TwoFoursW66R1.H4Ctx) (opt : ctx.H4OptN7)
    (hn7 : ctx.n3 = 7) (hw66 : ctx.w ctx.c_bo = 4) (h1 : H1) (h2 : H2)
    (hcase : (ctx.load (ctx.ord 3) = 5 ∧ ctx.load (ctx.ord 5) = 4 ∧
        ∀ v ∈ ctx.A (ctx.ord 3), ctx.score 3 v ≤ 4) ∨
      (ctx.load (ctx.ord 3) = 5 ∧ ctx.load (ctx.ord 4) = 5 ∧ ctx.load (ctx.ord 5) ≤ 4 ∧
        ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0 ∧
        ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)) : False := by
  obtain ⟨hw0, hw1, hord2, hw2, hwj3, hbg_eq, hw3_eq, hsm_eq⟩ := ctx.hw66_ord_profile hn7 hw66
  let U' : Fin 6 → Finset (Fin 13) := fun j => ctx.U (ctx.ord j)
  let S' : Fin 13 → Finset (Fin 6) := fun v => (ctx.S v).image ctx.ord.symm
  have hmemS' : ∀ v j, j ∈ S' v ↔ ctx.ord j ∈ ctx.S v := fun v j => by
    simp only [S', mem_image]; constructor
    · rintro ⟨c, hc, rfl⟩; simpa using hc
    · intro h; exact ⟨ctx.ord j, h, ctx.ord.symm_apply_apply j⟩
  have hld_eq : ∀ (T : Fin 13 → Finset (Fin 6)) j,
      (univ.filter fun v => j ∈ T v).card = (univ.filter fun v => ctx.ord j ∈ (T v).image ctx.ord).card := fun T j => by
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, he⟩ => ctx.ord.injective he ▸ hk⟩
  have hldS' : ∀ j, (univ.filter fun v => j ∈ S' v).card = ctx.load (ctx.ord j) := fun j => by
    dsimp only [E19H42TwoFoursW66R1.H4Ctx.load]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and, hmemS']
  have ho_eq : U' 2 = ctx.bother := by dsimp only [U']; rw [hord2, ctx.hbo_eq_U hw66]
  have hd3_eq : ∀ v : Fin 13, (univ.filter fun c : Fin 6 => v ∈ U' c).card + (if v ∈ ctx.bstar then 1 else 0) = ctx.d3 v := fun v => by
    have h1' : (univ.filter fun c : Fin 6 => v ∈ U' c).card = ctx.uCnt v := by
      dsimp only [E19H42TwoFoursW66R1.H4Ctx.uCnt, U']
      exact Finset.card_bij (fun j _ => ctx.ord j) (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => ctx.ord.injective h)
        (fun c hc => ⟨ctx.ord.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hc).2⟩, ctx.ord.apply_symm_apply c⟩)
    rw [h1', ctx.hd3_eq_uCnt v]; omega
  have hd2_eq : ∀ v : Fin 13,
      (12 - 2 * ((univ.filter fun c : Fin 6 => v ∈ U' c).card + if v ∈ ctx.bstar then 1 else 0) -
        (if v ∈ ctx.bstar then 1 else 0) - if v ∈ U' 2 then 1 else 0) = ctx.d2 v := fun v => by
    rw [hd3_eq v, ho_eq]; rfl
  have hnd_eq : ∀ v : Fin 13,
      ((12 - 2 * ((univ.filter fun c : Fin 6 => v ∈ U' c).card + if v ∈ ctx.bstar then 1 else 0) -
        (if v ∈ ctx.bstar then 1 else 0) - if v ∈ U' 2 then 1 else 0) -
        if v ∈ ctx.bstar.erase ctx.s0 then 5 else 6) =
      ctx.need v := fun v => by
    rw [hd2_eq v]; dsimp only [E19H42TwoFoursW66R1.H4Ctx.need, E19H42TwoFoursW66R1.H4Ctx.base]
    by_cases hb0 : v ∈ ctx.bstar.erase ctx.s0
    · rw [if_pos hb0, if_pos ⟨(mem_erase.mp hb0).2, (mem_erase.mp hb0).1⟩]
    · rw [if_neg hb0, if_neg (fun h => hb0 (mem_erase.mpr ⟨h.2, h.1⟩))]
  have hsm_img : ({2, 3, 4, 5} : Finset (Fin 6)).image ctx.ord = ctx.small := by
    rw [hsm_eq, ← hord2]; ext x; simp [mem_image]
  have hw3_img : ({3, 4, 5} : Finset (Fin 6)).image ctx.ord = ctx.w3 := by
    rw [hw3_eq]; ext x; simp [mem_image]
  have hbg_img : ({0, 1} : Finset (Fin 6)).image ctx.ord = ctx.big := by
    rw [hbg_eq]; ext x; simp [mem_image]
  have hfb1_eq : ∀ v : Fin 13, (univ.filter fun c : Fin 6 => v ∈ U' c).image ctx.ord = ctx.forbid1 v := fun v => by
    have hw0_ne7 : ctx.w 0 ≠ 7 := by
      have hall_le6 : ∀ h : Fin 6, ctx.w (ctx.ord h) ≤ 6 := fun h => by
        fin_cases h
        · change ctx.w (ctx.ord 0) ≤ 6; omega
        · change ctx.w (ctx.ord 1) ≤ 6; omega
        · change ctx.w (ctx.ord 2) ≤ 6; omega
        · change ctx.w (ctx.ord 3) ≤ 6; have := hwj3 3 (by decide); omega
        · change ctx.w (ctx.ord 4) ≤ 6; have := hwj3 4 (by decide); omega
        · change ctx.w (ctx.ord 5) ≤ 6; have := hwj3 5 (by decide); omega
      have hle := hall_le6 (ctx.ord.symm 0)
      rw [ctx.ord.apply_symm_apply 0] at hle; omega
    dsimp only [E19H42TwoFoursW66R1.H4Ctx.forbid1, E19H42TwoFoursW66R1.H4Ctx.forbid0]
    rw [if_neg (fun h => hw0_ne7 h.2)]
    ext c; simp only [mem_image, mem_filter, mem_univ, true_and, U']
    exact ⟨fun ⟨j, hj, hjc⟩ => hjc ▸ hj, fun hc => ⟨ctx.ord.symm c, by simpa using hc, ctx.ord.apply_symm_apply c⟩⟩
  have hfb_eq : ∀ v : Fin 13,
      (if ctx.need v = 0 then (univ : Finset (Fin 6))
       else if v ∈ ctx.bstar.erase ctx.s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U' c)).card
       then (univ.filter fun c => v ∈ U' c) ∪ {0, 1} else univ.filter fun c => v ∈ U' c).image ctx.ord = ctx.forbid v := fun v => by
    have hsmf_eq : (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U' c)).image ctx.ord = ctx.smFree v := by
      dsimp only [E19H42TwoFoursW66R1.H4Ctx.smFree]; rw [← hsm_img, ← hfb1_eq v]
      ext c; simp only [mem_image, mem_sdiff]; constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨⟨j, hj1, rfl⟩, fun ⟨k, hk, he⟩ => hj2 (ctx.ord.injective he ▸ hk)⟩
      · rintro ⟨⟨j, hj1, rfl⟩, hnot⟩
        exact ⟨j, ⟨hj1, fun hj2 => hnot ⟨j, hj2, rfl⟩⟩, rfl⟩
    have hsmf : (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U' c)).card = (ctx.smFree v).card := by
      rw [← hsmf_eq, card_image_of_injective _ ctx.ord.injective]
    dsimp only [E19H42TwoFoursW66R1.H4Ctx.forbid]
    by_cases h0 : ctx.need v = 0
    · rw [if_pos h0, if_pos h0]; ext c; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨ctx.ord.symm c, ctx.ord.apply_symm_apply c⟩
    · rw [if_neg h0, if_neg h0]
      by_cases h1' : v ∈ ctx.bstarNoS0 ∧ ctx.need v ≤ (ctx.smFree v).card
      · have h1'' : v ∈ ctx.bstar.erase ctx.s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U' c)).card :=
          ⟨h1'.1, hsmf.symm ▸ h1'.2⟩
        rw [if_pos h1'', if_pos h1', image_union, hfb1_eq v, hbg_img]
      · have h1'' : ¬(v ∈ ctx.bstar.erase ctx.s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U' c)).card) :=
          fun h => h1' ⟨h.1, hsmf ▸ h.2⟩
        rw [if_neg h1'', if_neg h1', hfb1_eq v]
  have hforced_empty : ∀ v, ctx.forced v = ∅ := (ctx.hbig_sub_forbid_n7 hn7).2.1
  have hback_ok : ∀ T : Fin 13 → Finset (Fin 6),
      ((∀ v, (T v).card = ctx.need v) ∧
       ∀ v, Disjoint (T v) (if ctx.need v = 0 then univ else if v ∈ ctx.bstar.erase ctx.s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U' c)).card then (univ.filter fun c => v ∈ U' c) ∪ {0, 1} else univ.filter fun c => v ∈ U' c)) →
      (∀ v, ((T v).image ctx.ord).card = ctx.need v) ∧ (∀ v, ctx.forced v ⊆ (T v).image ctx.ord) ∧
      (∀ v, Disjoint ((T v).image ctx.ord) (ctx.forbid v)) := fun T ⟨hTc, hTd⟩ =>
    ⟨fun v => by rw [card_image_of_injective _ ctx.ord.injective, hTc v],
     fun v => by rw [hforced_empty v]; exact empty_subset _,
     fun v => by
       rw [← hfb_eq v]
       refine disjoint_left.mpr fun c hc1 hc2 => ?_
       obtain ⟨i, hi, rfl⟩ := mem_image.mp hc1; obtain ⟨j, hj, he⟩ := mem_image.mp hc2
       exact disjoint_left.mp (hTd v) hi (ctx.ord.injective he ▸ hj)⟩
  have hback_vc : ∀ T : Fin 13 → Finset (Fin 6),
      (((∀ v, (T v).card = ctx.need v) ∧
        ∀ v, Disjoint (T v) (if ctx.need v = 0 then univ else if v ∈ ctx.bstar.erase ctx.s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U' c)).card then (univ.filter fun c => v ∈ U' c) ∪ {0, 1} else univ.filter fun c => v ∈ U' c)) ∧
       (∀ c, (univ.filter fun v => c ∈ T v).card + (U' c).card ≤ if c ∈ ({0, 1} : Finset (Fin 6)) then 9 else 8) ∧
       ∃ c ∈ ({3, 4, 5} : Finset (Fin 6)), (univ.filter fun v => c ∈ T v).card ≤ 4) →
      ctx.ValidCapN7 (fun v => (T v).image ctx.ord) := fun T ⟨hTok, hTcap, c4, hc4, hlc4⟩ => by
    obtain ⟨h1', h2', h3'⟩ := hback_ok T hTok
    refine ⟨h1', h2', h3', fun c => ?_, ⟨ctx.ord c4, ?_, by rw [← hld_eq T c4]; exact hlc4⟩⟩
    · have hc' := hTcap (ctx.ord.symm c); rw [hld_eq T (ctx.ord.symm c), ctx.ord.apply_symm_apply] at hc'
      dsimp only [U'] at hc'; rw [ctx.ord.apply_symm_apply] at hc'
      have hne7 : ctx.w c ≠ 7 := by
        by_cases hbo : c = ctx.c_bo; rw [hbo]; omega
        rcases ctx.hw_other c hbo with h' | h' <;> change ctx.w c = _ at h' <;> omega
      rw [if_neg hne7]
      have hiff : ctx.ord.symm c ∈ ({0, 1} : Finset (Fin 6)) ↔ ctx.w c = 6 := by
        constructor
        · intro hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h
          · rw [← ctx.ord.apply_symm_apply c, h]; exact hw0
          · rw [← ctx.ord.apply_symm_apply c, h]; exact hw1
        · intro h6; have hm : c ∈ ctx.big := by rw [E19H42TwoFoursW66R1.H4Ctx.hbig_iff]; omega
          rw [hbg_eq] at hm; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl; exact Or.inl (ctx.ord.symm_apply_apply 0); exact Or.inr (ctx.ord.symm_apply_apply 1)
      by_cases h6 : ctx.w c = 6
      · rw [if_pos h6]; rw [if_pos (hiff.mpr h6)] at hc'; exact hc'
      · rw [if_neg h6]; rw [if_neg (fun hm => h6 (hiff.mp hm))] at hc'; exact hc'
    · simp only [mem_insert, mem_singleton] at hc4
      rcases hc4 with rfl | rfl | rfl <;> exact hwj3 _ (by decide)
  have hE1_eq : ∀ T : Fin 13 → Finset (Fin 6),
      (∑ c : Fin 6, ((univ.filter fun v => c ∈ T v).card + (U' c).card) ^ 2) =
      ∑ c : Fin 6, ((univ.filter fun v => c ∈ (T v).image ctx.ord).card + ctx.w c) ^ 2 := fun T =>
    Fintype.sum_equiv ctx.ord _ _ fun j => by rw [hld_eq T j]; rfl
  have hEw_eq : ∀ T : Fin 13 → Finset (Fin 6),
      (∑ c ∈ ({3, 4, 5} : Finset (Fin 6)), (univ.filter fun v => c ∈ T v).card) =
      ctx.Ew3val (fun v => (T v).image ctx.ord) := fun T => by
    dsimp only [E19H42TwoFoursW66R1.H4Ctx.Ew3val]
    rw [← hw3_img, sum_image (fun _ _ _ _ h => ctx.ord.injective h)]
    exact sum_congr rfl fun j _ => hld_eq T j
  have himg_inter : ∀ (A B : Finset (Fin 6)), (A ∩ B).image ctx.ord = A.image ctx.ord ∩ B.image ctx.ord := fun A B => by
    ext c; simp only [mem_image, mem_inter]; constructor
    · rintro ⟨j, ⟨h1', h2'⟩, rfl⟩; exact ⟨⟨j, h1', rfl⟩, ⟨j, h2', rfl⟩⟩
    · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, he⟩⟩; exact ⟨i, ⟨hi, ctx.ord.injective he ▸ hj⟩, rfl⟩
  have hsm_inter_card : ∀ (T : Fin 13 → Finset (Fin 6)) v,
      ((T v).image ctx.ord ∩ ctx.small).card = (T v ∩ {2, 3, 4, 5}).card := fun T v => by
    rw [← hsm_img, ← himg_inter, card_image_of_injective _ ctx.ord.injective]
  have hw3_inter_card : ∀ (T : Fin 13 → Finset (Fin 6)) v,
      ((T v).image ctx.ord ∩ ctx.w3).card = (T v ∩ {3, 4, 5}).card := fun T v => by
    rw [← hw3_img, ← himg_inter, card_image_of_injective _ ctx.ord.injective]
  have hE6_eq : ∀ T : Fin 13 → Finset (Fin 6),
      (∑ c ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        (univ.filter fun v => c ∈ T v ∧ (v ∈ ctx.bstar.erase ctx.s0 ∨ (T v ∩ {2, 3, 4, 5}).card ≤ 1)).card ^ 2) =
      ∑ c ∈ ctx.small,
        (univ.filter fun v => c ∈ (T v).image ctx.ord ∧ (v ∈ ctx.bstarNoS0 ∨ ((T v).image ctx.ord ∩ ctx.small).card ≤ 1)).card ^ 2 := fun T => by
    rw [show (∑ c ∈ ctx.small, (univ.filter fun v => c ∈ (T v).image ctx.ord ∧ (v ∈ ctx.bstarNoS0 ∨ ((T v).image ctx.ord ∩ ctx.small).card ≤ 1)).card ^ 2) =
        ∑ c ∈ ({2, 3, 4, 5} : Finset (Fin 6)).image ctx.ord, (univ.filter fun v => c ∈ (T v).image ctx.ord ∧ (v ∈ ctx.bstarNoS0 ∨ ((T v).image ctx.ord ∩ ctx.small).card ≤ 1)).card ^ 2 from by rw [hsm_img]]
    rw [sum_image (fun _ _ _ _ h => ctx.ord.injective h)]
    refine sum_congr rfl fun j _ => ?_
    have hfeq : (univ.filter fun v => j ∈ T v ∧ (v ∈ ctx.bstar.erase ctx.s0 ∨ (T v ∩ {2, 3, 4, 5}).card ≤ 1)) =
        (univ.filter fun v => ctx.ord j ∈ (T v).image ctx.ord ∧ (v ∈ ctx.bstarNoS0 ∨ ((T v).image ctx.ord ∩ ctx.small).card ≤ 1)) := by
      ext v; rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, hsm_inter_card T v]
      exact ⟨fun ⟨hj, h⟩ => ⟨mem_image.mpr ⟨j, hj, rfl⟩, h⟩, fun ⟨hj, h⟩ => by
        obtain ⟨k, hk, he⟩ := mem_image.mp hj; exact ⟨ctx.ord.injective he ▸ hk, h⟩⟩
    rw [hfeq]
  have hE7_eq : ∀ T : Fin 13 → Finset (Fin 6),
      (∑ c ∈ ({3, 4, 5} : Finset (Fin 6)),
        (univ.filter fun v => c ∈ T v ∧ (v ∈ ctx.bstar.erase ctx.s0 ∨ (T v ∩ {3, 4, 5}).card ≤ 1)).card ^ 2) =
      ∑ c ∈ ctx.w3,
        (univ.filter fun v => c ∈ (T v).image ctx.ord ∧ (v ∈ ctx.bstarNoS0 ∨ ((T v).image ctx.ord ∩ ctx.w3).card ≤ 1)).card ^ 2 := fun T => by
    rw [show (∑ c ∈ ctx.w3, (univ.filter fun v => c ∈ (T v).image ctx.ord ∧ (v ∈ ctx.bstarNoS0 ∨ ((T v).image ctx.ord ∩ ctx.w3).card ≤ 1)).card ^ 2) =
        ∑ c ∈ ({3, 4, 5} : Finset (Fin 6)).image ctx.ord, (univ.filter fun v => c ∈ (T v).image ctx.ord ∧ (v ∈ ctx.bstarNoS0 ∨ ((T v).image ctx.ord ∩ ctx.w3).card ≤ 1)).card ^ 2 from by rw [hw3_img]]
    rw [sum_image (fun _ _ _ _ h => ctx.ord.injective h)]
    refine sum_congr rfl fun j _ => ?_
    have hfeq : (univ.filter fun v => j ∈ T v ∧ (v ∈ ctx.bstar.erase ctx.s0 ∨ (T v ∩ {3, 4, 5}).card ≤ 1)) =
        (univ.filter fun v => ctx.ord j ∈ (T v).image ctx.ord ∧ (v ∈ ctx.bstarNoS0 ∨ ((T v).image ctx.ord ∩ ctx.w3).card ≤ 1)) := by
      ext v; rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, hw3_inter_card T v]
      exact ⟨fun ⟨hj, h⟩ => ⟨mem_image.mpr ⟨j, hj, rfl⟩, h⟩, fun ⟨hj, h⟩ => by
        obtain ⟨k, hk, he⟩ := mem_image.mp hj; exact ⟨ctx.ord.injective he ▸ hk, h⟩⟩
    rw [hfeq]
  have hE8_eq : ∀ T : Fin 13 → Finset (Fin 6),
      (∑ i ∈ ({3, 4, 5} : Finset (Fin 6)), ∑ j ∈ ({3, 4, 5} : Finset (Fin 6)).erase i,
        (univ.filter fun v => i ∈ T v ∧ j ∈ T v ∧ v ∉ ctx.bstar.erase ctx.s0).card ^ 2) =
      ctx.E8val (fun v => (T v).image ctx.ord) := fun T => by
    dsimp only [E19H42TwoFoursW66R1.H4Ctx.E8val]
    rw [← hw3_img, sum_image (fun _ _ _ _ h => ctx.ord.injective h)]
    refine sum_congr rfl fun i _ => ?_
    rw [← image_erase ctx.ord.injective, sum_image (fun _ _ _ _ h => ctx.ord.injective h)]
    refine sum_congr rfl fun j _ => ?_
    have hfeq : (univ.filter fun v => i ∈ T v ∧ j ∈ T v ∧ v ∉ ctx.bstar.erase ctx.s0) =
        (univ.filter fun v => ctx.ord i ∈ (T v).image ctx.ord ∧ ctx.ord j ∈ (T v).image ctx.ord ∧ v ∉ ctx.bstarNoS0) := by
      ext v; rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and]
      constructor
      · rintro ⟨hi, hj, hnb⟩; exact ⟨mem_image.mpr ⟨i, hi, rfl⟩, mem_image.mpr ⟨j, hj, rfl⟩, hnb⟩
      · rintro ⟨hi, hj, hnb⟩
        obtain ⟨a, ha, hea⟩ := mem_image.mp hi; obtain ⟨b, hb, heb⟩ := mem_image.mp hj
        exact ⟨ctx.ord.injective hea ▸ ha, ctx.ord.injective heb ▸ hb, hnb⟩
    rw [hfeq]
  have hS'_back : (fun v => (S' v).image ctx.ord) = ctx.S := funext fun v => by
    ext c; simp only [S', mem_image]; constructor
    · rintro ⟨j, ⟨c', hc', rfl⟩, rfl⟩; simpa using hc'
    · intro hc; exact ⟨ctx.ord.symm c, ⟨c, hc, rfl⟩, ctx.ord.apply_symm_apply c⟩
  have hS'_back_pt : ∀ v, (S' v).image ctx.ord = ctx.S v := fun v => congrFun hS'_back v
  have hE45_of_P : ∀ T : Fin 13 → Finset (Fin 6),
      (∀ v, T v ∩ {0, 1} = S' v ∩ {0, 1}) →
      (∀ v, (T v ∩ {2, 3, 4, 5}).card = (S' v ∩ {2, 3, 4, 5}).card) →
      (∑ c ∈ ctx.big, (univ.filter fun x : Fin 13 => c ∈ (T x).image ctx.ord ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint ((T x).image ctx.ord) ctx.small)).card ^ 2 =
       ∑ c ∈ ctx.big, (univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧
        ((x ∈ ctx.bstarNoS0 ∧ ctx.need x ≤ 2) ∨ Disjoint (ctx.S x) ctx.small)).card ^ 2) ∧
      (∑ c ∈ ctx.big, (univ.filter fun x : Fin 13 => c ∈ (T x).image ctx.ord ∧ ((T x).image ctx.ord ∩ ctx.small).card ≤ 1).card ^ 2 =
       ∑ c ∈ ctx.big, (univ.filter fun x : Fin 13 => c ∈ ctx.S x ∧ (ctx.S x ∩ ctx.small).card ≤ 1).card ^ 2) := fun T hbg hsm => by
    have hbig_mem : ∀ c ∈ ctx.big, ∀ x, c ∈ (T x).image ctx.ord ↔ c ∈ ctx.S x := fun c hc x => by
      have h1' : (T x).image ctx.ord ∩ ctx.big = ctx.S x ∩ ctx.big := by
        rw [← hbg_img, ← himg_inter, hbg x, himg_inter, hbg_img, congrFun hS'_back x]
      constructor
      · intro h; exact (mem_inter.mp (h1' ▸ mem_inter.mpr ⟨h, hc⟩)).1
      · intro h; exact (mem_inter.mp (h1'.symm ▸ mem_inter.mpr ⟨h, hc⟩)).1
    have hsm_c : ∀ x, ((T x).image ctx.ord ∩ ctx.small).card = (ctx.S x ∩ ctx.small).card := fun x => by
      rw [hsm_inter_card T x, hsm x, ← hsm_inter_card S' x, congrFun hS'_back x]
    refine ⟨sum_congr rfl fun c hc => ?_, sum_congr rfl fun c hc => ?_⟩
    · congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem c hc x]
      have hdj_iff : Disjoint ((T x).image ctx.ord) ctx.small ↔ Disjoint (ctx.S x) ctx.small := by
        rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← card_eq_zero, ← card_eq_zero, hsm_c x]
      rw [hdj_iff]
    · congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hbig_mem c hc x, hsm_c x]
  have hbo_lin : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (ctx.bstar ∩ U' i).card ≤ 1 := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [ho_eq]; exact ctx.hlin ctx.bstar ctx.hbstarL ctx.bother ctx.hbotherL ctx.hbbne
    · rw [inter_comm]; exact ctx.hU_w3_inter_bstar_le1 (hwj3 3 (by decide))
    · rw [inter_comm]; exact ctx.hU_w3_inter_bstar_le1 (hwj3 4 (by decide))
    · rw [inter_comm]; exact ctx.hU_w3_inter_bstar_le1 (hwj3 5 (by decide))
  have hsm_lin : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∀ j ∈ ({2, 3, 4, 5} : Finset (Fin 6)), i ≠ j → (U' i ∩ U' j).card ≤ 1 := by
    intro i hi j hj hij
    have hne : ctx.ord i ≠ ctx.ord j := ctx.ord.injective.ne hij
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals try (rw [ho_eq, inter_comm]; exact ctx.hU_w3_inter_bother_le1 (hwj3 _ (by decide)))
    all_goals try (rw [ho_eq]; exact ctx.hU_w3_inter_bother_le1 (hwj3 _ (by decide)))
    all_goals exact ctx.hU_w3_inter_w3_le1 (hwj3 _ (by decide)) (hwj3 _ (by decide)) hne
  have hsm_bg_lin : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∀ j ∈ ({0, 1} : Finset (Fin 6)), (U' i ∩ U' j).card ≤ 2 := by
    intro i hi j hj
    have hwj : ctx.w (ctx.ord j) = 6 := by simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl; exact hw0; exact hw1
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [ho_eq, inter_comm]; exact ctx.hU_w6_inter_bother_le2 hn7 hwj
    · exact ctx.hU_inter_w3_w6_le2 (hwj3 3 (by decide)) hwj
    · exact ctx.hU_inter_w3_w6_le2 (hwj3 4 (by decide)) hwj
    · exact ctx.hU_inter_w3_w6_le2 (hwj3 5 (by decide)) hwj
  have hsum_eq : (∑ c : Fin 6, (univ.filter fun v => c ∈ S' v).card) +
      ((U' 2).filter fun v => (univ.filter fun c : Fin 6 => v ∈ U' c).card + (if v ∈ ctx.bstar then 1 else 0) ≤ 2).card =
      19 + if (univ.filter fun c : Fin 6 => ctx.s0 ∈ U' c).card + (if ctx.s0 ∈ ctx.bstar then 1 else 0) = 3 then 1 else 0 := by
    have h1' := (ctx.hsum_load_optN7 opt hn7).1
    have hsum1 : (∑ c : Fin 6, (univ.filter fun v => c ∈ S' v).card) = ∑ c : Fin 6, ctx.load c := by
      simp_rw [hldS']; exact Fintype.sum_equiv ctx.ord _ _ fun _ => rfl
    have hk : ((U' 2).filter fun v => (univ.filter fun c : Fin 6 => v ∈ U' c).card + (if v ∈ ctx.bstar then 1 else 0) ≤ 2).card = ctx.k_bo := by
      rw [ho_eq]; dsimp only [E19H42TwoFoursW66R1.H4Ctx.k_bo]; congr 1; ext v; simp [hd3_eq v]
    rw [hsum1, hk, hd3_eq ctx.s0]; exact h1'
  have hld_10 : (univ.filter fun v => (1 : Fin 6) ∈ S' v).card ≤ (univ.filter fun v => (0 : Fin 6) ∈ S' v).card := by
    rw [hldS', hldS']; exact ctx.hord_load_anti (by decide) (by rw [hw0, hw1])
  have hld_43 : (univ.filter fun v => (4 : Fin 6) ∈ S' v).card ≤ (univ.filter fun v => (3 : Fin 6) ∈ S' v).card := by
    rw [hldS', hldS']; exact ctx.hord_load_anti (by decide) (by rw [hwj3 3 (by decide), hwj3 4 (by decide)])
  have hld_54 : (univ.filter fun v => (5 : Fin 6) ∈ S' v).card ≤ (univ.filter fun v => (4 : Fin 6) ∈ S' v).card := by
    rw [hldS', hldS']; exact ctx.hord_load_anti (by decide) (by rw [hwj3 4 (by decide), hwj3 5 (by decide)])
  have hvcS' : ((∀ v, (S' v).card = ctx.need v) ∧
      ∀ v, Disjoint (S' v) (if ctx.need v = 0 then univ else if v ∈ ctx.bstar.erase ctx.s0 ∧ ctx.need v ≤ (({2, 3, 4, 5} : Finset (Fin 6)) \ (univ.filter fun c => v ∈ U' c)).card then (univ.filter fun c => v ∈ U' c) ∪ {0, 1} else univ.filter fun c => v ∈ U' c)) ∧
      (∀ c, (univ.filter fun v => c ∈ S' v).card + (U' c).card ≤ if c ∈ ({0, 1} : Finset (Fin 6)) then 9 else 8) ∧
      ∃ c ∈ ({3, 4, 5} : Finset (Fin 6)), (univ.filter fun v => c ∈ S' v).card ≤ 4 := by
    refine ⟨⟨fun v => by rw [card_image_of_injective _ ctx.ord.symm.injective, opt.hS_card v], fun v => ?_⟩, fun c => ?_, ⟨5, by decide, ?_⟩⟩
    · refine disjoint_left.mpr fun j hjS hjF => ?_
      have hcS : ctx.ord j ∈ ctx.S v := (hmemS' v j).mp hjS
      have hcF : ctx.ord j ∈ ctx.forbid v := by rw [← hfb_eq v]; exact mem_image.mpr ⟨j, hjF, rfl⟩
      exact disjoint_left.mp (opt.hS_disj v) hcS hcF
    · rw [hldS']; have hc := opt.hcap (ctx.ord c); dsimp only [E19H42TwoFoursW66R1.H4Ctx.Lval] at hc
      have hne7 : ctx.w (ctx.ord c) ≠ 7 := by
        by_cases hbo : ctx.ord c = ctx.c_bo; rw [hbo]; omega
        rcases ctx.hw_other (ctx.ord c) hbo with h' | h' <;> change ctx.w (ctx.ord c) = _ at h' <;> omega
      rw [if_neg hne7] at hc
      by_cases h01 : c ∈ ({0, 1} : Finset (Fin 6))
      · rw [if_pos h01]; have h6 : ctx.w (ctx.ord c) = 6 := by simp only [mem_insert, mem_singleton] at h01; rcases h01 with rfl | rfl; exact hw0; exact hw1
        rw [if_pos h6] at hc; exact hc
      · rw [if_neg h01]; have hne6 : ctx.w (ctx.ord c) ≠ 6 := by
          have : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by fin_cases c <;> simp at h01 ⊢
          rcases this with rfl | rfl | rfl | rfl
          · omega
          · have := hwj3 3 (by decide); omega
          · have := hwj3 4 (by decide); omega
          · have := hwj3 5 (by decide); omega
        rw [if_neg hne6] at hc; exact hc
    · rw [hldS']; exact ctx.hload_last_le4_optN7 opt
  rcases hcase with ⟨hl3, hl5, hall⟩ | ⟨hl3, hl4, hl5, h35, h45⟩
  · refine h1 ctx.bstar U' ctx.s0 S' ctx.hbstar4 (by rw [ho_eq]; exact ctx.hbother4) hbo_lin ctx.hs0_mem
      (fun v => by dsimp only; rw [hd3_eq v]; exact ctx.hdeg v)
      (fun v hv => by dsimp only; rw [hd2_eq v, hd2_eq ctx.s0]; exact ctx.hs0_max v hv)
      hw0 hw1 (hwj3 3 (by decide)) (hwj3 4 (by decide)) (hwj3 5 (by decide))
      hsm_lin hsm_bg_lin hsum_eq hld_10 hld_43 hld_54
      (by dsimp only; simp_rw [hnd_eq]; exact hvcS')
      (fun T hT => by dsimp only at hT ⊢; simp_rw [hnd_eq] at hT; rw [hE1_eq S', hE1_eq T]; simp_rw [hS'_back_pt]; exact opt.hminE1 _ (hback_ok T hT))
      (fun T ⟨hT, hE1, hbg, hsm⟩ => by
        dsimp only at hT hE1 hbg hsm ⊢; simp_rw [hnd_eq] at hT; rw [hE6_eq S', hE6_eq T]; simp_rw [hS'_back_pt]
        obtain ⟨hE4, hE5⟩ := hE45_of_P T hbg hsm
        rw [hE1_eq T, hE1_eq S'] at hE1; simp_rw [hS'_back_pt] at hE1
        exact opt.hminE6 _ (hback_vc T hT) hE1 hE4 hE5)
      (fun T ⟨⟨hT, hE1, hbg, hsm⟩, hE6⟩ => by
        dsimp only at hT hE1 hbg hsm hE6 ⊢; simp_rw [hnd_eq] at hT; rw [hEw_eq S', hEw_eq T, hS'_back]
        obtain ⟨hE4, hE5⟩ := hE45_of_P T hbg hsm
        rw [hE1_eq T, hE1_eq S'] at hE1; simp_rw [hS'_back_pt] at hE1
        rw [hE6_eq T, hE6_eq S'] at hE6; simp_rw [hS'_back_pt] at hE6
        exact opt.hminEw3 _ (hback_vc T hT) hE1 hE4 hE5 hE6)
      (fun T ⟨⟨hT, hE1, hbg, hsm⟩, hE6⟩ hEw => by
        dsimp only at hT hE1 hbg hsm hE6 hEw ⊢; simp_rw [hnd_eq] at hT; rw [hE7_eq S', hE7_eq T]; simp_rw [hS'_back_pt]
        obtain ⟨hE4, hE5⟩ := hE45_of_P T hbg hsm
        rw [hE1_eq T, hE1_eq S'] at hE1; simp_rw [hS'_back_pt] at hE1
        rw [hE6_eq T, hE6_eq S'] at hE6; simp_rw [hS'_back_pt] at hE6
        rw [hEw_eq T, hEw_eq S', hS'_back] at hEw
        exact opt.hminE7 _ (hback_vc T hT) hE1 hE4 hE5 hE6 hEw)
      (fun T ⟨⟨hT, hE1, hbg, hsm⟩, hE6⟩ hEw hE7 => by
        dsimp only at hT hE1 hbg hsm hE6 hEw hE7 ⊢; simp_rw [hnd_eq] at hT; rw [hE8_eq S', hE8_eq T, hS'_back]
        obtain ⟨hE4, hE5⟩ := hE45_of_P T hbg hsm
        rw [hE1_eq T, hE1_eq S'] at hE1; simp_rw [hS'_back_pt] at hE1
        rw [hE6_eq T, hE6_eq S'] at hE6; simp_rw [hS'_back_pt] at hE6
        rw [hEw_eq T, hEw_eq S', hS'_back] at hEw
        rw [hE7_eq T, hE7_eq S'] at hE7; simp_rw [hS'_back_pt] at hE7
        exact opt.hminE8 _ (hback_vc T hT) hE1 hE4 hE5 hE6 hEw hE7)
      (by dsimp only; rw [hldS']; exact hl3) (by dsimp only; rw [hldS']; exact hl5) ?_
    intro v hv3
    have hvA : v ∈ ctx.A (ctx.ord 3) := mem_filter.mpr ⟨mem_univ _, (hmemS' v 3).mp hv3⟩
    have hsc := hall v hvA
    dsimp only [E19H42TwoFoursW66R1.H4Ctx.score, E19H42TwoFoursW66R1.H4Ctx.base, E19H42TwoFoursW66R1.H4Ctx.fut] at hsc
    rw [hwj3 3 (by decide)] at hsc
    have hfut_eq : (univ.filter fun j : Fin 6 => 3 < j ∧ j ∈ S' v).card =
        (univ.filter fun j : Fin 6 => 3 < j ∧ ctx.ord j ∈ ctx.S v).card := by
      congr 1; ext j; simp [hmemS']
    rw [hfut_eq]
    by_cases hb0 : v ∈ ctx.bstar.erase ctx.s0
    · rw [if_pos hb0]; rw [if_pos ⟨(mem_erase.mp hb0).2, (mem_erase.mp hb0).1⟩] at hsc; omega
    · rw [if_neg hb0]; rw [if_neg (fun h => hb0 (mem_erase.mpr ⟨h.2, h.1⟩))] at hsc; omega
  · refine h2 ctx.bstar U' ctx.s0 S' ctx.hbstar4 (by rw [ho_eq]; exact ctx.hbother4) hbo_lin ctx.hs0_mem
      (fun v => by dsimp only; rw [hd3_eq v]; exact ctx.hdeg v)
      (fun v hv => by dsimp only; rw [hd2_eq v, hd2_eq ctx.s0]; exact ctx.hs0_max v hv)
      hw0 hw1 (hwj3 3 (by decide)) (hwj3 4 (by decide)) (hwj3 5 (by decide))
      hsm_lin hsm_bg_lin hsum_eq hld_10 hld_43 hld_54
      (by dsimp only; simp_rw [hnd_eq]; exact hvcS')
      (fun T hT => by dsimp only at hT ⊢; simp_rw [hnd_eq] at hT; rw [hE1_eq S', hE1_eq T]; simp_rw [hS'_back_pt]; exact opt.hminE1 _ (hback_ok T hT))
      (fun T ⟨hT, hE1, hbg, hsm⟩ => by
        dsimp only at hT hE1 hbg hsm ⊢; simp_rw [hnd_eq] at hT; rw [hE6_eq S', hE6_eq T]; simp_rw [hS'_back_pt]
        obtain ⟨hE4, hE5⟩ := hE45_of_P T hbg hsm
        rw [hE1_eq T, hE1_eq S'] at hE1; simp_rw [hS'_back_pt] at hE1
        exact opt.hminE6 _ (hback_vc T hT) hE1 hE4 hE5)
      (fun T ⟨⟨hT, hE1, hbg, hsm⟩, hE6⟩ => by
        dsimp only at hT hE1 hbg hsm hE6 ⊢; simp_rw [hnd_eq] at hT; rw [hEw_eq S', hEw_eq T, hS'_back]
        obtain ⟨hE4, hE5⟩ := hE45_of_P T hbg hsm
        rw [hE1_eq T, hE1_eq S'] at hE1; simp_rw [hS'_back_pt] at hE1
        rw [hE6_eq T, hE6_eq S'] at hE6; simp_rw [hS'_back_pt] at hE6
        exact opt.hminEw3 _ (hback_vc T hT) hE1 hE4 hE5 hE6)
      (fun T ⟨⟨hT, hE1, hbg, hsm⟩, hE6⟩ hEw => by
        dsimp only at hT hE1 hbg hsm hE6 hEw ⊢; simp_rw [hnd_eq] at hT; rw [hE7_eq S', hE7_eq T]; simp_rw [hS'_back_pt]
        obtain ⟨hE4, hE5⟩ := hE45_of_P T hbg hsm
        rw [hE1_eq T, hE1_eq S'] at hE1; simp_rw [hS'_back_pt] at hE1
        rw [hE6_eq T, hE6_eq S'] at hE6; simp_rw [hS'_back_pt] at hE6
        rw [hEw_eq T, hEw_eq S', hS'_back] at hEw
        exact opt.hminE7 _ (hback_vc T hT) hE1 hE4 hE5 hE6 hEw)
      (fun T ⟨⟨hT, hE1, hbg, hsm⟩, hE6⟩ hEw hE7 => by
        dsimp only at hT hE1 hbg hsm hE6 hEw hE7 ⊢; simp_rw [hnd_eq] at hT; rw [hE8_eq S', hE8_eq T, hS'_back]
        obtain ⟨hE4, hE5⟩ := hE45_of_P T hbg hsm
        rw [hE1_eq T, hE1_eq S'] at hE1; simp_rw [hS'_back_pt] at hE1
        rw [hE6_eq T, hE6_eq S'] at hE6; simp_rw [hS'_back_pt] at hE6
        rw [hEw_eq T, hEw_eq S', hS'_back] at hEw
        rw [hE7_eq T, hE7_eq S'] at hE7; simp_rw [hS'_back_pt] at hE7
        exact opt.hminE8 _ (hback_vc T hT) hE1 hE4 hE5 hE6 hEw hE7)
      (by dsimp only; rw [hldS']; exact hl3) (by dsimp only; rw [hldS']; exact hl4) (by dsimp only; rw [hldS']; exact hl5)
      (fun v hv3 hv5 => h35 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hmemS' v 3).mp hv3⟩, mem_filter.mpr ⟨mem_univ _, (hmemS' v 5).mp hv5⟩⟩))
      (fun v hv4 hv5 => h45 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hmemS' v 4).mp hv4⟩, mem_filter.mpr ⟨mem_univ _, (hmemS' v 5).mp hv5⟩⟩))

end

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hcard9 _hLlo _hLhi hW12 hdeg hex
  obtain ⟨bstar, bother, c3_raw, hbsL, hboL, hbbne, hbs4, hbo4, hb3', hc3_raw, hc6_raw, hbal_lo, hbal_hi, hboL3, hbo_card1⟩ := hex
  have hge9 : 9 ≤ L3.card := by omega
  have hle11 : L3.card ≤ 11 := by omega
  have hW12' : 12 ≤ (univ.filter fun v : Fin 13 => ∃ b ∈ L3, v ∈ b).card := by
    have heq : (univ.filter fun v : Fin 13 => ∃ b ∈ L3, v ∈ b) = L3.biUnion id := by ext v; simp [mem_biUnion]
    rw [heq]; exact hW12
  obtain ⟨ctx0, ⟨opt0⟩, hL0, hL30, hw66_0⟩ := E19H42TwoFoursW66R1.build_H4Ctx_opt_of_c3_w66 L L3 rfl hsize hlin hcov hge9 hle11 hW12'
    hdeg bstar bother c3_raw hbsL hboL hbbne hbs4 hbo4 hb3' hc3_raw hc6_raw hbal_lo hbal_hi hboL3 hbo_card1
  have hn7_0 : ctx0.n3 = 7 := by
    have h1' := ctx0.hL3_card; rw [hL30] at h1'; change L3.card = ctx0.n3 + 2 at h1'; omega
  obtain ⟨ctx, ⟨opt⟩, hL_eq, hL3_eq, hn7, hw66⟩ := ctx0.exists_opt_n7 opt0 hn7_0 hw66_0
  obtain ⟨hw0, hw1, hord2, hw2, hwj3, _, _, _⟩ := ctx.hw66_ord_profile hn7 hw66
  have hclose : ∀ (ord' : Fin 6 ≃ Fin 6)
      (hanti' : ∀ i j : Fin 6, i ≤ j →
        100 * ctx.w (ord' j) + (univ.filter fun v => ord' j ∈ ctx.S v).card ≤
        100 * ctx.w (ord' i) + (univ.filter fun v => ord' i ∈ ctx.S v).card),
      (∀ idx : Fin 6, ctx.w (ord' idx) = 3 → ∀ b : ℕ,
        ((ctx.A (ord' idx)).filter fun v : Fin 13 =>
          (if v ∈ ctx.bstar ∧ v ≠ ctx.s0 then 5 else 6) + 1 +
          (univ.filter fun j : Fin 6 => idx < j ∧ ord' j ∈ ctx.S v).card - ctx.w (ord' idx) ≤ b).card ≤ b) →
      ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := fun ord' hanti' hst_w3 => by
    let ctx' : E19H42TwoFoursW66R1.H4Ctx := { ctx with ord := ord', hord_anti := hanti' }
    have opt' : ctx'.H4OptN7 := ⟨opt.hS_card, opt.hS_forced, opt.hS_disj, opt.hcap, opt.hlast4,
      opt.hminE1, opt.hminE4, opt.hminE5, opt.hminE6, opt.hminEw3, opt.hminE7, opt.hminE8, opt.hcut_E1⟩
    have hMcore' : ∃ M ⊆ ctx'.L, (∀ a ∈ ctx'.L3, a ∈ M) ∧
        (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
        ¬ ∃ (k : ℕ) (c3 : ↑ctx'.L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
          (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
          (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
          (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
          (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
          ∀ B, B ⊆ univ.filter (fun v =>
              k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
            B.Nonempty →
            ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
              fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
      change ∃ M ⊆ ctx.L, _; rw [hL_eq, hL0, hL3_eq, hL30]; exact hMcore
    have hnotU : ∀ v : Fin 13, ∀ c : Fin 6, c ∈ ctx'.S v → v ∉ ctx'.U c := fun v c hc =>
      disjoint_left.mp (ctx'.hdisj_A_U_optN7 opt' c) (mem_filter.mpr ⟨mem_univ _, hc⟩)
    have hstair : ∀ idx : Fin 6, ∀ b : ℕ,
        ((ctx'.A (ctx'.ord idx)).filter fun v : Fin 13 => ctx'.score idx v ≤ b).card ≤ b := by
      intro idx b
      rcases ctx'.hw_cases (ctx'.ord idx) with hw3' | hw4' | hw6' | hw7'
      · exact hst_w3 idx hw3' b
      · exact ctx'.hstair_w4_n7 opt' hn7 idx hw4' b
      · exact ctx'.hstair_w6_n7 opt' hn7 idx hw6' b
      · by_cases hbo : ctx'.ord idx = ctx'.c_bo
        · rw [hbo] at hw7'; change ctx.w ctx.c_bo = 7 at hw7'; omega
        · rcases ctx'.hw_other (ctx'.ord idx) hbo with h' | h' <;> change ctx'.w (ctx'.ord idx) = _ at h' <;> omega
    exact False.elim (E19H42TwoFoursH4Main.close_of_schedule ctx'.L ctx'.L3 ctx'.hL3_def ctx'.hsize ctx'.hlin ctx'.hcov
      ctx'.bstar ctx'.bother ctx'.hbstarL ctx'.hbotherL ctx'.hbbne ctx'.hbstar4 ctx'.hbother4 ctx'.hb3 ctx'.hdeg
      hMcore' ctx'.c3 ctx'.hc3 ctx'.hc6 ctx'.U (fun c A hA v hv => (ctx'.hU_mem c v).mpr ⟨A, hA, hv⟩)
      ctx'.s0 ctx'.S ctx'.ord opt'.hS_card hnotU hstair)
  by_cases hswap : ctx.load (ctx.ord 3) = 5 ∧ ctx.load (ctx.ord 4) = 5 ∧
      ¬ (ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0)
  · obtain ⟨hl3, hl4, hnot35⟩ := hswap
    let ord' : Fin 6 ≃ Fin 6 := (Equiv.swap (3 : Fin 6) 4).trans ctx.ord
    have hval_eq : ∀ j : Fin 6, 100 * ctx.w (ord' j) + (univ.filter fun v => ord' j ∈ ctx.S v).card =
        100 * ctx.w (ctx.ord j) + (univ.filter fun v => ctx.ord j ∈ ctx.S v).card := fun j => by
      by_cases h3 : j = 3
      · subst h3
        have he : ord' 3 = ctx.ord 4 := by dsimp [ord']; simp
        rw [he, hwj3 3 (by decide), hwj3 4 (by decide)]; change _ + ctx.load (ctx.ord 4) = _ + ctx.load (ctx.ord 3); omega
      · by_cases h4 : j = 4
        · subst h4
          have he : ord' 4 = ctx.ord 3 := by dsimp [ord']; simp
          rw [he, hwj3 3 (by decide), hwj3 4 (by decide)]; change _ + ctx.load (ctx.ord 3) = _ + ctx.load (ctx.ord 4); omega
        · have he : ord' j = ctx.ord j := by dsimp [ord']; rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
          rw [he]
    have hanti' : ∀ i j : Fin 6, i ≤ j →
        100 * ctx.w (ord' j) + (univ.filter fun v => ord' j ∈ ctx.S v).card ≤
        100 * ctx.w (ord' i) + (univ.filter fun v => ord' i ∈ ctx.S v).card := fun i j hij => by
      rw [hval_eq i, hval_eq j]; exact ctx.hord_anti i j hij
    let ctx' : E19H42TwoFoursW66R1.H4Ctx := { ctx with ord := ord', hord_anti := hanti' }
    have opt' : ctx'.H4OptN7 := ⟨opt.hS_card, opt.hS_forced, opt.hS_disj, opt.hcap, opt.hlast4,
      opt.hminE1, opt.hminE4, opt.hminE5, opt.hminE6, opt.hminEw3, opt.hminE7, opt.hminE8, opt.hcut_E1⟩
    refine hclose ord' hanti' fun idx hw3' b => ctx'.hstair_w3_reduce_n7 opt' idx hw3' b fun _ hlc5 hidx5 hall => ?_
    have hidx34 : idx = 3 ∨ idx = 4 := by
      have hge3 : 3 ≤ idx.1 := by
        by_contra hlt; push Not at hlt
        have h012 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by fin_cases idx <;> simp at hlt ⊢
        rcases h012 with rfl | rfl | rfl
        · have he : ctx'.ord 0 = ctx.ord 0 := by dsimp [ctx', ord']; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
          change ctx.w (ctx'.ord 0) = 3 at hw3'; rw [he] at hw3'; omega
        · have he : ctx'.ord 1 = ctx.ord 1 := by dsimp [ctx', ord']; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
          change ctx.w (ctx'.ord 1) = 3 at hw3'; rw [he] at hw3'; omega
        · have he : ctx'.ord 2 = ctx.ord 2 := by dsimp [ctx', ord']; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
          change ctx.w (ctx'.ord 2) = 3 at hw3'; rw [he] at hw3'; omega
      have : idx.1 = 3 ∨ idx.1 = 4 := by omega
      rcases this with h | h; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)
    rcases hidx34 with rfl | rfl
    · have hl5_le4 : ctx'.load (ctx'.ord 5) ≤ 4 := ctx'.hload_last_le4_optN7 opt'
      by_cases hl5_le3 : ctx'.load (ctx'.ord 5) ≤ 3
      · exact ctx'.hstair_w3_case1_lt4_le3_n7 opt' hn7 3 hw3' hlc5 (by decide) hl5_le3 hall
      · exact w66_call_sorted ctx' opt' hn7 hw66 h1 h2 (Or.inl ⟨hlc5, by omega, hall⟩)
    · have h45' := (ctx'.hscore4_w3_props 4 hw3' hall).1 5 (by decide)
      exact hnot35 h45'
  · refine hclose ctx.ord ctx.hord_anti fun idx hw3' b => ctx.hstair_w3_reduce_n7 opt idx hw3' b fun _ hlc5 hidx5 hall => ?_
    have hidx34 : idx = 3 ∨ idx = 4 := by
      have hge3 : 3 ≤ idx.1 := by
        by_contra hlt; push Not at hlt
        have h012 : idx = 0 ∨ idx = 1 ∨ idx = 2 := by fin_cases idx <;> simp at hlt ⊢
        rcases h012 with rfl | rfl | rfl <;> omega
      have : idx.1 = 3 ∨ idx.1 = 4 := by omega
      rcases this with h | h; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)
    rcases hidx34 with rfl | rfl
    · have hl5_le4 : ctx.load (ctx.ord 5) ≤ 4 := ctx.hload_last_le4_optN7 opt
      by_cases hl5_le3 : ctx.load (ctx.ord 5) ≤ 3
      · exact ctx.hstair_w3_case1_lt4_le3_n7 opt hn7 3 hw3' hlc5 (by decide) hl5_le3 hall
      · exact w66_call_sorted ctx opt hn7 hw66 h1 h2 (Or.inl ⟨hlc5, by omega, hall⟩)
    · have hl3 : ctx.load (ctx.ord 3) = 5 := by
        have hge := ctx.hord_load_anti (show (3 : Fin 6) ≤ 4 by decide) (by rw [hwj3 3 (by decide), hwj3 4 (by decide)])
        have hle := ctx.hload_u3_le5_optN7 opt (ctx.ord 3) (hwj3 3 (by decide)); omega
      have h35 : ctx.A (ctx.ord 3) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0 := by
        by_contra hnot; exact hswap ⟨hl3, hlc5, hnot⟩
      have h45 : ctx.A (ctx.ord 4) ∩ ctx.A (ctx.ord 5) ⊆ ctx.bstarNoS0 := (ctx.hscore4_w3_props 4 hw3' hall).1 5 (by decide)
      exact w66_call_sorted ctx opt hn7 hw66 h1 h2 (Or.inr ⟨hl3, hlc5, ctx.hload_last_le4_optN7 opt, h35, h45⟩)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
