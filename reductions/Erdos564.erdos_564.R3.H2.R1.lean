import OMAReductions.R_Erdos564_erdos_564_R3
import Mathlib

-- Reduction Erdos564.erdos_564.R3.H2.R1 of step R3.H2

/-!
# Erdős (1947), Erdős–Hajnal (1965) 4-Color Stepping-Up, and Color-Compression Reduction for Erdős #564 (`R3.H2`)

Reduces `OMA.R_Erdos564_erdos_564_R3.H2` (`∃ c > 0, ∃ N, ∀ n ≥ N, 2 ^ (2 ^ (n / c)) ≤ hypergraphRamsey 3 n`)
cleanly to the two exact color-compression steps from 4 colors down to 2 colors:
- `H1`: 4-to-3 color linear compression (`∃ C₁ ≥ 1`, any 4-coloring avoiding `k`-cliques yields a
  3-coloring avoiding `(C₁ * k)`-cliques).
- `H2`: 3-to-2 color linear compression (`∃ C₂ ≥ 1`, any 3-coloring avoiding `k`-cliques yields a
  2-coloring avoiding `(C₂ * k)`-cliques).

Unconditionally proved from scratch inside this file (zero `sorry`, standard axioms only):
1. **Erdős (1947) Exponential 2-Color Graph Ramsey Lower Bound (`erdos_1947_lower`)**:
   by exact finite counting of 2-colorings of `powersetCard 2 (univ : Finset (Fin n))` and the
   binomial union bound `2 * n.choose t < 2 ^ (t.choose 2)` for `n = 2 ^ (t / 3)` (`t ≥ 9`), proves
   that `Fin (2 ^ (t / 3))` admits a symmetric 2-coloring of pairs with no monochromatic `t`-clique.
2. **Erdős–Hajnal (1965) 4-Color 3-Uniform Stepping-Up Lemma (`erdos_hajnal_step_up_4`)**:
   using the highest differing bit `δ(x, y) : Fin N` on `Fin (2 ^ N)`, lifts any 2-coloring of
   `Fin N` avoiding monochromatic `t`-cliques to a 4-coloring of 3-subsets of `Fin (2 ^ N)`
   avoiding monochromatic `(t + 1)`-cliques (`R_3(t + 1; 4) > 2 ^ (2 ^ (t / 3))`).
3. **3-Uniform 2-Color Ramsey Finiteness (`hasRamsey3_exists`)**:
   proves via 2-color Ramsey + Erdős–Rado stepping-down that `{m | HasRamsey 3 n m}` is nonempty
   for every `n`, enabling `Nat.le_csInf` to convert any avoiding 2-coloring on `Fin M` into
   `M ≤ hypergraphRamsey 3 n`.
-/

namespace OMA.R_Erdos564_erdos_564_R3_H2_R1

open Finset Combinatorics
open scoped Classical

/-- H1: 4-to-3 color linear compression for 3-uniform hypergraphs: any 4-coloring of `Fin m`
avoiding monochromatic `k`-cliques yields a 3-coloring avoiding monochromatic `(C₁ * k)`-cliques. -/
def H1 : Prop :=
  ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ m k : ℕ,
    (∃ f₄ : Finset (Fin m) → Fin 4,
      ∀ S : Finset (Fin m), S.card = k →
        ∀ b : Fin 4, ∃ e : Finset (Fin m), e ⊆ S ∧ e.card = 3 ∧ f₄ e ≠ b) →
    ∃ f₃ : Finset (Fin m) → Fin 3,
      ∀ S : Finset (Fin m), S.card = C₁ * k →
        ∀ b : Fin 3, ∃ e : Finset (Fin m), e ⊆ S ∧ e.card = 3 ∧ f₃ e ≠ b

/-- H2: 3-to-2 color linear compression for 3-uniform hypergraphs: any 3-coloring of `Fin m`
avoiding monochromatic `k`-cliques yields a 2-coloring avoiding monochromatic `(C₂ * k)`-cliques. -/
def H2 : Prop :=
  ∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ m k : ℕ,
    (∃ f₃ : Finset (Fin m) → Fin 3,
      ∀ S : Finset (Fin m), S.card = k →
        ∀ b : Fin 3, ∃ e : Finset (Fin m), e ⊆ S ∧ e.card = 3 ∧ f₃ e ≠ b) →
    ∃ f₂ : Finset (Fin m) → Bool,
      ∀ S : Finset (Fin m), S.card = C₂ * k →
        ∀ b : Bool, ∃ e : Finset (Fin m), e ⊆ S ∧ e.card = 3 ∧ f₂ e ≠ b

section Helpers

/- ## Part 1: Erdős (1947) Exponential 2-Color Graph Ramsey Lower Bound -/

private lemma erdos_1947_arith {t : ℕ} (ht : 9 ≤ t) :
    2 * (2 ^ (t / 3)).choose t < 2 ^ (t.choose 2) := by
  have h1 : (2 ^ (t / 3)).choose t ≤ (2 ^ (t / 3)) ^ t := by
    have hmul : t.factorial * (2 ^ (t / 3)).choose t = (2 ^ (t / 3)).descFactorial t :=
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    have hle : (2 ^ (t / 3)).descFactorial t ≤ (2 ^ (t / 3)) ^ t := Nat.descFactorial_le_pow _ _
    have hpos : 1 ≤ t.factorial := Nat.factorial_pos t
    nlinarith
  have h2 : (2 ^ (t / 3)) ^ t = 2 ^ ((t / 3) * t) := (pow_mul 2 (t / 3) t).symm
  have h3 : 2 * 2 ^ ((t / 3) * t) = 2 ^ ((t / 3) * t + 1) := by
    rw [pow_succ, mul_comm]
  have h4 : (t / 3) * t + 1 < t.choose 2 := by
    have hch : 2 * t.choose 2 = t * (t - 1) := by
      rw [Nat.choose_two_right]
      have heven : Even (t * (t - 1)) := Nat.even_mul_pred_self t
      obtain ⟨k, hk⟩ := heven
      omega
    have hdiv : 3 * (t / 3) ≤ t := Nat.mul_div_le t 3
    have hmul : 3 * ((t / 3) * t) ≤ t * t := by nlinarith
    have hquad : 2 * (t * t) + 6 < 3 * (t * (t - 1)) := by
      have : t * (t - 1) = t * t - t := Nat.mul_sub_one t t
      have : 9 * t ≤ t * t := Nat.mul_le_mul_right t ht
      omega
    omega
  calc 2 * (2 ^ (t / 3)).choose t
      ≤ 2 * (2 ^ (t / 3)) ^ t := Nat.mul_le_mul_left 2 h1
    _ = 2 ^ ((t / 3) * t + 1) := by rw [h2, h3]
    _ < 2 ^ (t.choose 2) := Nat.pow_lt_pow_right (by omega) h4

private lemma erdos_1947_lower (t : ℕ) (ht : 9 ≤ t) :
    ∃ f₂ : Fin (2 ^ (t / 3)) → Fin (2 ^ (t / 3)) → Bool,
      (∀ x y, f₂ x y = f₂ y x) ∧
      ∀ S : Finset (Fin (2 ^ (t / 3))), S.card = t →
        ∀ b : Bool, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f₂ x y ≠ b := by
  let n : ℕ := 2 ^ (t / 3)
  by_cases htn_le : t ≤ n
  swap
  · refine ⟨fun _ _ => false, fun _ _ => rfl, fun S hScard _ => ?_⟩
    have hle : S.card ≤ n := by
      calc S.card ≤ (univ : Finset (Fin n)).card := card_le_univ S
        _ = n := by simp
    omega
  let E : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 2
  let Col := ↥E → Bool
  let bad (S : Finset (Fin n)) (b : Bool) : Finset Col :=
    univ.filter (fun c : Col => ∀ e : ↥E, e.1 ⊆ S → c e = b)
  have hbad_card : ∀ (S : Finset (Fin n)), S.card = t → ∀ b : Bool,
      (bad S b).card = 2 ^ (n.choose 2 - t.choose 2) := by
    intro S hScard b
    let ES : Finset ↥E := univ.filter (fun e : ↥E => e.1 ⊆ S)
    let ER : Finset ↥E := univ.filter (fun e : ↥E => ¬ e.1 ⊆ S)
    have hES_card : ES.card = t.choose 2 := by
      have hbij : ES.card = (S.powersetCard 2).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_powersetCard.mp e.2).2⟩
        · intro e₁ _ e₂ _ heq; exact Subtype.ext heq
        · intro p hp
          have hpE : p ∈ E := mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hp).2⟩
          exact ⟨⟨p, hpE⟩, mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hp).1⟩, rfl⟩
      rw [hbij, card_powersetCard, hScard]
    have hER_card : ER.card = n.choose 2 - t.choose 2 := by
      have hdisj : Disjoint ES ER := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : ES ∪ ER = univ := by
        ext e; simp only [ES, ER, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
      have htot := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisj, hES_card, card_univ, Fintype.card_coe,
        card_powersetCard, card_univ, Fintype.card_fin] at htot
      omega
    have hbij : (bad S b).card = Fintype.card (↥ER → Bool) := by
      rw [← card_univ]
      refine Finset.card_bij (fun (c : Col) _ (e : ↥ER) => c e.1) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro c₁ hc₁ c₂ hc₂ heq
        funext e
        by_cases heS : e.1 ⊆ S
        · rw [(mem_filter.mp hc₁).2 e heS, (mem_filter.mp hc₂).2 e heS]
        · exact congrFun heq ⟨e, mem_filter.mpr ⟨mem_univ _, heS⟩⟩
      · intro g _
        refine ⟨fun e => if h : e.1 ⊆ S then b else g ⟨e, mem_filter.mpr ⟨mem_univ _, h⟩⟩,
          mem_filter.mpr ⟨mem_univ _, fun e he => by simp [he]⟩, ?_⟩
        funext ⟨e, heR⟩
        have hnot : ¬ e.1 ⊆ S := (mem_filter.mp heR).2
        simp [hnot]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hER_card]
  let allBad : Finset Col :=
    ((univ : Finset (Fin n)).powersetCard t).biUnion (fun S => bad S false ∪ bad S true)
  have hallBad_lt : allBad.card < (univ : Finset Col).card := by
    have h1 : allBad.card ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard t,
        (bad S false ∪ bad S true).card := card_biUnion_le
    have h2 : ∑ S ∈ (univ : Finset (Fin n)).powersetCard t, (bad S false ∪ bad S true).card ≤
        ∑ _S ∈ (univ : Finset (Fin n)).powersetCard t, (2 * 2 ^ (n.choose 2 - t.choose 2)) := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hScard : S.card = t := (mem_powersetCard.mp hS).2
      calc (bad S false ∪ bad S true).card
          ≤ (bad S false).card + (bad S true).card := card_union_le _ _
        _ = 2 * 2 ^ (n.choose 2 - t.choose 2) := by
            rw [hbad_card S hScard false, hbad_card S hScard true]; ring
    have h3 : (∑ _S ∈ (univ : Finset (Fin n)).powersetCard t, (2 * 2 ^ (n.choose 2 - t.choose 2))) =
        2 * n.choose t * 2 ^ (n.choose 2 - t.choose 2) := by
      rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have htot : (univ : Finset Col).card = 2 ^ (n.choose 2) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        card_powersetCard, card_univ, Fintype.card_fin]
    have htn : t.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 htn_le
    have hpow_split : 2 ^ (t.choose 2) * 2 ^ (n.choose 2 - t.choose 2) = 2 ^ (n.choose 2) := by
      rw [← pow_add, Nat.add_sub_of_le htn]
    have harith := erdos_1947_arith ht
    have hpos : 0 < 2 ^ (n.choose 2 - t.choose 2) := by positivity
    calc allBad.card ≤ 2 * n.choose t * 2 ^ (n.choose 2 - t.choose 2) := h1.trans (h2.trans h3.le)
      _ < 2 ^ (t.choose 2) * 2 ^ (n.choose 2 - t.choose 2) :=
          Nat.mul_lt_mul_of_pos_right harith hpos
      _ = (univ : Finset Col).card := by rw [hpow_split, htot]
  have hne : ((univ : Finset Col) \ allBad).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _)]
    omega
  obtain ⟨c, hc⟩ := hne
  have hc_not : c ∉ allBad := (mem_sdiff.mp hc).2
  refine ⟨fun x y => if h : x ≠ y then c ⟨{x, y}, mem_powersetCard.mpr ⟨subset_univ _, card_pair h⟩⟩ else false, ?_, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [dif_pos hxy, dif_pos hyx]
      congr 1
      apply Subtype.ext
      exact Finset.pair_comm x y
  · intro S hScard b
    have hc_not_bad : c ∉ bad S b := by
      intro hmem
      apply hc_not
      apply mem_biUnion.mpr
      refine ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hScard⟩, ?_⟩
      cases b
      · exact mem_union_left _ hmem
      · exact mem_union_right _ hmem
    have hnot : ¬ ∀ e : ↥E, e.1 ⊆ S → c e = b := by
      intro hall
      exact hc_not_bad (mem_filter.mpr ⟨mem_univ _, hall⟩)
    push Not at hnot
    obtain ⟨⟨p, hpE⟩, hpS, hcp⟩ := hnot
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hpE).2
    refine ⟨x, hpS (by simp), y, hpS (by simp), hxy, ?_⟩
    simpa [dif_pos hxy] using hcp

/- ## Part 2: Erdős–Hajnal (1965) 4-Color 3-Uniform Stepping-Up Lemma -/

private lemma highest_diff_bit {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) :
    ∃ i : Fin N,
      Nat.testBit x.val i.val = false ∧
      Nat.testBit y.val i.val = true ∧
      ∀ j : Fin N, i < j → Nat.testBit x.val j.val = Nat.testBit y.val j.val := by
  let D : Finset (Fin N) := univ.filter (fun i : Fin N => Nat.testBit x.val i.val ≠ Nat.testBit y.val i.val)
  have hDne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hbits : ∀ k : ℕ, Nat.testBit x.val k = Nat.testBit y.val k := by
      intro k
      by_cases hk : k < N
      · by_contra hne
        have : (⟨k, hk⟩ : Fin N) ∈ D := mem_filter.mpr ⟨mem_univ _, hne⟩
        rw [hemp] at this
        exact notMem_empty _ this
      · have hx0 : Nat.testBit x.val k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by omega) (by omega)))
        have hy0 : Nat.testBit y.val k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le y.2 (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hx0, hy0]
    have heq : x.val = y.val := Nat.eq_of_testBit_eq hbits
    exact (ne_of_lt hxy) (Fin.ext heq)
  let i : Fin N := D.max' hDne
  have hiD : i ∈ D := max'_mem D hDne
  have hdiff : Nat.testBit x.val i.val ≠ Nat.testBit y.val i.val := (mem_filter.mp hiD).2
  have hag : ∀ j : Fin N, i < j → Nat.testBit x.val j.val = Nat.testBit y.val j.val := by
    intro j hj
    by_contra hne
    have hjD : j ∈ D := mem_filter.mpr ⟨mem_univ _, hne⟩
    exact (not_le_of_gt hj) (le_max' D j hjD)
  have hlt_bit : Nat.testBit x.val i.val = false ∧ Nat.testBit y.val i.val = true := by
    cases hx : Nat.testBit x.val i.val <;> cases hy : Nat.testBit y.val i.val
    · exact (hdiff (hx.trans hy.symm)).elim
    · exact ⟨rfl, rfl⟩
    · exfalso
      -- If x has bit 1 at i and y has bit 0 at i, while all higher bits agree, then y < x
      have hgt : y.val < x.val := by
        have hdiv_eq : x.val / 2 ^ (i.val + 1) = y.val / 2 ^ (i.val + 1) := by
          apply Nat.eq_of_testBit_eq
          intro k
          rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, add_comm k (i.val + 1)]
          by_cases hk : i.val + 1 + k < N
          · exact hag ⟨i.val + 1 + k, hk⟩ (by simp [Fin.lt_def]; omega)
          · have hx0 : Nat.testBit x.val (i.val + 1 + k) = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by omega) (by omega)))
            have hy0 : Nat.testBit y.val (i.val + 1 + k) = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le y.2 (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [hx0, hy0]
        have hxq : (x.val / 2 ^ i.val) / 2 = x.val / 2 ^ (i.val + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        have hyq : (y.val / 2 ^ i.val) / 2 = y.val / 2 ^ (i.val + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        have hx_bit : (x.val / 2 ^ i.val) % 2 = 1 := by
          simpa [Nat.testBit_eq_decide_div_mod_eq] using hx
        have hy_bit : (y.val / 2 ^ i.val) % 2 = 0 := by
          have hne1 : (y.val / 2 ^ i.val) % 2 ≠ 1 := by
            simpa [Nat.testBit_eq_decide_div_mod_eq] using hy
          omega
        have hx_div : x.val / 2 ^ i.val = 2 * (x.val / 2 ^ (i.val + 1)) + 1 := by
          have := Nat.div_add_mod (x.val / 2 ^ i.val) 2; omega
        have hy_div : y.val / 2 ^ i.val = 2 * (y.val / 2 ^ (i.val + 1)) := by
          have := Nat.div_add_mod (y.val / 2 ^ i.val) 2; omega
        have hlt_div : y.val / 2 ^ i.val < x.val / 2 ^ i.val := by omega
        have h2pos : 0 < 2 ^ i.val := by positivity
        have hx_eq := Nat.div_add_mod x.val (2 ^ i.val)
        have hy_eq := Nat.div_add_mod y.val (2 ^ i.val)
        have hy_mod : y.val % 2 ^ i.val < 2 ^ i.val := Nat.mod_lt y.val h2pos
        have hmul : 2 ^ i.val * (y.val / 2 ^ i.val + 1) ≤ 2 ^ i.val * (x.val / 2 ^ i.val) :=
          Nat.mul_le_mul_left _ hlt_div
        have hmul' : 2 ^ i.val * (y.val / 2 ^ i.val) + 2 ^ i.val ≤ 2 ^ i.val * (x.val / 2 ^ i.val) := by
          simpa [Nat.mul_add_one] using hmul
        omega
      exact (not_lt_of_gt hxy) hgt
    · exact (hdiff (hx.trans hy.symm)).elim
  exact ⟨i, hlt_bit.1, hlt_bit.2, hag⟩

private noncomputable def deltaBit {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) : Fin N :=
  (highest_diff_bit hxy).choose

private lemma deltaBit_spec {N : ℕ} {x y : Fin (2 ^ N)} (hxy : x < y) :
    Nat.testBit x.val (deltaBit hxy).val = false ∧
    Nat.testBit y.val (deltaBit hxy).val = true ∧
    ∀ j : Fin N, deltaBit hxy < j → Nat.testBit x.val j.val = Nat.testBit y.val j.val :=
  (highest_diff_bit hxy).choose_spec

private lemma deltaBit_ne {N : ℕ} {x y z : Fin (2 ^ N)} (hxy : x < y) (hyz : y < z) :
    deltaBit hxy ≠ deltaBit hyz := by
  intro heq
  have h1 := (deltaBit_spec hxy).2.1
  have h2 := (deltaBit_spec hyz).1
  rw [heq] at h1
  exact Bool.false_ne_true (h2.symm.trans h1)

private lemma deltaBit_eq_max {N : ℕ} {x y z : Fin (2 ^ N)} (hxy : x < y) (hyz : y < z) :
    deltaBit (lt_trans hxy hyz) = max (deltaBit hxy) (deltaBit hyz) := by
  have hxz := lt_trans hxy hyz
  let d1 := deltaBit hxy
  let d2 := deltaBit hyz
  let d3 := deltaBit hxz
  have h1 := deltaBit_spec hxy
  have h2 := deltaBit_spec hyz
  have h3 := deltaBit_spec hxz
  have hne : d1 ≠ d2 := deltaBit_ne hxy hyz
  have hle : d3 ≤ max d1 d2 := by
    by_contra hgt
    push Not at hgt
    have hgt1 : d1 < d3 := lt_of_le_of_lt (le_max_left _ _) hgt
    have hgt2 : d2 < d3 := lt_of_le_of_lt (le_max_right _ _) hgt
    have heq := (h1.2.2 d3 hgt1).trans (h2.2.2 d3 hgt2)
    rw [h3.1, h3.2.1] at heq
    exact Bool.false_ne_true heq
  have hge : max d1 d2 ≤ d3 := by
    by_contra hlt
    push Not at hlt
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hmax : max d1 d2 = d2 := max_eq_right h12.le
      rw [hmax] at hlt
      have hx_eq_z := h3.2.2 d2 hlt
      have hx_eq_y := h1.2.2 d2 h12
      rw [h2.1] at hx_eq_y
      rw [h2.2.1] at hx_eq_z
      exact Bool.false_ne_true (hx_eq_y.symm.trans hx_eq_z)
    · have hmax : max d1 d2 = d1 := max_eq_left h21.le
      rw [hmax] at hlt
      have hx_eq_z := h3.2.2 d1 hlt
      have hy_eq_z := h2.2.2 d1 h21
      rw [h1.1] at hx_eq_z
      rw [h1.2.1] at hy_eq_z
      exact Bool.false_ne_true (hx_eq_z.trans hy_eq_z.symm)
  exact le_antisymm hle hge

private lemma erdos_hajnal_step_up_4 {N t : ℕ}
    (f₂ : Fin N → Fin N → Bool) (hsym : ∀ a b, f₂ a b = f₂ b a)
    (hno : ∀ S : Finset (Fin N), S.card = t → ∀ b : Bool, ∃ a ∈ S, ∃ c ∈ S, a ≠ c ∧ f₂ a c ≠ b) :
    ∃ f₄ : Finset (Fin (2 ^ N)) → Fin 4,
      ∀ S : Finset (Fin (2 ^ N)), S.card = t + 1 →
        ∀ b : Fin 4, ∃ e : Finset (Fin (2 ^ N)), e ⊆ S ∧ e.card = 3 ∧ f₄ e ≠ b := by
  let colTriple (x y z : Fin (2 ^ N)) (hxy : x < y) (hyz : y < z) : Fin 4 :=
    let d1 := deltaBit hxy
    let d2 := deltaBit hyz
    if d1 < d2 then
      if f₂ d1 d2 = false then 0 else 1
    else
      if f₂ d1 d2 = false then 2 else 3
  let f₄ : Finset (Fin (2 ^ N)) → Fin 4 := fun e =>
    if h : ∃ x y z, x < y ∧ y < z ∧ e = {x, y, z} then
      let x := h.choose
      let y := h.choose_spec.choose
      let z := h.choose_spec.choose_spec.choose
      colTriple x y z h.choose_spec.choose_spec.choose_spec.1 h.choose_spec.choose_spec.choose_spec.2.1
    else 0
  have hf₄_eq : ∀ (x y z : Fin (2 ^ N)) (hxy : x < y) (hyz : y < z),
      f₄ ({x, y, z} : Finset (Fin (2 ^ N))) = colTriple x y z hxy hyz := by
    intro x y z hxy hyz
    have hex : ∃ x' y' z', x' < y' ∧ y' < z' ∧ ({x, y, z} : Finset (Fin (2 ^ N))) = {x', y', z'} :=
      ⟨x, y, z, hxy, hyz, rfl⟩
    simp only [f₄, dif_pos hex]
    let x' := hex.choose
    let y' := hex.choose_spec.choose
    let z' := hex.choose_spec.choose_spec.choose
    have hx'y' : x' < y' := hex.choose_spec.choose_spec.choose_spec.1
    have hy'z' : y' < z' := hex.choose_spec.choose_spec.choose_spec.2.1
    have hset : ({x, y, z} : Finset (Fin (2 ^ N))) = {x', y', z'} :=
      hex.choose_spec.choose_spec.choose_spec.2.2
    have hxx' : x = x' := by
      have h1 : x ∈ ({x', y', z'} : Finset (Fin (2 ^ N))) := hset ▸ (by simp)
      have h2 : x' ∈ ({x, y, z} : Finset (Fin (2 ^ N))) := hset.symm ▸ (by simp)
      simp only [mem_insert, mem_singleton] at h1 h2
      apply Fin.ext
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        simp only [Fin.ext_iff] at h1 h2 <;>
        have := Fin.lt_def.mp hxy <;> have := Fin.lt_def.mp hyz <;>
        have := Fin.lt_def.mp hx'y' <;> have := Fin.lt_def.mp hy'z' <;> omega
    have hzz' : z = z' := by
      have h1 : z ∈ ({x', y', z'} : Finset (Fin (2 ^ N))) := hset ▸ (by simp)
      have h2 : z' ∈ ({x, y, z} : Finset (Fin (2 ^ N))) := hset.symm ▸ (by simp)
      simp only [mem_insert, mem_singleton] at h1 h2
      apply Fin.ext
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        simp only [Fin.ext_iff] at h1 h2 <;>
        have := Fin.lt_def.mp hxy <;> have := Fin.lt_def.mp hyz <;>
        have := Fin.lt_def.mp hx'y' <;> have := Fin.lt_def.mp hy'z' <;> omega
    have hyy' : y = y' := by
      have h1 : y ∈ ({x', y', z'} : Finset (Fin (2 ^ N))) := hset ▸ (by simp)
      simp only [mem_insert, mem_singleton] at h1
      apply Fin.ext
      rcases h1 with h1 | h1 | h1 <;>
        simp only [Fin.ext_iff] at h1 hxx' hzz' <;>
        have := Fin.lt_def.mp hxy <;> have := Fin.lt_def.mp hyz <;>
        have := Fin.lt_def.mp hx'y' <;> have := Fin.lt_def.mp hy'z' <;> omega
    have hcongr : ∀ {a b c a' b' c' : Fin (2 ^ N)} (hab : a < b) (hbc : b < c)
        (ha'b' : a' < b') (hb'c' : b' < c'),
        a = a' → b = b' → c = c' →
        colTriple a' b' c' ha'b' hb'c' = colTriple a b c hab hbc := by
      rintro a b c _ _ _ hab hbc _ _ rfl rfl rfl; rfl
    exact hcongr hxy hyz hx'y' hy'z' hxx' hyy' hzz'
  refine ⟨f₄, ?_⟩
  intro S hScard b
  by_contra hmono
  push Not at hmono
  let L := S.sort (· ≤ ·)
  have hLlen : L.length = t + 1 := by rw [Finset.length_sort, hScard]
  have hLpw : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hLnd : L.Nodup := S.sort_nodup (· ≤ ·)
  let x (i : Fin (t + 1)) : Fin (2 ^ N) := L[i.val]'(by omega)
  have hx_mem : ∀ i : Fin (t + 1), x i ∈ S := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := L) (n := i.val) (by omega))
  have hx_lt : ∀ i j : Fin (t + 1), i < j → x i < x j := by
    intro i j hij
    have hle : x i ≤ x j := List.pairwise_iff_getElem.mp hLpw i.val j.val (by omega) (by omega) hij
    have hne : x i ≠ x j := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hLnd).mp heq
      exact (ne_of_lt hij) (Fin.ext this)
    exact lt_of_le_of_ne hle hne
  have htriple_col : ∀ (i j k : Fin (t + 1)) (hij : i < j) (hjk : j < k),
      colTriple (x i) (x j) (x k) (hx_lt i j hij) (hx_lt j k hjk) = b := by
    intro i j k hij hjk
    rw [← hf₄_eq (x i) (x j) (x k) (hx_lt i j hij) (hx_lt j k hjk)]
    apply hmono {x i, x j, x k}
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact hx_mem _
    · rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨ne_of_lt (hx_lt i j hij), ne_of_lt (hx_lt i k (lt_trans hij hjk))⟩),
        card_pair (ne_of_lt (hx_lt j k hjk))]
  let d (i : Fin t) : Fin N :=
    deltaBit (hx_lt ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp [Fin.lt_def]))
  have hdelta_range : ∀ (p q : ℕ) (hp : p < q) (hq : q < t + 1),
      (∀ i : Fin (t - 1), d ⟨i.val, by omega⟩ < d ⟨i.val + 1, by omega⟩) →
      deltaBit (hx_lt ⟨p, by omega⟩ ⟨q, hq⟩ (by simp [Fin.lt_def, hp])) = d ⟨q - 1, by omega⟩ := by
    intro p q hp hq hinc
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hpq : p = q
      · subst hpq; rfl
      · have hpq' : p < q := by omega
        have heq := deltaBit_eq_max
          (hx_lt ⟨p, by omega⟩ ⟨q, by omega⟩ (by simp [Fin.lt_def, hpq']))
          (hx_lt ⟨q, by omega⟩ ⟨q + 1, hq⟩ (by simp [Fin.lt_def]))
        rw [heq, ih hpq' (by omega) hinc]
        have hstep : d ⟨q - 1, by omega⟩ < d ⟨q, by omega⟩ := by
          have := hinc ⟨q - 1, by omega⟩
          simpa [show q - 1 + 1 = q by omega] using this
        exact max_eq_right hstep.le
  have hdelta_range_dec : ∀ (p q : ℕ) (hp : p < q) (hq : q < t + 1),
      (∀ i : Fin (t - 1), d ⟨i.val + 1, by omega⟩ < d ⟨i.val, by omega⟩) →
      deltaBit (hx_lt ⟨p, by omega⟩ ⟨q, hq⟩ (by simp [Fin.lt_def, hp])) = d ⟨p, by omega⟩ := by
    intro p q hp hq hdec
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hpq : p = q
      · subst hpq; rfl
      · have hpq' : p < q := by omega
        have heq := deltaBit_eq_max
          (hx_lt ⟨p, by omega⟩ ⟨q, by omega⟩ (by simp [Fin.lt_def, hpq']))
          (hx_lt ⟨q, by omega⟩ ⟨q + 1, hq⟩ (by simp [Fin.lt_def]))
        rw [heq, ih hpq' (by omega) hdec]
        have hstep : d ⟨q, by omega⟩ < d ⟨p, by omega⟩ := by
          have haux : ∀ (r : ℕ) (hrp : p < r) (hrt : r < t), d ⟨r, hrt⟩ < d ⟨p, by omega⟩ := by
            intro r
            induction r with
            | zero => intro hrp _; omega
            | succ r ih2 =>
              intro hrp hrt
              have h1 : d ⟨r + 1, hrt⟩ < d ⟨r, by omega⟩ := hdec ⟨r, by omega⟩
              by_cases hpr : p = r
              · subst hpr; exact h1
              · exact lt_trans h1 (ih2 (by omega) (by omega))
          exact haux q hpq' (by omega)
        exact max_eq_left hstep.le
  have hinc_inj : (∀ i : Fin (t - 1), d ⟨i.val, by omega⟩ < d ⟨i.val + 1, by omega⟩) →
      Function.Injective d := by
    intro hinc
    have hlt : ∀ a b : Fin t, a < b → d a < d b := by
      intro a b hab
      obtain ⟨k, hk⟩ : ∃ k, b.val = a.val + 1 + k := ⟨b.val - a.val - 1, by omega⟩
      induction k generalizing b with
      | zero =>
        have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]; exact hinc ⟨a.val, by omega⟩
      | succ k ih =>
        have h1 : d a < d ⟨a.val + 1 + k, by omega⟩ := ih ⟨a.val + 1 + k, by omega⟩ (by simp [Fin.lt_def]; omega) rfl
        have h2 : d ⟨a.val + 1 + k, by omega⟩ < d ⟨a.val + 1 + k + 1, by omega⟩ := hinc ⟨a.val + 1 + k, by omega⟩
        have hb : b = ⟨a.val + 1 + k + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]; exact lt_trans h1 h2
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (ne_of_lt (hlt i j h)) hij
    · exact (ne_of_lt (hlt j i h)) hij.symm
  have hdec_inj : (∀ i : Fin (t - 1), d ⟨i.val + 1, by omega⟩ < d ⟨i.val, by omega⟩) →
      Function.Injective d := by
    intro hdec
    have hgt : ∀ a b : Fin t, a < b → d b < d a := by
      intro a b hab
      obtain ⟨k, hk⟩ : ∃ k, b.val = a.val + 1 + k := ⟨b.val - a.val - 1, by omega⟩
      induction k generalizing b with
      | zero =>
        have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]; exact hdec ⟨a.val, by omega⟩
      | succ k ih =>
        have h1 : d ⟨a.val + 1 + k, by omega⟩ < d a := ih ⟨a.val + 1 + k, by omega⟩ (by simp [Fin.lt_def]; omega) rfl
        have h2 : d ⟨a.val + 1 + k + 1, by omega⟩ < d ⟨a.val + 1 + k, by omega⟩ := hdec ⟨a.val + 1 + k, by omega⟩
        have hb : b = ⟨a.val + 1 + k + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]; exact lt_trans h2 h1
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (ne_of_lt (hgt i j h)) hij.symm
    · exact (ne_of_lt (hgt j i h)) hij
  fin_cases b
  · -- b = 0: d is strictly increasing and f₂ (d i) (d j) = false
    have hinc : ∀ i : Fin (t - 1), d ⟨i.val, by omega⟩ < d ⟨i.val + 1, by omega⟩ := by
      intro i
      have hc := htriple_col ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      dsimp only [colTriple] at hc
      split_ifs at hc with hlt
      · exact hlt
      · simp at hc
      · simp at hc
      · simp at hc
    have hdinj : Function.Injective d := hinc_inj hinc
    let Dset : Finset (Fin N) := (univ : Finset (Fin t)).image d
    have hDcard : Dset.card = t := by
      rw [card_image_of_injective _ hdinj, card_univ, Fintype.card_fin]
    obtain ⟨u, hu, w, hw, huw, hne_col⟩ := hno Dset hDcard false
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    have hij_ne : i ≠ j := fun h => huw (congrArg d h)
    have hf2_false : ∀ a c : Fin t, a < c → f₂ (d a) (d c) = false := by
      intro a c hac
      have hc := htriple_col ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def, hac])
      have hd2 := hdelta_range (a.val + 1) (c.val + 1) (by omega) (by omega) hinc
      dsimp only [colTriple] at hc
      rw [hd2] at hc
      split_ifs at hc with _ hcol
      · exact hcol
      · simp at hc
      · simp at hc
      · simp at hc
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact hne_col (hf2_false i j hij)
    · exact hne_col (by rw [hsym]; exact hf2_false j i hji)
  · -- b = 1: d is strictly increasing and f₂ (d i) (d j) = true
    have hinc : ∀ i : Fin (t - 1), d ⟨i.val, by omega⟩ < d ⟨i.val + 1, by omega⟩ := by
      intro i
      have hc := htriple_col ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      dsimp only [colTriple] at hc
      split_ifs at hc with hlt
      · exact hlt
      · exact hlt
      · simp at hc
      · simp at hc
    have hdinj : Function.Injective d := hinc_inj hinc
    let Dset : Finset (Fin N) := (univ : Finset (Fin t)).image d
    have hDcard : Dset.card = t := by
      rw [card_image_of_injective _ hdinj, card_univ, Fintype.card_fin]
    obtain ⟨u, hu, w, hw, huw, hne_col⟩ := hno Dset hDcard true
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    have hij_ne : i ≠ j := fun h => huw (congrArg d h)
    have hf2_true : ∀ a c : Fin t, a < c → f₂ (d a) (d c) = true := by
      intro a c hac
      have hc := htriple_col ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def, hac])
      have hd2 := hdelta_range (a.val + 1) (c.val + 1) (by omega) (by omega) hinc
      dsimp only [colTriple] at hc
      rw [hd2] at hc
      split_ifs at hc with _ hcol
      · simp at hc
      · exact Bool.eq_true_of_not_eq_false hcol
      · simp at hc
      · simp at hc
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact hne_col (hf2_true i j hij)
    · exact hne_col (by rw [hsym]; exact hf2_true j i hji)
  · -- b = 2: d is strictly decreasing and f₂ (d i) (d j) = false
    have hdec : ∀ i : Fin (t - 1), d ⟨i.val + 1, by omega⟩ < d ⟨i.val, by omega⟩ := by
      intro i
      have hc := htriple_col ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      have hne_d := deltaBit_ne
        (hx_lt ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp [Fin.lt_def]))
        (hx_lt ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩ (by simp [Fin.lt_def]))
      dsimp only [colTriple] at hc
      split_ifs at hc with hlt
      · simp at hc
      · simp at hc
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne_d.symm
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne_d.symm
    have hdinj : Function.Injective d := hdec_inj hdec
    let Dset : Finset (Fin N) := (univ : Finset (Fin t)).image d
    have hDcard : Dset.card = t := by
      rw [card_image_of_injective _ hdinj, card_univ, Fintype.card_fin]
    obtain ⟨u, hu, w, hw, huw, hne_col⟩ := hno Dset hDcard false
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    have hij_ne : i ≠ j := fun h => huw (congrArg d h)
    have hf2_false : ∀ a c : Fin t, a < c → f₂ (d a) (d c) = false := by
      intro a c hac
      have hc := htriple_col ⟨a.val, by omega⟩ ⟨c.val, by omega⟩ ⟨c.val + 1, by omega⟩
        (by simp [Fin.lt_def, hac]) (by simp [Fin.lt_def])
      have hd1 := hdelta_range_dec a.val c.val hac (by omega) hdec
      dsimp only [colTriple] at hc
      rw [hd1] at hc
      split_ifs at hc with _ _ hcol
      · simp at hc
      · simp at hc
      · exact hcol
      · simp at hc
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact hne_col (hf2_false i j hij)
    · exact hne_col (by rw [hsym]; exact hf2_false j i hji)
  · -- b = 3: d is strictly decreasing and f₂ (d i) (d j) = true
    have hdec : ∀ i : Fin (t - 1), d ⟨i.val + 1, by omega⟩ < d ⟨i.val, by omega⟩ := by
      intro i
      have hc := htriple_col ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      have hne_d := deltaBit_ne
        (hx_lt ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp [Fin.lt_def]))
        (hx_lt ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩ (by simp [Fin.lt_def]))
      dsimp only [colTriple] at hc
      split_ifs at hc with hlt
      · simp at hc
      · simp at hc
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne_d.symm
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne_d.symm
    have hdinj : Function.Injective d := hdec_inj hdec
    let Dset : Finset (Fin N) := (univ : Finset (Fin t)).image d
    have hDcard : Dset.card = t := by
      rw [card_image_of_injective _ hdinj, card_univ, Fintype.card_fin]
    obtain ⟨u, hu, w, hw, huw, hne_col⟩ := hno Dset hDcard true
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    have hij_ne : i ≠ j := fun h => huw (congrArg d h)
    have hf2_true : ∀ a c : Fin t, a < c → f₂ (d a) (d c) = true := by
      intro a c hac
      have hc := htriple_col ⟨a.val, by omega⟩ ⟨c.val, by omega⟩ ⟨c.val + 1, by omega⟩
        (by simp [Fin.lt_def, hac]) (by simp [Fin.lt_def])
      have hd1 := hdelta_range_dec a.val c.val hac (by omega) hdec
      dsimp only [colTriple] at hc
      rw [hd1] at hc
      split_ifs at hc with _ _ hcol
      · simp at hc
      · simp at hc
      · simp at hc
      · exact Bool.eq_true_of_not_eq_false hcol
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact hne_col (hf2_true i j hij)
    · exact hne_col (by rw [hsym]; exact hf2_true j i hji)

/- ## Part 3: 3-Uniform 2-Color Ramsey Finiteness (`hypergraphRamsey` Nonemptiness) -/

private lemma ramsey2_bool_aux : ∀ s : ℕ, ∀ a b m : ℕ,
    a + b = s → 2 ^ s ≤ m →
    ∀ f : Fin m → Fin m → Bool, (∀ x y, f x y = f y x) →
    ∃ col : Bool, ∃ S : Finset (Fin m), S.card = (if col then b else a) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y = col := by
  intro s
  induction s with
  | zero =>
    intro a b m hs _ _ _
    exact ⟨false, ∅, by simp; omega, by simp⟩
  | succ s ih =>
    intro a b m hs hm f hsym
    by_cases ha0 : a = 0
    · exact ⟨false, ∅, by simp [ha0], by simp⟩
    by_cases hb0 : b = 0
    · exact ⟨true, ∅, by simp [hb0], by simp⟩
    have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
    let v : Fin m := ⟨0, hm_pos⟩
    let U := (univ : Finset (Fin m)).erase v
    let C0 := U.filter (fun w => f v w = false)
    let C1 := U.filter (fun w => f v w = true)
    have hsum : C0.card + C1.card = m - 1 := by
      have hdisj : Disjoint C0 C1 := by
        rw [Finset.disjoint_left]; intro w h0 h1
        exact Bool.false_ne_true ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2)
      have hunion : C0 ∪ C1 = U := by
        ext w; simp only [C0, C1, mem_union, mem_filter]
        constructor
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
        · intro hw; cases h : f v w <;> simp [hw]
      rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ v),
        card_univ, Fintype.card_fin]
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    by_cases h0 : 2 ^ s ≤ C0.card
    · let eqW : ↥C0 ≃ Fin C0.card := Fintype.equivFinOfCardEq (by simp)
      let e : Fin C0.card ↪ Fin m := eqW.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ C0))
      obtain ⟨col, S', hScard, hSmono⟩ := ih (a - 1) b C0.card (by omega) h0
        (fun x y => f (e x) (e y)) (fun x y => hsym _ _)
      have hv_not : v ∉ S'.image e := by
        intro hv; obtain ⟨i, _, hi⟩ := mem_image.mp hv
        exact (mem_erase.mp (mem_filter.mp (eqW.symm i).2).1).1 hi
      cases col
      · refine ⟨false, insert v (S'.image e), ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at hScard ⊢
          rw [card_insert_of_notMem hv_not, card_image_of_injective _ e.injective, hScard]; omega
        · intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact (hxy rfl).elim
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hy'
            exact (mem_filter.mp (eqW.symm i).2).2
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hx'
            rw [hsym]; exact (mem_filter.mp (eqW.symm i).2).2
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hy'
            exact hSmono i hi j hj (fun h => hxy (congrArg e h))
      · refine ⟨true, S'.image e, ?_, ?_⟩
        · simp only [↓reduceIte] at hScard ⊢
          rw [card_image_of_injective _ e.injective, hScard]
        · intro x hx y hy hxy
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
          exact hSmono i hi j hj (fun h => hxy (congrArg e h))
    · have h1 : 2 ^ s ≤ C1.card := by omega
      let eqW : ↥C1 ≃ Fin C1.card := Fintype.equivFinOfCardEq (by simp)
      let e : Fin C1.card ↪ Fin m := eqW.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ C1))
      obtain ⟨col, S', hScard, hSmono⟩ := ih a (b - 1) C1.card (by omega) h1
        (fun x y => f (e x) (e y)) (fun x y => hsym _ _)
      have hv_not : v ∉ S'.image e := by
        intro hv; obtain ⟨i, _, hi⟩ := mem_image.mp hv
        exact (mem_erase.mp (mem_filter.mp (eqW.symm i).2).1).1 hi
      cases col
      · refine ⟨false, S'.image e, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at hScard ⊢
          rw [card_image_of_injective _ e.injective, hScard]
        · intro x hx y hy hxy
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
          exact hSmono i hi j hj (fun h => hxy (congrArg e h))
      · refine ⟨true, insert v (S'.image e), ?_, ?_⟩
        · simp only [↓reduceIte] at hScard ⊢
          rw [card_insert_of_notMem hv_not, card_image_of_injective _ e.injective, hScard]; omega
        · intro x hx y hy hxy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact (hxy rfl).elim
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hy'
            exact (mem_filter.mp (eqW.symm i).2).2
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hx'
            rw [hsym]; exact (mem_filter.mp (eqW.symm i).2).2
          · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hy'
            exact hSmono i hi j hj (fun h => hxy (congrArg e h))

private lemma erdos_rado_step_down_bool (t m : ℕ) (hm : 2 ^ (t * t) ≤ m)
    (g : Finset (Fin m) → Bool) :
    ∀ j : ℕ, j ≤ t →
      ∃ (v : Fin j ↪ Fin m) (U : Finset (Fin m)),
        2 ^ (t * t - j * t) ≤ U.card ∧
        (∀ i : Fin j, v i ∉ U) ∧
        (∀ (a b : Fin j), a < b → ∀ w₁ ∈ U, ∀ w₂ ∈ U,
          g ({v a, v b, w₁} : Finset (Fin m)) = g ({v a, v b, w₂} : Finset (Fin m))) ∧
        (∀ (a b c : Fin j), a < b → b < c → ∀ w ∈ U,
          g ({v a, v b, v c} : Finset (Fin m)) = g ({v a, v b, w} : Finset (Fin m))) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, univ, ?_, fun i => i.elim0,
      fun a => a.elim0, fun a => a.elim0⟩
    simpa using hm
  | succ j ih =>
    intro hjt
    obtain ⟨v, U, hUcard, hdisj, hpair, htri⟩ := ih (by omega)
    have hUpos : 0 < U.card := lt_of_lt_of_le (Nat.one_le_pow _ 2 (by omega)) hUcard
    obtain ⟨x, hxU⟩ := Finset.card_pos.mp hUpos
    let U' : Finset (Fin m) := U.erase x
    let pat (w : Fin m) : Fin j → Bool := fun i => g ({v i, x, w} : Finset (Fin m))
    let fib (p : Fin j → Bool) : Finset (Fin m) := U'.filter (fun w => pat w = p)
    have hsum : ∑ p : Fin j → Bool, (fib p).card = U'.card := by
      rw [← card_biUnion]
      · congr 1; ext w
        simp only [fib, mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨pat w, hw, rfl⟩⟩
      · intro p₁ _ p₂ _ hp; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro w hw1 hw2; exact hp ((mem_filter.mp hw1).2.symm.trans (mem_filter.mp hw2).2)
    have hU'card : U'.card = U.card - 1 := card_erase_of_mem hxU
    let B : ℕ := 2 ^ (t * t - (j + 1) * t)
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ 2 (by omega)
    have hmul_bound : 2 ^ j * B + 1 ≤ U.card := by
      have hstep : t * t - j * t = t + (t * t - (j + 1) * t) := by
        have h1 : (j + 1) * t ≤ t * t := Nat.mul_le_mul_right t hjt
        have h2 : j * t + t = (j + 1) * t := by ring
        omega
      have hpow : 2 ^ (t * t - j * t) = 2 ^ t * B := by rw [hstep, pow_add]
      have h2j_lt : 2 ^ j + 1 ≤ 2 ^ t := by
        have h1 : 2 ^ (j + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hjt
        have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        have h3 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
        omega
      calc 2 ^ j * B + 1 ≤ 2 ^ j * B + B := by omega
        _ = (2 ^ j + 1) * B := by ring
        _ ≤ 2 ^ t * B := Nat.mul_le_mul_right B h2j_lt
        _ = 2 ^ (t * t - j * t) := hpow.symm
        _ ≤ U.card := hUcard
    have hex : ∃ p : Fin j → Bool, B ≤ (fib p).card := by
      by_contra hno
      push Not at hno
      have hle : ∑ p : Fin j → Bool, (fib p).card ≤ ∑ _p : Fin j → Bool, (B - 1) :=
        Finset.sum_le_sum fun p _ => by have := hno p; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul] at hle
      have hcard_lt : 2 ^ j * (B - 1) < U'.card := by
        have h1 : 2 ^ j * (B - 1) + 2 ^ j = 2 ^ j * B := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hB_pos]
        have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
        omega
      omega
    obtain ⟨p, hp⟩ := hex
    let W := fib p
    have hW_sub_U : W ⊆ U := (filter_subset _ _).trans (erase_subset x U)
    let v'fun : Fin (j + 1) → Fin m := fun i => if h : i.val < j then v ⟨i.val, h⟩ else x
    have hv'inj : Function.Injective v'fun := by
      intro a b hab
      by_cases ha : a.val < j <;> by_cases hb : b.val < j
      · simp only [v'fun, dif_pos ha, dif_pos hb] at hab
        have := congrArg Fin.val (v.injective hab)
        exact Fin.ext this
      · simp only [v'fun, dif_pos ha, dif_neg hb] at hab
        exact (hdisj ⟨a.val, ha⟩ (hab ▸ hxU)).elim
      · simp only [v'fun, dif_neg ha, dif_pos hb] at hab
        exact (hdisj ⟨b.val, hb⟩ (hab.symm ▸ hxU)).elim
      · exact Fin.ext (by omega)
    let v' : Fin (j + 1) ↪ Fin m := ⟨v'fun, hv'inj⟩
    refine ⟨v', W, hp, ?_, ?_, ?_⟩
    · intro i hiW
      by_cases hi : i.val < j
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos hi] at hiW
        exact hdisj ⟨i.val, hi⟩ (hW_sub_U hiW)
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_neg hi] at hiW
        exact (mem_erase.mp (mem_filter.mp hiW).1).1 rfl
    · intro a b hab w₁ hw₁ w₂ hw₂
      have ha : a.val < j := by omega
      by_cases hb : b.val < j
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos ha, dif_pos hb]
        exact hpair ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab w₁ (hW_sub_U hw₁) w₂ (hW_sub_U hw₂)
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos ha, dif_neg hb]
        have h1 : pat w₁ ⟨a.val, ha⟩ = p ⟨a.val, ha⟩ := congrFun (mem_filter.mp hw₁).2 _
        have h2 : pat w₂ ⟨a.val, ha⟩ = p ⟨a.val, ha⟩ := congrFun (mem_filter.mp hw₂).2 _
        exact h1.trans h2.symm
    · intro a b c hab hbc w hw
      have ha : a.val < j := by omega
      have hb : b.val < j := by omega
      by_cases hc : c.val < j
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos ha, dif_pos hb, dif_pos hc]
        exact htri ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ hab hbc w (hW_sub_U hw)
      · simp only [v', Function.Embedding.coeFn_mk, v'fun, dif_pos ha, dif_pos hb, dif_neg hc]
        exact hpair ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab x hxU w (hW_sub_U hw)

private lemma hasRamsey3_exists (n : ℕ) :
    ∃ m : ℕ, ∀ c : Finset (Fin m) → Bool,
      ∃ S : Finset (Fin m), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = color := by
  let t : ℕ := 2 ^ (2 * n)
  refine ⟨2 ^ (t * t), fun g => ?_⟩
  obtain ⟨v, U, hUcard, _, _, htri⟩ := erdos_rado_step_down_bool t (2 ^ (t * t)) le_rfl g t le_rfl
  have hUpos : 0 < U.card := lt_of_lt_of_le (Nat.one_le_pow _ 2 (by omega)) hUcard
  obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hUpos
  let f : Fin t → Fin t → Bool := fun a b =>
    if a < b then g ({v a, v b, w0} : Finset _)
    else if b < a then g ({v b, v a, w0} : Finset _)
    else false
  have hsym : ∀ a b, f a b = f b a := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [f, h, not_lt_of_gt h]
    · simp [f]
    · simp [f, h, not_lt_of_gt h]
  obtain ⟨col, S0, hS0card, hS0mono⟩ := ramsey2_bool_aux (2 * n) n n t (by omega) le_rfl f hsym
  have hS0n : S0.card = n := by cases col <;> simpa using hS0card
  refine ⟨S0.image v, by rw [card_image_of_injective S0 v.injective, hS0n], col, ?_⟩
  intro e heSub heCard
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp heCard
  obtain ⟨a, haS, rfl⟩ := mem_image.mp (heSub (by simp : x ∈ ({x, y, z} : Finset _)))
  obtain ⟨b, hbS, rfl⟩ := mem_image.mp (heSub (by simp : y ∈ ({v a, y, z} : Finset _)))
  obtain ⟨c, hcS, rfl⟩ := mem_image.mp (heSub (by simp : z ∈ ({v a, v b, z} : Finset _)))
  have hab_ne : a ≠ b := fun h => hxy (congrArg v h)
  have hac_ne : a ≠ c := fun h => hxz (congrArg v h)
  have hbc_ne : b ≠ c := fun h => hyz (congrArg v h)
  have hord : ∀ (i j k : Fin t), i ∈ S0 → j ∈ S0 → k ∈ S0 →
      i < j → j < k → g ({v i, v j, v k} : Finset _) = col := by
    intro i j k hi hj _ hij hjk
    rw [htri i j k hij hjk w0 hw0]
    simpa [f, hij] using hS0mono i hi j hj (ne_of_lt hij)
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
    · exact hord a b c haS hbS hcS hab hbc
    · rcases lt_or_gt_of_ne hac_ne with hac | hca
      · rw [show ({v a, v b, v c} : Finset _) = {v a, v c, v b} by ext u; simp; tauto]
        exact hord a c b haS hcS hbS hac hcb
      · rw [show ({v a, v b, v c} : Finset _) = {v c, v a, v b} by ext u; simp; tauto]
        exact hord c a b hcS haS hbS hca hab
  · rcases lt_or_gt_of_ne hac_ne with hac | hca
    · rw [show ({v a, v b, v c} : Finset _) = {v b, v a, v c} by ext u; simp; tauto]
      exact hord b a c hbS haS hcS hba hac
    · rcases lt_or_gt_of_ne hbc_ne with hbc | hcb
      · rw [show ({v a, v b, v c} : Finset _) = {v b, v c, v a} by ext u; simp; tauto]
        exact hord b c a hbS hcS haS hbc hca
      · rw [show ({v a, v b, v c} : Finset _) = {v c, v b, v a} by ext u; simp; tauto]
        exact hord c b a hcS hbS haS hcb hba

private lemma le_hypergraphRamsey_of_avoiding {M n : ℕ}
    (c : Finset (Fin M) → Bool)
    (havoid : ∀ S : Finset (Fin M), S.card = n →
      ∀ b : Bool, ∃ e : Finset (Fin M), e ⊆ S ∧ e.card = 3 ∧ c e ≠ b) :
    M ≤ hypergraphRamsey 3 n := by
  unfold hypergraphRamsey
  apply le_csInf (hasRamsey3_exists n)
  intro m hm
  by_contra hlt
  push Not at hlt
  have hle : m ≤ M := le_of_lt hlt
  let emb : Fin m ↪ Fin M := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  obtain ⟨S, hScard, b, hSmono⟩ := hm (fun e => c (e.image emb))
  obtain ⟨e', he'sub, he'card, he'ne⟩ := havoid (S.image emb)
    (by rw [card_image_of_injective S emb.injective, hScard]) b
  let e : Finset (Fin m) := S.filter (fun x => emb x ∈ e')
  have he_img : e.image emb = e' := by
    ext y
    simp only [e, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxe'⟩, rfl⟩; exact hxe'
    · intro hy
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp (he'sub hy)
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
  have he_card : e.card = 3 := by
    have := congrArg Finset.card he_img
    rw [card_image_of_injective e emb.injective, he'card] at this
    exact this
  have hcol := hSmono e (filter_subset _ _) he_card
  rw [he_img] at hcol
  exact he'ne hcol

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R3.H2 := by
  rintro ⟨C₁, hC₁, h43⟩ ⟨C₂, hC₂, h32⟩
  let C : ℕ := C₂ * C₁
  have hC : 1 ≤ C := Nat.mul_pos (by omega) (by omega)
  refine ⟨6 * C, by omega, 20 * C, ?_⟩
  intro n hn
  let t : ℕ := n / C - 1
  have ht9 : 9 ≤ t := by
    have hdiv : 20 ≤ n / C := (Nat.le_div_iff_mul_le (by omega : 0 < C)).mpr (by omega)
    omega
  have hCt_le : C * (t + 1) ≤ n := by
    have ht1 : t + 1 = n / C := by omega
    rw [ht1]
    exact Nat.mul_div_le n C
  have hexp : n / (6 * C) ≤ t / 3 := by
    have h1 : (6 * C) * (n / (6 * C)) ≤ n := Nat.mul_div_le n (6 * C)
    have h2 : 6 * (n / (6 * C)) ≤ n / C := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < C)).mpr ?_
      calc 6 * (n / (6 * C)) * C = (6 * C) * (n / (6 * C)) := by ring
        _ ≤ n := h1
    omega
  obtain ⟨f₂_base, hsym, hno_base⟩ := erdos_1947_lower t ht9
  have hf₄ := erdos_hajnal_step_up_4 f₂_base hsym hno_base
  have hf₃ := h43 (2 ^ (2 ^ (t / 3))) (t + 1) hf₄
  obtain ⟨f₂, hf₂⟩ := h32 (2 ^ (2 ^ (t / 3))) (C₁ * (t + 1)) hf₃
  have hf₂_n : ∀ S : Finset (Fin (2 ^ (2 ^ (t / 3)))), S.card = n →
      ∀ b : Bool, ∃ e : Finset (Fin (2 ^ (2 ^ (t / 3)))), e ⊆ S ∧ e.card = 3 ∧ f₂ e ≠ b := by
    intro S hScard b
    have hle : C₂ * (C₁ * (t + 1)) ≤ S.card := by
      rw [hScard, ← mul_assoc]; exact hCt_le
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hle
    obtain ⟨e, heS', he3, hene⟩ := hf₂ S' hS'card b
    exact ⟨e, heS'.trans hS'sub, he3, hene⟩
  have hbound : 2 ^ (2 ^ (t / 3)) ≤ hypergraphRamsey 3 n :=
    le_hypergraphRamsey_of_avoiding f₂ hf₂_n
  have hmono : 2 ^ (2 ^ (n / (6 * C))) ≤ 2 ^ (2 ^ (t / 3)) :=
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hexp)
  exact hmono.trans hbound

end OMA.R_Erdos564_erdos_564_R3_H2_R1
