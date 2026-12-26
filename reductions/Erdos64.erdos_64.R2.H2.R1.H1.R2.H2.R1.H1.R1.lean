import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1
import Mathlib

/-
Improved order bounds for a 4-regular C4,C8-free graph containing a triangle.

Let a-b-c be a triangle with pairwise disjoint outer neighbour pairs
A = {a1, a2}, B = {b1, b2}, C = {c1, c2}. By C4-freedom, no edge joins two
distinct pairs or joins a pair vertex to the wrong triangle vertex, and each
outside vertex r ∈ R = V  ({a,b,c} ∪ A ∪ B ∪ C) has at most one neighbour in
each pair. Let m ∈ {0,1,2,3} be the number of pair-edges among
{a1-a2, b1-b2, c1-c2} (equivalently, how many of a, b, c lie in a second
triangle).

1. Edge count: ∑ r ∈ R, deg_P(r) = 18 - 2m.
2. Pair-pair C8 exclusion: for any two pairs (say A, B), we cannot have both
   (a1, b1) and (a2, b2) joined by paths of length 2 through R (else
   a-a1-r1-b1-b-b2-r2-a2-a is a C8), nor both (a1, b2) and (a2, b1). Thus each
   pair of pairs contributes at most 2 common neighbours in R.
3. Bowtie-edge C8 exclusion: if both A and B contain pair-edges (a1-a2 and
   b1-b2), then NO vertex r ∈ R can meet both A and B (else
   a-a1-a2-r-b2-b1-b-c-a is a C8). Thus that pair of pairs contributes 0.
4. For every r ∈ R, deg_P(r) ≤ 1 + (indA r * indB r + indA r * indC r + indB r * indC r).
   Summing over R yields:
     18 - 2m ≤ |R| + pairAB + pairAC + pairBC.
   - m = 0: pair sum ≤ 6  ⇒ |R| ≥ 12 ⇒ |V| ≥ 21.
   - m = 1: pair sum ≤ 6  ⇒ |R| ≥ 10 ⇒ |V| ≥ 19.
   - m = 2: pair sum ≤ 4  ⇒ |R| ≥ 10 ⇒ |V| ≥ 19.
   - m = 3: pair sum = 0  ⇒ |R| ≥ 12 ⇒ |V| ≥ 21.

So every such graph has |V| ≥ 19 (and |V| ≥ 21 when m ∈ {0, 3}), upgrading the
parent bound |V| ≥ 9. The proof splits remaining C8-free graphs into
m ∈ {1, 2} (H1, |V| ≥ 19) and m ∈ {0, 3} (H2, |V| ≥ 21).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H1_R1

open SimpleGraph Finset

private lemma copy_eight {W : Type} (H : SimpleGraph W) (v0 v1 v2 v3 v4 v5 v6 v7 : W)
    (h01 : H.Adj v0 v1) (h12 : H.Adj v1 v2) (h23 : H.Adj v2 v3) (h34 : H.Adj v3 v4)
    (h45 : H.Adj v4 v5) (h56 : H.Adj v5 v6) (h67 : H.Adj v6 v7) (h70 : H.Adj v7 v0)
    (nd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List W).Nodup) : cycleGraph 8 ⊑ H := by
  let f : ℕ → W := fun n =>
    match n % 8 with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
    | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7
  apply OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2.copy_of_periodic H 8 (by omega) f
  · intro n; simp [f, Nat.add_mod_right]
  · intro n
    have hen : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    obtain h | h | h | h | h | h | h | h :
        n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
    all_goals simp [f, hen, h, h01, h12, h23, h34, h45, h56, h67, h70]
  · intro i j hi hj hij
    have hf : ∀ k : ℕ, k < 8 → f k = ([v0, v1, v2, v3, v4, v5, v6, v7] : List W).getD k v0 := by
      intro k hk; interval_cases k <;> simp [f]
    rw [hf i hi, hf j hj] at hij
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)] at hij
    have := (List.nodup_iff_injective_getElem.mp nd) (a₁ := ⟨i, by simp; omega⟩) (a₂ := ⟨j, by simp; omega⟩) hij
    simp only [Fin.ext_iff] at this
    exact this

private lemma outer_pair_exists {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v = 4) {u v w : W} (huv : H.Adj u v) (hvw : H.Adj v w) (hwu : H.Adj w u) :
    ∃ x y : W, x ≠ y ∧ x ≠ v ∧ x ≠ w ∧ y ≠ v ∧ y ≠ w ∧ H.Adj u x ∧ H.Adj u y ∧
      ((H.neighborFinset u).erase v).erase w = {x, y} := by
  classical
  have hvN : v ∈ H.neighborFinset u := (H.mem_neighborFinset u v).mpr huv
  have hwN : w ∈ H.neighborFinset u := (H.mem_neighborFinset u w).mpr hwu.symm
  have hwE : w ∈ (H.neighborFinset u).erase v := mem_erase.mpr ⟨(H.ne_of_adj hvw).symm, hwN⟩
  have hcard : (((H.neighborFinset u).erase v).erase w).card = 2 := by
    rw [card_erase_of_mem hwE, card_erase_of_mem hvN, card_neighborFinset_eq_degree, hdeg u]
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hcard
  have hx : x ∈ ((H.neighborFinset u).erase v).erase w := heq ▸ mem_insert_self x {y}
  have hy : y ∈ ((H.neighborFinset u).erase v).erase w := heq ▸ mem_insert_of_mem (mem_singleton_self y)
  refine ⟨x, y, hxy,
    (mem_erase.mp (mem_of_mem_erase hx)).1, (mem_erase.mp hx).1,
    (mem_erase.mp (mem_of_mem_erase hy)).1, (mem_erase.mp hy).1,
    (H.mem_neighborFinset u x).mp (mem_of_mem_erase (mem_of_mem_erase hx)),
    (H.mem_neighborFinset u y).mp (mem_of_mem_erase (mem_of_mem_erase hy)), heq⟩

private lemma pair_sum_le_two {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ cycleGraph 8 ⊑ H)
    {a b c a1 a2 b1 b2 : W} (R : Finset W)
    (hR : ∀ r ∈ R, r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ a1 ∧ r ≠ a2 ∧ r ≠ b1 ∧ r ≠ b2)
    (_hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (haa1 : H.Adj a a1) (haa2 : H.Adj a a2) (hbb1 : H.Adj b b1) (hbb2 : H.Adj b b2)
    (ha1b1 : a1 ≠ b1) (ha1b2 : a1 ≠ b2) (ha2b1 : a2 ≠ b1) (ha2b2 : a2 ≠ b2)
    (ha12 : a1 ≠ a2) (hb12 : b1 ≠ b2)
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (haa1_ne : a ≠ a1) (haa2_ne : a ≠ a2) (hab1_ne : a ≠ b1) (hab2_ne : a ≠ b2)
    (hba1_ne : b ≠ a1) (hba2_ne : b ≠ a2) (hbb1_ne : b ≠ b1) (hbb2_ne : b ≠ b2)
    (hca1_ne : c ≠ a1) (hca2_ne : c ≠ a2) (hcb1_ne : c ≠ b1) (hcb2_ne : c ≠ b2) :
    ((R.filter (fun r => (H.Adj r a1 ∨ H.Adj r a2) ∧ (H.Adj r b1 ∨ H.Adj r b2))).card ≤ 2) ∧
    (H.Adj a1 a2 → H.Adj b1 b2 →
      (R.filter (fun r => (H.Adj r a1 ∨ H.Adj r a2) ∧ (H.Adj r b1 ∨ H.Adj r b2))).card = 0) := by
  classical
  have hbowtie : H.Adj a1 a2 → H.Adj b1 b2 →
      (R.filter (fun r => (H.Adj r a1 ∨ H.Adj r a2) ∧ (H.Adj r b1 ∨ H.Adj r b2))).card = 0 := by
    intro hA12 hB12
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr ⟨hA, hB⟩
    obtain ⟨hra, hrb, hrc, hra1, hra2, hrb1, hrb2⟩ := hR r hr
    rcases hA with h1 | h1 <;> rcases hB with h2 | h2
    · exact hno8 (copy_eight H a a2 a1 r b1 b2 b c haa2 hA12.symm h1.symm h2 hB12 hbb2.symm hbc hca
        (by simp [hab_ne, hca_ne.symm, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne,
                  hca1_ne, hca2_ne, hcb1_ne, hcb2_ne, ha12, hb12, ha1b1, ha1b2, ha2b1, ha2b2,
                  hra, hrb, hrc, hra1, hra2, hrb1, hrb2, hbc_ne, Ne.symm]))
    · exact hno8 (copy_eight H a a2 a1 r b2 b1 b c haa2 hA12.symm h1.symm h2 hB12.symm hbb1.symm hbc hca
        (by simp [hab_ne, hca_ne.symm, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne,
                  hca1_ne, hca2_ne, hcb1_ne, hcb2_ne, ha12, hb12, ha1b1, ha1b2, ha2b1, ha2b2,
                  hra, hrb, hrc, hra1, hra2, hrb1, hrb2, hbc_ne, Ne.symm]))
    · exact hno8 (copy_eight H a a1 a2 r b1 b2 b c haa1 hA12 h1.symm h2 hB12 hbb2.symm hbc hca
        (by simp [hab_ne, hca_ne.symm, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne,
                  hca1_ne, hca2_ne, hcb1_ne, hcb2_ne, ha12, hb12, ha1b1, ha1b2, ha2b1, ha2b2,
                  hra, hrb, hrc, hra1, hra2, hrb1, hrb2, hbc_ne, Ne.symm]))
    · exact hno8 (copy_eight H a a1 a2 r b2 b1 b c haa1 hA12 h1.symm h2 hB12.symm hbb1.symm hbc hca
        (by simp [hab_ne, hca_ne.symm, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne,
                  hca1_ne, hca2_ne, hcb1_ne, hcb2_ne, ha12, hb12, ha1b1, ha1b2, ha2b1, ha2b2,
                  hra, hrb, hrc, hra1, hra2, hrb1, hrb2, hbc_ne, Ne.symm]))
  refine ⟨?_, hbowtie⟩
  let S := R.filter (fun r => (H.Adj r a1 ∨ H.Adj r a2) ∧ (H.Adj r b1 ∨ H.Adj r b2))
  let f : W → Bool × Bool := fun r => (decide (H.Adj r a1), decide (H.Adj r b1))
  have hf_inj : Set.InjOn f S := by
    intro r1 hr1 r2 hr2 heq
    have h1 := (mem_filter.mp hr1).2
    have h2 := (mem_filter.mp hr2).2
    have he1 : decide (H.Adj r1 a1) = decide (H.Adj r2 a1) := congrArg Prod.fst heq
    have he2 : decide (H.Adj r1 b1) = decide (H.Adj r2 b1) := congrArg Prod.snd heq
    by_cases ha : H.Adj r1 a1
    · have ha' : H.Adj r2 a1 := of_decide_eq_true (he1 ▸ decide_eq_true ha)
      by_cases hb : H.Adj r1 b1
      · have hb' : H.Adj r2 b1 := of_decide_eq_true (he2 ▸ decide_eq_true hb)
        exact (hsq a1 r1 b1 r2 ha.symm hb hb'.symm ha').resolve_left ha1b1
      · have hb1 : H.Adj r1 b2 := h1.2.resolve_left hb
        have hb' : ¬ H.Adj r2 b1 := fun hf => hb (of_decide_eq_true (he2.symm ▸ decide_eq_true hf))
        have hb2 : H.Adj r2 b2 := h2.2.resolve_left hb'
        exact (hsq a1 r1 b2 r2 ha.symm hb1 hb2.symm ha').resolve_left ha1b2
    · have ha1' : H.Adj r1 a2 := h1.1.resolve_left ha
      have ha' : ¬ H.Adj r2 a1 := fun hf => ha (of_decide_eq_true (he1.symm ▸ decide_eq_true hf))
      have ha2' : H.Adj r2 a2 := h2.1.resolve_left ha'
      by_cases hb : H.Adj r1 b1
      · have hb' : H.Adj r2 b1 := of_decide_eq_true (he2 ▸ decide_eq_true hb)
        exact (hsq a2 r1 b1 r2 ha1'.symm hb hb'.symm ha2').resolve_left ha2b1
      · have hb1 : H.Adj r1 b2 := h1.2.resolve_left hb
        have hb' : ¬ H.Adj r2 b1 := fun hf => hb (of_decide_eq_true (he2.symm ▸ decide_eq_true hf))
        have hb2 : H.Adj r2 b2 := h2.2.resolve_left hb'
        exact (hsq a2 r1 b2 r2 ha1'.symm hb1 hb2.symm ha2').resolve_left ha2b2
  have hno_cross : ∀ r1 ∈ S, ∀ r2 ∈ S, (f r1).1 ≠ (f r2).1 → (f r1).2 ≠ (f r2).2 → False := by
    intro r1 hr1 r2 hr2 hne1 hne2
    have h1 := (mem_filter.mp hr1).2
    have h2 := (mem_filter.mp hr2).2
    obtain ⟨h1a_, h1b_, _, h1a1_, h1a2_, h1b1_, h1b2_⟩ := hR r1 (mem_filter.mp hr1).1
    obtain ⟨h2a_, h2b_, _, h2a1_, h2a2_, h2b1_, h2b2_⟩ := hR r2 (mem_filter.mp hr2).1
    have hrr : r1 ≠ r2 := fun h => by subst h; exact hne1 rfl
    by_cases h1a : H.Adj r1 a1
    · have h2a : H.Adj r2 a2 := h2.1.resolve_left (fun h => hne1 (by simp [f, h1a, h]))
      by_cases h1b : H.Adj r1 b1
      · have h2b : H.Adj r2 b2 := h2.2.resolve_left (fun h => hne2 (by simp [f, h1b, h]))
        exact hno8 (copy_eight H a a1 r1 b1 b b2 r2 a2 haa1 h1a.symm h1b hbb1.symm hbb2 h2b.symm h2a haa2.symm
          (by simp [hab_ne, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne,
                    ha12, hb12, ha1b1, ha1b2, ha2b1, ha2b2, hrr, h1a_, h1b_, h1a1_, h1a2_, h1b1_, h1b2_,
                    h2a_, h2b_, h2a1_, h2a2_, h2b1_, h2b2_, Ne.symm]))
      · have h1b' : H.Adj r1 b2 := h1.2.resolve_left h1b
        have h2b : H.Adj r2 b1 := by by_contra hc; exact hne2 (by simp [f, h1b, hc])
        exact hno8 (copy_eight H a a1 r1 b2 b b1 r2 a2 haa1 h1a.symm h1b' hbb2.symm hbb1 h2b.symm h2a haa2.symm
          (by simp [hab_ne, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne,
                    ha12, hb12, ha1b1, ha1b2, ha2b1, ha2b2, hrr, h1a_, h1b_, h1a1_, h1a2_, h1b1_, h1b2_,
                    h2a_, h2b_, h2a1_, h2a2_, h2b1_, h2b2_, Ne.symm]))
    · have h1a' : H.Adj r1 a2 := h1.1.resolve_left h1a
      have h2a : H.Adj r2 a1 := by by_contra hc; exact hne1 (by simp [f, h1a, hc])
      by_cases h1b : H.Adj r1 b1
      · have h2b : H.Adj r2 b2 := h2.2.resolve_left (fun h => hne2 (by simp [f, h1b, h]))
        exact hno8 (copy_eight H a a2 r1 b1 b b2 r2 a1 haa2 h1a'.symm h1b hbb1.symm hbb2 h2b.symm h2a haa1.symm
          (by simp [hab_ne, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne,
                    ha12, hb12, ha1b1, ha1b2, ha2b1, ha2b2, hrr, h1a_, h1b_, h1a1_, h1a2_, h1b1_, h1b2_,
                    h2a_, h2b_, h2a1_, h2a2_, h2b1_, h2b2_, Ne.symm]))
      · have h1b' : H.Adj r1 b2 := h1.2.resolve_left h1b
        have h2b : H.Adj r2 b1 := by by_contra hc; exact hne2 (by simp [f, h1b, hc])
        exact hno8 (copy_eight H a a2 r1 b2 b b1 r2 a1 haa2 h1a'.symm h1b' hbb2.symm hbb1 h2b.symm h2a haa1.symm
          (by simp [hab_ne, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne,
                    ha12, hb12, ha1b1, ha1b2, ha2b1, ha2b2, hrr, h1a_, h1b_, h1a1_, h1a2_, h1b1_, h1b2_,
                    h2a_, h2b_, h2a1_, h2a2_, h2b1_, h2b2_, Ne.symm]))
  have hcard_eq : (S.image f).card = S.card := card_image_of_injOn hf_inj
  rw [← hcard_eq]
  have hsub : ∀ p ∈ S.image f, ∀ q ∈ S.image f, p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq
    obtain ⟨r1, hr1, rfl⟩ := mem_image.mp hp
    obtain ⟨r2, hr2, rfl⟩ := mem_image.mp hq
    by_contra h; push Not at h
    exact hno_cross r1 hr1 r2 hr2 h.1 h.2
  have hna1 : ¬ ((true, true) ∈ S.image f ∧ (false, false) ∈ S.image f) := by
    rintro ⟨h1, h2⟩; rcases hsub _ h1 _ h2 with h | h <;> simp at h
  have hna2 : ¬ ((true, false) ∈ S.image f ∧ (false, true) ∈ S.image f) := by
    rintro ⟨h1, h2⟩; rcases hsub _ h1 _ h2 with h | h <;> simp at h
  have huniv : S.image f ⊆ ({(true, true), (false, false), (true, false), (false, true)} : Finset (Bool × Bool)) := by
    intro ⟨x, y⟩ _; cases x <;> cases y <;> simp
  have hsum : (S.image f).card =
      ∑ p ∈ ({(true, true), (false, false), (true, false), (false, true)} : Finset (Bool × Bool)),
        if p ∈ S.image f then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr huniv, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
             Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false, false_and,
             or_self, not_false_eq_true]
  have h1 : (if (true, true) ∈ S.image f then 1 else 0) + (if (false, false) ∈ S.image f then 1 else 0) ≤ 1 := by
    by_cases a : (true, true) ∈ S.image f <;> by_cases b : (false, false) ∈ S.image f
    · exact absurd ⟨a, b⟩ hna1
    · simp [a, b]
    · simp [a, b]
    · simp [a, b]
  have h2 : (if (true, false) ∈ S.image f then 1 else 0) + (if (false, true) ∈ S.image f then 1 else 0) ≤ 1 := by
    by_cases a : (true, false) ∈ S.image f <;> by_cases b : (false, true) ∈ S.image f
    · exact absurd ⟨a, b⟩ hna2
    · simp [a, b]
    · simp [a, b]
    · simp [a, b]
  omega

private lemma deg_in_R {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {u v w x x' p1 p2 q1 q2 : W} {TP : Finset W}
    (huv : H.Adj u v) (hwu : H.Adj w u) (hvw : H.Adj v w)
    (hux : H.Adj u x) (hux' : H.Adj u x')
    (hvp1 : H.Adj v p1) (hvp2 : H.Adj v p2) (hwq1 : H.Adj w q1) (hwq2 : H.Adj w q2)
    (hxv : x ≠ v) (hxw : x ≠ w) (hp1u : p1 ≠ u) (hp2u : p2 ≠ u) (hq1u : q1 ≠ u) (hq2u : q2 ≠ u)
    (hTPmem : ∀ z, z ∈ TP ↔ z = u ∨ z = v ∨ z = w ∨ z = x ∨ z = x' ∨ z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2) :
    ((Finset.univ \ TP).filter (fun r => H.Adj x r)).card = 3 - (if H.Adj x x' then 1 else 0) := by
  classical
  have no_cross : ∀ {a b y z : W}, H.Adj a b → H.Adj a y → H.Adj b z → y ≠ b → z ≠ a → ¬ H.Adj y z := by
    intro a b y z hab hay hbz hyb hza hyz
    rcases hsq a y z b hay hyz hbz.symm hab.symm with h | h
    · exact hza h.symm
    · exact hyb h
  have hnotv : ¬ H.Adj x v := fun h => by
    rcases hsq u x v w hux h hvw hwu with h' | h'
    · exact (H.ne_of_adj huv) h'
    · exact hxw h'
  have hnotw : ¬ H.Adj x w := fun h => by
    rcases hsq u x w v hux h hvw.symm huv.symm with h' | h'
    · exact (H.ne_of_adj hwu).symm h'
    · exact hxv h'
  have hnotp1 := no_cross huv hux hvp1 hxv hp1u
  have hnotp2 := no_cross huv hux hvp2 hxv hp2u
  have hnotq1 := no_cross hwu.symm hux hwq1 hxw hq1u
  have hnotq2 := no_cross hwu.symm hux hwq2 hxw hq2u
  have hinter : H.neighborFinset x ∩ TP = if H.Adj x x' then {u, x'} else {u} := by
    ext z
    rw [Finset.mem_inter, H.mem_neighborFinset, hTPmem z]
    split_ifs with hxx
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxz, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd hxz hnotv
        · exact absurd hxz hnotw
        · exact absurd hxz (H.loopless.irrefl _)
        · exact Or.inr rfl
        · exact absurd hxz hnotp1
        · exact absurd hxz hnotp2
        · exact absurd hxz hnotq1
        · exact absurd hxz hnotq2
      · rintro (rfl | rfl)
        · exact ⟨hux.symm, Or.inl rfl⟩
        · exact ⟨hxx, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hxz, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
        · rfl
        · exact absurd hxz hnotv
        · exact absurd hxz hnotw
        · exact absurd hxz (H.loopless.irrefl _)
        · exact absurd hxz hxx
        · exact absurd hxz hnotp1
        · exact absurd hxz hnotp2
        · exact absurd hxz hnotq1
        · exact absurd hxz hnotq2
      · rintro rfl; exact ⟨hux.symm, Or.inl rfl⟩
  have hdiff : (Finset.univ \ TP).filter (fun r => H.Adj x r) = H.neighborFinset x \ TP := by
    ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, H.mem_neighborFinset]; tauto
  have hsplit := Finset.card_sdiff_add_card_inter (H.neighborFinset x) TP
  rw [← hdiff, card_neighborFinset_eq_degree, hdeg x, hinter] at hsplit
  have hux'ne : u ≠ x' := H.ne_of_adj hux'
  split_ifs at hsplit ⊢
  · rw [Finset.card_insert_of_notMem (by simp [hux'ne]), Finset.card_singleton] at hsplit; omega
  · rw [Finset.card_singleton] at hsplit; omega

private lemma order_bounds_of_triangle {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (hno8 : ¬ cycleGraph 8 ⊑ H)
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    19 ≤ Fintype.card W ∧
    ((((∃ x y : W, x ≠ b ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c ∧ H.Adj a x ∧ H.Adj a y ∧ H.Adj x y) ∧
       (∃ x y : W, x ≠ c ∧ x ≠ a ∧ y ≠ c ∧ y ≠ a ∧ H.Adj b x ∧ H.Adj b y ∧ H.Adj x y) ∧
       (∃ x y : W, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.Adj c x ∧ H.Adj c y ∧ H.Adj x y)) ∨
      (¬ (∃ x y : W, x ≠ b ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c ∧ H.Adj a x ∧ H.Adj a y ∧ H.Adj x y) ∧
       ¬ (∃ x y : W, x ≠ c ∧ x ≠ a ∧ y ≠ c ∧ y ≠ a ∧ H.Adj b x ∧ H.Adj b y ∧ H.Adj x y) ∧
       ¬ (∃ x y : W, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.Adj c x ∧ H.Adj c y ∧ H.Adj x y))) →
      21 ≤ Fintype.card W) := by
  classical
  have hab_ne := H.ne_of_adj hab
  have hbc_ne := H.ne_of_adj hbc
  have hca_ne := H.ne_of_adj hca
  obtain ⟨a1, a2, ha12, ha1b, ha1c, ha2b, ha2c, haa1, haa2, hAeq⟩ := outer_pair_exists H hdeg hab hbc hca
  obtain ⟨b1, b2, hb12, hb1c, hb1a, hb2c, hb2a, hbb1, hbb2, hBeq⟩ := outer_pair_exists H hdeg hbc hca hab
  obtain ⟨c1, c2, hc12, hc1a, hc1b, hc2a, hc2b, hcc1, hcc2, hCeq⟩ := outer_pair_exists H hdeg hca hab hbc
  have haa1_ne := H.ne_of_adj haa1; have haa2_ne := H.ne_of_adj haa2
  have hbb1_ne := H.ne_of_adj hbb1; have hbb2_ne := H.ne_of_adj hbb2
  have hcc1_ne := H.ne_of_adj hcc1; have hcc2_ne := H.ne_of_adj hcc2
  have no_AB : ∀ x y, H.Adj a x → H.Adj b y → x ≠ b → x ≠ c → y ≠ a → y ≠ c → x ≠ y := by
    intro x y hax hby _ hxc _ _ hxy; subst hxy
    exact (hsq a x b c hax hby.symm hbc hca).elim hab_ne hxc
  have no_AC : ∀ x y, H.Adj a x → H.Adj c y → x ≠ b → x ≠ c → y ≠ a → y ≠ b → x ≠ y := by
    intro x y hax hcy hxb _ _ _ hxy; subst hxy
    exact (hsq a x c b hax hcy.symm hbc.symm hab.symm).elim hca_ne.symm hxb
  have no_BC : ∀ x y, H.Adj b x → H.Adj c y → x ≠ a → x ≠ c → y ≠ a → y ≠ b → x ≠ y := by
    intro x y hbx hcy hxa _ _ _ hxy; subst hxy
    exact (hsq b x c a hbx hcy.symm hca hab).elim hbc_ne hxa
  have ha1b1 := no_AB a1 b1 haa1 hbb1 ha1b ha1c hb1a hb1c
  have ha1b2 := no_AB a1 b2 haa1 hbb2 ha1b ha1c hb2a hb2c
  have ha2b1 := no_AB a2 b1 haa2 hbb1 ha2b ha2c hb1a hb1c
  have ha2b2 := no_AB a2 b2 haa2 hbb2 ha2b ha2c hb2a hb2c
  have ha1c1 := no_AC a1 c1 haa1 hcc1 ha1b ha1c hc1a hc1b
  have ha1c2 := no_AC a1 c2 haa1 hcc2 ha1b ha1c hc2a hc2b
  have ha2c1 := no_AC a2 c1 haa2 hcc1 ha2b ha2c hc1a hc1b
  have ha2c2 := no_AC a2 c2 haa2 hcc2 ha2b ha2c hc2a hc2b
  have hb1c1 := no_BC b1 c1 hbb1 hcc1 hb1a hb1c hc1a hc1b
  have hb1c2 := no_BC b1 c2 hbb1 hcc2 hb1a hb1c hc2a hc2b
  have hb2c1 := no_BC b2 c1 hbb2 hcc1 hb2a hb2c hc1a hc1b
  have hb2c2 := no_BC b2 c2 hbb2 hcc2 hb2a hb2c hc2a hc2b
  -- Distinctness of triangle vertices from wrong outer pairs
  have hac1_ne : a ≠ c1 := hc1a.symm; have hac2_ne : a ≠ c2 := hc2a.symm
  have hbc1_ne : b ≠ c1 := hc1b.symm; have hbc2_ne : b ≠ c2 := hc2b.symm
  have hab1_ne : a ≠ b1 := hb1a.symm; have hab2_ne : a ≠ b2 := hb2a.symm
  have hba1_ne : b ≠ a1 := ha1b.symm; have hba2_ne : b ≠ a2 := ha2b.symm
  have hca1_ne : c ≠ a1 := ha1c.symm; have hca2_ne : c ≠ a2 := ha2c.symm
  have hcb1_ne : c ≠ b1 := hb1c.symm; have hcb2_ne : c ≠ b2 := hb2c.symm
  let TP : Finset W := {a, b, c, a1, a2, b1, b2, c1, c2}
  let R : Finset W := Finset.univ \ TP
  have hTP_card : TP.card = 9 := by
    dsimp [TP]
    simp [Finset.card_insert_of_notMem, hab_ne, hca_ne.symm, haa1_ne, haa2_ne, hab1_ne, hab2_ne, hac1_ne, hac2_ne,
          hbc_ne, hba1_ne, hba2_ne, hbb1_ne, hbb2_ne, hbc1_ne, hbc2_ne,
          hca1_ne, hca2_ne, hcb1_ne, hcb2_ne, hcc1_ne, hcc2_ne,
          ha12, ha1b1, ha1b2, ha1c1, ha1c2, ha2b1, ha2b2, ha2c1, ha2c2,
          hb12, hb1c1, hb1c2, hb2c1, hb2c2, hc12]
  have hcard_split : Fintype.card W = 9 + R.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ TP)
    have h2 : (Finset.univ : Finset W).card = Fintype.card W := Finset.card_univ
    dsimp [R]; omega
  have hmemTP : ∀ z, z ∈ TP ↔ z = a ∨ z = b ∨ z = c ∨ z = a1 ∨ z = a2 ∨ z = b1 ∨ z = b2 ∨ z = c1 ∨ z = c2 := fun z => by
    simp only [TP, Finset.mem_insert, Finset.mem_singleton]
  have hd_a1 := deg_in_R H hdeg hsq hab hca hbc haa1 haa2 hbb1 hbb2 hcc1 hcc2 ha1b ha1c hb1a hb2a hc1a hc2a hmemTP
  have hd_a2 := deg_in_R H hdeg hsq hab hca hbc haa2 haa1 hbb1 hbb2 hcc1 hcc2 ha2b ha2c hb1a hb2a hc1a hc2a
    (fun z => (hmemTP z).trans ⟨fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h], fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h]⟩)
  have hd_b1 := deg_in_R H hdeg hsq hbc hab hca hbb1 hbb2 hcc1 hcc2 haa1 haa2 hb1c hb1a hc1b hc2b ha1b ha2b
    (fun z => (hmemTP z).trans ⟨fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h], fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h]⟩)
  have hd_b2 := deg_in_R H hdeg hsq hbc hab hca hbb2 hbb1 hcc1 hcc2 haa1 haa2 hb2c hb2a hc1b hc2b ha1b ha2b
    (fun z => (hmemTP z).trans ⟨fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h], fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h]⟩)
  have hd_c1 := deg_in_R H hdeg hsq hca hbc hab hcc1 hcc2 haa1 haa2 hbb1 hbb2 hc1a hc1b ha1c ha2c hb1c hb2c
    (fun z => (hmemTP z).trans ⟨fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h], fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h]⟩)
  have hd_c2 := deg_in_R H hdeg hsq hca hbc hab hcc2 hcc1 haa1 haa2 hbb1 hbb2 hc2a hc2b ha1c ha2c hb1c hb2c
    (fun z => (hmemTP z).trans ⟨fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h], fun h => by rcases h with h|h|h|h|h|h|h|h|h <;> simp [h]⟩)
  have no_both : ∀ (u x1 x2 r : W), H.Adj u x1 → H.Adj u x2 → x1 ≠ x2 → r ≠ u → H.Adj r x1 → H.Adj r x2 → False := by
    intro u x1 x2 r h1 h2 hx hru hr1 hr2
    exact (hsq u x1 r x2 h1 hr1.symm hr2 h2.symm).elim (fun h => hru h.symm) hx
  have hRmem : ∀ r ∈ R, r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ a1 ∧ r ≠ a2 ∧ r ≠ b1 ∧ r ≠ b2 ∧ r ≠ c1 ∧ r ≠ c2 := by
    intro r hr; have h := (Finset.mem_sdiff.mp hr).2; rw [hmemTP] at h; simpa only [not_or] using h
  let iA : W → ℕ := fun r => if H.Adj r a1 ∨ H.Adj r a2 then 1 else 0
  let iB : W → ℕ := fun r => if H.Adj r b1 ∨ H.Adj r b2 then 1 else 0
  let iC : W → ℕ := fun r => if H.Adj r c1 ∨ H.Adj r c2 then 1 else 0
  have hsum_pair : ∀ (u x1 x2 : W), H.Adj u x1 → H.Adj u x2 → x1 ≠ x2 → (∀ r ∈ R, r ≠ u) →
      ∑ r ∈ R, (if H.Adj r x1 ∨ H.Adj r x2 then 1 else 0) =
      (R.filter (fun r => H.Adj x1 r)).card + (R.filter (fun r => H.Adj x2 r)).card := by
    intro u x1 x2 h1 h2 hx hRu
    have hdisj : Disjoint (R.filter (fun r => H.Adj x1 r)) (R.filter (fun r => H.Adj x2 r)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      exact no_both u x1 x2 r h1 h2 hx (hRu r (mem_filter.mp hr1).1) (mem_filter.mp hr1).2.symm (mem_filter.mp hr2).2.symm
    have heq : R.filter (fun r => H.Adj r x1 ∨ H.Adj r x2) =
        R.filter (fun r => H.Adj x1 r) ∪ R.filter (fun r => H.Adj x2 r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hr, h⟩ => h.elim (fun h1 => Or.inl ⟨hr, h1.symm⟩) (fun h2 => Or.inr ⟨hr, h2.symm⟩),
             fun h => h.elim (fun ⟨hr, h1⟩ => ⟨hr, Or.inl h1.symm⟩) (fun ⟨hr, h2⟩ => ⟨hr, Or.inr h2.symm⟩)⟩
    rw [← Finset.card_filter, heq, Finset.card_union_of_disjoint hdisj]
  have hsumA := hsum_pair a a1 a2 haa1 haa2 ha12 (fun r hr => (hRmem r hr).1)
  have hsumB := hsum_pair b b1 b2 hbb1 hbb2 hb12 (fun r hr => (hRmem r hr).2.1)
  have hsumC := hsum_pair c c1 c2 hcc1 hcc2 hc12 (fun r hr => (hRmem r hr).2.2.1)
  have hAB := pair_sum_le_two H hsq hno8 R (fun r hr => let ⟨h1,h2,h3,h4,h5,h6,h7,_,_⟩ := hRmem r hr; ⟨h1,h2,h3,h4,h5,h6,h7⟩)
    hab hbc hca haa1 haa2 hbb1 hbb2 ha1b1 ha1b2 ha2b1 ha2b2 ha12 hb12
    hab_ne hbc_ne hca_ne haa1_ne haa2_ne hab1_ne hab2_ne hba1_ne hba2_ne hbb1_ne hbb2_ne
    hca1_ne hca2_ne hcb1_ne hcb2_ne
  have hAC := pair_sum_le_two H hsq hno8 R (fun r hr => let ⟨h1,h2,h3,h4,h5,_,_,h8,h9⟩ := hRmem r hr; ⟨h1,h3,h2,h4,h5,h8,h9⟩)
    hca.symm hbc.symm hab.symm haa1 haa2 hcc1 hcc2 ha1c1 ha1c2 ha2c1 ha2c2 ha12 hc12
    hca_ne.symm hbc_ne.symm hab_ne.symm haa1_ne haa2_ne hac1_ne hac2_ne hca1_ne hca2_ne hcc1_ne hcc2_ne
    hba1_ne hba2_ne hbc1_ne hbc2_ne
  have hBC := pair_sum_le_two H hsq hno8 R (fun r hr => let ⟨h1,h2,h3,_,_,h6,h7,h8,h9⟩ := hRmem r hr; ⟨h2,h3,h1,h6,h7,h8,h9⟩)
    hbc hca hab hbb1 hbb2 hcc1 hcc2 hb1c1 hb1c2 hb2c1 hb2c2 hb12 hc12
    hbc_ne hca_ne hab_ne hbb1_ne hbb2_ne hbc1_ne hbc2_ne hcb1_ne hcb2_ne hcc1_ne hcc2_ne
    hab1_ne hab2_ne hac1_ne hac2_ne
  have hpair_eq : ∀ (p q : W → Prop) [DecidablePred p] [DecidablePred q],
      ∑ r ∈ R, (if p r then 1 else 0) * (if q r then 1 else 0) = (R.filter (fun r => p r ∧ q r)).card := by
    intro p q _ _
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro r _
    by_cases hp : p r <;> by_cases hq : q r <;> simp [hp, hq]
  have hpt : ∀ r ∈ R, iA r + iB r + iC r ≤ 1 + (iA r * iB r + iA r * iC r + iB r * iC r) := by
    intro r _; dsimp [iA, iB, iC]; split_ifs <;> omega
  have hmain_ineq :
      (∑ r ∈ R, iA r) + (∑ r ∈ R, iB r) + (∑ r ∈ R, iC r) ≤
      R.card + (R.filter (fun r => (H.Adj r a1 ∨ H.Adj r a2) ∧ (H.Adj r b1 ∨ H.Adj r b2))).card +
      (R.filter (fun r => (H.Adj r a1 ∨ H.Adj r a2) ∧ (H.Adj r c1 ∨ H.Adj r c2))).card +
      (R.filter (fun r => (H.Adj r b1 ∨ H.Adj r b2) ∧ (H.Adj r c1 ∨ H.Adj r c2))).card := by
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [hpair_eq, hpair_eq, hpair_eq] at hsum
    omega
  rw [show (∑ r ∈ R, iA r) = _ from hsumA, show (∑ r ∈ R, iB r) = _ from hsumB, show (∑ r ∈ R, iC r) = _ from hsumC,
      hd_a1, hd_a2, hd_b1, hd_b2, hd_c1, hd_c2] at hmain_ineq
  have htri_iff : ∀ (u v w x1 x2 : W),
      ((H.neighborFinset u).erase v).erase w = {x1, x2} →
      ((∃ x y : W, x ≠ v ∧ x ≠ w ∧ y ≠ v ∧ y ≠ w ∧ H.Adj u x ∧ H.Adj u y ∧ H.Adj x y) ↔ H.Adj x1 x2) := by
    intro u v w x1 x2 heq
    constructor
    · rintro ⟨x, y, hxv, hxw, hyv, hyw, hux, huy, hxy⟩
      have hx : x ∈ ({x1, x2} : Finset W) := heq ▸ mem_erase.mpr ⟨hxw, mem_erase.mpr ⟨hxv, (H.mem_neighborFinset u x).mpr hux⟩⟩
      have hy : y ∈ ({x1, x2} : Finset W) := heq ▸ mem_erase.mpr ⟨hyw, mem_erase.mpr ⟨hyv, (H.mem_neighborFinset u y).mpr huy⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (H.loopless.irrefl _)
      · exact hxy
      · exact hxy.symm
      · exact absurd hxy (H.loopless.irrefl _)
    · intro h12
      have h1 : x1 ∈ ((H.neighborFinset u).erase v).erase w := heq ▸ mem_insert_self x1 {x2}
      have h2 : x2 ∈ ((H.neighborFinset u).erase v).erase w := heq ▸ mem_insert_of_mem (mem_singleton_self x2)
      exact ⟨x1, x2,
        (mem_erase.mp (mem_of_mem_erase h1)).1, (mem_erase.mp h1).1,
        (mem_erase.mp (mem_of_mem_erase h2)).1, (mem_erase.mp h2).1,
        (H.mem_neighborFinset u x1).mp (mem_of_mem_erase (mem_of_mem_erase h1)),
        (H.mem_neighborFinset u x2).mp (mem_of_mem_erase (mem_of_mem_erase h2)), h12⟩
  have h1a := htri_iff a b c a1 a2 hAeq
  have h1b := htri_iff b c a b1 b2 hBeq
  have h1c := htri_iff c a b c1 c2 hCeq
  have hcA : H.Adj a1 a2 ↔ H.Adj a2 a1 := H.adj_comm a1 a2
  have hcB : H.Adj b1 b2 ↔ H.Adj b2 b1 := H.adj_comm b1 b2
  have hcC : H.Adj c1 c2 ↔ H.Adj c2 c1 := H.adj_comm c1 c2
  by_cases eA : H.Adj a1 a2 <;> by_cases eB : H.Adj b1 b2 <;> by_cases eC : H.Adj c1 c2
  · have zAB := hAB.2 eA eB; have zAC := hAC.2 eA eC; have zBC := hBC.2 eB eC
    simp [eA, eB, eC, hcA.mp eA, hcB.mp eB, hcC.mp eC, zAB, zAC, zBC] at hmain_ineq
    exact ⟨by omega, fun _ => by omega⟩
  · have zAB := hAB.2 eA eB
    simp [eA, eB, eC, hcA.mp eA, hcB.mp eB, mt hcC.mpr eC, zAB] at hmain_ineq
    have := hAC.1; have := hBC.1
    exact ⟨by omega, fun h => by rcases h with ⟨_, _, hc⟩ | ⟨ha, _, _⟩ <;> [exact absurd (h1c.mp hc) eC; exact absurd (h1a.mpr eA) ha]⟩
  · have zAC := hAC.2 eA eC
    simp [eA, eB, eC, hcA.mp eA, mt hcB.mpr eB, hcC.mp eC, zAC] at hmain_ineq
    have := hAB.1; have := hBC.1
    exact ⟨by omega, fun h => by rcases h with ⟨_, hb, _⟩ | ⟨ha, _, _⟩ <;> [exact absurd (h1b.mp hb) eB; exact absurd (h1a.mpr eA) ha]⟩
  · simp [eA, eB, eC, hcA.mp eA, mt hcB.mpr eB, mt hcC.mpr eC] at hmain_ineq
    have := hAB.1; have := hAC.1; have := hBC.1
    exact ⟨by omega, fun h => by rcases h with ⟨_, hb, _⟩ | ⟨ha, _, _⟩ <;> [exact absurd (h1b.mp hb) eB; exact absurd (h1a.mpr eA) ha]⟩
  · have zBC := hBC.2 eB eC
    simp [eA, eB, eC, mt hcA.mpr eA, hcB.mp eB, hcC.mp eC, zBC] at hmain_ineq
    have := hAB.1; have := hAC.1
    exact ⟨by omega, fun h => by rcases h with ⟨ha, _, _⟩ | ⟨_, hb, _⟩ <;> [exact absurd (h1a.mp ha) eA; exact absurd (h1b.mpr eB) hb]⟩
  · simp [eA, eB, eC, mt hcA.mpr eA, hcB.mp eB, mt hcC.mpr eC] at hmain_ineq
    have := hAB.1; have := hAC.1; have := hBC.1
    exact ⟨by omega, fun h => by rcases h with ⟨ha, _, _⟩ | ⟨_, hb, _⟩ <;> [exact absurd (h1a.mp ha) eA; exact absurd (h1b.mpr eB) hb]⟩
  · simp [eA, eB, eC, mt hcA.mpr eA, mt hcB.mpr eB, hcC.mp eC] at hmain_ineq
    have := hAB.1; have := hAC.1; have := hBC.1
    exact ⟨by omega, fun h => by rcases h with ⟨ha, _, _⟩ | ⟨_, _, hc⟩ <;> [exact absurd (h1a.mp ha) eA; exact absurd (h1c.mpr eC) hc]⟩
  · simp [eA, eB, eC, mt hcA.mpr eA, mt hcB.mpr eB, mt hcC.mpr eC] at hmain_ineq
    have := hAB.1; have := hAC.1; have := hBC.1
    exact ⟨by omega, fun _ => by omega⟩

/-- A 4-regular C4,C8-free graph with a 5-cycle and a triangle on ≥ 19 vertices where
1 or 2 of the triangle's vertices lie in a second triangle has a cycle of length `2^k` (`k ≥ 3`). -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    cycleGraph 5 ⊑ H →
    ¬ cycleGraph 8 ⊑ H →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      ((∃ x y : W, x ≠ b ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c ∧ H.Adj a x ∧ H.Adj a y ∧ H.Adj x y) ∨
       (∃ x y : W, x ≠ c ∧ x ≠ a ∧ y ≠ c ∧ y ≠ a ∧ H.Adj b x ∧ H.Adj b y ∧ H.Adj x y) ∨
       (∃ x y : W, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.Adj c x ∧ H.Adj c y ∧ H.Adj x y)) ∧
      ¬ ((∃ x y : W, x ≠ b ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c ∧ H.Adj a x ∧ H.Adj a y ∧ H.Adj x y) ∧
         (∃ x y : W, x ≠ c ∧ x ≠ a ∧ y ≠ c ∧ y ≠ a ∧ H.Adj b x ∧ H.Adj b y ∧ H.Adj x y) ∧
         (∃ x y : W, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.Adj c x ∧ H.Adj c y ∧ H.Adj x y))) →
    19 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- A 4-regular C4,C8-free graph with a 5-cycle and a triangle on ≥ 21 vertices where
either all 3 or none of the triangle's vertices lie in a second triangle has a cycle of length `2^k` (`k ≥ 3`). -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    cycleGraph 5 ⊑ H →
    ¬ cycleGraph 8 ⊑ H →
    (∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧
      (((∃ x y : W, x ≠ b ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c ∧ H.Adj a x ∧ H.Adj a y ∧ H.Adj x y) ∧
        (∃ x y : W, x ≠ c ∧ x ≠ a ∧ y ≠ c ∧ y ≠ a ∧ H.Adj b x ∧ H.Adj b y ∧ H.Adj x y) ∧
        (∃ x y : W, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.Adj c x ∧ H.Adj c y ∧ H.Adj x y)) ∨
       (¬ (∃ x y : W, x ≠ b ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c ∧ H.Adj a x ∧ H.Adj a y ∧ H.Adj x y) ∧
        ¬ (∃ x y : W, x ≠ c ∧ x ≠ a ∧ y ≠ c ∧ y ≠ a ∧ H.Adj b x ∧ H.Adj b y ∧ H.Adj x y) ∧
        ¬ (∃ x y : W, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.Adj c x ∧ H.Adj c y ∧ H.Adj x y)))) →
    21 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 W H _ _ hne hdeg hsq ⟨a, b, c, hab, hbc, hca⟩ h5 _
  by_cases h8 : cycleGraph 8 ⊑ H
  · exact ⟨3, le_rfl, by simpa using h8⟩
  classical
  obtain ⟨h19, h21⟩ := order_bounds_of_triangle H hdeg hsq h8 hab hbc hca
  by_cases hA : ∃ x y : W, x ≠ b ∧ x ≠ c ∧ y ≠ b ∧ y ≠ c ∧ H.Adj a x ∧ H.Adj a y ∧ H.Adj x y <;>
  by_cases hB : ∃ x y : W, x ≠ c ∧ x ≠ a ∧ y ≠ c ∧ y ≠ a ∧ H.Adj b x ∧ H.Adj b y ∧ H.Adj x y <;>
  by_cases hC : ∃ x y : W, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.Adj c x ∧ H.Adj c y ∧ H.Adj x y
  · exact h2 W H hne hdeg hsq h5 h8 ⟨a, b, c, hab, hbc, hca, Or.inl ⟨hA, hB, hC⟩⟩ (h21 (Or.inl ⟨hA, hB, hC⟩))
  · exact h1 W H hne hdeg hsq h5 h8 ⟨a, b, c, hab, hbc, hca, Or.inl hA, fun h => hC h.2.2⟩ h19
  · exact h1 W H hne hdeg hsq h5 h8 ⟨a, b, c, hab, hbc, hca, Or.inl hA, fun h => hB h.2.1⟩ h19
  · exact h1 W H hne hdeg hsq h5 h8 ⟨a, b, c, hab, hbc, hca, Or.inl hA, fun h => hB h.2.1⟩ h19
  · exact h1 W H hne hdeg hsq h5 h8 ⟨a, b, c, hab, hbc, hca, Or.inr (Or.inl hB), fun h => hA h.1⟩ h19
  · exact h1 W H hne hdeg hsq h5 h8 ⟨a, b, c, hab, hbc, hca, Or.inr (Or.inl hB), fun h => hA h.1⟩ h19
  · exact h1 W H hne hdeg hsq h5 h8 ⟨a, b, c, hab, hbc, hca, Or.inr (Or.inr hC), fun h => hA h.1⟩ h19
  · exact h2 W H hne hdeg hsq h5 h8 ⟨a, b, c, hab, hbc, hca, Or.inr ⟨hA, hB, hC⟩⟩ (h21 (Or.inr ⟨hA, hB, hC⟩))

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H1_R1
