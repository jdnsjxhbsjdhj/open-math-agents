import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1

/-!
Separate primes up to 16L, whose contribution is controlled by prime density.
Among the remaining hits, those without a successor within 16 occupy distinct
blocks of length 16. Thus only simultaneous square divisibility at one of
sixteen fixed shifts needs an arithmetic estimate.
-/

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    let L := Nat.ceil (Real.log (x : ℝ) / (m : ℝ))
    16 ≤ L ∧ 4 * ((Ioc L (16 * L)).filter Nat.Prime).card ≤ L

def H2 : Prop :=
  ∃ m X : ℕ, 1 ≤ m ∧ ∀ x : ℕ, X ≤ x →
    let L := Nat.ceil (Real.log (x : ℝ) / (m : ℝ))
    ∀ d : ℕ, 1 ≤ d → d ≤ 16 →
      80 * ((Ioc x (x + 8 * L)).filter (fun y =>
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 16 * L < p ∧ 16 * L < q ∧
          p * p ∣ y ∧ q * q ∣ y + d)).card < L

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨m, X, hm, hpair⟩ := h2
  obtain ⟨Y, hprime⟩ := h1 m hm
  refine ⟨m, max X Y, hm, ?_⟩
  intro x hx
  let L := Nat.ceil (Real.log (x : ℝ) / (m : ℝ))
  let I := Ioc x (x + 8 * L)
  let P := (Ioc L (16 * L)).filter Nat.Prime
  obtain ⟨hL, hp⟩ := hprime x (le_of_max_le_right hx)
  change 16 ≤ L at hL
  change 4 * P.card ≤ L at hp
  let S := fun p : ℕ => I.filter (fun y => p * p ∣ y)
  have hs : (P.biUnion S).card ≤ P.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _p ∈ P, (1 : ℕ) := by
        apply sum_le_sum
        intro p h
        have hl : L < p := (mem_Ioc.mp (mem_filter.mp h).1).1
        have hsq : 8 * L < p * p := by nlinarith
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha, da⟩ := mem_filter.mp ha
        obtain ⟨hb, db⟩ := mem_filter.mp hb
        have ia := mem_Ioc.mp ha
        have ib := mem_Ioc.mp hb
        have dab := Nat.dvd_sub da db
        have dba := Nat.dvd_sub db da
        rcases lt_trichotomy a b with hlt | he | hgt
        · have := Nat.le_of_dvd (by omega : 0 < b - a) dba
          omega
        · exact he
        · have := Nat.le_of_dvd (by omega : 0 < a - b) dab
          omega
      _ = P.card := by simp
  let B := I.filter (fun y => ∃ p : ℕ, p.Prime ∧ 16 * L < p ∧ p * p ∣ y)
  let D := Icc 1 16
  let A := fun d : ℕ => I.filter (fun y => y ∈ B ∧ y + d ∈ B)
  have ha : 80 * (D.biUnion A).card < 16 * L := by
    calc
      _ ≤ 80 * ∑ d ∈ D, (A d).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ d ∈ D, 80 * (A d).card := by rw [mul_sum]
      _ < ∑ _d ∈ D, L := by
        apply sum_lt_sum_of_nonempty (show D.Nonempty from ⟨1, mem_Icc.mpr ⟨le_rfl, by decide⟩⟩)
        intro d hd
        obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
        apply lt_of_le_of_lt _ (hpair x (le_of_max_le_left hx) d hd1 hd2)
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro y hy
        obtain ⟨hi, h, h'⟩ := mem_filter.mp hy
        obtain ⟨p, pp, pl, pd⟩ := (mem_filter.mp h).2
        obtain ⟨q, qp, ql, qd⟩ := (mem_filter.mp h').2
        exact mem_filter.mpr ⟨hi, p, q, pp, qp, pl, ql, pd, qd⟩
      _ = 16 * L := by simp [D]
  let T := B \ D.biUnion A
  have ht : T.card ≤ (L + 1) / 2 := by
    let f := fun y : ℕ => (y - x - 1) / 16
    have sep : ∀ a ∈ T, ∀ b ∈ T, a < b → f a ≠ f b := by
      intro a ha b hb hab he
      obtain ⟨hba, hn⟩ := mem_sdiff.mp ha
      have hbb := (mem_sdiff.mp hb).1
      have ia := mem_Ioc.mp (mem_filter.mp hba).1
      unfold f at he
      apply hn
      refine mem_biUnion.mpr ⟨b - a, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact mem_filter.mpr ⟨(mem_filter.mp hba).1, hba, by rwa [Nat.add_sub_of_le hab.le]⟩
    calc
      _ ≤ (range ((L + 1) / 2)).card := by
        apply card_le_card_of_injOn f
        · intro y hy
          have iy := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hy).1).1
          apply mem_range.mpr
          unfold f
          omega
        · intro a ha b hb he
          rcases lt_trichotomy a b with h | h | h
          · exact (sep a ha b hb h he).elim
          · exact h
          · exact (sep b hb a ha h he.symm).elim
      _ = _ := card_range _
  have hb := card_le_card (show B ⊆ T ∪ D.biUnion A by
    intro y hy
    by_cases h : y ∈ D.biUnion A
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, h⟩))
  have hb' := hb.trans (card_union_le _ _)
  apply lt_of_le_of_lt _ (show (P.biUnion S ∪ B).card < L from
    lt_of_le_of_lt (card_union_le _ _) (by omega))
  apply card_le_card
  intro y hy
  obtain ⟨hi, p, hi', pp, pd⟩ := mem_filter.mp hy
  by_cases h : p ≤ 16 * L
  · exact mem_union_left _ (mem_biUnion.mpr ⟨p,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi').1, h⟩, pp⟩, mem_filter.mpr ⟨hi, pd⟩⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hi, p, pp, lt_of_not_ge h, pd⟩)

end OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1_H2_R1
