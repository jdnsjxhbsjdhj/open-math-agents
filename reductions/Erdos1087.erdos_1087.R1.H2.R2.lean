import OMAReductions.R_Erdos1087_erdos_1087_R1

/-! Split a distance collision according to the size of the union of its two edges.
The shared endpoint case costs one free point. The disjoint case is the
four-distinct-points contribution to distance energy. -/
namespace OMA.R_Erdos1087_erdos_1087_R1_H2_R2
open Filter Asymptotics Erdos1087
open scoped EuclideanGeometry Classical

/-- Local pigeonhole step on the six edges, with the common vertex first
when the two colliding edges meet. -/
def H1 : Prop := ∀ S : Finset ℝ², S.card = 4 → HasRepeatedDistance S →
  ∃ a b c d : ℝ², S = {a,b,c,d} ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (dist a b = dist a c ∨ dist a b = dist c d)

/-- Near-quadratic bound for ordered isosceles triples. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset ℝ²,
  (((P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c).card : ℝ) ≤ C * (P.card : ℝ) ^ (2 + ε)

/-- Near-cubic bound for ordered pairs of disjoint congruent segments. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset ℝ²,
  (((P ×ˢ P ×ˢ P ×ˢ P).filter fun (a,b,c,d) => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ dist a b = dist c d).card : ℝ) ≤ C * (P.card : ℝ) ^ (3 + ε)

lemma count_le (h : H1) (P : Finset ℝ²) :
    degenerateCount P ≤ ((P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c).card * P.card + ((P ×ˢ P ×ˢ P ×ˢ P).filter fun (a,b,c,d) => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ dist a b = dist c d).card := by
  let T := (P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c
  let A := T ×ˢ P
  let B := (P ×ˢ P ×ˢ P ×ˢ P).filter fun (a,b,c,d) => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ dist a b = dist c d
  let g : (ℝ² × ℝ² × ℝ²) × ℝ² → Finset ℝ² := fun ((a,b,c),d) => {a,b,c,d}
  let k : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² := fun (a,b,c,d) => {a,b,c,d}
  have sub : ((P.powersetCard 4).filter HasRepeatedDistance) ⊆
      A.image g ∪ B.image k := by
    intro S hs
    obtain ⟨hs,hrep⟩ := Finset.mem_filter.mp hs
    obtain ⟨hp,hcard⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨a,b,c,d,rfl,hab,hac,had,hbc,hbd,hcd,he⟩ := h S hcard hrep
    have ha : a ∈ P := hp (by simp)
    have hb : b ∈ P := hp (by simp)
    have hc : c ∈ P := hp (by simp)
    have hd : d ∈ P := hp (by simp)
    apply Finset.mem_union.mpr
    rcases he with he | he
    · left
      exact Finset.mem_image.mpr ⟨((a,b,c),d), by
        simp [A, T, ha,hb,hc,hd,hab,hac,hbc,he], rfl⟩
    · right
      exact Finset.mem_image.mpr ⟨(a,b,c,d), by
        simp [B, ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,he], rfl⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [← Finset.card_product]
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

theorem main : H1 → H2 → H3 → OMA.R_Erdos1087_erdos_1087_R1.H2 := by
  intro h hi he ε hε _
  obtain ⟨C,hC,hI⟩ := hi ε hε
  obtain ⟨D,hD,hE⟩ := he ε hε
  refine Asymptotics.IsBigO.of_bound (C + D) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (f n : ℝ)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (3 + ε))]
  apply (Nat.le_floor_iff (by positivity : 0 ≤ (C+D) * (n : ℝ) ^ (3 + ε))).mp
  unfold f
  apply csSup_le'
  rintro m ⟨P,hP,rfl⟩
  apply Nat.le_floor
  have hcount := count_le h P
  have ht := hI P
  have hm := hE P
  rw [hP] at hcount ht hm
  calc
    _ ≤ (((P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c).card : ℝ) * n + ((P ×ˢ P ×ˢ P ×ˢ P).filter fun (a,b,c,d) => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ dist a b = dist c d).card := by exact_mod_cast hcount
    _ ≤ C * (n : ℝ) ^ (2 + ε) * n + D * (n : ℝ) ^ (3 + ε) :=
      add_le_add (mul_le_mul_of_nonneg_right ht (by positivity)) hm
    _ = _ := by
      have hr : (n : ℝ) ^ (3 + ε) = (n : ℝ) ^ (2 + ε) * n := by
        rw [show 3 + ε = 2 + ε + 1 by ring, Real.rpow_add_one (by positivity)]
      rw [hr]
      ring

end OMA.R_Erdos1087_erdos_1087_R1_H2_R2
