import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-! Full fan sections for LRC07's merged H2. The fan parametrization
adapts the merged OMA.DenseTwoRed reduction; intersections use DavidZag's
two-hyperbola theorem. Equal sections have identical midpoints, so the
diagonals of all their bases belong to one matching. -/
namespace FanSections
open Finset EuclideanGeometry Erdos827 OMA.CircumradiusHyperbola
open scoped Classical
lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
    (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

lemma centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e; subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma complex_sq_eq {u1 v1 u2 v2 : ℝ}
    (h1 : u1 ^ 2 - v1 ^ 2 = u2 ^ 2 - v2 ^ 2) (h2 : 2 * u1 * v1 = 2 * u2 * v2) :
    (u1 = u2 ∧ v1 = v2) ∨ (u1 = -u2 ∧ v1 = -v2) := by
  have hsq_eq : (u1 ^ 2 + v1 ^ 2) ^ 2 = (u2 ^ 2 + v2 ^ 2) ^ 2 := by
    have e1 : (u1 ^ 2 - v1 ^ 2) ^ 2 + (2 * u1 * v1) ^ 2 = (u1 ^ 2 + v1 ^ 2) ^ 2 := by ring
    have e2 : (u2 ^ 2 - v2 ^ 2) ^ 2 + (2 * u2 * v2) ^ 2 = (u2 ^ 2 + v2 ^ 2) ^ 2 := by ring
    rw [← e1, ← e2, h1, h2]
  have hnorm : u1 ^ 2 + v1 ^ 2 = u2 ^ 2 + v2 ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
    · exact h
    · nlinarith
  have hu_sq : u1 ^ 2 = u2 ^ 2 := by linarith
  have hv_sq : v1 ^ 2 = v2 ^ 2 := by linarith
  have hprod : u1 * v1 = u2 * v2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq with hu | hu <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq with hv | hv
  · exact Or.inl ⟨hu, hv⟩
  · by_cases hu0 : u2 = 0
    · rw [hu0] at hu; exact Or.inr ⟨by linarith, hv⟩
    · have hv0 : v2 = 0 := (mul_eq_zero.mp (by rw [hu, hv] at hprod; linarith)).resolve_left hu0
      rw [hv0] at hv; exact Or.inl ⟨hu, by linarith⟩
  · by_cases hv0 : v2 = 0
    · rw [hv0] at hv; exact Or.inr ⟨hu, by linarith⟩
    · have hu0 : u2 = 0 := (mul_eq_zero.mp (by rw [hu, hv] at hprod; linarith)).resolve_right hv0
      rw [hu0] at hu; exact Or.inl ⟨by linarith, hv⟩
  · exact Or.inr ⟨hu, hv⟩

lemma fan_core (a0 a1 p1 p2 p3 p4 q1 q2 q3 q4 r : ℝ)
    (h1 : (p1 - a0) ^ 2 + (q1 - a1) ^ 2 = r ^ 2)
    (h2 : (p2 - a0) ^ 2 + (q2 - a1) ^ 2 = r ^ 2)
    (h3 : (p3 - a0) ^ 2 + (q3 - a1) ^ 2 = r ^ 2)
    (h4 : (p4 - a0) ^ 2 + (q4 - a1) ^ 2 = r ^ 2) (M0 M1 : ℝ)
    (hM0 : M0 = (p1 + p2 - a0) + (p1 + p3 - a0) + (p3 + p4 - a0) + (p2 + p4 - a0))
    (hM1 : M1 = (q1 + q2 - a1) + (q1 + q3 - a1) + (q3 + q4 - a1) + (q2 + q4 - a1)) :
    (((4 * (p1 + p2 - a0) - M0) ^ 2 - (4 * (q1 + q2 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) *
      (2 * (4 * (p1 + p3 - a0) - M0) * (4 * (q1 + q3 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) -
    (2 * (4 * (p1 + p2 - a0) - M0) * (4 * (q1 + q2 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) *
      (((4 * (p1 + p3 - a0) - M0) ^ 2 - (4 * (q1 + q3 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) = 0 := by
  subst hM0 hM1
  linear_combination
    (-256 * (2*a0*q2 - 2*a0*q3 - 2*a1*p2 + 2*a1*p3 + p2*q3 + p2*q4 - p3*q2 - p3*q4
      - p4*q2 + p4*q3)) * h1
    + (-256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q3 + p1*q4 - p3*q1 + p3*q4
      - p4*q1 - p4*q3)) * h2
    + (256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q2 + p1*q4 - p2*q1 + p2*q4
      - p4*q1 - p4*q2)) * h3
    + (-256 * (-2*a0*q2 + 2*a0*q3 + 2*a1*p2 - 2*a1*p3 + p1*q2 - p1*q3 - p2*q1 - p2*q3
      + p3*q1 + p3*q2)) * h4

lemma apex_geom {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    let M := b₁ + b₂ + b₃ + b₄
    b₁ + b₃ = b₂ + b₄ ∧
    (((4 * b₁ 0 - M 0) ^ 2 - (4 * b₁ 1 - M 1) ^ 2) - ((4 * a 0 - M 0) ^ 2 - (4 * a 1 - M 1) ^ 2)) *
      (2 * (4 * b₂ 0 - M 0) * (4 * b₂ 1 - M 1) - 2 * (4 * a 0 - M 0) * (4 * a 1 - M 1)) -
    (2 * (4 * b₁ 0 - M 0) * (4 * b₁ 1 - M 1) - 2 * (4 * a 0 - M 0) * (4 * a 1 - M 1)) *
      (((4 * b₂ 0 - M 0) ^ 2 - (4 * b₂ 1 - M 1) ^ 2) - ((4 * a 0 - M 0) ^ 2 - (4 * a 1 - M 1) ^ 2)) = 0 := by
  intro M
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp)) (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp)) (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp)) (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp)) (k₄ b₃ (by simp))
  have hpara : b₁ + b₃ = b₂ + b₄ := by
    have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by rw [hb, hc, hd, he]; abel
    have k := congrArg (fun z => z - (a + a)) this
    have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
    have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
    change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
    rwa [l, m] at k
  refine ⟨hpara, ?_⟩
  have coord (x p q : ℝ²) (h : a + x = p + q) (i : Fin 2) : x i = p i + q i - a i := by
    have := congrArg (fun z : ℝ² => z i) h
    simp only [PiLp.add_apply] at this; linarith
  have hb0 := coord b₁ o₁ o₂ hb 0; have hb1 := coord b₁ o₁ o₂ hb 1
  have hc0 := coord b₂ o₁ o₃ hc 0; have hc1 := coord b₂ o₁ o₃ hc 1
  have he0 := coord b₃ o₃ o₄ he 0; have he1 := coord b₃ o₃ o₄ he 1
  have hd0 := coord b₄ o₂ o₄ hd 0; have hd1 := coord b₄ o₂ o₄ hd 1
  have sq (o : ℝ²) (h : dist a o = r) : (o 0 - a 0) ^ 2 + (o 1 - a 1) ^ 2 = r ^ 2 := by
    rw [← h, dist_comm, dist_sq]
  have hM0 : M 0 = (o₁ 0 + o₂ 0 - a 0) + (o₁ 0 + o₃ 0 - a 0) + (o₃ 0 + o₄ 0 - a 0) + (o₂ 0 + o₄ 0 - a 0) := by
    dsimp only [M]; simp only [PiLp.add_apply]; linarith
  have hM1 : M 1 = (o₁ 1 + o₂ 1 - a 1) + (o₁ 1 + o₃ 1 - a 1) + (o₃ 1 + o₄ 1 - a 1) + (o₂ 1 + o₄ 1 - a 1) := by
    dsimp only [M]; simp only [PiLp.add_apply]; linarith
  have K := fan_core (a 0) (a 1) (o₁ 0) (o₂ 0) (o₃ 0) (o₄ 0) (o₁ 1) (o₂ 1) (o₃ 1) (o₄ 1) r
    (sq o₁ (k₁ a (by simp))) (sq o₂ (k₂ a (by simp))) (sq o₃ (k₃ a (by simp))) (sq o₄ (k₄ a (by simp)))
    (M 0) (M 1) hM0 hM1
  rw [← hb0, ← hb1, ← hc0, ← hc1] at K
  exact K

def isFan (a : ℝ²) (Q : Finset ℝ²) : Prop :=
    ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
      OnCircleOfRadius {a, b₁, b₂} r ∧ OnCircleOfRadius {a, b₂, b₃} r ∧
      OnCircleOfRadius {a, b₃, b₄} r ∧ OnCircleOfRadius {a, b₄, b₁} r

noncomputable def apices (X Q : Finset ℝ²) := X.filter fun a => a ∉ Q ∧ isFan a Q
noncomputable def rings (X : Finset ℝ²) :=
  (X.powersetCard 4).filter (fun Q => (apices X Q).Nonempty)
noncomputable def R (N z : ℝ²) := (z 0-N 0/2)^2-(z 1-N 1/2)^2
noncomputable def I (N z : ℝ²) := 2*(z 0-N 0/2)*(z 1-N 1/2)
noncomputable def sec (X : Finset ℝ²) (N : ℝ²) (A B C : ℝ) :=
  X.filter fun z => A*R N z+B*I N z=C
def Valid (X Q : Finset ℝ²) (N : ℝ²) (S : Finset ℝ²) : Prop :=
  Q ∪ apices X Q ⊆ S ∧
  (∃ p q u v : ℝ², Q = {p,u,q,v} ∧ p+q=N ∧ u+v=N) ∧
  ∃ A B C : ℝ, A^2+B^2 ≠ 0 ∧ S = sec X N A B C

lemma construct (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (Q : Finset ℝ²) (h : Q ∈ rings X) :
    ∃ N S, Valid X Q N S := by
  obtain ⟨qm,a,ha⟩ := mem_filter.mp h
  obtain ⟨ax,out,fan⟩ := mem_filter.mp ha
  have hQ : Q ∈ (X.powersetCard 4).filter (fun U => ∃ a ∈ X, a ∉ U ∧ isFan a U) :=
    mem_filter.mpr ⟨qm,a,ax,out,fan⟩
  obtain ⟨hQ4, a₀, ha₀X, ha₀Q, r₀, b₁, b₂, b₃, b₄, hQe, c12, c23, c34, c41⟩ := mem_filter.mp hQ
  obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQ4
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQe ▸ hQc)
  have hb₁ : b₁ ∈ X := hQX (hQe ▸ by simp)
  have hb₂ : b₂ ∈ X := hQX (hQe ▸ by simp)
  have hb₃ : b₃ ∈ X := hQX (hQe ▸ by simp)
  have hb₄ : b₄ ∈ X := hQX (hQe ▸ by simp)
  have ha01 : a₀ ≠ b₁ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha02 : a₀ ≠ b₂ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha03 : a₀ ≠ b₃ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have ha04 : a₀ ≠ b₄ := fun e => ha₀Q (hQe ▸ e ▸ by simp)
  have hpara0 := (apex_geom gp.2 ha₀X hb₁ hb₂ hb₃ hb₄ ha01 ha02 ha03 ha04
    ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41).1
  let M : ℝ² := b₁ + b₂ + b₃ + b₄
  let c : ℝ² := (1 / 4 : ℝ) • M
  have hc0 : c 0 = M 0 / 4 := by simp [c]; ring
  have hc1 : c 1 = M 1 / 4 := by simp [c]; ring
  let sx (x : ℝ²) : ℝ := (4 * x 0 - M 0) ^ 2 - (4 * x 1 - M 1) ^ 2
  let sy (x : ℝ²) : ℝ := 2 * (4 * x 0 - M 0) * (4 * x 1 - M 1)
  let α : ℝ := sy b₂ - sy b₁
  let β : ℝ := -(sx b₂ - sx b₁)
  let γ : ℝ := α * ((b₁ 0 - c 0) ^ 2 - (b₁ 1 - c 1) ^ 2) + 2 * β * (b₁ 0 - c 0) * (b₁ 1 - c 1)
  have hab : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have hα : α = 0 := by nlinarith only [h0]
    have hβ : β = 0 := by nlinarith only [h0]
    have hsx : sx b₁ = sx b₂ := by dsimp only [β] at hβ; linarith only [hβ]
    have hsy : sy b₁ = sy b₂ := by dsimp only [α] at hα; linarith only [hα]
    rcases complex_sq_eq hsx hsy with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact d12 (ext2 (by linarith only [hu]) (by linarith only [hv]))
    · have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
      have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
      simp only [PiLp.add_apply] at hp0 hp1
      have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
      have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
      exact d23 (ext2 (by linarith only [hu, hp0, hM0]) (by linarith only [hv, hp1, hM1]))
  let H := X.filter fun x =>
    α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ
  have hH_iff (x : ℝ²) :
      (α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) = γ) ↔
      ((sx b₁ - sx x) * (sy b₂ - sy x) - (sy b₁ - sy x) * (sx b₂ - sx x) = 0) := by
    have heq : 16 * (α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) + 2 * β * (x 0 - c 0) * (x 1 - c 1) - γ) =
        -((sx b₁ - sx x) * (sy b₂ - sy x) - (sy b₁ - sy x) * (sx b₂ - sx x)) := by
      dsimp only [α, β, γ, sx, sy]
      rw [hc0, hc1]; ring
    constructor <;> intro h <;> linarith only [heq, h]
  have hsq13 : sx b₃ = sx b₁ ∧ sy b₃ = sy b₁ := by
    have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
    have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
    simp only [PiLp.add_apply] at hp0 hp1
    have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
    have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
    have e0 : 4 * b₃ 0 - M 0 = -(4 * b₁ 0 - M 0) := by linarith only [hp0, hM0]
    have e1 : 4 * b₃ 1 - M 1 = -(4 * b₁ 1 - M 1) := by linarith only [hp1, hM1]
    exact ⟨by dsimp only [sx]; rw [e0, e1]; ring, by dsimp only [sy]; rw [e0, e1]; ring⟩
  have hsq24 : sx b₄ = sx b₂ ∧ sy b₄ = sy b₂ := by
    have hp0 := congrArg (fun z : ℝ² => z 0) hpara0
    have hp1 := congrArg (fun z : ℝ² => z 1) hpara0
    simp only [PiLp.add_apply] at hp0 hp1
    have hM0 : M 0 = b₁ 0 + b₂ 0 + b₃ 0 + b₄ 0 := by simp only [M, PiLp.add_apply]
    have hM1 : M 1 = b₁ 1 + b₂ 1 + b₃ 1 + b₄ 1 := by simp only [M, PiLp.add_apply]
    have e0 : 4 * b₄ 0 - M 0 = -(4 * b₂ 0 - M 0) := by linarith only [hp0, hM0]
    have e1 : 4 * b₄ 1 - M 1 = -(4 * b₂ 1 - M 1) := by linarith only [hp1, hM1]
    exact ⟨by dsimp only [sx]; rw [e0, e1]; ring, by dsimp only [sy]; rw [e0, e1]; ring⟩
  have hQH : Q ⊆ H := by
    intro x hx
    refine mem_filter.mpr ⟨hQX hx, (hH_iff x).mpr ?_⟩
    rw [hQe] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · ring
    · ring
    · rw [hsq13.1, hsq13.2]; ring
    · rw [hsq24.1, hsq24.2]; ring
  have hAH : (X.filter fun a => a ∉ Q ∧ isFan a Q) ⊆ H := by
    intro a ha
    obtain ⟨haX, haQ, r, c₁, c₂, c₃, c₄, hQce, k12, k23, k34, k41⟩ := mem_filter.mp ha
    obtain ⟨e12, e13, e14, e23, e24, e34⟩ := distinct4 (hQce ▸ hQc)
    have hc1' : c₁ ∈ X := hQX (hQce ▸ by simp)
    have hc2' : c₂ ∈ X := hQX (hQce ▸ by simp)
    have hc3' : c₃ ∈ X := hQX (hQce ▸ by simp)
    have hc4' : c₄ ∈ X := hQX (hQce ▸ by simp)
    have ac1 : a ≠ c₁ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac2 : a ≠ c₂ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac3 : a ≠ c₃ := fun e => haQ (hQce ▸ e ▸ by simp)
    have ac4 : a ≠ c₄ := fun e => haQ (hQce ▸ e ▸ by simp)
    have hgeom := apex_geom gp.2 haX hc1' hc2' hc3' hc4' ac1 ac2 ac3 ac4
      ⟨e12, e13, e14, e23, e24, e34⟩ k12 k23 k34 k41
    have hMeq : c₁ + c₂ + c₃ + c₄ = M := by
      have hsumQ (x₁ x₂ x₃ x₄ : ℝ²) (h : Q = {x₁, x₂, x₃, x₄})
          (hd : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄) :
          ∑ x ∈ Q, x = x₁ + x₂ + x₃ + x₄ := by
        rw [h, sum_insert (by simp [hd.1, hd.2.1, hd.2.2.1]),
          sum_insert (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
          sum_pair hd.2.2.2.2.2]; abel
      rw [← hsumQ c₁ c₂ c₃ c₄ hQce ⟨e12, e13, e14, e23, e24, e34⟩,
        hsumQ b₁ b₂ b₃ b₄ hQe ⟨d12, d13, d14, d23, d24, d34⟩]
    have hcol_c : (sx c₁ - sx a) * (sy c₂ - sy a) - (sy c₁ - sy a) * (sx c₂ - sx a) = 0 := by
      dsimp only [sx, sy]; rw [← hMeq]; exact hgeom.2
    have hsq_mem (x : ℝ²) (hx : x ∈ Q) :
        (sx x = sx b₁ ∧ sy x = sy b₁) ∨ (sx x = sx b₂ ∧ sy x = sy b₂) := by
      rw [hQe] at hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl hsq13
      · exact Or.inr hsq24
    have hne_sq : ¬ (sx c₁ = sx c₂ ∧ sy c₁ = sy c₂) := by
      rintro ⟨hsx, hsy⟩
      rcases complex_sq_eq hsx hsy with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact e12 (ext2 (by linarith only [hu]) (by linarith only [hv]))
      · have hp0 := congrArg (fun z : ℝ² => z 0) hgeom.1
        have hp1 := congrArg (fun z : ℝ² => z 1) hgeom.1
        simp only [PiLp.add_apply] at hp0 hp1
        have hM0 : M 0 = c₁ 0 + c₂ 0 + c₃ 0 + c₄ 0 := by rw [← hMeq]; simp only [PiLp.add_apply]
        have hM1 : M 1 = c₁ 1 + c₂ 1 + c₃ 1 + c₄ 1 := by rw [← hMeq]; simp only [PiLp.add_apply]
        exact e23 (ext2 (by linarith only [hu, hp0, hM0]) (by linarith only [hv, hp1, hM1]))
    refine mem_filter.mpr ⟨haX, (hH_iff a).mpr ?_⟩
    rcases hsq_mem c₁ (hQce ▸ by simp) with ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ <;>
      rcases hsq_mem c₂ (hQce ▸ by simp) with ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩
    · exact (hne_sq ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩).elim
    · rw [h1x, h1y, h2x, h2y] at hcol_c; exact hcol_c
    · rw [h1x, h1y, h2x, h2y] at hcol_c; linarith only [hcol_c]
    · exact (hne_sq ⟨h1x.trans h2x.symm, h1y.trans h2y.symm⟩).elim
  have hdisj : Disjoint Q (X.filter fun a => a ∉ Q ∧ isFan a Q) := by
    rw [disjoint_left]
    intro x hxQ hxF
    exact (mem_filter.mp hxF).2.1 hxQ
  have hunion : Q ∪ (X.filter fun a => a ∉ Q ∧ isFan a Q) ⊆ H := union_subset hQH hAH

  let N := b₁+b₃
  have hM : M = N+N := by
    change b₁+b₂+b₃+b₄ = _
    rw [show b₁+b₂+b₃+b₄ = (b₁+b₃)+(b₂+b₄) by abel,← hpara0]
  have co (i : Fin 2) : c i = N i/2 := by
    unfold c
    rw [hM]
    change (1/4:ℝ)*(N i + N i)=_
    ring
  refine ⟨N,H,hunion,⟨b₁,b₃,b₂,b₄,hQe,rfl,hpara0.symm⟩,α,β,γ,hab,?_⟩
  unfold H sec
  apply filter_congr
  intro z _
  simp only [R,I,co]
  ring_nf

lemma large {X Q S : Finset ℝ²} {N : ℝ²} (h : Q ∈ rings X) (v : Valid X Q N S) :
    (apices X Q).card + 4 ≤ S.card ∧ 5 ≤ S.card := by
  obtain ⟨q,ne⟩ := mem_filter.mp h
  have four := (mem_powersetCard.mp q).2
  have non := card_pos.mpr ne
  have sep : Disjoint Q (apices X Q) := disjoint_left.mpr (fun _ l k => (mem_filter.mp k).2.1 l)
  have cap := card_le_card v.1
  rw [card_union_of_disjoint sep,four] at cap
  omega

lemma normalized {X Q S : Finset ℝ²} {N : ℝ²} (v : Valid X Q N S) :
    S ⊆ X ∧ ∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
      ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C := by
  obtain ⟨A,B,C,nz,rfl⟩ := v.2.2
  refine ⟨filter_subset _ _,N+N,A,B,16*C,nz,?_⟩
  intro x h
  have eq := (mem_filter.mp h).2
  unfold R I at eq
  change A*((4*x 0-(N 0+N 0))^2-(4*x 1-(N 1+N 1))^2)+
    B*(2*(4*x 0-(N 0+N 0))*(4*x 1-(N 1+N 1)))=16*C
  linear_combination 16*eq

lemma line_det {A B r i u v : ℝ} (nz : A^2+B^2 ≠ 0)
    (h : A*r+B*i=0) (g : A*u+B*v=0) : r*v-i*u=0 := by
  by_cases e : A = 0
  · have bn : B ≠ 0 := by intro k; simp [e,k] at nz
    have eq : B*(r*v-i*u)=0 := by linear_combination r*g-u*h
    exact (mul_eq_zero.mp eq).resolve_left bn
  have eq : A*(r*v-i*u)=0 := by linear_combination v*h-i*g
  exact (mul_eq_zero.mp eq).resolve_left e

private def reQuad (p q x : ℝ²) : ℝ :=
  (x 0-p 0)*(x 0-q 0) - (x 1-p 1)*(x 1-q 1)

private def imQuad (p q x : ℝ²) : ℝ :=
  (x 0-p 0)*(x 1-q 1) + (x 1-p 1)*(x 0-q 0)

def locus (p q x y : ℝ²) : Prop :=
  reQuad p q x * imQuad p q y - imQuad p q x * reQuad p q y = 0



lemma sec_locus {X : Finset ℝ²} {p q x y : ℝ²} {A B C : ℝ} (nz : A^2+B^2 ≠ 0)
    (hp : p ∈ sec X (p+q) A B C) (hx : x ∈ sec X (p+q) A B C)
    (hy : y ∈ sec X (p+q) A B C) : locus p q x y := by
  have aux (z) (hz : z ∈ sec X (p+q) A B C) : A*reQuad p q z+B*imQuad p q z=0 := by
    have a := (mem_filter.mp hz).2
    have b := (mem_filter.mp hp).2
    unfold R I at a b
    simp only [PiLp.add_apply] at a b
    unfold reQuad imQuad
    linear_combination a-b
  exact line_det nz (aux x hx) (aux y hy)

lemma center_equal {X Q T S U : Finset ℝ²} {N M : ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (v : Valid X Q N S) (w : Valid X T M U) (many : 5 ≤ (S ∩ U).card) : N=M := by
  by_contra ne
  obtain ⟨sub,⟨p,q,b,c,eq,rfl,_⟩,A,B,C,nz,rfl⟩ := v
  obtain ⟨sub',⟨r,s,d,e,eq',rfl,_⟩,D,E,F,nn,rfl⟩ := w
  let S := sec X (p+q) A B C
  let U := sec X (r+s) D E F
  change 5 ≤ (S ∩ U).card at many
  have hp : p ∈ S := sub (mem_union_left _ (by simp [eq]))
  have hr : r ∈ U := sub' (mem_union_left _ (by simp [eq']))
  obtain ⟨x,hx,avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q,r,s} : Finset ℝ²).card < (S ∩ U).card from lt_of_le_of_lt card_le_four (by omega))
  simp only [mem_insert,mem_singleton,not_or] at avoid
  have bound := two_hyperbolas_le_four gp avoid.1 avoid.2.1 avoid.2.2.1 avoid.2.2.2 ne
  change (X.filter (fun y => locus p q x y ∧ locus r s x y)).card ≤ 4 at bound
  obtain ⟨xs,xu⟩ := mem_inter.mp hx
  have incl : S ∩ U ⊆ X.filter (fun y => locus p q x y ∧ locus r s x y) := by
    intro y hy
    obtain ⟨ys,yu⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp ys).1,sec_locus nz hp xs ys,sec_locus nn hr xu yu⟩
  have := (card_le_card incl).trans bound
  omega



lemma two_preimages {N p q : ℝ²} (h : R N q=R N p) (k : I N q=I N p) :
    q=p ∨ q=N-p := by
  rcases complex_sq_eq h k with ⟨a,b⟩|⟨a,b⟩
  · left; exact ext2 (by linarith) (by linarith)
  right
  apply ext2
  · change q 0=N 0-p 0; linarith
  · change q 1=N 1-p 1; linarith

lemma transfer_line {A B D E r i u v : ℝ} (nz : A^2+B^2 ≠ 0)
    (different : r ≠ 0 ∨ i ≠ 0) (h : A*r+B*i=0) (k : D*r+E*i=0) (g : A*u+B*v=0) :
    D*u+E*v=0 := by
  have det := line_det nz h g
  rcases different with n|n
  · have eq : r*(D*u+E*v)=0 := by linear_combination u*k+E*det
    exact (mul_eq_zero.mp eq).resolve_left n
  · have eq : i*(D*u+E*v)=0 := by linear_combination v*k-D*det
    exact (mul_eq_zero.mp eq).resolve_left n

lemma concentric_sub {X : Finset ℝ²} {N : ℝ²} {A B C D E F : ℝ}
    (nz : A^2+B^2 ≠ 0) (many : 3 ≤ (sec X N A B C ∩ sec X N D E F).card) :
    sec X N A B C ⊆ sec X N D E F := by
  let W := sec X N A B C ∩ sec X N D E F
  change 3 ≤ W.card at many
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨q,hq,avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,N-p} : Finset ℝ²).card < W.card from lt_of_le_of_lt card_le_two (by omega))
  have diff : R N q-R N p ≠ 0 ∨ I N q-I N p ≠ 0 := by
    by_contra! no
    have t := two_preimages (sub_eq_zero.mp no.1) (sub_eq_zero.mp no.2)
    exact avoid (by simpa using t)
  have p1 := (mem_filter.mp (mem_inter.mp hp).1).2
  have p2 := (mem_filter.mp (mem_inter.mp hp).2).2
  have q1 := (mem_filter.mp (mem_inter.mp hq).1).2
  have q2 := (mem_filter.mp (mem_inter.mp hq).2).2
  intro y hy
  obtain ⟨mem,eq⟩ := mem_filter.mp hy
  have trans : D*(R N y-R N p)+E*(I N y-I N p)=0 :=
    transfer_line nz diff (by linear_combination q1-p1)
      (by linear_combination q2-p2) (by linear_combination eq-p1)
  exact mem_filter.mpr ⟨mem,by linarith⟩

theorem intersection {X Q T S U : Finset ℝ²} {N M : ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (v : Valid X Q N S) (w : Valid X T M U) (ne : S ≠ U) : (S ∩ U).card ≤ 4 := by
  by_contra! big
  have e := center_equal gp v w big
  subst M
  obtain ⟨A,B,C,nz,rfl⟩ := v.2.2
  obtain ⟨D,E,F,nn,rfl⟩ := w.2.2
  apply ne
  exact Subset.antisymm (concentric_sub nz (by omega))
    (concentric_sub nn (by rw [inter_comm];omega))

noncomputable def pairs (S : Finset ℝ²) (N : ℝ²) :=
  (S.powersetCard 2).filter fun B => ∑ p ∈ B, p = N

lemma pair_unique {S B : Finset ℝ²} {N p : ℝ²} (h : B ∈ pairs S N) (hp : p ∈ B) :
    B = {p,N-p} := by
  obtain ⟨hb,eq⟩ := mem_filter.mp h
  have size := (mem_powersetCard.mp hb).2
  have one : (B.erase p).card=1 := by rw [card_erase_of_mem hp,size]
  obtain ⟨q,e⟩ := card_eq_one.mp one
  have out : p ≠ q := by simpa [e] using notMem_erase p B
  have pe : B = {p,q} := by rw [← insert_erase hp,e]
  rw [pe,sum_pair out] at eq
  have qe : q = N-p := by rw [← eq];abel
  exact pe.trans (by rw [qe])

theorem matching (S : Finset ℝ²) (N : ℝ²) : (pairs S N).card ≤ S.card/2 := by
  let B := pairs S N
  have dis : (B : Set (Finset ℝ²)).PairwiseDisjoint id := by
    intro T ht U hu ne
    exact disjoint_left.mpr (fun p h k => ne ((pair_unique ht h).trans (pair_unique hu k).symm))
  have sub : B.biUnion id ⊆ S := by
    intro p hp
    obtain ⟨T,ht,m⟩ := mem_biUnion.mp hp
    exact (mem_powersetCard.mp (mem_filter.mp ht).1).1 m
  have count : (B.biUnion id).card=B.card*2 := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _T ∈ B, 2 := sum_congr rfl (fun T ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2)
      _ = _ := by simp
  have bound := card_le_card sub
  change B.card ≤ S.card / 2
  omega

lemma generated {X Q S : Finset ℝ²} {N : ℝ²} (v : Valid X Q N S) (h : Q ∈ rings X) :
    Q ∈ ((pairs S N).powersetCard 2).image (fun L => L.biUnion id) := by
  have four := (mem_powersetCard.mp (mem_filter.mp h).1).2
  obtain ⟨sub,⟨p,q,u,w,rfl,hp,hu⟩,_⟩ := v
  obtain ⟨pu,pq,pw,uq,uw,qw⟩ := distinct4 four
  let B : Finset ℝ² := {p,q}
  let C : Finset ℝ² := {u,w}
  have incl : {p,u,q,w} ⊆ S := subset_union_left.trans sub
  have first : B ∈ pairs S N := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨(by intro x hx; apply incl; simp only [B,mem_insert,mem_singleton] at hx ⊢; tauto),
      card_pair pq⟩,by simpa [B,pq] using hp⟩
  have last : C ∈ pairs S N := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨(by intro x hx; apply incl; simp only [C,mem_insert,mem_singleton] at hx ⊢; tauto),
      card_pair uw⟩,by simpa [C,uw] using hu⟩
  have ne : B ≠ C := by intro eq; have m : p ∈ C := eq ▸ (by simp [B]); simp [C,pu,pw] at m
  refine mem_image.mpr ⟨{B,C},mem_powersetCard.mpr
    ⟨insert_subset first (singleton_subset_iff.mpr last),card_pair ne⟩,?_⟩
  ext x
  simp [B,C]
  <;> tauto

theorem assignments (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²)) :
    ∃ F : Finset ℝ² → Finset ℝ²,
    (∀ Q ∈ rings X, F Q ⊆ X ∧ (apices X Q).card + 4 ≤ (F Q).card ∧
      (let S := F Q; ∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C)) ∧
    (∀ Q ∈ rings X, ∀ T ∈ rings X, F Q ≠ F T → (F Q ∩ F T).card ≤ 4) ∧
    (∀ Q ∈ rings X, ((rings X).filter (fun T => F T = F Q)).card ≤ ((F Q).card / 2).choose 2) := by
  have pick (Q : Finset ℝ²) : ∃ N S, Q ∈ rings X → Valid X Q N S := by
    by_cases h : Q ∈ rings X
    · obtain ⟨N,S,v⟩ := construct X gp Q h
      exact ⟨N,S,fun _ => v⟩
    · exact ⟨0,∅,fun m => (h m).elim⟩
  choose N F valid using pick
  refine ⟨F,?_,?_,?_⟩
  · intro Q h
    obtain ⟨sub,eq⟩ := normalized (valid Q h)
    exact ⟨sub,(large h (valid Q h)).1,eq⟩
  · intro Q h T k ne
    exact intersection gp (valid Q h) (valid T k) ne
  intro Q h
  let B := pairs (F Q) (N Q)
  have incl : ((rings X).filter (fun T => F T = F Q)) ⊆
      (B.powersetCard 2).image (fun L => L.biUnion id) := by
    intro T m
    obtain ⟨k,e⟩ := mem_filter.mp m
    have same : N T = N Q := center_equal gp (valid T k) (valid Q h) (by
      rw [e,inter_self];exact (large h (valid Q h)).2)
    have v := valid T k
    rw [e,same] at v
    exact generated v k
  calc
    _ ≤ ((B.powersetCard 2).image (fun L => L.biUnion id)).card := card_le_card incl
    _ ≤ (B.powersetCard 2).card := card_image_le
    _ = B.card.choose 2 := card_powersetCard 2 B
    _ ≤ _ := Nat.choose_le_choose 2 (matching (F Q) (N Q))
end FanSections


theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1.H2 := FanSections.assignments
