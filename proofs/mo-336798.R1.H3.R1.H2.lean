import OMAReductions.R_mo_336798_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H2

open OMA.R_mo_336798_R1_H3_R1

private lemma sum_indicator {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∑ v : Fin n, (if P v then (1 : ℤ) else 0)) = ({v : Fin n | P v}.ncard : ℤ) := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  exact_mod_cast congrArg Finset.card
    (by ext v; simp : Finset.univ.filter P = {v : Fin n | P v}.toFinset)

private lemma exists_nat_of_unique {α : Type*} (P : α → Prop) (f : α → ℕ)
    (h : ∀ a b, P a → P b → f a = f b) : ∃ c : ℕ, ∀ a, P a → f a = c := by
  by_cases hex : ∃ a, P a
  · rcases hex with ⟨a0, ha0⟩
    exact ⟨f a0, fun a ha => h a a0 ha ha0⟩
  · exact ⟨0, fun a ha => (hex ⟨a, ha⟩).elim⟩

end OMA.P_mo_336798_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1.H2 := by
  classical
  intro n G hn ⟨r, H, hnr, hpm, hdiag, hsym, hadj, hrow, hhad, hstar⟩
  let A : Fin n → Fin n → ℤ := fun x y => if G.Adj x y then 1 else 0
  have hH_eq : ∀ x y : Fin n, H x y = 1 - 2 * A x y := by
    intro x y
    dsimp [A]
    by_cases h : G.Adj x y
    · rw [if_pos h, (hadj x y).mp h]; ring
    · rw [if_neg h]
      rcases hpm x y with h1 | hm1
      · rw [h1]; ring
      · exact (h ((hadj x y).mpr hm1)).elim
  have hA_sym : ∀ x y : Fin n, A x y = A y x := by
    intro x y
    dsimp [A]
    simp [G.adj_comm]
  have hsumA : ∀ x : Fin n, ∑ v : Fin n, A v x = ({v : Fin n | G.Adj v x}.ncard : ℤ) := by
    intro x
    exact OMA.P_mo_336798_R1_H3_R1_H2.sum_indicator (fun v => G.Adj v x)
  have hsumAA : ∀ x y : Fin n,
      ∑ v : Fin n, A v x * A v y = ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) := by
    intro x y
    have hpt : ∀ v : Fin n, A v x * A v y = if G.Adj v x ∧ G.Adj v y then (1 : ℤ) else 0 := by
      intro v
      dsimp [A]
      by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y <;> simp [hx, hy]
    simp_rw [hpt]
    exact OMA.P_mo_336798_R1_H3_R1_H2.sum_indicator (fun v => G.Adj v x ∧ G.Adj v y)
  have hsumAAA : ∀ x y z : Fin n,
      ∑ v : Fin n, A v x * A v y * A v z =
        ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) := by
    intro x y z
    have hpt : ∀ v : Fin n,
        A v x * A v y * A v z = if G.Adj v x ∧ G.Adj v y ∧ G.Adj v z then (1 : ℤ) else 0 := by
      intro v
      dsimp [A]
      by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y <;> by_cases hz : G.Adj v z <;>
        simp [hx, hy, hz]
    simp_rw [hpt]
    exact OMA.P_mo_336798_R1_H3_R1_H2.sum_indicator (fun v => G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)
  have hdegZ : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 2 * r ^ 2 - r := by
    intro x
    have h1 := hrow x
    have h2 : ∑ v : Fin n, H x v = ∑ v : Fin n, (1 - 2 * A v x) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hsym x v, hH_eq v x]
    rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hsumA x, hnr] at h1
    linarith
  have hcnZ : ∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = r ^ 2 - r := by
    intro x y hxy
    have h1 := hhad x y
    rw [if_neg hxy] at h1
    have h2 : ∑ w : Fin n, H x w * H y w =
        ∑ w : Fin n, (1 - 2 * A w x - 2 * A w y + 4 * (A w x * A w y)) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hsym x w, hsym y w, hH_eq w x, hH_eq w y]
      ring
    rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hsumA x, hsumA y, hsumAA x y, hdegZ x, hdegZ y, hnr] at h1
    linarith
  have htriZ : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      8 * ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) =
        4 * r ^ 2 - 6 * r - 2 * r * H x y * H y z * H z x := by
    intro x y z hxy hyz hxz
    have h1 := hstar x y z
    have h2 : ∑ w : Fin n, H x w * H y w * H z w =
        ∑ w : Fin n, (1 - 2 * A w x - 2 * A w y - 2 * A w z +
          4 * (A w x * A w y) + 4 * (A w y * A w z) + 4 * (A w x * A w z) -
          8 * (A w x * A w y * A w z)) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hsym x w, hsym y w, hsym z w, hH_eq w x, hH_eq w y, hH_eq w z]
      ring
    rw [h2] at h1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      hsumA, hsumAA, hsumAAA] at h1
    rw [hdegZ x, hdegZ y, hdegZ z, hcnZ x y hxy, hcnZ y z hyz, hcnZ x z hxz, hnr] at h1
    linarith
  have h0n : 0 < n := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{v : Fin n | G.Adj v ⟨0, h0n⟩}.ncard, fun x => ?_⟩
    exact_mod_cast (hdegZ x).trans (hdegZ ⟨0, h0n⟩).symm
  · have hnn : 0 ≤ r ^ 2 - r := by
      by_cases hr : r ≤ 0 <;> nlinarith
    refine ⟨(r ^ 2 - r).toNat, (r ^ 2 - r).toNat, fun x y hxy => ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · have hc := hcnZ x y hxy
      omega
    · have hc := hcnZ x y hxy
      omega
  · have hH_pos : ∀ u v : Fin n, G.Adj u v → H u v = -1 := fun u v h => (hadj u v).mp h
    have hH_neg : ∀ u v : Fin n, ¬ G.Adj u v → H u v = 1 := by
      intro u v h
      rcases hpm u v with h1 | hm1
      · exact h1
      · exact (h ((hadj u v).mpr hm1)).elim
    let f : Fin n × Fin n × Fin n → ℕ :=
      fun t => {v : Fin n | G.Adj v t.1 ∧ G.Adj v t.2.1 ∧ G.Adj v t.2.2}.ncard
    have hP0 : ∃ a0 : ℕ, ∀ t : Fin n × Fin n × Fin n,
        (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          ¬ G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ ¬ G.Adj t.1 t.2.2) → f t = a0 := by
      apply OMA.P_mo_336798_R1_H3_R1_H2.exists_nat_of_unique
      rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hxy, hyz, hxz, h1, h2, h3⟩ ⟨hxy', hyz', hxz', h1', h2', h3'⟩
      have ha := htriZ x y z hxy hyz hxz
      have hb := htriZ x' y' z' hxy' hyz' hxz'
      rw [hH_neg x y h1, hH_neg y z h2, hsym z x, hH_neg x z h3] at ha
      rw [hH_neg x' y' h1', hH_neg y' z' h2', hsym z' x', hH_neg x' z' h3'] at hb
      dsimp [f]
      omega
    have hP1 : ∃ a1 : ℕ, ∀ t : Fin n × Fin n × Fin n,
        (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          ((G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ ¬ G.Adj t.1 t.2.2) ∨
           (¬ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ ¬ G.Adj t.1 t.2.2) ∨
           (¬ G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2))) → f t = a1 := by
      apply OMA.P_mo_336798_R1_H3_R1_H2.exists_nat_of_unique
      rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hxy, hyz, hxz, hp⟩ ⟨hxy', hyz', hxz', hp'⟩
      have hprod : ∀ u v w : Fin n,
          ((G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj u w) ∨
           (¬ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w) ∨
           (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj u w)) → H u v * H v w * H w u = -1 := by
        rintro u v w (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · rw [hH_pos u v h1, hH_neg v w h2, hsym w u, hH_neg u w h3]; ring
        · rw [hH_neg u v h1, hH_pos v w h2, hsym w u, hH_neg u w h3]; ring
        · rw [hH_neg u v h1, hH_neg v w h2, hsym w u, hH_pos u w h3]; ring
      have ha := htriZ x y z hxy hyz hxz
      have hb := htriZ x' y' z' hxy' hyz' hxz'
      have hpa := hprod x y z hp
      have hpb := hprod x' y' z' hp'
      have ha' : 8 * (f (x, y, z) : ℤ) = 4 * r ^ 2 - 4 * r := by
        dsimp [f]; linear_combination ha - 2 * r * hpa
      have hb' : 8 * (f (x', y', z') : ℤ) = 4 * r ^ 2 - 4 * r := by
        dsimp [f]; linear_combination hb - 2 * r * hpb
      omega
    have hP2 : ∃ a2 : ℕ, ∀ t : Fin n × Fin n × Fin n,
        (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          ((G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ ¬ G.Adj t.1 t.2.2) ∨
           (G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2) ∨
           (¬ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2))) → f t = a2 := by
      apply OMA.P_mo_336798_R1_H3_R1_H2.exists_nat_of_unique
      rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hxy, hyz, hxz, hp⟩ ⟨hxy', hyz', hxz', hp'⟩
      have hprod : ∀ u v w : Fin n,
          ((G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w) ∨
           (G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj u w) ∨
           (¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) → H u v * H v w * H w u = 1 := by
        rintro u v w (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · rw [hH_pos u v h1, hH_pos v w h2, hsym w u, hH_neg u w h3]; ring
        · rw [hH_pos u v h1, hH_neg v w h2, hsym w u, hH_pos u w h3]; ring
        · rw [hH_neg u v h1, hH_pos v w h2, hsym w u, hH_pos u w h3]; ring
      have ha := htriZ x y z hxy hyz hxz
      have hb := htriZ x' y' z' hxy' hyz' hxz'
      have hpa := hprod x y z hp
      have hpb := hprod x' y' z' hp'
      have ha' : 8 * (f (x, y, z) : ℤ) = 4 * r ^ 2 - 8 * r := by
        dsimp [f]; linear_combination ha - 2 * r * hpa
      have hb' : 8 * (f (x', y', z') : ℤ) = 4 * r ^ 2 - 8 * r := by
        dsimp [f]; linear_combination hb - 2 * r * hpb
      omega
    have hP3 : ∃ a3 : ℕ, ∀ t : Fin n × Fin n × Fin n,
        (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
          G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2) → f t = a3 := by
      apply OMA.P_mo_336798_R1_H3_R1_H2.exists_nat_of_unique
      rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hxy, hyz, hxz, h1, h2, h3⟩ ⟨hxy', hyz', hxz', h1', h2', h3'⟩
      have ha := htriZ x y z hxy hyz hxz
      have hb := htriZ x' y' z' hxy' hyz' hxz'
      rw [hH_pos x y h1, hH_pos y z h2, hsym z x, hH_pos x z h3] at ha
      rw [hH_pos x' y' h1', hH_pos y' z' h2', hsym z' x', hH_pos x' z' h3'] at hb
      dsimp [f]
      omega
    rcases hP0 with ⟨a0, ha0⟩
    rcases hP1 with ⟨a1, ha1⟩
    rcases hP2 with ⟨a2, ha2⟩
    rcases hP3 with ⟨a3, ha3⟩
    exact ⟨a0, a1, a2, a3, fun x y z hxy hyz hxz =>
      ⟨fun h => ha0 (x, y, z) ⟨hxy, hyz, hxz, h⟩,
       fun h => ha1 (x, y, z) ⟨hxy, hyz, hxz, h⟩,
       fun h => ha2 (x, y, z) ⟨hxy, hyz, hxz, h⟩,
       fun h => ha3 (x, y, z) ⟨hxy, hyz, hxz, h⟩⟩⟩
