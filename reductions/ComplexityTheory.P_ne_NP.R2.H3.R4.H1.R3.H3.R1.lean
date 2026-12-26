import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R3.H3
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1

open ComplexityTheory

/-- Packaging a polytime suffix predicate as an erasing map is polytime. -/
def H1 : Prop :=
  ∀ accept : List Bool → List Bool → Bool,
    IsPolyTime (fun p : List Bool × List Bool => accept p.1 p.2) →
    let F := fun v : List Bool =>
      let b := v.length / 3
      let u := v.take (2 * b)
      let w := v.drop (2 * b)
      if v.length = 3 * b ∧ 0 < b ∧ w ≠ List.replicate b false ∧ accept u w then
        u ++ List.replicate b false
      else List.replicate v.length false
    IsPolyTime F

/-- Suffix extraction from a polytime inverter is polytime. -/
def H2 : Prop :=
  ∀ g : ((List Bool × List Bool) × List Bool) → List Bool,
    IsPolyTime g →
    IsPolyTime (fun q => (g q).drop (2 * (q.2.length / 3)))

/-- A polytime suffix predicate with no polytime finder on the exponential pad. -/
def H3 : Prop :=
  ∃ accept : List Bool → List Bool → Bool,
    IsPolyTime (fun p : List Bool × List Bool => accept p.1 p.2) ∧
    ¬ ∃ h : ((List Bool × List Bool) × List Bool) → List Bool,
      IsPolyTime h ∧
      ∀ t : ℕ, ∀ x : List Bool, (16 ≤ t ∧ 3 * x.length ≤ t ^ 4) →
        (∃ (b : ℕ) (w : List Bool),
          0 < b ∧ x.length = 3 * b ∧
          x = x.take (2 * b) ++ List.replicate b false ∧
          x ≠ List.replicate x.length false ∧
          w.length = b ∧ w ≠ List.replicate b false ∧
          accept (x.take (2 * b)) w) →
        let b := x.length / 3
        let w := h ((List.replicate t false, List.replicate (2 ^ t) false), x)
        w.length = b ∧ w ≠ List.replicate b false ∧ accept (x.take (2 * b)) w

lemma package_length (accept : List Bool → List Bool → Bool) (v : List Bool) :
    let F := fun v : List Bool =>
      let b := v.length / 3
      let u := v.take (2 * b)
      let w := v.drop (2 * b)
      if v.length = 3 * b ∧ 0 < b ∧ w ≠ List.replicate b false ∧ accept u w then
        u ++ List.replicate b false
      else List.replicate v.length false
    (F v).length = v.length := by
  let b := fun s : List Bool => s.length / 3
  let u := fun s : List Bool => s.take (2 * b s)
  let w := fun s : List Bool => s.drop (2 * b s)
  let valid := fun s : List Bool =>
    s.length = 3 * b s ∧ 0 < b s ∧ w s ≠ List.replicate (b s) false ∧ accept (u s) (w s)
  change (if valid v then u v ++ List.replicate (b v) false else List.replicate v.length false).length = v.length
  by_cases h : valid v
  · rw [if_pos h]
    rcases h with ⟨hlen, hb, hnz, ha⟩
    have hu : (u v).length = 2 * b v := by
      dsimp [u]
      rw [List.length_take, Nat.min_eq_left (by omega : 2 * b v ≤ v.length)]
    rw [List.length_append, List.length_replicate, hu]
    omega
  · rw [if_neg h, List.length_replicate]

lemma package_cases (accept : List Bool → List Bool → Bool) (v : List Bool) :
    let F := fun v : List Bool =>
      let b := v.length / 3
      let u := v.take (2 * b)
      let w := v.drop (2 * b)
      if v.length = 3 * b ∧ 0 < b ∧ w ≠ List.replicate b false ∧ accept u w then
        u ++ List.replicate b false
      else List.replicate v.length false
    F v = List.replicate v.length false ∨
      ∃ b : ℕ, 0 < b ∧ v.length = 3 * b ∧
        F v = v.take (2 * b) ++ List.replicate b false := by
  let b := fun s : List Bool => s.length / 3
  let u := fun s : List Bool => s.take (2 * b s)
  let w := fun s : List Bool => s.drop (2 * b s)
  let valid := fun s : List Bool =>
    s.length = 3 * b s ∧ 0 < b s ∧ w s ≠ List.replicate (b s) false ∧ accept (u s) (w s)
  change (if valid v then u v ++ List.replicate (b v) false else List.replicate v.length false) =
      List.replicate v.length false ∨
    ∃ b0 : ℕ, 0 < b0 ∧ v.length = 3 * b0 ∧
      (if valid v then u v ++ List.replicate (b v) false else List.replicate v.length false) =
        v.take (2 * b0) ++ List.replicate b0 false
  by_cases h : valid v
  · right
    refine ⟨b v, h.2.1, h.1, ?_⟩
    rw [if_pos h]
  · left
    rw [if_neg h]

lemma package_zero (accept : List Bool → List Bool → Bool) (v : List Bool) :
    let F := fun v : List Bool =>
      let b := v.length / 3
      let u := v.take (2 * b)
      let w := v.drop (2 * b)
      if v.length = 3 * b ∧ 0 < b ∧ w ≠ List.replicate b false ∧ accept u w then
        u ++ List.replicate b false
      else List.replicate v.length false
    F (F v) = List.replicate v.length false := by
  let b := fun s : List Bool => s.length / 3
  let u := fun s : List Bool => s.take (2 * b s)
  let w := fun s : List Bool => s.drop (2 * b s)
  let valid := fun s : List Bool =>
    s.length = 3 * b s ∧ 0 < b s ∧ w s ≠ List.replicate (b s) false ∧ accept (u s) (w s)
  let F := fun s : List Bool =>
    if valid s then u s ++ List.replicate (b s) false else List.replicate s.length false
  change F (F v) = List.replicate v.length false
  have hzero (s : List Bool) (hs : s.length = 3 * b s) (hu : (u s).length = 2 * b s) :
      ¬ valid (u s ++ List.replicate (b s) false) := by
    intro hv
    have hbout : b (u s ++ List.replicate (b s) false) = b s := by
      dsimp [b]
      have hlen : (u s ++ List.replicate (b s) false).length = 3 * b s := by
        rw [List.length_append, List.length_replicate, hu]
        omega
      rw [hlen]
      omega
    have hwout : w (u s ++ List.replicate (b s) false) = List.replicate (b s) false := by
      dsimp [w]
      rw [hbout, show 2 * b s = (u s).length from hu.symm]
      exact List.drop_left
    apply hv.2.2.1
    rw [hbout, hwout]
  by_cases h : valid v
  · have hFv : F v = u v ++ List.replicate (b v) false := by simp [F, h]
    rw [hFv]
    have hu : (u v).length = 2 * b v := by
      dsimp [u]
      rw [List.length_take, Nat.min_eq_left (by have := h.1; omega : 2 * b v ≤ v.length)]
    have hlen : (u v ++ List.replicate (b v) false).length = v.length := by
      rw [List.length_append, List.length_replicate, hu]
      have := h.1
      omega
    have hout := hzero v h.1 hu
    rw [show F (u v ++ List.replicate (b v) false) =
      List.replicate (u v ++ List.replicate (b v) false).length false by simp [F, hout]]
    rw [hlen]
  · have hFv : F v = List.replicate v.length false := by simp [F, h]
    rw [hFv]
    have hvalid : ¬ valid (List.replicate v.length false) := by
      intro hv
      apply hv.2.2.1
      dsimp [w, b]
      simp only [List.length_replicate, List.drop_replicate]
      congr 1
      have hlen := hv.1
      simp only [List.length_replicate] at hlen
      omega
    rw [show F (List.replicate v.length false) =
      List.replicate (List.replicate v.length false).length false by simp [F, hvalid]]
    rw [List.length_replicate]

lemma package_preimage (accept : List Bool → List Bool → Bool)
    (x w0 : List Bool) (b0 : ℕ) (hb0 : 0 < b0) (hxlen : x.length = 3 * b0)
    (hxtrunc : x = x.take (2 * b0) ++ List.replicate b0 false)
    (hw0len : w0.length = b0) (hw0nz : w0 ≠ List.replicate b0 false)
    (ha : accept (x.take (2 * b0)) w0) :
    let F := fun v : List Bool =>
      let b := v.length / 3
      let u := v.take (2 * b)
      let w := v.drop (2 * b)
      if v.length = 3 * b ∧ 0 < b ∧ w ≠ List.replicate b false ∧ accept u w then
        u ++ List.replicate b false
      else List.replicate v.length false
    ∃ v, F v = x := by
  let b := fun s : List Bool => s.length / 3
  let u := fun s : List Bool => s.take (2 * b s)
  let w := fun s : List Bool => s.drop (2 * b s)
  let valid := fun s : List Bool =>
    s.length = 3 * b s ∧ 0 < b s ∧ w s ≠ List.replicate (b s) false ∧ accept (u s) (w s)
  let F := fun s : List Bool =>
    if valid s then u s ++ List.replicate (b s) false else List.replicate s.length false
  change ∃ v, F v = x
  let pre := x.take (2 * b0)
  let v := pre ++ w0
  have hpre : pre.length = 2 * b0 := by
    dsimp [pre]
    rw [List.length_take, Nat.min_eq_left (by omega : 2 * b0 ≤ x.length)]
  have hvl : v.length = 3 * b0 := by
    dsimp [v]
    rw [List.length_append, hpre, hw0len]
    omega
  have hbv : b v = b0 := by
    dsimp [b]
    omega
  have huv : u v = pre := by
    dsimp [u]
    rw [hbv, show 2 * b0 = pre.length from hpre.symm]
    exact List.take_left
  have hwv : w v = w0 := by
    dsimp [w]
    rw [hbv, show 2 * b0 = pre.length from hpre.symm]
    exact List.drop_left
  have hvalid : valid v := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hbv, hwv]
      exact hw0nz
    · rw [huv, hwv]
      exact ha
  refine ⟨v, ?_⟩
  rw [show F v = u v ++ List.replicate (b v) false by simp [F, hvalid]]
  rw [hbv, huv]
  exact hxtrunc.symm

lemma package_suffix_of_eq (accept : List Bool → List Bool → Bool) (x z : List Bool)
    (hxnz : x ≠ List.replicate x.length false)
    (h : let F := fun v : List Bool =>
      let b := v.length / 3
      let u := v.take (2 * b)
      let w := v.drop (2 * b)
      if v.length = 3 * b ∧ 0 < b ∧ w ≠ List.replicate b false ∧ accept u w then
        u ++ List.replicate b false
      else List.replicate v.length false
    F z = x) :
    z.length = x.length ∧
    (z.drop (2 * (z.length / 3))).length = z.length / 3 ∧
    z.drop (2 * (z.length / 3)) ≠ List.replicate (z.length / 3) false ∧
    accept (x.take (2 * (z.length / 3))) (z.drop (2 * (z.length / 3))) := by
  let b := fun s : List Bool => s.length / 3
  let u := fun s : List Bool => s.take (2 * b s)
  let w := fun s : List Bool => s.drop (2 * b s)
  let valid := fun s : List Bool =>
    s.length = 3 * b s ∧ 0 < b s ∧ w s ≠ List.replicate (b s) false ∧ accept (u s) (w s)
  let F := fun s : List Bool =>
    if valid s then u s ++ List.replicate (b s) false else List.replicate s.length false
  change F z = x at h
  by_cases hz : valid z
  · have hFz : F z = u z ++ List.replicate (b z) false := by simp [F, hz]
    have hxeq : u z ++ List.replicate (b z) false = x := by rw [← hFz]; exact h
    have huzlen : (u z).length = 2 * b z := by
      dsimp [u]
      rw [List.length_take, Nat.min_eq_left (by have := hz.1; omega : 2 * b z ≤ z.length)]
    have hxlen : x.length = 3 * b z := by
      have hlen := congrArg List.length hxeq
      simp only [List.length_append, List.length_replicate, huzlen] at hlen
      omega
    have hzhx : z.length = x.length := by
      have := hz.1
      omega
    have hux : u z = x.take (2 * b z) := by
      calc
        u z = (u z ++ List.replicate (b z) false).take (2 * b z) := by
          rw [← huzlen]
          exact (List.take_left).symm
        _ = x.take (2 * b z) := by rw [hxeq]
    have hwlen : (w z).length = b z := by
      dsimp [w]
      rw [List.length_drop]
      have := hz.1
      omega
    have hwnz : w z ≠ List.replicate (b z) false := hz.2.2.1
    have ha : accept (x.take (2 * b z)) (w z) := by
      rw [← hux]
      exact hz.2.2.2
    exact ⟨hzhx, hwlen, hwnz, ha⟩
  · have hFz : F z = List.replicate z.length false := by simp [F, hz]
    have hxzero : x = List.replicate z.length false := h.symm.trans hFz
    have hlen : z.length = x.length := by
      have hlength := congrArg List.length hxzero
      simp only [List.length_replicate] at hlength
      exact hlength.symm
    exfalso
    apply hxnz
    calc
      x = List.replicate z.length false := hxzero
      _ = List.replicate x.length false := by rw [hlen]

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3.H3 := by
  rintro hpack hextract ⟨accept, tAccept, hard⟩
  unfold OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3.H3
  let b := fun s : List Bool => s.length / 3
  let u := fun s : List Bool => s.take (2 * b s)
  let w := fun s : List Bool => s.drop (2 * b s)
  let valid := fun s : List Bool =>
    s.length = 3 * b s ∧ 0 < b s ∧ w s ≠ List.replicate (b s) false ∧ accept (u s) (w s)
  let F := fun s : List Bool =>
    if valid s then u s ++ List.replicate (b s) false else List.replicate s.length false
  have tF : IsPolyTime F := hpack accept tAccept
  refine ⟨F, tF, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    exact package_length accept v
  · intro v
    exact package_zero accept v
  · intro v
    exact package_cases accept v
  · rintro ⟨g, tg, hg⟩
    apply hard
    let h := fun q : ((List Bool × List Bool) × List Bool) =>
      (g q).drop (2 * (q.2.length / 3))
    have th : IsPolyTime h := hextract g tg
    refine ⟨h, th, ?_⟩
    intro t x ht hex
    rcases hex with ⟨b0, w0, hb0, hxlen, hxtrunc, hxnz, hw0len, hw0nz, ha⟩
    let q := ((List.replicate t false, List.replicate (2 ^ t) false), x)
    let z := g q
    have hpre : ∃ v, F v = x := by
      exact package_preimage accept x w0 b0 hb0 hxlen hxtrunc hw0len hw0nz ha
    have hFz : F z = x := hg t x ht hpre
    rcases package_suffix_of_eq accept x z hxnz hFz with ⟨hzhx, hwlen, hwnz, ha'⟩
    have hdiv : z.length / 3 = x.length / 3 := by rw [hzhx]
    change (z.drop (2 * (x.length / 3))).length = x.length / 3 ∧
      z.drop (2 * (x.length / 3)) ≠ List.replicate (x.length / 3) false ∧
      accept (x.take (2 * (x.length / 3))) (z.drop (2 * (x.length / 3)))
    rw [← hdiv]
    exact ⟨hwlen, hwnz, ha'⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R3_H3_R1
