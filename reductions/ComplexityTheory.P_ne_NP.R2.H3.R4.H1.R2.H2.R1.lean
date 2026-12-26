import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1

open ComplexityTheory

/-- Concrete code eval has the required short and long prefix behavior. -/
def H1 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTime R →
    (∀ n : ℕ, R (List.replicate n false, List.replicate n false) = true) →
    let eval := fun p : List Bool × List Bool =>
      let c := p.1
      let a := p.2
      let n := a.length
      let x := c.take n
      let w := (c.drop n).take n
      let i := a.foldl (fun j b => 2 * j + cond b 1 0) 0
      if c.length = 2 * n ∧ R (x, w) = true ∧ i < c.length then
        c.getD i false
      else false
    let viable := fun (n : ℕ) (v : List Bool) =>
      ∃ table : List Bool, table.length = 2 ^ n ∧ table.take v.length = v ∧
        ∃ c : List Bool, c.length ≤ (n + 1) ^ 4 ∧ ∀ a : List Bool, a.length = n →
          eval (c, a) = (table[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false
    IsPolyTime eval ∧
    (∀ (n : ℕ) (x : List Bool), x.length = n →
      (viable n x ↔ ∃ w : List Bool, w.length = n ∧ R (x, w) = true)) ∧
    (∀ (n : ℕ) (v : List Bool), 2 * n ≤ v.length → v.length ≤ 2 ^ n →
      (viable n v ↔
        R (v.take n, (v.drop n).take n) = true ∧
          ∀ b ∈ v.drop (2 * n), b = false))

/-- A capped polytime scan checks the relation and a zero suffix. -/
def H2 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTime R →
    (∀ n : ℕ, R (List.replicate n false, List.replicate n false) = true) →
    ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
      ∀ (n : ℕ) (v : List Bool), v.length ≤ 2 ^ n →
        let q := v.foldl (fun s b => step (s, b)) (init (List.replicate n false))
        q.length ≤ 4 * n + 2 ∧
          (2 * n ≤ v.length →
            (out q = true ↔
              R (v.take n, (v.drop n).take n) = true ∧
                ∀ b ∈ v.drop (2 * n), b = false))

/-- A hard bounded-witness relation with a known all-zero witness. -/
def H3 : Prop :=
  ∃ R : List Bool × List Bool → Bool,
    IsPolyTime R ∧
    (∀ n : ℕ, R (List.replicate n false, List.replicate n false) = true) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool,
      IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ R (x, w) = true)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2.H2 := by
  rintro heval hscan ⟨R, tR, hzero, hard⟩
  unfold OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2.H2
  let eval := fun p : List Bool × List Bool =>
    let c := p.1
    let a := p.2
    let n := a.length
    let x := c.take n
    let w := (c.drop n).take n
    let i := a.foldl (fun j b => 2 * j + cond b 1 0) 0
    if c.length = 2 * n ∧ R (x, w) = true ∧ i < c.length then
      c.getD i false
    else false
  let viable := fun (n : ℕ) (v : List Bool) =>
    ∃ table : List Bool, table.length = 2 ^ n ∧ table.take v.length = v ∧
      ∃ c : List Bool, c.length ≤ (n + 1) ^ 4 ∧ ∀ a : List Bool, a.length = n →
        eval (c, a) = (table[a.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false
  rcases heval R tR hzero with ⟨teval, hshort, hlong⟩
  obtain ⟨init, step, out, ti, ts, tout, scan⟩ := hscan R tR hzero
  refine ⟨eval, teval, ⟨init, step, out, ti, ts, tout, ?_⟩, ?_⟩
  · intro n v hv
    have hs := scan n v hv
    refine ⟨hs.1, ?_⟩
    intro h2n
    rw [hs.2 h2n, hlong n v h2n hv]
  · rintro ⟨test, tt, hdec⟩
    apply hard
    refine ⟨test, tt, ?_⟩
    intro t ht x hx
    rw [hdec t ht x hx]
    exact hshort x.length x rfl

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R1
