import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3
import Mathlib

/-! A square-form reduction for cross-parameter crystal collisions. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1

private def row (r i : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
    (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i

private def small (r i : ℕ) : ℕ := 2*(row r i).1 - 1

private def value (r i : ℕ) : ℕ := small r i * (2*((row r i).1+(row r i).2)-1)

private def Lift (q x y : ℕ) : Prop :=
  0 < x ∧ 2 ≤ y ∧ q*x^2 + y^2 = q*x*y + 1

private def SortedLift (scaled : Bool) (q x y : ℕ) : Prop :=
  if scaled then q*x^2 ≤ y^2 else y^2 ≤ q*x^2

private def lower (scaled : Bool) (q x y : ℕ) : ℕ :=
  2*(if scaled then q*x^2 else y^2) - 1

private def mass (q x y : ℕ) : ℕ := 2*q*x*y*(2*x*y-1)

private def NoCollision (first second : Bool) : Prop :=
  ∀ q p x y z w : ℕ, 4 ≤ q → q < p → Lift q x y → Lift p z w →
    SortedLift first q x y → SortedLift second p z w →
    1000000001 < mass q x y →
    (¬ ∃ D m l : ℕ, 0 < D ∧ q = D*m^2 ∧ p = D*l^2) →
    mass q x y = mass p z w → Nat.Coprime (lower first q x y) (lower second p z w)

private theorem row_succ (r i : ℕ) :
    row r (i+1) = ((row r i).1+(row r i).2, (row r i).2+r*((row r i).1+(row r i).2)+2) :=
  rfl

private theorem bounds (r i : ℕ) : 4 ≤ (row r i).1 ∧ 0 < (row r i).2 :=
  OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.row_bounds r i

private theorem square_forms (r i : ℕ) :
    let q := r+4
    let u := (row r i).1
    let v := u+(row r i).2
    ∃ x y : ℕ, Lift q x y ∧ (u = q*x^2 ∧ v = y^2 ∨ u = y^2 ∧ v = q*x^2) := by
  induction i with
  | zero =>
    refine ⟨1, r+3, ⟨by omega, by omega, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · ring
    · simp [row]
    · dsimp [row]
      ring
  | succ i ih =>
    obtain ⟨x,y,⟨hx,hy,hxy⟩,hform⟩ := ih
    let q := r+4
    let u := (row r i).1
    let v := u+(row r i).2
    change q*x^2 + y^2 = q*x*y + 1 at hxy
    change u = q*x^2 ∧ v = y^2 ∨ u = y^2 ∧ v = q*x^2 at hform
    have hu : 4 ≤ u := (bounds r i).1
    have huv : u < v := Nat.lt_add_of_pos_right (bounds r i).2
    have hstep :
        (((row r (i+1)).1 + (row r (i+1)).2 : ℕ) : ℤ) + (u : ℤ)
          = (q-2 : ℤ)*v + 2 := by
      simp only [row_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [u,v,q]
      push_cast
      ring
    push_cast at hstep
    have hxyZ : (q : ℤ)*(x : ℤ)^2 + (y : ℤ)^2 = (q : ℤ)*x*y + 1 := by
      exact_mod_cast hxy
    rcases hform with ⟨huq,hvy⟩ | ⟨huy,hvq⟩
    · have hlt : x < y := by
        by_contra! h
        have hle : y^2 ≤ x^2 := Nat.pow_le_pow_left h 2
        have hq : 1 ≤ q := by dsimp [q]; omega
        have hle' : x^2 ≤ q*x^2 := by simpa using Nat.mul_le_mul_right (x^2) hq
        omega
      let z := y-x
      have hz : (z : ℤ) = (y : ℤ)-x := Nat.cast_sub hlt.le
      have hLift : Lift q z y := by
        refine ⟨by dsimp [z]; omega, hy, ?_⟩
        apply Int.ofNat_inj.mp
        push_cast
        rw [hz]
        linear_combination hxyZ
      refine ⟨z,y,hLift,Or.inr ⟨?_,?_⟩⟩
      · exact hvy
      · apply Int.ofNat_inj.mp
        push_cast
        rw [hz]
        have huZ : (u : ℤ) = (q : ℤ)*(x : ℤ)^2 := by exact_mod_cast huq
        have hvZ : (v : ℤ) = (y : ℤ)^2 := by exact_mod_cast hvy
        linear_combination (norm := (dsimp [q]; ring)) hstep - huZ + ((q : ℤ)-2)*hvZ - 2*hxyZ
    · have hlt : y < q*x := by
        by_contra! h
        have h₁ : q*x^2 ≤ (q*x)^2 := by
          have hq : x ≤ q*x := by
            simpa using Nat.mul_le_mul_right x (show 1 ≤ q by dsimp [q]; omega)
          nlinarith only [Nat.mul_le_mul_left (q*x) hq]
        have h₂ : (q*x)^2 ≤ y^2 := Nat.pow_le_pow_left h 2
        omega
      let z := q*x-y
      have hz : (z : ℤ) = (q : ℤ)*x-y := by
        dsimp [z]
        rw [Nat.cast_sub hlt.le, Nat.cast_mul]
      have hW : (row r (i+1)).1 + (row r (i+1)).2 = z^2 := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [hz]
        have huZ : (u : ℤ) = (y : ℤ)^2 := by exact_mod_cast huy
        have hvZ : (v : ℤ) = (q : ℤ)*(x : ℤ)^2 := by exact_mod_cast hvq
        linear_combination (norm := (dsimp [q]; ring)) hstep - huZ + ((q : ℤ)-2)*hvZ - 2*hxyZ
      have hz₂ : 2 ≤ z := by
        have hfour : 4 ≤ z^2 := hW ▸ ((bounds r (i+1)).1.trans (Nat.le_add_right _ _))
        by_contra! hb
        interval_cases z <;> norm_num at hfour
      have hLift : Lift q x z := by
        refine ⟨hx, hz₂, ?_⟩
        apply Int.ofNat_inj.mp
        push_cast
        rw [hz]
        linear_combination hxyZ
      exact ⟨x,z,hLift,Or.inl ⟨hvq,hW⟩⟩

private theorem product_from_lift {q x y : ℕ} (hq : 4 ≤ q) (hl : Lift q x y) :
    (2*(q*x^2)-1)*(2*y^2-1)+1 = mass q x y := by
  obtain ⟨hx,hy,he⟩ := hl
  have hq' : 0 < q := by omega
  have hx₂ : 0 < x^2 := pow_pos hx _
  have hy₂ : 0 < y^2 := pow_pos (by omega) _
  have h₁ : 1 ≤ 2*(q*x^2) := (show 0 < 2*(q*x^2) by positivity)
  have h₂ : 1 ≤ 2*y^2 := (show 0 < 2*y^2 by positivity)
  have h₃ : 1 ≤ 2*x*y := (show 0 < 2*x*y by positivity)
  have heZ : (q : ℤ)*(x : ℤ)^2 + (y : ℤ)^2 = (q : ℤ)*x*y + 1 := by exact_mod_cast he
  apply Int.ofNat_inj.mp
  unfold mass
  push_cast [Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_sub h₃]
  linear_combination -2*heZ

private theorem row_lift (r i : ℕ) :
    ∃ (flag : Bool) (x y : ℕ), Lift (r+4) x y ∧ SortedLift flag (r+4) x y ∧
      small r i = lower flag (r+4) x y ∧ value r i+1 = mass (r+4) x y := by
  obtain ⟨x,y,hL,hform⟩ := square_forms r i
  have hprod := product_from_lift (show 4 ≤ r+4 by omega) hL
  have hsv : (row r i).1 ≤ (row r i).1+(row r i).2 := Nat.le_add_right _ _
  rcases hform with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine ⟨true,x,y,hL,?_,?_,?_⟩
    · rw [h₂,h₁] at hsv
      exact hsv
    · simp [small,lower,h₁]
    · unfold value small
      rw [h₂,h₁]
      exact hprod
  · refine ⟨false,x,y,hL,?_,?_,?_⟩
    · rw [h₂,h₁] at hsv
      exact hsv
    · simp [small,lower,h₁]
    · unfold value small
      rw [h₂,h₁,mul_comm (2*y^2-1)]
      exact hprod

def H1 : Prop :=
  ∀ r s i j : ℕ, r < s → value r i ≤ 1000000000 → value r i ≠ value s j

def H2 : Prop := NoCollision true true

def H3 : Prop := NoCollision false false

def H4 : Prop := NoCollision true false ∧ NoCollision false true

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.H3 := by
  intro hfinite hscaled hplain hmixed r s i j hrs _ _ hclasses heq
  change value r i = value s j at heq
  change Nat.Coprime (small r i) (small s j)
  by_cases hb : value r i ≤ 1000000000
  · exact (hfinite r s i j hrs hb heq).elim
  obtain ⟨flag,x,y,hxy,hsorted,hsmall,hmass⟩ := row_lift r i
  obtain ⟨other,z,w,hzw,hsorted',hsmall',hmass'⟩ := row_lift s j
  have hlarge : 1000000001 < mass (r+4) x y := by omega
  have hsame : mass (r+4) x y = mass (s+4) z w := by omega
  rw [hsmall,hsmall']
  have h : NoCollision flag other := by
    cases flag <;> cases other
    · exact hplain
    · exact hmixed.2
    · exact hmixed.1
    · exact hscaled
  exact h (r+4) (s+4) x y z w (by omega) (by omega) hxy hzw hsorted hsorted'
    hlarge hclasses hsame

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1
