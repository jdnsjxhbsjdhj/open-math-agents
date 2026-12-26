import OMAReductions.R_mo_462058_R1_H2_R1

-- Reduction mo-462058.R1.H2.R1.H3.R1 of step mo-462058.R1.H2.R1.H3
-- Credit: @a458312

/-!
# Consecutive Pascal rows and the folded image

For GSofer's MathOverflow question 462058, in the crossed-profile step
of @thomasharvey94. The argument only needs total readings. I checked
the transfer from walks to integer equations (H1) separately in Lean.
The first moment is a sum of the convolutions of the walk counts to
each marked site with themselves. Earlier folded layers cancel by
reflection. The first possible contribution on layer n is B², where
B = binom(n,i). Two steps later it is 2BD, where D counts paths with
exactly one backward step. The two directions of this step give the
two summands of D.

The remaining H2 asks only about small signed digits in two adjacent
rows of integers. In the first row alone, unique recovery fails:
1001² + 2·2002² = 3003² in row 14 at indices 4,5,6. The second row
removes this ambiguity even allowing arbitrary new digits. In a separate
exact enumeration through n=200, the only rows ambiguous on their own
were 14,33,62, and no ambiguity extended one level. The check is evidence
only. The unbounded arithmetic assertion remains open.

Source: https://mathoverflow.net/questions/462058
The single-layer squared-binomial observation is due to domotorp
in the comments. Here arbitrary inner orientations are allowed.
-/

namespace OMA.R_mo_462058_R1_H2_R1_H3_R1
open OMA.S_mo_462058 Finset

/-- The first two affected total readings give two explicit equations,
irrespective of the orientations in the inner triangle. -/
def H1 : Prop :=
  ∀ (f g : Vertex → Bool) (n : ℕ),
    (∀ v : Vertex, v.1+v.2 < n →
      (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat) →
    (walkSums f (2*n) (0,0)).sum = (walkSums g (2*n) (0,0)).sum →
    (walkSums f (2*(n+1)) (0,0)).sum = (walkSums g (2*(n+1)) (0,0)).sum →
    let x := fun i : ℕ => ((f (i,n-i)).toNat : ℤ) - (g (i,n-i)).toNat
    let y := fun i : ℕ => ((f (i,n+1-i)).toNat : ℤ) - (g (i,n+1-i)).toNat
    (∑ i ∈ range (n+1), x i * (n.choose i : ℤ)^2) = 0 ∧
      (∑ i ∈ range (n+1), x i * (2 * (n.choose i : ℤ)) *
        (((i:ℤ)+1)*((n+2).choose (i+2):ℤ) +
          (((n-i:ℕ):ℤ)+1)*((n+2).choose i:ℤ))) +
      (∑ i ∈ range (n+2), y i *((n+1).choose i : ℤ)^2) = 0

/-- Compatibility of two adjacent Pascal rows with signed digits.
Unknown further layers and all walk data have disappeared. -/
def H2 : Prop :=
  ∀ (n : ℕ) (x y : ℕ → ℤ),
    (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
    ((∑ i ∈ range (n+1), x i * (n.choose i : ℤ)^2) = 0 ∧
      (∑ i ∈ range (n+1), x i * (2 * (n.choose i : ℤ)) *
        (((i:ℤ)+1)*((n+2).choose (i+2):ℤ) +
          (((n-i:ℕ):ℤ)+1)*((n+2).choose i:ℤ))) +
      (∑ i ∈ range (n+2), y i *((n+1).choose i : ℤ)^2) = 0) →
    ∀ i ≤ n, x i + x (n-i) = 0

lemma digits (u v : Bool) : |(u.toNat:ℤ)-v.toNat| ≤ 1 := by
  cases u <;> cases v <;> decide

/-- Only total readings at consecutive lengths are needed under
the arithmetic condition. -/
theorem profiles (h1 : H1) (h2 : H2) (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, (walkSums f (2*n) (0,0)).sum = (walkSums g (2*n) (0,0)).sum) :
    ∀ v : Vertex, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat := by
  suffices ∀ n : ℕ, ∀ v : Vertex, v.1+v.2=n →
      (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat from
    fun v => this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    let x := fun i : ℕ => ((f (i,n-i)).toNat : ℤ) - (g (i,n-i)).toNat
    let y := fun i : ℕ => ((f (i,n+1-i)).toNat : ℤ) - (g (i,n+1-i)).toNat
    have e := h1 f g n (fun u hu => ih _ hu u rfl) (obs n) (obs (n+1))
    have h := h2 n x y (fun i => digits _ _) (fun i => digits _ _) e v.1 (by omega)
    dsimp only [x] at h
    rw [show n-v.1=v.2 by omega,show n-v.2=v.1 by omega] at h
    change (f (v.1,v.2)).toNat + (f (v.2,v.1)).toNat =
      (g (v.1,v.2)).toNat + (g (v.2,v.1)).toNat
    omega

theorem main : H1 → H2 → OMA.R_mo_462058_R1_H2_R1.H3 := by
  rintro h1 h2 f g ⟨u,hu⟩ _
  by_contra! h
  exact hu.ne (profiles h1 h2 f g (fun n => congrArg Multiset.sum (h n)) u)

end OMA.R_mo_462058_R1_H2_R1_H3_R1
