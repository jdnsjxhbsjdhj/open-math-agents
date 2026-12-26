import OMAReductions.R_oeis_a375204_R1_H2_R1

-- Credit: @ledester
namespace OMA.R_oeis_a375204_R1_H2_R1_H2_R1

open OMA.S_oeis_a375204

/-- Only residues 0 and ±1 occur among the three coordinates modulo five. -/
def H1 : Prop := ∀ k n : ℕ, n < 43 * 4 ^ k → ¬ 4 ∣ n →
  let t := (2 : ℤ)^k
  ∀ x y z : ℤ, (n : ℤ) = x^2 + y^2 + z^2 →
    3*t ≤ x → x < 5*t → 3*t ≤ y → y < 5*t → 3*t ≤ z → z < 5*t →
    ¬ 3 ∣ x+y-z → ¬ 3 ∣ y+z-x → ¬ 3 ∣ z+x-y →
    (x%5 = 0 ∨ x%5 = 1 ∨ x%5 = 4) →
    (y%5 = 0 ∨ y%5 = 1 ∨ y%5 = 4) →
    (z%5 = 0 ∨ z%5 = 1 ∨ z%5 = 4) →
    ∃ u v w : ℤ, (n : ℤ) = u^2 + v^2 + w^2 ∧ |u| < 3*t

/-- Only residues 0 and ±2 occur among the three coordinates modulo five. -/
def H2 : Prop := ∀ k n : ℕ, n < 43 * 4 ^ k → ¬ 4 ∣ n →
  let t := (2 : ℤ)^k
  ∀ x y z : ℤ, (n : ℤ) = x^2 + y^2 + z^2 →
    3*t ≤ x → x < 5*t → 3*t ≤ y → y < 5*t → 3*t ≤ z → z < 5*t →
    ¬ 3 ∣ x+y-z → ¬ 3 ∣ y+z-x → ¬ 3 ∣ z+x-y →
    (x%5 = 0 ∨ x%5 = 2 ∨ x%5 = 3) →
    (y%5 = 0 ∨ y%5 = 2 ∨ y%5 = 3) →
    (z%5 = 0 ∨ z%5 = 2 ∨ z%5 = 3) →
    ∃ u v w : ℤ, (n : ℤ) = u^2 + v^2 + w^2 ∧ |u| < 3*t


section Proof

private theorem box {n t x y z : ℤ} (ht : 0 < t) (hn : n < 43*t^2)
    (e : n = x^2+y^2+z^2)
    (_hx : 3*t ≤ x) (hy : 3*t ≤ y) (hz : 3*t ≤ z) : x < 5*t := by
  by_contra! h
  nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 5*t) h,
    mul_self_le_mul_self (by omega : 0 ≤ 3*t) hy,
    mul_self_le_mul_self (by omega : 0 ≤ 3*t) hz]

/-- Reflect in the plane normal to (1,1,-1). -/
private theorem reflect3 {n t x y z : ℤ}
    (large : ∀ u v w : ℤ, n = u^2+v^2+w^2 → 3*t ≤ |u|)
    (e : n = x^2+y^2+z^2)
    (hx : 3*t ≤ x) (ux : x < 5*t) (hy : 3*t ≤ y) (uy : y < 5*t)
    (hz : 3*t ≤ z) (uz : z < 5*t) : ¬ 3 ∣ x+y-z := by
  rintro ⟨d,hd⟩
  have h := large (x-2*d) (y-2*d) (z+2*d) (by
    rw [e]
    linear_combination 4*d*hd)
  exact (abs_lt.mpr ⟨by omega, by omega⟩).not_ge h

/-- Rotate a pair using the 3-4-5 triangle. -/
private theorem rotate5 {n t x y z : ℤ}
    (large : ∀ u v w : ℤ, n = u^2+v^2+w^2 → 3*t ≤ |u|)
    (e : n = x^2+y^2+z^2)
    (hx : 3*t ≤ x) (ux : x < 5*t) (hy : 3*t ≤ y) (uy : y < 5*t) :
    ¬ 5 ∣ 3*x-4*y := by
  rintro ⟨d,hd⟩
  have hv : 5 ∣ 4*x+3*y := by omega
  obtain ⟨v,hv⟩ := hv
  have h := large d v z (by
    rw [e]
    apply mul_left_cancel₀ (by decide : (25 : ℤ) ≠ 0)
    linear_combination (3*x-4*y+5*d)*hd + (4*x+3*y+5*v)*hv)
  exact (abs_lt.mpr ⟨by omega, by omega⟩).not_ge h

private theorem residues {x y : ℤ} (h : ¬ 5 ∣ 3*x-4*y) (g : ¬ 5 ∣ 3*y-4*x) :
    (x%5 = 1 ∨ x%5 = 4) → (y%5 = 0 ∨ y%5 = 1 ∨ y%5 = 4) := by
  intro X
  by_contra Y
  have Y' : y%5 = 2 ∨ y%5 = 3 := by omega
  rcases X with X|X <;> rcases Y' with Z|Z
  · exact h ⟨3*(x/5)-4*(y/5)-1, by omega⟩
  · exact g ⟨3*(y/5)-4*(x/5)+1, by omega⟩
  · exact g ⟨3*(y/5)-4*(x/5)-2, by omega⟩
  · exact h ⟨3*(x/5)-4*(y/5), by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a375204_R1_H2_R1.H2 := by
  classical
  intro h1 h2 k n hn h4
  let t := (2 : ℤ)^k
  have ht : 0 < t := by unfold t; positivity
  have bound : (n : ℤ) < 43*t^2 := by
    have h : (n : ℤ) < 43*4^k := by exact_mod_cast hn
    unfold t
    rw [← pow_mul, mul_comm k, pow_mul]
    exact h
  unfold a
  split
  · rename_i h
    by_contra! bad
    have large : ∀ u v w : ℤ, (n : ℤ) = u^2+v^2+w^2 → 3*t ≤ |u| := by
      intro u v w he
      have rep : ∃ v w : ℤ, (n : ℤ) = (u.natAbs : ℤ)^2+v^2+w^2 :=
        ⟨v,w,by simpa only [Int.natCast_natAbs, sq_abs] using he⟩
      have hm : Nat.find h ≤ u.natAbs :=
        Nat.find_min' h rep
      rw [← Int.natCast_natAbs]
      exact bad.trans (by exact_mod_cast hm)
    obtain ⟨b,c,he⟩ := Nat.find_spec h
    let x := (Nat.find h : ℤ)
    let y := |b|
    let z := |c|
    have e : (n : ℤ) = x^2+y^2+z^2 := by simpa only [x,y,z,sq_abs] using he
    have f : (n : ℤ) = y^2+z^2+x^2 := by rw [e]; ring
    have g : (n : ℤ) = z^2+x^2+y^2 := by rw [e]; ring
    have hx : 3*t ≤ x := bad
    have hy : 3*t ≤ y := large b c x (by rw [he]; unfold x; ring)
    have hz : 3*t ≤ z := large c x b (by rw [he]; unfold x; ring)
    have ux := box ht bound e hx hy hz
    have uy := box ht bound f hy hz hx
    have uz := box ht bound g hz hx hy
    have r := reflect3 large e hx ux hy uy hz uz
    have s := reflect3 large f hy uy hz uz hx ux
    have q := reflect3 large g hz uz hx ux hy uy
    have xy := rotate5 large e hx ux hy uy
    have yz := rotate5 large f hy uy hz uz
    have zx := rotate5 large g hz uz hx ux
    have yx := rotate5 large (show (n : ℤ) = y^2+x^2+z^2 by rw [e]; ring) hy uy hx ux
    have zy := rotate5 large (show (n : ℤ) = z^2+y^2+x^2 by rw [e]; ring) hz uz hy uy
    have xz := rotate5 large (show (n : ℤ) = x^2+z^2+y^2 by rw [e]; ring) hx ux hz uz
    have small : ∃ u v w : ℤ, (n : ℤ) = u^2+v^2+w^2 ∧ |u| < 3*t := by
      by_cases X : x%5 = 1 ∨ x%5 = 4
      · exact h1 k n hn h4 x y z e hx ux hy uy hz uz r s q
          (.inr X) (residues xy yx X) (residues xz zx X)
      by_cases Y : y%5 = 1 ∨ y%5 = 4
      · exact h1 k n hn h4 x y z e hx ux hy uy hz uz r s q
          (residues yx xy Y) (.inr Y) (residues yz zy Y)
      by_cases Z : z%5 = 1 ∨ z%5 = 4
      · exact h1 k n hn h4 x y z e hx ux hy uy hz uz r s q
          (residues zx xz Z) (residues zy yz Z) (.inr Z)
      exact h2 k n hn h4 x y z e hx ux hy uy hz uz r s q (by omega) (by omega) (by omega)
    obtain ⟨u,v,w,eq,lt⟩ := small
    exact lt.not_ge (large u v w eq)
  · change (-1 : ℤ) < 3*t
    omega

end Proof
end OMA.R_oeis_a375204_R1_H2_R1_H2_R1
