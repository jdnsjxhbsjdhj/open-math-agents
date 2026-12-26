import OMAReductions.R_mo_152889_R1

/-!
# Further integral transfers between two ternary forms

Credit: @huynd2210
Source: https://mathoverflow.net/questions/152889

In the residual classes of the denominator-six cover, four more transfers
settle every value congruent to 2 modulo 3 or divisible by 9. Two transfers
at the ramified prime 29 settle all multiples of 29, by factoring the
form modulo 29. Three more transfers restrict the possible inputs modulo 5.
The open cases are split by the exact 3-adic order of the represented value.
-/

namespace OMA.R_mo_152889_R1_H2_R1
open OMA.S_mo_152889

lemma transfer (d : ℤ) (hd : d ≠ 0) (p q r s t u v w m : ℤ)
    (hT : ∀ i j k : ℤ, Q₂ (p*i+q*j+r*k) (s*i+t*j+u*k) (v*i+w*j+m*k) = d^2 * Q₁ i j k)
    (x y z : ℤ) (h1 : d ∣ p*x+q*y+r*z) (h2 : d ∣ s*x+t*y+u*z)
    (h3 : d ∣ v*x+w*y+m*z) : ∃ a b c : ℤ, Q₂ a b c = Q₁ x y z := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hc⟩ := h3
  refine ⟨a,b,c,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [← hT,ha,hb,hc]
  unfold Q₂
  ring

lemma at29 (x y z : ℤ) (h : 29 ∣ Q₁ x y z) :
    ∃ a b c : ℤ, Q₂ a b c = Q₁ x y z := by
  have he : 3*((x+18*y+9*z)*(x+21*y+11*z)) =
      Q₁ x y z + 29*(4*x*y + 2*x*z + 39*y^2 + 40*y*z + 10*z^2) := by
    unfold Q₁
    ring
  have hp : Prime (29:ℤ) := by decide
  have hd : (29:ℤ) ∣ 3*((x+18*y+9*z)*(x+21*y+11*z)) := by
    rw [he]
    exact dvd_add h (dvd_mul_right _ _)
  rcases hp.dvd_or_dvd ((hp.dvd_or_dvd hd).resolve_left (by decide)) with h₁ | h₂
  · exact transfer 29 (by decide) 14 20 39 (-24) 3 (-13) (-1) (-18) 20
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  · exact transfer 29 (by decide) 16 17 (-27) (-25) (-3) (-14) 5 18 26
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)

set_option maxHeartbeats 1500000 in
lemma residue_check : ∀ i j k : Fin 9,
    let x := (i.val : ℤ)
    let y := (j.val : ℤ)
    let z := (k.val : ℤ)
    ¬ 3 ∣ y-z → ¬ 3 ∣ x+y-z →
    ¬ 9 ∣ x+y+z → ¬ 9 ∣ 2*x-3*y-13*z →
    ¬ 9 ∣ -x+2*y+2*z → ¬ 9 ∣ x+4*y-5*z →
    Q₁ x y z % 9 = 1 ∨ Q₁ x y z % 9 = 4 ∨ Q₁ x y z % 9 = 7 ∨
      Q₁ x y z % 9 = 3 ∨ Q₁ x y z % 9 = 6 := by
  decide +kernel

lemma restrict_three (x y z : ℤ)
    (a : ¬ 3 ∣ y-z) (b : ¬ 3 ∣ x+y-z)
    (c : ¬ 9 ∣ x+y+z) (d : ¬ 9 ∣ 2*x-3*y-13*z)
    (e : ¬ 9 ∣ -x+2*y+2*z) (f : ¬ 9 ∣ x+4*y-5*z) :
    Q₁ x y z % 3 = 1 ∨ (3 ∣ Q₁ x y z ∧ ¬ 9 ∣ Q₁ x y z) := by
  let idx (v : ℤ) : Fin 9 := ⟨(v%9).toNat,by omega⟩
  have red (v : ℤ) : (↑(idx v).val : ℤ) = v%9 := by unfold idx; simp; omega
  have hr := residue_check (idx x) (idx y) (idx z)
  dsimp only at hr
  rw [red,red,red] at hr
  have hv := hr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have he (v : ℤ) : v ≡ v%9 [ZMOD 9] := by simp [Int.ModEq]
  have h : Q₁ x y z ≡ Q₁ (x%9) (y%9) (z%9) [ZMOD 9] := by
    unfold Q₁
    exact ((((((he x).pow 2).mul_left 3).add (((he y).pow 2).mul_left 3)).add
      (((he z).pow 2).mul_left 7)).add ((he y).mul (he z))).add
      (((he z).mul_left 2).mul (he x)) |>.add ((he x).mul (he y))
  unfold Int.ModEq at h
  omega

/-- Remaining unit case at 3. -/
def H1 : Prop :=
  ∀ x y z : ℤ, y % 2 = 1 → (x-z) % 2 = 0 →
    ¬ 3 ∣ y-z → ¬ 3 ∣ x+y-z →
    ¬ 5 ∣ y → ¬ 5 ∣ z → ¬ 5 ∣ x-z → ¬ 29 ∣ Q₁ x y z →
    Q₁ x y z % 3 = 1 → ∃ a b c : ℤ, Q₂ a b c = Q₁ x y z

/-- Remaining case of valuation one at 3. -/
def H2 : Prop :=
  ∀ x y z : ℤ, y % 2 = 1 → (x-z) % 2 = 0 →
    ¬ 3 ∣ y-z → ¬ 3 ∣ x+y-z →
    ¬ 5 ∣ y → ¬ 5 ∣ z → ¬ 5 ∣ x-z → ¬ 29 ∣ Q₁ x y z →
    3 ∣ Q₁ x y z → ¬ 9 ∣ Q₁ x y z → ∃ a b c : ℤ, Q₂ a b c = Q₁ x y z

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_152889_R1.H2 := by
  intro unit single x y z par ha hb
  have hxz : (x-z) % 2 = 0 := by omega
  have hy : y % 2 = 1 := by omega
  by_cases h29 : 29 ∣ Q₁ x y z
  · exact at29 x y z h29
  by_cases h5y : 5 ∣ y
  · exact transfer 5 (by decide) 5 (-1) 0 0 3 5 0 2 (-5)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  by_cases h5x : 5 ∣ x-z
  · exact transfer 5 (by decide) 1 5 4 1 0 (-6) (-4) 0 (-1)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  by_cases h5z : 5 ∣ z
  · exact transfer 10 (by decide) 5 10 (-1) (-5) 0 9 (-5) 0 (-11)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  by_cases h₁ : 9 ∣ x+y+z
  · exact transfer 9 (by decide) 7 7 (-2) (-6) 3 3 (-2) (-2) (-11)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  by_cases h₂ : 9 ∣ 2*x-3*y-13*z
  · exact transfer 9 (by decide) 2 (-3) (-13) (-4) 6 (-1) 7 3 4
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  by_cases h₃ : 9 ∣ -x+2*y+2*z
  · exact transfer 9 (by decide) 8 2 11 (-6) 3 3 (-1) (-7) 2
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  by_cases h₄ : 9 ∣ x+4*y-5*z
  · exact transfer 18 (by decide) 19 4 13 (-3) 6 (-21) 1 (-14) (-5)
      (by intros; unfold Q₁ Q₂; ring) x y z (by omega) (by omega) (by omega)
  rcases restrict_three x y z ha hb h₁ h₂ h₃ h₄ with h | ⟨h,h'⟩
  · exact unit x y z hy hxz ha hb h5y h5z h5x h29 h
  · exact single x y z hy hxz ha hb h5y h5z h5x h29 h h'

end OMA.R_mo_152889_R1_H2_R1
