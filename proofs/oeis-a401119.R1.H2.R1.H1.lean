-- Credit: @longvvy
import OMAReductions.R_oeis_a401119_R1_H2_R1
import Mathlib

namespace A401119H1

section Alg
variable {R : Type*} [CommRing R]

theorem alg1 (h2 : (2:R) = 0) (x0 x1 x2 x3 p0 p1 p2 p3 b0 b1 b2 b3 : R)
    (hx0 : (x0+1)*(x1+1)*(x2+1)+x0*x1*x2 = b0) (hx1 : (x1+1)*(x2+1)*(x3+1)+x1*x2*x3 = b1)
    (hx2 : (x2+1)*(x3+1)*(x0+1)+x2*x3*x0 = b2) (hx3 : (x3+1)*(x0+1)*(x1+1)+x3*x0*x1 = b3)
    (hp0 : (p0+1)*(p1+1)*(p2+1)+p0*p1*p2 = b0) (hp1 : (p1+1)*(p2+1)*(p3+1)+p1*p2*p3 = b1)
    (hp2 : (p2+1)*(p3+1)*(p0+1)+p2*p3*p0 = b2) (hp3 : (p3+1)*(p0+1)*(p1+1)+p3*p0*p1 = b3) :
    (p0+x0)+(p1+x1)+(p2+x2)+(p3+x3) = 0 := by
  linear_combination (hp0 - hx0) + (hp1 - hx1) + (hp2 - hx2) + (hp3 - hx3) + (-p0*p1*p2 - p0*p1*p3 - p0*p1 - p0*p2*p3 - p0*p2 - p0*p3 - p0 - p1*p2*p3 - p1*p2 - p1*p3 - p1 - p2*p3 - p2 - p3 + x0*x1*x2 + x0*x1*x3 + x0*x1 + x0*x2*x3 + x0*x2 + x0*x3 + 2*x0 + x1*x2*x3 + x1*x2 + x1*x3 + 2*x1 + x2*x3 + 2*x2 + 2*x3) * h2

theorem alg2 (h2 : (2:R) = 0) (x0 x1 x2 x3 p0 p1 p2 p3 b0 b2 : R)
    (hx0 : (x0+1)*(x1+1)*(x2+1)+x0*x1*x2 = b0)
    (hx2 : (x2+1)*(x3+1)*(x0+1)+x2*x3*x0 = b2)
    (hp0 : (p0+1)*(p1+1)*(p2+1)+p0*p1*p2 = b0)
    (hp2 : (p2+1)*(p3+1)*(p0+1)+p2*p3*p0 = b2)
    (hsum : (p0+x0)+(p1+x1)+(p2+x2)+(p3+x3) = 0) :
    ((p0+x0)+(p2+x2)) * ((x0+x2)+(x1+x3)+1+((p0+x0)+(p2+x2))) = 0 := by
  linear_combination (hp0 - hx0) + (hp2 - hx2) + (-2*p0*p2 - p0 - p2 - 1) * hsum + (p0^2*p2 + p0^2 + p0*p2^2 + p0*p2*x0 + p0*p2*x1 + p0*p2*x2 + p0*p2*x3 + p0*p2 + 2*p0*x0 + p0*x1 + 2*p0*x2 + p0*x3 + p2^2 + 2*p2*x0 + p2*x1 + 2*p2*x2 + p2*x3 + x0^2 + x0*x1*x2 + x0*x1 + x0*x2*x3 + 3*x0*x2 + x0*x3 + 2*x0 + x1*x2 + x1 + x2^2 + x2*x3 + 2*x2 + x3) * h2

theorem alg3 (h2 : (2:R) = 0) (x0 x1 x2 x3 p0 p1 p2 p3 b0 b1 : R)
    (hx0 : (x0+1)*(x1+1)*(x2+1)+x0*x1*x2 = b0) (hx1 : (x1+1)*(x2+1)*(x3+1)+x1*x2*x3 = b1)
    (hp0 : (p0+1)*(p1+1)*(p2+1)+p0*p1*p2 = b0) (hp1 : (p1+1)*(p2+1)*(p3+1)+p1*p2*p3 = b1)
    (hsum : (p0+x0)+(p1+x1)+(p2+x2)+(p3+x3) = 0)
    (htau : (x0+x2)+(x1+x3)+1+((p0+x0)+(p2+x2)) = 0) :
    ((p0+x0)+(p1+x1)) * (((p0+x0)+(p1+x1)) + ((p0+x0)+(p2+x2))) = 0 := by
  linear_combination (hp0 - hx0) + (hp1 - hx1) + (-2*p1*p2 - p1 - p2 - 1) * hsum + (2*p0 + 3*p1 - p2 + x1 - 3*x2 - 2*x3 - 2) * htau + (p1^2*p2 + p1^2 + p1*p2^2 + p1*p2*x0 + p1*p2*x1 + p1*p2*x2 + p1*p2*x3 - p1*p2 - p1*x0 - 2*p1*x2 - p1*x3 - 2*p1 + p2^2 + 2*p2*x0 + p2*x1 + 3*p2*x2 + 2*p2*x3 + p2 + x0^2 + x0*x1*x2 + x0*x1 + 4*x0*x2 + 2*x0*x3 + 3*x0 + x1*x2*x3 + 2*x1*x2 + x1*x3 + 2*x1 + 3*x2^2 + 4*x2*x3 + 5*x2 + x3^2 + 3*x3 + 1) * h2

theorem alg4 (h2 : (2:R) = 0) (x0 x1 x2 x3 p0 p1 p2 p3 b0 b1 : R)
    (hx0 : (x0+1)*(x1+1)*(x2+1)+x0*x1*x2 = b0) (hx1 : (x1+1)*(x2+1)*(x3+1)+x1*x2*x3 = b1)
    (hp0 : (p0+1)*(p1+1)*(p2+1)+p0*p1*p2 = b0) (hp1 : (p1+1)*(p2+1)*(p3+1)+p1*p2*p3 = b1)
    (hsum : (p0+x0)+(p1+x1)+(p2+x2)+(p3+x3) = 0)
    (hd0 : (p0+x0)+(p2+x2) = 0) :
    ((p0+x0)+(p1+x1)) * (((p0+x0)+(p1+x1)) + (x0+x2)+(x1+x3)+1) = 0 := by
  linear_combination (hp0 - hx0) + (hp1 - hx1) + (-2*p1*p2 - p1 - p2 - 1) * hsum + (-2*p0*p1 - p0 + 2*p1^2 + 2*p1*p2 + 2*p1*x1 + 2*p1*x3 + p2 + x1 + x3 - 1) * hd0 + (p0^2*p1 + p0^2 - p0*p1^2 + p0*p1*x0 - p0*p1*x1 + p0*p1*x2 - p0*p1*x3 + p0*p1 + 2*p0*x0 + p0*x1 + p0*x2 + p0 - p1^2*x0 - p1^2*x2 + p1^2 - p1*x0*x1 - p1*x0*x3 + 2*p1*x0 - p1*x1*x2 + 2*p1*x1 - p1*x2*x3 + p1*x2 + p1*x3 + x0^2 + x0*x1*x2 + 2*x0*x1 + x0*x2 + 2*x0 + x1^2 + x1*x2*x3 + x1*x2 + x1*x3 + 2*x1 + 2*x2 + x3) * h2

theorem alg5 (h2 : (2:R) = 0) (x0 x1 x2 x3 p0 p1 p2 p3 b1 : R)
    (hx1 : (x1+1)*(x2+1)*(x3+1)+x1*x2*x3 = b1)
    (hp1 : (p1+1)*(p2+1)*(p3+1)+p1*p2*p3 = b1)
    (hsum : (p0+x0)+(p1+x1)+(p2+x2)+(p3+x3) = 0)
    (hd0 : (p0+x0)+(p2+x2) = 0) (hm : (p0+x0)+(p1+x1) = 0) :
    (p0+x0)^2+(p0+x0) = 0 := by
  linear_combination (hp1 - hx1) + (-2*p1*p2 - p1 - p2 - 1) * hsum + (2*p1^2 + 2*p1*p2 + 2*p1*x1 + 2*p1*x3 + p1 + p2 + x1 + x3) * hd0 + (2*p0^2 - 2*p0*p1 + 4*p0*x0 + 2*p0*x2 - 2*p0*x3 - p0 - 2*p1*x0 - 2*p1*x2 + p1 + 2*x0^2 + 2*x0*x2 - 2*x0*x3 - x0 - 2*x2*x3 + x3) * hm + (-p0^3 - 3*p0^2*x0 - p0^2*x1 - p0^2*x2 + p0^2*x3 + p0^2 - 3*p0*x0^2 - 2*p0*x0*x1 - 2*p0*x0*x2 + 2*p0*x0*x3 + 2*p0*x0 - p0*x1*x2 + p0*x1*x3 + p0*x2*x3 - p0*x3 + p0 - x0^3 - x0^2*x1 - x0^2*x2 + x0^2*x3 + x0^2 - x0*x1*x2 + x0*x1*x3 + x0*x2*x3 - x0*x3 + x0 + 2*x1*x2*x3 + x1 + x2 + x3) * h2

theorem alg6 (h2 : (2:R) = 0) (x0 x1 x2 x3 p0 p1 p2 p3 b1 : R)
    (hx1 : (x1+1)*(x2+1)*(x3+1)+x1*x2*x3 = b1)
    (hp1 : (p1+1)*(p2+1)*(p3+1)+p1*p2*p3 = b1)
    (hsum : (p0+x0)+(p1+x1)+(p2+x2)+(p3+x3) = 0)
    (hd0 : (p0+x0)+(p2+x2) = 0) (hm : (p0+x0)+(p1+x1)+((x0+x2)+(x1+x3)+1) = 0) :
    (p0+x0)^2+(p0+x0) = (x0+x2+1)*((x0+x2)+(x1+x3)+1) := by
  linear_combination (hp1 - hx1) + (-2*p1*p2 - p1 - p2 - 1) * hsum + (2*p1^2 + 2*p1*p2 + 2*p1*x1 + 2*p1*x3 + p1 + p2 + x1 + x3) * hd0 + (2*p0^2 - 2*p0*p1 + 6*p0*x0 + 2*p0*x1 + 4*p0*x2 + p0 - 2*p1*x0 - 2*p1*x2 + p1 + 4*x0^2 + 2*x0*x1 + 6*x0*x2 + 2*x1*x2 - x1 + 2*x2^2 + x2 - 1) * hm + (-p0^3 - 5*p0^2*x0 - 3*p0^2*x1 - 3*p0^2*x2 - p0^2*x3 - p0^2 - 8*p0*x0^2 - 9*p0*x0*x1 - 10*p0*x0*x2 - 3*p0*x0*x3 - 3*p0*x0 - 2*p0*x1^2 - 6*p0*x1*x2 - p0*x1*x3 - 2*p0*x1 - 3*p0*x2^2 - 2*p0*x2*x3 - 3*p0*x2 - p0*x3 + p0 - 4*x0^3 - 6*x0^2*x1 - 8*x0^2*x2 - 2*x0^2*x3 - 2*x0^2 - 2*x0*x1^2 - 9*x0*x1*x2 - x0*x1*x3 - x0*x1 - 5*x0*x2^2 - 3*x0*x2*x3 - 5*x0*x2 - x0*x3 + x0 - 2*x1^2*x2 + x1^2 - 3*x1*x2^2 - 2*x1*x2 + x1*x3 + 2*x1 - x2^3 - x2^2*x3 - 2*x2^2 - x2*x3 + x3) * h2

end Alg

section BL
variable {F : Type*} [Field F]

theorem eq_of_add_zero (two : (2:F) = 0) {a b : F} (h : a + b = 0) : a = b := by
  linear_combination h - b * two

theorem chain_contra (two : (2:F) = 0) (φ : F →+* F) (hφ : ∀ x, φ (φ (φ (φ x))) = x) (h : F)
    (hδ : ¬ (h + φ (φ h) = 0)) (hc : h + φ h = 0 ∨ (h + φ h) + (h + φ (φ h)) = 0) : False := by
  apply hδ
  rcases hc with hm | hm
  · have e1 : h = φ h := eq_of_add_zero two hm
    have e2 : φ h = φ (φ h) := congrArg φ e1
    linear_combination e1 + e2 + (φ (φ h)) * two
  · have e2 : φ h = φ (φ h) := by linear_combination hm - (h + φ (φ h)) * two
    have e3 : φ (φ h) = φ (φ (φ h)) := congrArg φ e2
    have e4 := congrArg φ e3
    rw [hφ] at e4
    linear_combination e3 + e4 + h * two

theorem bl_key (two : (2:F) = 0) (φ : F →+* F) (hφ : ∀ x, φ (φ (φ (φ x))) = x) (b x x' : F)
    (hx : (x+1)*(φ x+1)*(φ (φ x)+1) + x*φ x*φ (φ x) = b)
    (hx' : (x'+1)*(φ x'+1)*(φ (φ x')+1) + x'*φ x'*φ (φ x') = b) :
    (x'+x)^2+(x'+x) = 0 ∨
      (x'+x)^2+(x'+x) = (x+φ (φ x)+1)*((x+φ (φ x))+(φ x+φ (φ (φ x)))+1) := by
  have Dmap : ∀ u v w c : F, (u+1)*(v+1)*(w+1)+u*v*w = c →
      (φ u+1)*(φ v+1)*(φ w+1)+φ u*φ v*φ w = φ c := by
    intro u v w c h
    have := congrArg φ h
    simpa [map_add, map_mul, map_one] using this
  have hx1 := Dmap _ _ _ _ hx
  have hx2 := Dmap _ _ _ _ hx1
  rw [hφ] at hx2
  have hx3 := Dmap _ _ _ _ hx2
  rw [hφ] at hx3
  have hp1 := Dmap _ _ _ _ hx'
  have hp2 := Dmap _ _ _ _ hp1
  rw [hφ] at hp2
  have hp3 := Dmap _ _ _ _ hp2
  rw [hφ] at hp3
  have hsum := alg1 two _ _ _ _ _ _ _ _ _ _ _ _ hx hx1 hx2 hx3 hx' hp1 hp2 hp3
  have hL2 := alg2 two _ _ _ _ _ _ _ _ _ _ hx hx2 hx' hp2 hsum
  by_cases hδ : (x'+x) + (φ (φ x') + φ (φ x)) = 0
  · have h4 := alg4 two _ _ _ _ _ _ _ _ _ _ hx hx1 hx' hp1 hsum hδ
    rcases mul_eq_zero.1 h4 with hm | hm
    · left
      exact alg5 two _ _ _ _ _ _ _ _ _ hx1 hp1 hsum hδ hm
    · right
      exact alg6 two _ _ _ _ _ _ _ _ _ hx1 hp1 hsum hδ (by linear_combination hm)
  · exfalso
    have htau := (mul_eq_zero.1 hL2).resolve_left hδ
    have h3 := alg3 two _ _ _ _ _ _ _ _ _ _ hx hx1 hx' hp1 hsum htau
    have e1 : φ (x'+x) = φ x' + φ x := map_add φ x' x
    have e2 : φ (φ (x'+x)) = φ (φ x') + φ (φ x) := by rw [e1, map_add]
    rw [← e2] at hδ
    apply chain_contra two φ hφ (x'+x) hδ
    rcases mul_eq_zero.1 h3 with hm | hm
    · left
      rw [← e1] at hm
      exact hm
    · right
      rw [← e2, ← e1] at hm
      exact hm

theorem sq_cases (two : (2:F) = 0) {u : F} (h : u^2+u = 0) : u = 0 ∨ u = 1 := by
  have : u * (u + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; exact h1
  · right; exact eq_of_add_zero two h1

theorem sq_cases' (two : (2:F) = 0) {u w : F} (h : u^2+u = w^2+w) : u = w ∨ u = w + 1 := by
  have : (u + w) * (u + w + 1) = 0 := by linear_combination h + (u*w + w^2 + w) * two
  rcases mul_eq_zero.1 this with h1 | h1
  · left; exact eq_of_add_zero two h1
  · right; exact eq_of_add_zero two (by linear_combination h1)

theorem card_le_four_of_sub (S : Set F) (x s y0 : F)
    (h : ∀ x' ∈ S, x' = x ∨ x' = x + s ∨ x' = y0 ∨ x' = y0 + s) : S.ncard ≤ 4 := by
  classical
  have hsub : S ⊆ ↑({x, x+s, y0, y0+s} : Finset F) := by
    intro x' hx'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact h x' hx'
  calc S.ncard ≤ (↑({x, x+s, y0, y0+s} : Finset F) : Set F).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ({x, x+s, y0, y0+s} : Finset F).card := Set.ncard_coe_finset _
    _ ≤ 4 := Finset.card_le_four

theorem bl_card_le (two : (2:F) = 0) (φ : F →+* F) (hφ : ∀ x, φ (φ (φ (φ x))) = x) (b : F) :
    {x : F | (x+1)*(φ x+1)*(φ (φ x)+1) + x*φ x*φ (φ x) = b}.ncard ≤ 4 := by
  set S : Set F := {x : F | (x+1)*(φ x+1)*(φ (φ x)+1) + x*φ x*φ (φ x) = b} with hS
  rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · have hcl : ∀ x' ∈ S, x' = x ∨ x' = x + 1 ∨ (x'+x)^2+(x'+x) =
        (x+φ (φ x)+1)*((x+φ (φ x))+(φ x+φ (φ (φ x)))+1) := by
      intro x' hx'
      rcases bl_key two φ hφ b x x' hx hx' with h | h
      · rcases sq_cases two h with h0 | h0
        · left; exact eq_of_add_zero two h0 
        · right; left
          linear_combination h0 - x * two
      · right; right; exact h
    by_cases hw : ∃ x1 ∈ S, (x1+x)^2+(x1+x) =
        (x+φ (φ x)+1)*((x+φ (φ x))+(φ x+φ (φ (φ x)))+1)
    · obtain ⟨x1, hx1, hx1e⟩ := hw
      apply card_le_four_of_sub S x 1 x1
      intro x' hx'
      rcases hcl x' hx' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right
        rcases sq_cases' two (h.trans hx1e.symm) with h1 | h1
        · left; linear_combination h1
        · right; linear_combination h1
    · apply card_le_four_of_sub S x 1 x
      intro x' hx'
      rcases hcl x' hx' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd ⟨x', hx', h⟩ hw

end BL

section Inv
variable {R : Type*} [CommRing R]

theorem inv_solutions (two : (2:R) = 0) (d d' : ℕ) (h1 : ∀ x : R, (x^d)^d' = x)
    (h2 : ∀ x : R, (x^d')^d = x) (a b : R) :
    Set.ncard {x : R | (x+a)^d' + x^d' = b} = Set.ncard {u : R | (u+b)^d + u^d = a} := by
  have hinj : Function.Injective (fun x : R => x^d') := by
    intro x y hxy
    have := congrArg (fun z => z^d) hxy
    simpa [h2] using this
  rw [← Set.ncard_image_of_injective {x : R | (x+a)^d' + x^d' = b} hinj]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : x^d' + b = (x+a)^d' := by linear_combination (-1:R) * hx + x^d' * two
    rw [e, h2, h2]
    linear_combination x * two
  · intro hu
    refine ⟨u^d, ?_, h1 u⟩
    have e : u^d + a = (u+b)^d := by linear_combination (-1:R) * hu + u^d * two
    rw [e, h1, h1]
    linear_combination u * two

end Inv

section Diff
open OMA.S_oeis_a401119

theorem diffUnif_eq_four (n d : ℕ)
    (hub : ∀ a : GaloisField 2 n, a ≠ 0 → ∀ b : GaloisField 2 n,
      Set.ncard {x : GaloisField 2 n | (x+a)^d + x^d = b} ≤ 4)
    (hex : ∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
      Set.ncard {x : GaloisField 2 n | (x+a)^d + x^d = b} = 4) : diffUnif n d = 4 := by
  unfold diffUnif
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, b, hb⟩ := hex
    exact ⟨a, ha, b, hb.symm⟩
  · rintro m ⟨a, ha, b, hm⟩
    rw [hm]
    exact hub a ha b

theorem diffUnif_of_inv (n d d' : ℕ) (two : (2:GaloisField 2 n) = 0)
    (h1 : ∀ x : GaloisField 2 n, (x^d)^d' = x) (h2 : ∀ x : GaloisField 2 n, (x^d')^d = x)
    (hub : ∀ a : GaloisField 2 n, a ≠ 0 → ∀ b : GaloisField 2 n,
      Set.ncard {x : GaloisField 2 n | (x+a)^d + x^d = b} ≤ 4)
    (hex : Set.ncard {x : GaloisField 2 n | (x+1)^d + x^d = 1} = 4) : diffUnif n d' = 4 := by
  apply diffUnif_eq_four
  · intro a ha b
    rw [inv_solutions two d d' h1 h2 a b]
    by_cases hb : b = 0
    · subst hb
      have : {u : GaloisField 2 n | (u+0)^d + u^d = a} = ∅ := by
        ext u
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        apply ha
        rw [← h, add_zero]
        linear_combination u^d * two
      rw [this]; simp
    · exact hub b hb a
  · refine ⟨1, one_ne_zero, 1, ?_⟩
    rw [inv_solutions two d d' h1 h2 1 1]
    exact hex

end Diff

section InvExp
variable {F : Type*} [Field F] [Fintype F]

theorem inv_exp_mul (hq : 3 ≤ Fintype.card F) (x : F) (hx : x ≠ 0) :
    x * x^(Fintype.card F - 2) = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one x hx
  calc x * x^(Fintype.card F - 2) = x^(Fintype.card F - 1) := by
        rw [← pow_succ']; congr 1; omega
    _ = 1 := h

theorem inv_exp_zero (hq : 3 ≤ Fintype.card F) : (0:F)^(Fintype.card F - 2) = 0 :=
  zero_pow (by omega)

theorem inv_exp_eq (hq : 3 ≤ Fintype.card F) (x : F) (hx : x ≠ 0) :
    x^(Fintype.card F - 2) = x⁻¹ :=
  (inv_eq_of_mul_eq_one_right (inv_exp_mul hq x hx)).symm

theorem inv_ub (two : (2:F) = 0) (hq : 3 ≤ Fintype.card F) (a : F) (ha : a ≠ 0) (b : F) :
    {x : F | (x+a)^(Fintype.card F - 2) + x^(Fintype.card F - 2) = b}.ncard ≤ 4 := by
  set S : Set F := {x : F | (x+a)^(Fintype.card F - 2) + x^(Fintype.card F - 2) = b} with hS
  have key : ∀ x ∈ S, x ≠ 0 → x + a ≠ 0 → b * (x * (x + a)) = a := by
    intro x hx hx0 hxa
    have h : (x+a)⁻¹ + x⁻¹ = b := by
      have := hx
      rw [hS] at this
      simp only [Set.mem_setOf_eq] at this
      rwa [inv_exp_eq hq x hx0, inv_exp_eq hq (x+a) hxa] at this
    have hu : (x+a) * (x+a)⁻¹ = 1 := mul_inv_cancel₀ hxa
    have hv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination (-(x*(x+a))) * h + x * hu + (x+a) * hv + x * two
  by_cases hex : ∃ x1 ∈ S, x1 ≠ 0 ∧ x1 + a ≠ 0
  · obtain ⟨x1, hx1, hx10, hx1a⟩ := hex
    apply card_le_four_of_sub S 0 a x1
    intro x' hx'
    by_cases h0 : x' = 0
    · exact Or.inl h0
    by_cases h1 : x' + a = 0
    · right; left
      linear_combination h1 - a * two
    right; right
    have k1 := key x' hx' h0 h1
    have k2 := key x1 hx1 hx10 hx1a
    have hb : b ≠ 0 := by
      rintro rfl
      apply ha
      rw [← k1]; ring
    have : x' * (x' + a) = x1 * (x1 + a) := mul_left_cancel₀ hb (k1.trans k2.symm)
    have h3 : (x' + x1) * (x' + x1 + a) = 0 := by
      linear_combination this + (x1*(x1+a) + x'*x1) * two
    rcases mul_eq_zero.1 h3 with h | h
    · left; exact eq_of_add_zero two h
    · right; linear_combination h - (x1 + a) * two
  · apply card_le_four_of_sub S 0 a 0
    intro x' hx'
    by_cases h0 : x' = 0
    · exact Or.inl h0
    by_cases h1 : x' + a = 0
    · right; left
      linear_combination h1 - a * two
    exact absurd ⟨x', hx', h0, h1⟩ hex

theorem four_of_elems (two : (2:F) = 0) (S : Set F) (hub : S.ncard ≤ 4) (ω : F)
    (hω : ω * (ω + 1) = 1) (h0 : 0 ∈ S) (h1 : 1 ∈ S) (hw : ω ∈ S) (hw1 : ω + 1 ∈ S) :
    S.ncard = 4 := by
  classical
  apply le_antisymm hub
  have hω0 : ω ≠ 0 := by
    rintro rfl; simp at hω
  have hω1 : ω ≠ 1 := by
    rintro rfl
    have : (1:F) = 0 := by linear_combination (-1:F) * hω + two
    exact one_ne_zero this
  have hsub : ↑({0, 1, ω, ω + 1} : Finset F) ⊆ S := by
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have n3 : ω ≠ ω + 1 := by
    intro h
    have h' : (0:F) = 1 := by linear_combination h
    exact zero_ne_one h'
  have n2 : (1:F) ∉ ({ω, ω + 1} : Finset F) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hω1.symm, ?_⟩
    intro h
    apply hω0
    linear_combination (-1:F) * h
  have n1 : (0:F) ∉ ({1, ω, ω + 1} : Finset F) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨zero_ne_one, hω0.symm, ?_⟩
    intro h
    apply hω1
    linear_combination (-1:F) * h - two
  have hcard : ({0, 1, ω, ω + 1} : Finset F).card = 4 := by
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_pair n3]
  calc 4 = (↑({0, 1, ω, ω + 1} : Finset F) : Set F).ncard := by
        rw [Set.ncard_coe_finset, hcard]
    _ ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)

end InvExp

section PInv
variable {F : Type*} [Field F] [Fintype F]

theorem P_succ (two : (2:F) = 0) {x : F} (hP : x * (x + 1) = 1) : (x + 1) * ((x + 1) + 1) = 1 := by
  linear_combination hP + (x + 1) * two

theorem cube_of_P (two : (2:F) = 0) {x : F} (hP : x * (x + 1) = 1) : x ^ 3 = 1 := by
  linear_combination (x - 1) * hP + (x - 1) * two

theorem sum_of_P (two : (2:F) = 0) (hq : 3 ≤ Fintype.card F) (x : F) (hP : x * (x + 1) = 1) :
    (x + 1) ^ (Fintype.card F - 2) + x ^ (Fintype.card F - 2) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl; simp at hP
  have hx1 : x + 1 ≠ 0 := by
    intro h; rw [h] at hP; simp at hP
  rw [inv_exp_eq hq x hx0, inv_exp_eq hq (x + 1) hx1,
    inv_eq_of_mul_eq_one_right hP, inv_eq_of_mul_eq_one_right (a := x + 1) (b := x)
      (by linear_combination hP)]
  linear_combination x * two

end PInv

section GF
open OMA.S_oeis_a401119

variable (n : ℕ) [Fintype (GaloisField 2 n)]

theorem gf_two : (2 : GaloisField 2 n) = 0 := CharTwo.two_eq_zero

theorem gf_card (hn : n ≠ 0) : Fintype.card (GaloisField 2 n) = 2 ^ n := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n hn

theorem exists_omega (hn : n ≠ 0) (hev : Even n) :
    ∃ ω : GaloisField 2 n, ω * (ω + 1) = 1 := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : 3 ∣ Fintype.card (GaloisField 2 n)ˣ := by
    rw [Fintype.card_units, gf_card n hn]
    obtain ⟨m, hm⟩ := hev
    have h4 : 2 ^ n = 4 ^ m := by
      rw [hm, ← two_mul, pow_mul]; norm_num
    rw [h4]
    simpa using Nat.sub_dvd_pow_sub_pow 4 1 m
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hg3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg1 : g ≠ 1 := by
    intro h; rw [h, orderOf_one] at hg; omega
  have hω3 : (g : GaloisField 2 n) ^ 3 = 1 := by
    have := congrArg Units.val hg3
    simpa using this
  have hω1 : (g : GaloisField 2 n) ≠ 1 := by
    intro h; apply hg1; ext; simpa using h
  have hq : (g : GaloisField 2 n) ^ 2 + (g : GaloisField 2 n) + 1 = 0 := by
    have : ((g : GaloisField 2 n) - 1) * ((g : GaloisField 2 n) ^ 2 + (g : GaloisField 2 n) + 1) = 0 := by
      linear_combination hω3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hω1
    · exact h
  exact ⟨g, by linear_combination hq - gf_two n⟩

theorem diffUnif_inv (hn : n ≠ 0) (hev : Even n) (hn2 : 2 ≤ n) : diffUnif n (2 ^ n - 2) = 4 := by
  have hc := gf_card n hn
  have hq : 3 ≤ Fintype.card (GaloisField 2 n) := by
    rw [hc]
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
    omega
  have two := gf_two n
  obtain ⟨ω, hω⟩ := exists_omega n hn hev
  rw [← hc]
  apply diffUnif_eq_four
  · intro a ha b
    exact inv_ub two hq a ha b
  · refine ⟨1, one_ne_zero, 1, ?_⟩
    apply four_of_elems two _ (inv_ub two hq 1 one_ne_zero 1) ω hω
    · simp only [Set.mem_setOf_eq]
      rw [zero_add, one_pow, inv_exp_zero hq, add_zero]
    · simp only [Set.mem_setOf_eq]
      rw [show (1 : GaloisField 2 n) + 1 = 0 by linear_combination two, inv_exp_zero hq, one_pow,
        zero_add]
    · exact sum_of_P two hq ω hω
    · exact sum_of_P two hq (ω + 1) (P_succ two hω)

theorem pow_modM (hn : n ≠ 0) (t e : ℕ) (he : e = (2 ^ n - 1) * t + 1) (x : GaloisField 2 n) :
    x ^ e = x := by
  by_cases hx : x = 0
  · subst hx; rw [he]; exact zero_pow (Nat.succ_ne_zero _)
  · have h1 := FiniteField.pow_card_sub_one_eq_one x hx
    rw [gf_card n hn] at h1
    rw [he, pow_succ, pow_mul, h1, one_pow, one_mul]

noncomputable abbrev frobk (k : ℕ) : GaloisField 2 n →+* GaloisField 2 n :=
  iterateFrobenius (GaloisField 2 n) 2 k

theorem frobk_apply (k : ℕ) (x : GaloisField 2 n) : frobk n k x = x ^ 2 ^ k := rfl

theorem frobk_four (hn : n ≠ 0) (k : ℕ) (hk : n = 4 * k) (x : GaloisField 2 n) :
    frobk n k (frobk n k (frobk n k (frobk n k x))) = x := by
  simp only [frobk_apply]
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  have : 2 ^ k * (2 ^ k * (2 ^ k * 2 ^ k)) = Fintype.card (GaloisField 2 n) := by
    rw [gf_card n hn, hk, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  rw [this]
  exact FiniteField.pow_card x

theorem bl_pow (k : ℕ) (u : GaloisField 2 n) :
    u ^ (2 ^ (2 * k) + 2 ^ k + 1) = u * frobk n k u * frobk n k (frobk n k u) := by
  have e : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add]; congr 1; ring
  simp only [frobk_apply]
  rw [← pow_mul, e, pow_add, pow_add, pow_one]
  ring

theorem bl_D (k : ℕ) (u : GaloisField 2 n) :
    (u + 1) ^ (2 ^ (2 * k) + 2 ^ k + 1) + u ^ (2 ^ (2 * k) + 2 ^ k + 1) =
      (u + 1) * (frobk n k u + 1) * (frobk n k (frobk n k u) + 1) +
        u * frobk n k u * frobk n k (frobk n k u) := by
  rw [bl_pow, bl_pow]
  simp only [map_add, map_one]

theorem bl_ub (hn : n ≠ 0) (k : ℕ) (hk : n = 4 * k) (a : GaloisField 2 n) (ha : a ≠ 0)
    (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + a) ^ (2 ^ (2 * k) + 2 ^ k + 1) +
      x ^ (2 ^ (2 * k) + 2 ^ k + 1) = b} ≤ 4 := by
  have two := gf_two n
  have h1 : Set.ncard {u : GaloisField 2 n | (u + 1) ^ (2 ^ (2 * k) + 2 ^ k + 1) +
      u ^ (2 ^ (2 * k) + 2 ^ k + 1) = b / a ^ (2 ^ (2 * k) + 2 ^ k + 1)} ≤ 4 := by
    have := bl_card_le two (frobk n k) (frobk_four n hn k hk) (b / a ^ (2 ^ (2 * k) + 2 ^ k + 1))
    have e : {u : GaloisField 2 n | (u + 1) ^ (2 ^ (2 * k) + 2 ^ k + 1) +
        u ^ (2 ^ (2 * k) + 2 ^ k + 1) = b / a ^ (2 ^ (2 * k) + 2 ^ k + 1)} =
        {x : GaloisField 2 n | (x + 1) * (frobk n k x + 1) * (frobk n k (frobk n k x) + 1) +
          x * frobk n k x * frobk n k (frobk n k x) = b / a ^ (2 ^ (2 * k) + 2 ^ k + 1)} := by
      ext u
      simp only [Set.mem_setOf_eq, bl_D n k]
    rw [e]
    exact this
  calc Set.ncard {x : GaloisField 2 n | (x + a) ^ (2 ^ (2 * k) + 2 ^ k + 1) +
        x ^ (2 ^ (2 * k) + 2 ^ k + 1) = b}
      ≤ Set.ncard {u : GaloisField 2 n | (u + 1) ^ (2 ^ (2 * k) + 2 ^ k + 1) +
          u ^ (2 ^ (2 * k) + 2 ^ k + 1) = b / a ^ (2 ^ (2 * k) + 2 ^ k + 1)} := by
        apply Set.ncard_le_ncard_of_injOn (fun x => x / a)
        · intro x hx
          simp only [Set.mem_setOf_eq] at hx ⊢
          rw [show x / a + 1 = (x + a) / a by field_simp, div_pow, div_pow, ← add_div, hx]
        · intro x _ y _ hxy
          exact (div_left_inj' ha).1 hxy
    _ ≤ 4 := h1

theorem bl_gf4 (k : ℕ) (hk : Odd k) (x : GaloisField 2 n) (hx : x ^ 4 = x) :
    x ^ (2 ^ (2 * k) + 2 ^ k + 1) = x := by
  obtain ⟨c, hc⟩ : 3 ∣ 2 ^ k + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hk
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (2 * k) + 2 ^ k = 3 * m := by
    refine ⟨2 ^ k * c, ?_⟩
    have e : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← pow_add]; congr 1; ring
    have e2 : 2 ^ k * 2 ^ k + 2 ^ k = 2 ^ k * (2 ^ k + 1) := by ring
    rw [e, e2, hc]; ring
  by_cases h0 : x = 0
  · subst h0
    exact zero_pow (by omega)
  · have h3 : x ^ 3 = 1 := by
      have : x * (x ^ 3 - 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h0
      · exact sub_eq_zero.1 h
    rw [show 2 ^ (2 * k) + 2 ^ k + 1 = 1 + 3 * m by omega, pow_add, pow_mul, h3, one_pow, mul_one,
      pow_one]

theorem bl_elem (k : ℕ) (hk : Odd k) (x : GaloisField 2 n) (hx : x ^ 4 = x) :
    (x + 1) ^ (2 ^ (2 * k) + 2 ^ k + 1) + x ^ (2 ^ (2 * k) + 2 ^ k + 1) = 1 := by
  have two := gf_two n
  have hx1 : (x + 1) ^ 4 = x + 1 := by
    linear_combination hx + (2 * x ^ 3 + 3 * x ^ 2 + 2 * x) * two
  rw [bl_gf4 n k hk (x + 1) hx1, bl_gf4 n k hk x hx]
  linear_combination x * two

theorem bl_ex (hn : n ≠ 0) (hev : Even n) (k : ℕ) (hk : n = 4 * k) (hodd : Odd k) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ (2 * k) + 2 ^ k + 1) +
      x ^ (2 ^ (2 * k) + 2 ^ k + 1) = 1} = 4 := by
  obtain ⟨ω, hω⟩ := exists_omega n hn hev
  have two := gf_two n
  have h4 : ∀ y : GaloisField 2 n, y * (y + 1) = 1 → y ^ 4 = y := by
    intro y hy
    have := cube_of_P two hy
    linear_combination y * this
  apply four_of_elems two _ (bl_ub n hn k hk 1 one_ne_zero 1) ω hω
  · exact bl_elem n k hodd 0 (by simp)
  · exact bl_elem n k hodd 1 (by simp)
  · exact bl_elem n k hodd ω (h4 ω hω)
  · exact bl_elem n k hodd (ω + 1) (h4 (ω + 1) (P_succ two hω))

theorem diffUnif_bl (hn : n ≠ 0) (hev : Even n) (k : ℕ) (hk : n = 4 * k) (hodd : Odd k) :
    diffUnif n (2 ^ (2 * k) + 2 ^ k + 1) = 4 := by
  apply diffUnif_eq_four
  · intro a ha b
    exact bl_ub n hn k hk a ha b
  · exact ⟨1, one_ne_zero, 1, bl_ex n hn hev k hk hodd⟩

theorem diffUnif_bl_inv (hn : n ≠ 0) (hev : Even n) (k : ℕ) (hk : n = 4 * k) (hodd : Odd k)
    (d' : ℕ) (hd : (2 ^ (2 * k) + 2 ^ k + 1) * d' % (2 ^ n - 1) = 1) : diffUnif n d' = 4 := by
  have two := gf_two n
  set d := 2 ^ (2 * k) + 2 ^ k + 1 with hdd
  have ht : d * d' = (2 ^ n - 1) * (d * d' / (2 ^ n - 1)) + 1 := by
    have := Nat.div_add_mod (d * d') (2 ^ n - 1)
    omega
  have ht' : d' * d = (2 ^ n - 1) * (d * d' / (2 ^ n - 1)) + 1 := by rw [mul_comm]; exact ht
  apply diffUnif_of_inv n d d' two
  · intro x
    rw [← pow_mul]; exact pow_modM n hn _ _ ht x
  · intro x
    rw [← pow_mul]; exact pow_modM n hn _ _ ht' x
  · intro a ha b
    exact bl_ub n hn k hk a ha b
  · exact bl_ex n hn hev k hk hodd

end GF

section Final
open OMA.S_oeis_a401119

theorem coprime_bl (k : ℕ) (hk : Odd k) :
    Nat.Coprime (2 ^ (2 * k) + 2 ^ k + 1) (2 ^ (4 * k) - 1) := by
  obtain ⟨c, hc⟩ : 3 ∣ 2 ^ k + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hk
    simpa using this
  rw [← Nat.isCoprime_iff_coprime]
  have hcast : ((2 ^ (4 * k) - 1 : ℕ) : ℤ) = ((2:ℤ) ^ k) ^ 4 - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have hd : (((2 ^ (2 * k) + 2 ^ k + 1 : ℕ)) : ℤ) = ((2:ℤ) ^ k) ^ 2 + (2:ℤ) ^ k + 1 := by
    push_cast; ring
  rw [hcast, hd]
  have hc' : (2:ℤ) ^ k + 1 = 3 * c := by exact_mod_cast hc
  generalize hq : (2:ℤ) ^ k = q at hc' ⊢
  have e : q ^ 4 - 1 = (q - 1) * ((q + 1) * (q ^ 2 + 1)) := by ring
  rw [e]
  apply IsCoprime.mul_right
  · refine ⟨-(c - 1 : ℤ), 1 + (c - 1) * (q + 2), ?_⟩
    linear_combination hc'
  · apply IsCoprime.mul_right
    · exact ⟨1, -q, by ring⟩
    · exact ⟨-q, q + 1, by ring⟩

theorem mem_orbit_zmod (n e d : ℕ) (h : d ∈ orbit n e) :
    ∃ j < n, (d : ZMod (2 ^ n - 1)) = 2 ^ j * (e : ZMod (2 ^ n - 1)) := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
  refine ⟨j, Finset.mem_range.1 hj, ?_⟩
  rw [ZMod.natCast_mod]
  push_cast
  rfl

theorem self_mem_orbit (n d : ℕ) (hn : 0 < n) (hd : d < 2 ^ n - 1) : d ∈ orbit n d := by
  refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, ?_⟩
  simp [Nat.mod_eq_of_lt hd]

theorem not_dvd_d2 (k : ℕ) (hk3 : 3 ≤ k) (i : ℕ) (hi : i ≤ 4 * k) :
    ¬ ((2 ^ (4 * k) - 1) ∣ (2 ^ (2 * k) + 2 ^ k + 1) + 2 ^ i) := by
  rintro ⟨c, hc⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ k := ⟨_, rfl⟩
  have hq8 : 8 ≤ q := by
    rw [hq]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
  have h4 : 2 ^ (4 * k) = q ^ 4 := by rw [hq, ← pow_mul, mul_comm]
  have h2 : 2 ^ (2 * k) = q ^ 2 := by rw [hq, ← pow_mul, mul_comm]
  have hi2 : 2 ^ i ≤ q ^ 4 := by
    rw [← h4]; exact Nat.pow_le_pow_right (by norm_num) hi
  have hqq2 : 8 * q ≤ q ^ 2 := by nlinarith
  have hqq3 : 8 * q ^ 2 ≤ q ^ 3 := by nlinarith
  have hqq4 : 8 * q ^ 3 ≤ q ^ 4 := by nlinarith
  rw [h4, h2, ← hq] at hc
  obtain ⟨m, hm⟩ : ∃ m, q ^ 4 = m + 1 := ⟨q ^ 4 - 1, by have := Nat.one_le_pow 4 q (by omega); omega⟩
  have hm' : q ^ 4 - 1 = m := by omega
  rw [hm'] at hc
  have hpos : 0 < 2 ^ i := by positivity
  rcases c with _ | _ | c
  · simp at hc
  · -- c = 1
    simp at hc
    rcases Nat.lt_or_ge i (4 * k) with hlt | hge
    · have h5 : 2 ^ (i + 1) ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ, h4] at h5
      nlinarith
    · have : i = 4 * k := by omega
      rw [this, h4] at hc
      nlinarith
  · have : m * (c + 1 + 1) ≥ 2 * m := by nlinarith
    nlinarith

set_option maxHeartbeats 2000000 in
theorem lower (n k : ℕ) (hk : n = 4 * k) (hodd : Odd k) (hk3 : 3 ≤ k) : 3 ≤ a n := by
  haveI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hn0 : n ≠ 0 := by omega
  have hev : Even n := ⟨2 * k, by omega⟩
  have hn2 : 2 ≤ n := by omega
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ k := ⟨_, rfl⟩
  have hq8 : 8 ≤ q := by
    rw [hq]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
  have h4 : 2 ^ n = q ^ 4 := by rw [hk, hq, ← pow_mul, mul_comm]
  have h2 : 2 ^ (2 * k) = q ^ 2 := by rw [hq, ← pow_mul, mul_comm]
  have h3 : 2 ^ (3 * k) = q ^ 3 := by rw [hq, ← pow_mul, mul_comm]
  have hqq2 : 8 * q ≤ q ^ 2 := by nlinarith
  have hqq3 : 8 * q ^ 2 ≤ q ^ 3 := by nlinarith
  have hqq4 : 8 * q ^ 3 ≤ q ^ 4 := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  have hMm : 2 ^ n - 1 = m := by omega
  have hmq : m + 1 = q ^ 4 := by rw [← hm, h4]
  -- the three exponents
  have hd2lt : 2 ^ (2 * k) + 2 ^ k + 1 < 2 ^ n - 1 := by
    rw [h2, ← hq, hMm]; nlinarith
  have hd1 : 1 ≤ 2 ^ n - 2 := by omega
  have hd1le : 2 ^ n - 2 ≤ 2 ^ n - 2 := le_refl _
  have hcop2 : Nat.Coprime (2 ^ (2 * k) + 2 ^ k + 1) (2 ^ n - 1) := by
    rw [hk]; exact coprime_bl k hodd
  have hM1 : 1 < 2 ^ n - 1 := by omega
  obtain ⟨d3, hd3lt, hd3⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop2 hM1
  have hd3pos : 1 ≤ d3 := by
    by_contra hcon
    have : d3 = 0 := by omega
    rw [this] at hd3; simp at hd3
  -- gcd facts
  have hg1 : Nat.gcd (2 ^ n - 2) (2 ^ n - 1) = 1 := by
    have e1 : Nat.gcd (2 ^ n - 2) (2 ^ n - 1) ∣ 2 ^ n - 2 := Nat.gcd_dvd_left _ _
    have e2 : Nat.gcd (2 ^ n - 2) (2 ^ n - 1) ∣ 2 ^ n - 1 := Nat.gcd_dvd_right _ _
    have e3 := Nat.dvd_sub e2 e1
    have : 2 ^ n - 1 - (2 ^ n - 2) = 1 := by omega
    rw [this] at e3
    exact Nat.dvd_one.1 e3
  have hg2 : Nat.gcd (2 ^ (2 * k) + 2 ^ k + 1) (2 ^ n - 1) = 1 := hcop2
  have hg3 : Nat.gcd d3 (2 ^ n - 1) = 1 := by
    have : d3 * (2 ^ (2 * k) + 2 ^ k + 1) ≡ 1 [MOD 2 ^ n - 1] := by
      unfold Nat.ModEq
      rw [mul_comm, hd3, Nat.mod_eq_of_lt hM1]
    exact Nat.coprime_of_mul_modEq_one _ this
  -- the three diffUnif values
  have hu1 : diffUnif n (2 ^ n - 2) = 4 := diffUnif_inv n hn0 hev hn2
  have hu2 : diffUnif n (2 ^ (2 * k) + 2 ^ k + 1) = 4 := diffUnif_bl n hn0 hev k hk hodd
  have hu3 : diffUnif n d3 = 4 := diffUnif_bl_inv n hn0 hev k hk hodd d3 hd3
  -- ZMod facts
  have hz2n : (2 : ZMod (2 ^ n - 1)) ^ n = 1 := by
    have h1 : ((2 ^ n : ℕ) : ZMod (2 ^ n - 1)) = (((2 ^ n - 1) + 1 : ℕ) : ZMod (2 ^ n - 1)) := by
      congr 1; omega
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at h1
    simpa using h1
  have hd1z : ((2 ^ n - 2 : ℕ) : ZMod (2 ^ n - 1)) = -1 := by
    have h1 : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
    have h := congrArg (Nat.cast : ℕ → ZMod (2 ^ n - 1)) h1
    rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one] at h
    linear_combination h
  have hd23z : ((2 ^ (2 * k) + 2 ^ k + 1 : ℕ) : ZMod (2 ^ n - 1)) * (d3 : ZMod (2 ^ n - 1)) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' ((2 ^ (2 * k) + 2 ^ k + 1) * d3) 1 (2 ^ n - 1)).2
      (by rw [hd3, Nat.mod_eq_of_lt hM1])
    rw [Nat.cast_mul, Nat.cast_one] at this
    exact this
  -- not in orbit of d1
  have hnot1 : ∀ i, i ≤ n → ¬ (2 ^ n - 1 ∣ (2 ^ (2 * k) + 2 ^ k + 1) + 2 ^ i) := by
    intro i hi
    rw [hk] at hi ⊢
    exact not_dvd_d2 k hk3 i hi
  have hd2_not1 : (2 ^ (2 * k) + 2 ^ k + 1) ∉ orbit n (2 ^ n - 2) := by
    intro hmem
    obtain ⟨j, hj, hz⟩ := mem_orbit_zmod n _ _ hmem
    rw [hd1z] at hz
    apply hnot1 j hj.le
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    push_cast at hz
    linear_combination hz
  have hd3_not1 : d3 ∉ orbit n (2 ^ n - 2) := by
    intro hmem
    obtain ⟨j, hj, hz⟩ := mem_orbit_zmod n _ _ hmem
    rw [hd1z] at hz
    apply hnot1 (n - j) (by omega)
    rw [← ZMod.natCast_eq_zero_iff]
    have he : (2 : ZMod (2 ^ n - 1)) ^ (n - j) * 2 ^ j = 1 := by
      rw [← pow_add, show n - j + j = n by omega]; exact hz2n
    push_cast
    push_cast at hd23z
    linear_combination (-((2:ZMod (2 ^ n - 1)) ^ (2 * k) + 2 ^ k + 1)) * he
      + (-((2 : ZMod (2 ^ n - 1)) ^ (n - j))) * hd23z
      + ((2 : ZMod (2 ^ n - 1)) ^ (n - j) * ((2:ZMod (2 ^ n - 1)) ^ (2 * k) + 2 ^ k + 1)) * hz
  -- not in orbit of d2
  have hV_ne : ∀ i, 2 * q ^ 3 + 3 * q ^ 2 + 2 * q + 2 ≠ 2 ^ i := by
    intro i hi
    rcases Nat.lt_or_ge i (3 * k + 2) with hlt | hge
    · have : 2 ^ i ≤ 2 ^ (3 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ, h3] at this
      nlinarith
    · have : 2 ^ (3 * k + 2) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hge
      rw [pow_succ, pow_succ, h3] at this
      nlinarith
  have hV_lt : 2 * q ^ 3 + 3 * q ^ 2 + 2 * q + 2 < 2 ^ n - 1 := by
    rw [hMm]; nlinarith
  have hd3_not2 : d3 ∉ orbit n (2 ^ (2 * k) + 2 ^ k + 1) := by
    intro hmem
    obtain ⟨j, hj, hz⟩ := mem_orbit_zmod n _ _ hmem
    have he : (2 : ZMod (2 ^ n - 1)) ^ (n - j) * 2 ^ j = 1 := by
      rw [← pow_add, show n - j + j = n by omega]; exact hz2n
    have hQ4 : ((2 : ZMod (2 ^ n - 1)) ^ k) ^ 4 = 1 := by
      rw [← pow_mul, show k * 4 = n by omega]; exact hz2n
    push_cast at hz hd23z
    have hVz : (((2 * q ^ 3 + 3 * q ^ 2 + 2 * q + 2 : ℕ)) : ZMod (2 ^ n - 1)) =
        ((2 ^ (n - j) : ℕ) : ZMod (2 ^ n - 1)) := by
      have hqz : ((q : ℕ) : ZMod (2 ^ n - 1)) = (2 : ZMod (2 ^ n - 1)) ^ k := by
        rw [hq]; push_cast; rfl
      push_cast
      rw [hqz]
      have h22 : (2 : ZMod (2 ^ n - 1)) ^ (2 * k) = ((2 : ZMod (2 ^ n - 1)) ^ k) ^ 2 := by ring
      rw [h22] at hz hd23z
      generalize (2 : ZMod (2 ^ n - 1)) ^ k = Q at hz hd23z hQ4 ⊢
      generalize (2 : ZMod (2 ^ n - 1)) ^ j = T at hz hd23z he ⊢
      generalize (2 : ZMod (2 ^ n - 1)) ^ (n - j) = E at he ⊢
      generalize (d3 : ZMod (2 ^ n - 1)) = D at hz hd23z
      have h1 : T * (Q ^ 2 + Q + 1) ^ 2 = 1 := by
        linear_combination hd23z - (Q ^ 2 + Q + 1) * hz
      have h5 : T * (2 * Q ^ 3 + 3 * Q ^ 2 + 2 * Q + 2) = 1 := by
        linear_combination h1 - T * hQ4 + T * ((Q ^ 2 + Q + 1) ^ 2 - (2 * Q ^ 3 + 3 * Q ^ 2 + 2 * Q + 2) - (Q ^ 4 - 1)) * 0
      linear_combination (-(2 * Q ^ 3 + 3 * Q ^ 2 + 2 * Q + 2)) * he + E * h5
    have h6 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hVz
    rw [Nat.mod_eq_of_lt hV_lt] at h6
    have hmod : 2 ^ n % (2 ^ n - 1) = 1 := by
      have key : ∀ M : ℕ, 1 < M → (M + 1) % M = 1 := fun M hM => by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hM]
      have := key (2 ^ n - 1) hM1
      rwa [show 2 ^ n - 1 + 1 = 2 ^ n by omega] at this
    rcases Nat.lt_or_ge (n - j) n with hlt | hge
    · have h7 : 2 ^ (n - j + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h7
      rw [Nat.mod_eq_of_lt (by omega)] at h6
      exact hV_ne _ h6
    · have hnj : n - j = n := by omega
      rw [hnj, hmod] at h6
      omega
  have self_mem : ∀ d, d < 2 ^ n - 1 → d ∈ orbit n d := fun d hd => self_mem_orbit n d (by omega) hd
  -- assemble
  unfold a
  show 2 < _
  rw [Finset.two_lt_card_iff]
  refine ⟨orbit n (2 ^ n - 2), orbit n (2 ^ (2 * k) + 2 ^ k + 1), orbit n d3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨2 ^ n - 2, ⟨⟨hd1, le_refl _⟩, hg1, hu1⟩, rfl⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨_, ⟨⟨by omega, by omega⟩, hg2, hu2⟩, rfl⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨d3, ⟨⟨hd3pos, by omega⟩, hg3, hu3⟩, rfl⟩
  · intro h
    exact hd2_not1 (h ▸ self_mem _ hd2lt)
  · intro h
    exact hd3_not1 (h ▸ self_mem _ hd3lt)
  · intro h
    exact hd3_not2 (h ▸ self_mem _ hd3lt)

end Final

theorem solution_aux : OMA.R_oeis_a401119_R1_H2_R1.H1 := by
  intro n hn hev h8
  obtain ⟨j, hj⟩ : ∃ j, n = 8 * j + 4 := ⟨n / 8, by omega⟩
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  exact lower n (2 * j + 1) (by omega) hodd (by omega)

end A401119H1

theorem OMA.solution : OMA.R_oeis_a401119_R1_H2_R1.H1 := A401119H1.solution_aux
