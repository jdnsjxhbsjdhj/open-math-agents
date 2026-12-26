import OMAStatements.S_mo_337233

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_337233
open Matrix

namespace OMA.P_mo_337233

abbrev I := Fin 2 ⊕ Fin 2
abbrev Mat := Matrix I I ℂ
abbrev Vec := I → ℂ
instance : LieRing Mat := LieRing.ofAssociativeRing

def M (a b c : ℂ) : Mat :=
  Matrix.fromBlocks !![c, b; 3*a, -c] !![a+b, 2*c; 2*c, -3*a+9*b]
    !![3*a+9*b, 2*c; 2*c, a-b] !![-c, -3*a; -b, c]

set_option maxHeartbeats 2000000 in
def L : LieSubalgebra ℂ Mat where
  carrier := {X | ∃ a b c : ℂ, X = M a b c}
  zero_mem' := by
    refine ⟨0, 0, 0, ?_⟩
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;> simp [M]
  add_mem' := by
    rintro X Y ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
    refine ⟨a+d,b+e,c+f,?_⟩
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [M] <;> ring
  smul_mem' := by
    rintro k X ⟨a,b,c,rfl⟩
    refine ⟨k*a,k*b,k*c,?_⟩
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [M, smul_eq_mul] <;> ring
  lie_mem' := by
    rintro X Y ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
    refine ⟨2*(c*d-a*f),2*(b*f-c*e),3*(a*e-b*d),?_⟩
    change M a b c * M d e f - M d e f * M a b c = _
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

def V (x y z w : ℂ) : Vec := Sum.elim ![x,y] ![z,w]

lemma vec_eq (v : Vec) :
    v = V (v (Sum.inl 0)) (v (Sum.inl 1)) (v (Sum.inr 0)) (v (Sum.inr 1)) := by
  funext i
  rcases i with i|i <;> fin_cases i <;> rfl

lemma actE (x y z w : ℂ) :
    M 1 0 0 *ᵥ V x y z w = V z (3*(x-w)) (3*(x-w)) y := by
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [M, V, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma actF (x y z w : ℂ) :
    M 0 1 0 *ᵥ V x y z w = V (y+z) (9*w) (9*x) (-(y+z)) := by
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [M, V, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

lemma scaleV (k x y z w : ℂ) : k • V x y z w = V (k*x) (k*y) (k*z) (k*w) := by
  funext i
  rcases i with i|i <;> fin_cases i <;> simp [V, smul_eq_mul]

lemma addV (x y z w p q r s : ℂ) :
    V x y z w + V p q r s = V (x+p) (y+q) (z+r) (w+s) := by
  funext i
  rcases i with i|i <;> fin_cases i <;> rfl

lemma Vzero : V 0 0 0 0 = 0 := by
  funext i
  rcases i with i|i <;> fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
lemma irred : IsIrreducibleAction L := by
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  have hmE : M 1 0 0 ∈ L := ⟨1,0,0,rfl⟩
  have hmF : M 0 1 0 ∈ L := ⟨0,1,0,rfl⟩
  rcases (W.ne_bot_iff.mp h) with ⟨v,hv,hn⟩
  rw [vec_eq v] at hv hn
  generalize v (Sum.inl 0) = x at hv hn
  generalize v (Sum.inl 1) = y at hv hn
  generalize v (Sum.inr 0) = z at hv hn
  generalize v (Sum.inr 1) = w at hv hn
  have h1 := hW _ hmE _ hv
  rw [actE] at h1
  have h2 := hW _ hmE _ h1
  rw [actE] at h2
  have h3 := hW _ hmE _ h2
  rw [actE] at h3
  simp only [sub_self, mul_zero] at h3
  have take (k : ℂ) (hk : k ≠ 0) (hw : V k 0 0 k ∈ W) : V 1 0 0 1 ∈ W := by
    have t := W.smul_mem k⁻¹ hw
    rwa [scaleV, inv_mul_cancel₀ hk, mul_zero] at t
  have u : V 1 0 0 1 ∈ W := by
    by_cases hz : z = y
    · by_cases hx : x = w
      · rw [hz, hx] at h1 hv hn
        simp only [sub_self, mul_zero] at h1
        by_cases hy : y = 0
        · rw [hy] at hv hn
          apply take w _ hv
          intro hw
          exact hn (by rw [hw, Vzero])
        · exact take y hy h1
      · rw [hz] at h2
        simp only [sub_self, mul_zero] at h2
        exact take _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx)) h2
    · exact take _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hz)) h3
  have u1 := hW _ hmF _ u
  rw [actF] at u1
  norm_num at u1
  have b1 := W.smul_mem (1/9 : ℂ) u1
  rw [scaleV] at b1
  norm_num at b1
  have u2 := hW _ hmF _ b1
  rw [actF] at u2
  norm_num at u2
  have b2 := W.smul_mem (1/2 : ℂ) u2
  rw [scaleV] at b2
  norm_num at b2
  have u3 := hW _ hmF _ b2
  rw [actF] at u3
  norm_num at u3
  have b3 := W.smul_mem (1/9 : ℂ) u3
  rw [scaleV] at b3
  norm_num at b3
  apply Submodule.eq_top_iff'.2
  intro p
  rw [vec_eq p]
  generalize p (Sum.inl 0) = A
  generalize p (Sum.inl 1) = B
  generalize p (Sum.inr 0) = C
  generalize p (Sum.inr 1) = D
  have hmem := W.add_mem (W.add_mem (W.smul_mem ((A+D)/2) u)
    (W.smul_mem ((A-D)/2) b2))
    (W.add_mem (W.smul_mem ((B+C)/2) b1) (W.smul_mem ((C-B)/2) b3))
  simp only [scaleV, addV] at hmem
  convert hmem using 1 <;> ring

end OMA.P_mo_337233

open OMA.P_mo_337233

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_337233.main := by
  refine ⟨2, L, by decide, ?_, ?_, irred⟩
  · rintro X ⟨a,b,c,rfl⟩
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (M a b c)ᵀ * Matrix.J (Fin 2) ℂ = Matrix.J (Fin 2) ℂ * -(M a b c)
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply] <;> ring
  · rintro X ⟨a,b,c,rfl⟩
    simp [Matrix.trace, centerGen, M, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.one_apply] <;> ring
