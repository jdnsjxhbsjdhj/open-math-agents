import OMAReductions.R_OeisA69191_conjecture_2_R2

-- Reduction OeisA69191.conjecture_2.R2.H1.R1 of step OeisA69191.conjecture_2.R2.H1
-- Credit: @marksbuild

namespace OMA.R_OeisA69191_conjecture_2_R2_H1_R1

open OeisA69191 Matrix Finset

-- The two square Hankel matrices use the indicators of 2(i+j)+3
-- and 2(i+j)+5 respectively. Their sizes start at 12.
def H1 : Prop :=
  ∀ (r : ℕ) (hr : 12 ≤ r),
    let A : Matrix (Fin r) (Fin r) ℝ := fun i j =>
      if Nat.Prime (2*(i.val+j.val)+3) then 1 else 0
    ∀ x : Fin r → ℝ, (∀ t : Fin r, ((A^(2*t.val)) *ᵥ x) ⟨0,by omega⟩ = 0) → x = 0

def H2 : Prop :=
  ∀ r : ℕ, 12 ≤ r →
    let A : Matrix (Fin r) (Fin r) ℝ := fun i j =>
      if Nat.Prime (2*(i.val+j.val)+5) then 1 else 0
    let u : Fin r → ℝ := fun i => if Nat.Prime (2*i.val+3) then 1 else 0
    ∀ x : Fin r → ℝ, (∀ t : Fin r, u ⬝ᵥ ((A^(2*t.val)) *ᵥ x) = 0) → x = 0

def H3 : Prop :=
  ∀ r : ℕ, 12 ≤ r →
    let A : Matrix (Fin r) (Fin r) ℝ := fun i j =>
      if Nat.Prime (2*(i.val+j.val)+5) then 1 else 0
    A.det ≠ 0

lemma project {n r : ℕ} (a : Fin r → Fin n) (ha : Function.Injective a)
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (v : Fin n → ℝ) (b : Fin r → ℝ)
    (hin : ∀ j, M i (a j) = b j)
    (hout : ∀ j, (∀ t, a t ≠ j) → M i j * v j = 0) :
    (M *ᵥ v) i = b ⬝ᵥ (v ∘ a) := by
  change (∑ j, M i j * v j) = ∑ t, b t * v (a t)
  rw [← sum_subset (subset_univ (univ.image a)) (fun j _ hj =>
    hout j fun t e => hj (mem_image.mpr ⟨t,mem_univ _,e⟩))]
  rw [sum_image ha.injOn]
  simp only [hin]

-- The odd-size block decomposition follows note 1781066 by brennanmceachran.
-- At each step the observation vanishes, so the first coordinate contributes
-- nothing when passing from the other even vertices to the odd vertices.
set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA69191_conjecture_2_R2.H1 := by
  intro h1 h2 h3 n hn k B v hv hz
  let r := n/2
  let d := n%2
  have hr : 12 ≤ r := by unfold r; omega
  have hd : d ≤ 1 := by unfold d; omega
  have nn : n = 2*r+d := by unfold r d; omega
  let E (i : Fin r) : Fin n := ⟨2*i.val+2*d,by omega⟩
  let O (i : Fin r) : Fin n := ⟨2*i.val+1,by omega⟩
  let A : Matrix (Fin r) (Fin r) ℝ := fun i j =>
    if Nat.Prime (2*(i.val+j.val)+3+2*d) then 1 else 0
  let u : Fin r → ℝ := fun i => if Nat.Prime (2*i.val+3) then 1 else 0
  have ei : Function.Injective E := by
    intro i j h
    have := congrArg Fin.val h
    dsimp [E] at this
    exact Fin.ext (by omega)
  have oi : Function.Injective O := by
    intro i j h
    have := congrArg Fin.val h
    dsimp [O] at this
    exact Fin.ext (by omega)
  have coverO (j : Fin n) (h : j.val % 2 = 1) : O ⟨j.val/2, by omega⟩ = j :=
    Fin.ext (by dsimp [O]; omega)
  have coverE (j : Fin n) (h : j.val % 2 = 0) (h0 : d = 0 ∨ j ≠ k) :
      ∃ t, E t = j := by
    have jj : d = 0 ∨ j.val ≠ 0 := h0.imp_right fun h' e => h' (Fin.ext e)
    exact ⟨⟨j.val/2-d,by omega⟩, Fin.ext (by dsimp [E]; omega)⟩
  have same (i j : Fin n) (h : i.val%2 = j.val%2) : B i j = 0 := by
    simp only [B,Matrix.sub_apply,primeMatrix,Matrix.single_apply]
    by_cases hj : k = i ∧ k = j
    · obtain ⟨rfl,rfl⟩ := hj
      norm_num [k,Nat.prime_two]
    rw [if_neg hj]
    have hnp : ¬ Nat.Prime (i.val+j.val+2) := by
      intro hp
      rcases hp.eq_two_or_odd with h2 | h2
      · exact hj ⟨Fin.ext (by dsimp [k]; omega),Fin.ext (by dsimp [k]; omega)⟩
      · omega
    rw [if_neg hnp,sub_zero]
  have ko (j : Fin r) : k ≠ O j := fun h => by
    have := congrArg Fin.val h
    dsimp [k,O] at this
    omega
  have toE (z : Fin n → ℝ) : (B *ᵥ z) ∘ E = A *ᵥ (z ∘ O) := by
    funext i
    apply project O oi B (E i) z (A i)
    · intro j
      simp only [B,Matrix.sub_apply,primeMatrix,Matrix.single_apply,ko,and_false,if_false,sub_zero]
      dsimp [E,O,A]
      rw [show 2*i.val+2*d+(2*j.val+1)+2=2*(i.val+j.val)+3+2*d by omega]
    · intro j hj
      have h : j.val%2 ≠ 1 := fun e => hj _ (coverO j e)
      rw [same _ _ (by dsimp [E]; omega),zero_mul]
  have toO (z : Fin n → ℝ) (h : z k = 0) : (B *ᵥ z) ∘ O = A *ᵥ (z ∘ E) := by
    funext i
    apply project E ei B (O i) z (A i)
    · intro j
      simp only [B,Matrix.sub_apply,primeMatrix,Matrix.single_apply,ko,false_and,if_false,sub_zero]
      dsimp [E,O,A]
      rw [show 2*i.val+1+(2*j.val+2*d)+2=2*(i.val+j.val)+3+2*d by omega]
    · intro j hj
      by_cases hjk : j = k
      · rw [hjk,h,mul_zero]
      have h' : j.val%2 ≠ 0 := by
        intro he
        obtain ⟨t,ht⟩ := coverE j he (.inr hjk)
        exact hj t ht
      rw [same _ _ (by dsimp [O]; omega),zero_mul]
  have root (z : Fin n → ℝ) : (B *ᵥ z) k = u ⬝ᵥ (z ∘ O) := by
    apply project O oi
    · intro j
      simp only [B,Matrix.sub_apply,primeMatrix,Matrix.single_apply,ko,and_false,if_false,sub_zero]
      dsimp [k,O,u]
      rw [show 0+(2*j.val+1)+2=2*j.val+3 by omega]
    · intro j hj
      have h : j.val%2 ≠ 1 := fun e => hj _ (coverO j e)
      rw [same _ _ (by dsimp [k]; omega),zero_mul]
  let X (t : ℕ) := B^(2*t) *ᵥ v
  have vanish (t : ℕ) (ht : t < (n+1)/2) : X t k = 0 := hz ⟨t,ht⟩
  have base : X 0 = v := by simp [X]
  have step (t : ℕ) : X (t+1) = B *ᵥ B *ᵥ X t := by
    unfold X
    rw [show 2*(t+1) = 2+2*t by omega,pow_add,sq,← mulVec_mulVec,← mulVec_mulVec]
  have dyn (t : ℕ) (ht : t ≤ r) : X t ∘ E = A^(2*t) *ᵥ (v ∘ E) := by
    induction t with
    | zero => simp [base]
    | succ t ih =>
      rw [step,toE,toO _ (vanish t (by omega)),ih (by omega),
        show 2*(t+1) = 2+2*t by omega,pow_add,sq,← mulVec_mulVec,← mulVec_mulVec]
  have empty : v ∘ E = 0 := by
    by_cases h : d = 0
    · have hA : A = (fun i j : Fin r =>
          if Nat.Prime (2*(i.val+j.val)+3) then (1:ℝ) else 0) := by
        ext i j
        simp [A,h]
      apply h1 r hr
      intro t
      rw [← hA,← dyn t.val t.isLt.le]
      have hE : E ⟨0,by omega⟩ = k := Fin.ext (by dsimp [E,k]; omega)
      rw [Function.comp_apply,hE]
      exact vanish t.val (by omega)
    have hA : A = (fun i j : Fin r =>
        if Nat.Prime (2*(i.val+j.val)+5) then (1:ℝ) else 0) := by
      ext i j
      dsimp [A]
      rw [show 2*(i.val+j.val)+3+2*d = 2*(i.val+j.val)+5 by omega]
    have hi : Function.Injective A.mulVec := by
      apply Matrix.mulVec_injective_of_isUnit
      rw [Matrix.isUnit_iff_isUnit_det,hA,isUnit_iff_ne_zero]
      exact h3 r hr
    apply hi
    rw [mulVec_zero]
    apply h2 r hr
    intro t
    have H := vanish (t.val+1) (by omega)
    rw [step,root,toO _ (vanish t.val (by omega)),dyn t.val t.isLt.le,mulVec_mulVec,
      ← pow_succ'] at H
    rw [← hA,mulVec_mulVec,← pow_succ]
    exact H
  funext j
  by_cases hj : j.val%2 = 1
  · exact hv j hj
  by_cases hjk : j = k
  · rw [hjk,← base]
    exact vanish 0 (by omega)
  obtain ⟨t,rfl⟩ := coverE j (by omega) (.inr hjk)
  exact congrFun empty t

end OMA.R_OeisA69191_conjecture_2_R2_H1_R1
