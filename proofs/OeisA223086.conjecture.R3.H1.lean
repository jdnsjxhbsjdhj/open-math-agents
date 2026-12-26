import OMAReductions.R_OeisA223086_conjecture_R3
import Mathlib

/-! Product estimates for a simple cycle of Conway's permutation. -/
namespace ConwayWindow
open Function Finset OeisA223086

theorem bern (a k : ℕ) (h : k ≤ a+1) :
    (a+1)^k * (a+1-k) ≤ a^k * (a+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (a+1)*(a+1-(k+1)) ≤ (a+1-k)*a := by
      have g : a+1-k = (a+1-(k+1))+1 := by omega
      rw [g]
      nlinarith [show a+1-(k+1) ≤ a by omega]
    rw [pow_succ,pow_succ,mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ step) ?_
    rw [← mul_assoc,mul_right_comm (a^k) a]
    exact Nat.mul_le_mul_right a (ih (by omega))

theorem closePow (x a b : ℕ) (large : 8 ≤ x) (le : a ≤ b+1) (near : 3*x ≤ b+1) :
    a^12*(x-4) ≤ b^12*x := by
  have v := bern b 12 (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b+1)
  have aux : (x-4)*(b+1) ≤ (b+1-12)*x := by
    have e : x=(x-4)+4 := by omega
    have f : b+1=(b+1-12)+12 := by omega
    nlinarith [congrArg (fun z => z*(b+1)) e,congrArg (fun z => z*x) f]
  calc
    _ = a^12*((x-4)*(b+1)) := by ring
    _ ≤ (b+1)^12*((b+1-12)*x) := Nat.mul_le_mul (Nat.pow_le_pow_left le _) aux
    _ = (b+1)^12*(b+1-12)*x := by ring
    _ ≤ b^12*(b+1)*x := Nat.mul_le_mul_right _ v
    _ = _ := by ring

theorem telescope (s : Finset ℕ) (r : ℕ) (ok : ∀ x ∈ s, 8 ≤ x ∧ x%4=r) :
    (∏ x ∈ s, x) ≤ (s.card+1)*∏ x ∈ s, (x-4) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s gt ih =>
    have hx := ok x (mem_insert_self _ _)
    have rest (y : ℕ) (hy : y ∈ s) := ok y (mem_insert_of_mem hy)
    have inj : Set.InjOn (fun y : ℕ => y/4-2) ↑s := by
      intro i hi j hj eq
      have := rest i hi
      have := rest j hj
      change i/4-2 = j/4-2 at eq
      omega
    have count : s.card ≤ x/4-2 := by
      rw [← card_image_of_injOn inj]
      refine le_trans (card_le_card (t := range (x/4-2)) ?_) (card_range _).le
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have := rest y hy
      have := gt y hy
      exact mem_range.mpr (by omega)
    have ratio : x*(s.card+1) ≤ (s.card+1+1)*(x-4) := by
      nlinarith [show x = x-4+4 by omega,show 4*(s.card+2) ≤ x by omega,
        congrArg (fun z => z*(s.card+2)) (show x = x-4+4 by omega)]
    have ne : x ∉ s := fun h => (gt x h).false
    rw [prod_insert ne,prod_insert ne,card_insert_of_notMem ne]
    refine le_trans (Nat.mul_le_mul_left x (ih rest)) ?_
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ ratio

theorem compare (s : Finset ℕ) (r : ℕ) (f g : ℕ → ℕ)
    (big : ∀ x ∈ s, 8 ≤ x)
    (one : ∀ x ∈ s, x%4=r → f x ≤ g x+1 ∧ 3*x ≤ g x+1)
    (rest : ∀ x ∈ s, x%4≠r → f x ≤ g x) :
    (∏ x ∈ s, f x)^12 ≤ (s.card+1)*(∏ x ∈ s, g x)^12 := by
  let T := s.filter (fun x => x%4=r)
  have pay := telescope T r (fun x hx =>
    ⟨big x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  have cost : 0 < ∏ x ∈ T, (x-4) := by
    refine Finset.prod_pos fun x hx => ?_
    have := big x (mem_filter.mp hx).1
    omega
  apply Nat.le_of_mul_le_mul_right _ cost
  calc
    _ ≤ (∏ x ∈ s, g x)^12 * ∏ x ∈ T, x := by
      unfold T
      rw [prod_filter,prod_filter,← prod_pow,← prod_pow,← prod_mul_distrib,
        ← prod_mul_distrib]
      apply prod_le_prod'
      intro x hx
      split
      · rename_i h
        exact closePow _ _ _ (big _ hx) (one _ hx h).1 (one _ hx h).2
      · rename_i h
        simpa using Nat.pow_le_pow_left (rest x hx h) 12
    _ ≤ (∏ x ∈ s, g x)^12 * ((s.card+1)*∏ x ∈ T, (x-4)) :=
        Nat.mul_le_mul_left _ (pay.trans (Nat.mul_le_mul_right _
          (Nat.add_le_add_right (card_filter_le _ _) 1)))
    _ = _ := by ring

def scaled (x : ℕ) := 2^(1+x%2) * step x

theorem formula (x : ℕ) : scaled x =
    if x%4=1 then 3*x+1 else if x%4=3 then 3*x-1 else 3*x := by
  unfold scaled step
  rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;>
    rw [e] <;> split_ifs <;> first | contradiction | omega

theorem cycle (p : ℕ) (x : ℕ → ℕ) (nxt : ∀ i, x (i+1) = step (x i))
    (endpt : x p = x 0) (inj : Set.InjOn x ↑(range p))
    (big : ∀ i, 8 ≤ x i) :
    let b := ∑ i ∈ range p, x i%2
    (2^(p+b))^12 ≤ (p+1)*(3^p)^12 ∧ (3^p)^12 ≤ (p+1)*(2^(p+b))^12 := by
  intro b
  let s := (range p).image x
  have large (y : ℕ) (hy : y ∈ s) : 8 ≤ y := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact big _
  have f := compare s 1 scaled (fun y => 3*y) large
    (by intro y hy r; rw [formula,if_pos r]; omega)
    (by intro y hy r; rw [formula,if_neg r]; split <;> omega)
  have g := compare s 3 (fun y => 3*y) scaled large
    (by intro y hy r; rw [formula]; split_ifs <;> omega)
    (by intro y hy r; rw [formula,if_neg r]; split <;> omega)
  have shift : (∏ i ∈ range p, step (x i)) = ∏ i ∈ range p, x i := by
    have hh := prod_range_succ' x p
    rw [prod_range_succ,endpt] at hh
    simp_rw [← nxt]
    exact Nat.eq_of_mul_eq_mul_right (by have := big 0; omega) hh.symm
  have pos : 0 < (∏ i ∈ range p, x i)^12 :=
    Nat.pow_pos (prod_pos (fun i _ => by have := big i; omega))
  have card : s.card=p := (card_image_of_injOn inj).trans (card_range _)
  have e : (∏ y ∈ s, scaled y) = 2^(p+b) * ∏ i ∈ range p, x i := by
    unfold s scaled
    rw [prod_image inj,prod_mul_distrib,shift,Finset.prod_pow_eq_pow_sum,
      sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  have d : (∏ y ∈ s, 3*y) = 3^p * ∏ i ∈ range p, x i := by
    unfold s
    rw [prod_image inj,prod_mul_distrib,prod_const,card_range]
  rw [card,e,d,mul_pow,mul_pow,← mul_assoc] at f g
  exact ⟨Nat.le_of_mul_le_mul_right f pos,Nat.le_of_mul_le_mul_right g pos⟩

end ConwayWindow

theorem OMA.solution : OMA.R_OeisA223086_conjecture_R3.H1 := by
  exact ConwayWindow.cycle

