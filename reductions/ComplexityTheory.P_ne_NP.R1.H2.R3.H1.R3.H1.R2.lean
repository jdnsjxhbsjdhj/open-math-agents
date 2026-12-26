import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3
import Mathlib.Algebra.Order.BigOperators.Expect

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2
-- Credit: @rara-error

/-
Hard image membership for a marked subset of a four-coloured two-to-one map.
Suppose every exact two-suffix sampler has an efficient selector. First sample
the two colours. Equality with the selected colour orients each fibre. Now
duplicate each point and expose the orientation as part of the new prefix.
Both completions encode the same mark, so a second selector reads it. Querying
both sides decides image membership. No efficient ordering of the fibres is
assumed, and the selector need never return the other colour.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2
open ComplexityTheory Finset
open scoped BigOperators

/-- U and V name the two points over each y, in arbitrary order.
The hard language consists of those y with at least one marked preimage. -/
def H1 : Prop :=
  ∃ (f U V : List Bool → List Bool) (a b t : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime a ∧ IsPolyTime b ∧ IsPolyTime t ∧
    (∀ i x, (f (i :: x)).length = x.length) ∧
    (∀ y, U y ≠ [] ∧ V y ≠ [] ∧ f (U y) = y ∧ f (V y) = y ∧
      [a (U y), b (U y)] ≠ [a (V y), b (V y)]) ∧
    ¬ IsPolyTime (fun y => t (U y) || t (V y))

/-- Attach the two colour bits. -/
def H2 : Prop :=
  ∀ (f : List Bool → List Bool) (a b : List Bool → Bool),
    IsPolyTime f → IsPolyTime a → IsPolyTime b →
    IsPolyTime (fun s : List Bool => if s.isEmpty then [false] else f s ++ [a s,b s])

/-- Use equality with the chosen colour to address a point in the fibre. -/
def H3 : Prop :=
  ∀ (f D : List Bool → List Bool) (a b t : List Bool → Bool),
    IsPolyTime f → IsPolyTime D → IsPolyTime a → IsPolyTime b → IsPolyTime t →
    IsPolyTime (fun s : List Bool =>
      let x := s.tail
      if x.isEmpty then s ++ [false] else
        ((D (f x) == [a x,b x]) :: f x) ++ [s.headD false,t x])

/-- Read the two marks and take their disjunction. -/
def H4 : Prop :=
  ∀ E : List Bool → List Bool, IsPolyTime E →
    IsPolyTime (fun y : List Bool =>
      (E (false :: y)).tail.headD false || (E (true :: y)).tail.headD false)

lemma sampling {G : List Bool → List Bool} (len : ∀ s, (G s).length = s.length + 1)
    (p : List Bool → Bool → Bool × Bool) (inj : ∀ x, Function.Injective (p x))
    (hit : ∀ x b, x ++ [(p x b).1,(p x b).2] ∈ Set.range G) (m : ℕ) (F : List Bool → ℚ) :
    (𝔼 s : Fin (m+1) → Bool, F (G (List.ofFn s))) =
    𝔼 y : Fin m → Bool, (F (List.ofFn y ++ [(p (List.ofFn y) true).1,(p (List.ofFn y) true).2]) +
      F (List.ofFn y ++ [(p (List.ofFn y) false).1,(p (List.ofFn y) false).2])) / 2 := by
  let g := fun q : (Fin m → Bool) × Bool => List.ofFn q.1 ++ [(p (List.ofFn q.1) q.2).1,(p (List.ofFn q.1) q.2).2]
  have sur (q : (Fin m → Bool) × Bool) :
      ∃ s : Fin (m+1) → Bool, G (List.ofFn s) = g q := by
    obtain ⟨s,hs⟩ := hit (List.ofFn q.1) q.2
    have l := len s
    rw [hs] at l
    simp at l
    have e : s.length = m+1 := by omega
    have aux (k : ℕ) (h : s.length = k) : ∃ t : Fin k → Bool, List.ofFn t = s := by
      subst k
      exact ⟨s.get,List.ofFn_get s⟩
    obtain ⟨t,ht⟩ := aux _ e
    exact ⟨t,by rw [ht]; exact hs⟩
  choose f hf using sur
  have fi : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,c⟩ he
    have eq := (hf (x,b)).symm.trans ((congrArg (fun s => G (List.ofFn s)) he).trans (hf (y,c)))
    simp only [g] at eq
    have xy := congrArg (List.take m) eq
    simp only [List.take_left' List.length_ofFn] at xy
    have e : x = y := List.ofFn_injective xy
    subst y
    have h := List.append_cancel_left eq
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext rfl (inj _ (Prod.ext h.1 h.2))
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fi,by simp [pow_succ]⟩
  trans 𝔼 q, F (g q)
  · symm
    exact Fintype.expect_equiv (Equiv.ofBijective f bij) _ _ (fun q => congrArg F (hf q).symm)
  rw [← univ_product_univ, expect_product]
  apply expect_congr rfl
  intro x _
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp [g]

lemma selectSuffix (no : ¬ OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3.H1)
    {G : List Bool → List Bool} (hg : IsPolyTime G)
    (len : ∀ s, (G s).length = s.length + 1)
    (u v : List Bool → Bool × Bool) (diff : ∀ y, u y ≠ v y)
    (hu : ∀ y, y ++ [(u y).1,(u y).2] ∈ Set.range G)
    (hv : ∀ y, y ++ [(v y).1,(v y).2] ∈ Set.range G) :
    ∃ D : List Bool → List Bool, IsPolyTime D ∧
      ∀ y, D y = [(u y).1,(u y).2] ∨ D y = [(v y).1,(v y).2] := by
  let p := fun y (i : Bool) => if i then u y else v y
  have inj (y) : Function.Injective (p y) := by
    intro i j
    cases i <;> cases j <;> simp [p, diff y, (diff y).symm]
  have hit (y) (i : Bool) : y ++ [(p y i).1,(p y i).2] ∈ Set.range G := by
    cases i
    · exact hv y
    · exact hu y
  by_contra! bad
  exact no ⟨G,u,v,hg,len,diff,sampling len p inj hit,bad⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3.H1 := by
  rintro ⟨f,U,V,a,b,t,hf,ha,hb,ht,width,pair,hard⟩ paint duplicate readMarks
  by_contra no
  let G := fun s : List Bool => if s.isEmpty then [false] else f s ++ [a s,b s]
  have len (s) : (G s).length = s.length + 1 := by cases s <;> simp [G,width]
  have reach (x y) (h : x ≠ []) (e : f x = y) : y ++ [a x,b x] ∈ Set.range G := by
    refine ⟨x,?_⟩
    simp [G,h,e]
  have diff (y) : (a (U y),b (U y)) ≠ (a (V y),b (V y)) := by
    intro e
    exact (pair y).2.2.2.2 (congrArg (fun p : Bool × Bool => [p.1,p.2]) e)
  obtain ⟨D,hd,sel⟩ := selectSuffix no (paint f a b hf ha hb) len
    (fun y => (a (U y),b (U y))) (fun y => (a (V y),b (V y))) diff
    (fun y => reach _ _ (pair y).1 (pair y).2.2.1)
    (fun y => reach _ _ (pair y).2.1 (pair y).2.2.2.1)
  let G' := fun s : List Bool =>
    let x := s.tail
    if x.isEmpty then s ++ [false] else
      ((D (f x) == [a x,b x]) :: f x) ++ [s.headD false,t x]
  have len' (s) : (G' s).length = s.length + 1 := by
    rcases s with _ | ⟨i, _ | ⟨j,x⟩⟩ <;> simp [G',width]
  have reach' (x y) (h : x ≠ []) (e : f x = y) (i : Bool) :
      ((D y == [a x,b x]) :: y) ++ [i,t x] ∈ Set.range G' := by
    refine ⟨i :: x,?_⟩
    simp [G',h,e]
  have sides (y) : ∃ k : Bool → Bool,
      (∀ j i : Bool, (j :: y) ++ [i,k j] ∈ Set.range G') ∧
      (k false || k true) = (t (U y) || t (V y)) := by
    obtain ⟨hu,hv,eu,ev,ne⟩ := pair y
    have l := reach' _ _ hu eu
    have r := reach' _ _ hv ev
    rcases sel y with h | h
    · simp only [h,beq_self_eq_true,beq_eq_false_iff_ne.mpr ne] at l r
      refine ⟨fun j => if j then t (U y) else t (V y),?_,Bool.or_comm _ _⟩
      intro j i
      cases j
      · exact r i
      · exact l i
    · simp only [h,beq_self_eq_true,beq_eq_false_iff_ne.mpr ne.symm] at l r
      refine ⟨fun j => if j then t (V y) else t (U y),?_,rfl⟩
      intro j i
      cases j
      · exact l i
      · exact r i
  choose k hit eq using sides
  let mark : List Bool → Bool := fun z => k z.tail (z.headD false) && !z.isEmpty
  have cover (z : List Bool) (i : Bool) : z ++ [i,mark z] ∈ Set.range G' := by
    cases z with
    | nil => exact ⟨[i],by simp [G',mark]⟩
    | cons j y => simpa [mark] using hit y j i
  obtain ⟨E,he,ok⟩ := selectSuffix no (duplicate f D a b t hf hd ha hb ht) len'
    (fun z => (false,mark z)) (fun z => (true,mark z)) (by simp)
    (fun z => cover z false) (fun z => cover z true)
  have field (z) : (E z).tail.headD false = mark z := by
    rcases ok z with h | h <;> rw [h] <;> rfl
  apply hard
  convert readMarks E he using 1
  funext y
  rw [field,field]
  simpa [mark] using (eq y).symm

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2
