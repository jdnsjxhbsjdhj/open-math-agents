import OMAReductions.R_mo_74932_R1

-- Reduction mo-74932.R1.H2.R1 of step mo-74932.R1.H2
-- Credit: @marksbuild

/-!
# Two counting problems for a weighted sum of eight fourth powers

Write A for the values of the first two blocks. To represent 25m+r,
one needs u+v=m with u in A and 25v+r in A. A half-density estimate
for the ordinary prefix and a strict half-density estimate in each of
twenty progressions suffice. Both count distinct values.

Below m=75 the indices v=0,25,50 cover the whole interval via explicit
eight-variable witnesses and 0 ≤ u < 25. Thus small_range is unconditional.
The parent reduction's rotation deals with multiples of five.
The resulting universal theorem needs no prior rational representation.

Source for rotation: https://github.com/lefttosolve2/open-math-agents/blob/cb5f3760eaf1349bb63179bec87c5005ee63ccef/reductions/mo-74932.R1.lean#L187-L190
-/

namespace OMA.R_mo_74932_R1_H2_R1

open Finset

def H1 : Prop :=
  let A (s : ℕ) := ∃ w x : Fin 4 → ℤ, (s : ℤ) = (∑ i, w i ^ 4) + 5 * ∑ i, x i ^ 4
  ∀ m : ℕ, 75 ≤ m → ∃ U : Finset ℕ,
    U ⊆ range (m+1) ∧ m+1 ≤ 2*U.card ∧ ∀ u ∈ U, A u

def H2 : Prop :=
  let A (s : ℕ) := ∃ w x : Fin 4 → ℤ, (s : ℤ) = (∑ i, w i ^ 4) + 5 * ∑ i, x i ^ 4
  ∀ m : ℕ, 75 ≤ m → ∀ r : ℕ, r < 25 → ¬ 5 ∣ r → ∃ V : Finset ℕ,
    V ⊆ range (m+1) ∧ m+1 < 2*V.card ∧ ∀ v ∈ V, A (25*v+r)

lemma meet (m : ℕ) (U V : Finset ℕ) (hU : U ⊆ range (m+1)) (hV : V ⊆ range (m+1))
    (size : m+1 < U.card + V.card) : ∃ u ∈ U, ∃ v ∈ V, u+v=m := by
  let W := U.image (fun u => m-u)
  have sizeW : W.card = U.card := by
    refine card_image_of_injOn ?_
    intro x hx y hy hxy
    have := mem_range.mp (hU hx)
    have := mem_range.mp (hU hy)
    change m-x=m-y at hxy
    omega
  have inside : W ∪ V ⊆ range (m+1) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (by omega)
    · exact hV hx
  have bound := card_le_card inside
  rw [card_range] at bound
  have balance := card_union_add_card_inter W V
  have pos : 0 < (W ∩ V).card := by omega
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨hw,hv⟩ := mem_inter.mp hv
  obtain ⟨u,hu,huv⟩ := mem_image.mp hw
  exact ⟨u, hu, v, hv, by have := mem_range.mp (hU hu); omega⟩

lemma table (s a b c d e f g h : ℕ)
    (hs : s = a^4+b^4+c^4+d^4+5*(e^4+f^4+g^4+h^4)) :
    ∃ w x : Fin 4 → ℤ, (s : ℤ) = (∑ i, w i ^ 4) + 5 * ∑ i, x i ^ 4 := by
  refine ⟨![a,b,c,d], ![e,f,g,h], ?_⟩
  rw [hs]
  simp [Fin.sum_univ_four]

lemma digits (r : ℕ) (hr : r < 25) :
    ∃ w x : Fin 4 → ℤ, ((r : ℕ) : ℤ) = (∑ i, w i ^ 4) + 5 * ∑ i, x i ^ 4 := by
  interval_cases r
  · exact table _ 0 0 0 0 0 0 0 0 rfl
  · exact table _ 0 0 0 1 0 0 0 0 rfl
  · exact table _ 0 0 1 1 0 0 0 0 rfl
  · exact table _ 0 1 1 1 0 0 0 0 rfl
  · exact table _ 1 1 1 1 0 0 0 0 rfl
  · exact table _ 0 0 0 0 0 0 0 1 rfl
  · exact table _ 0 0 0 1 0 0 0 1 rfl
  · exact table _ 0 0 1 1 0 0 0 1 rfl
  · exact table _ 0 1 1 1 0 0 0 1 rfl
  · exact table _ 1 1 1 1 0 0 0 1 rfl
  · exact table _ 0 0 0 0 0 0 1 1 rfl
  · exact table _ 0 0 0 1 0 0 1 1 rfl
  · exact table _ 0 0 1 1 0 0 1 1 rfl
  · exact table _ 0 1 1 1 0 0 1 1 rfl
  · exact table _ 1 1 1 1 0 0 1 1 rfl
  · exact table _ 0 0 0 0 0 1 1 1 rfl
  · exact table _ 0 0 0 2 0 0 0 0 rfl
  · exact table _ 0 0 1 2 0 0 0 0 rfl
  · exact table _ 0 1 1 2 0 0 0 0 rfl
  · exact table _ 1 1 1 2 0 0 0 0 rfl
  · exact table _ 0 0 0 0 1 1 1 1 rfl
  · exact table _ 0 0 0 2 0 0 0 1 rfl
  · exact table _ 0 0 1 2 0 0 0 1 rfl
  · exact table _ 0 1 1 2 0 0 0 1 rfl
  · exact table _ 1 1 1 2 0 0 0 1 rfl

lemma middle (r : ℕ) (hr : r < 25) (hd : ¬ 5 ∣ r) :
    ∃ w x : Fin 4 → ℤ, ((25*25+r : ℕ) : ℤ) = (∑ i, w i ^ 4) + 5 * ∑ i, x i ^ 4 := by
  interval_cases r
  · exact (hd (by decide)).elim
  · exact table _ 0 0 1 5 0 0 0 0 rfl
  · exact table _ 0 1 1 5 0 0 0 0 rfl
  · exact table _ 1 1 1 5 0 0 0 0 rfl
  · exact table _ 2 3 4 4 1 1 1 1 rfl
  · exact (hd (by decide)).elim
  · exact table _ 0 0 1 5 0 0 0 1 rfl
  · exact table _ 0 1 1 5 0 0 0 1 rfl
  · exact table _ 1 1 1 5 0 0 0 1 rfl
  · exact table _ 2 2 4 4 0 1 1 2 rfl
  · exact (hd (by decide)).elim
  · exact table _ 0 0 1 5 0 0 1 1 rfl
  · exact table _ 0 1 1 5 0 0 1 1 rfl
  · exact table _ 1 1 1 5 0 0 1 1 rfl
  · exact table _ 2 2 4 4 1 1 1 2 rfl
  · exact (hd (by decide)).elim
  · exact table _ 0 0 2 5 0 0 0 0 rfl
  · exact table _ 0 1 2 5 0 0 0 0 rfl
  · exact table _ 1 1 2 5 0 0 0 0 rfl
  · exact table _ 3 3 3 3 2 2 2 2 rfl
  · exact (hd (by decide)).elim
  · exact table _ 0 0 2 5 0 0 0 1 rfl
  · exact table _ 0 1 2 5 0 0 0 1 rfl
  · exact table _ 1 1 2 5 0 0 0 1 rfl
  · exact table _ 1 3 3 3 0 0 0 3 rfl

lemma upper (r : ℕ) (hr : r < 25) (hd : ¬ 5 ∣ r) :
    ∃ w x : Fin 4 → ℤ, ((25*50+r : ℕ) : ℤ) = (∑ i, w i ^ 4) + 5 * ∑ i, x i ^ 4 := by
  interval_cases r
  · exact (hd (by decide)).elim
  · exact table _ 0 1 5 5 0 0 0 0 rfl
  · exact table _ 1 1 5 5 0 0 0 0 rfl
  · exact table _ 0 4 4 4 0 0 2 3 rfl
  · exact table _ 3 4 4 4 0 0 0 3 rfl
  · exact (hd (by decide)).elim
  · exact table _ 0 1 5 5 0 0 0 1 rfl
  · exact table _ 1 1 5 5 0 0 0 1 rfl
  · exact table _ 0 4 4 4 0 1 2 3 rfl
  · exact table _ 3 4 4 4 0 0 1 3 rfl
  · exact (hd (by decide)).elim
  · exact table _ 0 1 5 5 0 0 1 1 rfl
  · exact table _ 1 1 5 5 0 0 1 1 rfl
  · exact table _ 0 4 4 4 1 1 2 3 rfl
  · exact table _ 4 4 4 4 0 2 2 2 rfl
  · exact (hd (by decide)).elim
  · exact table _ 0 2 5 5 0 0 0 0 rfl
  · exact table _ 1 2 5 5 0 0 0 0 rfl
  · exact table _ 0 2 2 2 1 3 3 3 rfl
  · exact table _ 4 4 4 4 1 2 2 2 rfl
  · exact (hd (by decide)).elim
  · exact table _ 0 2 5 5 0 0 0 1 rfl
  · exact table _ 1 2 5 5 0 0 0 1 rfl
  · exact table _ 3 3 3 5 0 0 0 3 rfl
  · exact table _ 2 4 4 4 0 1 2 3 rfl

/-- Pair a progression value with a complementary ordinary value. -/
lemma glue (m r u v : ℕ) (huv : u+v=m)
    (hu : ∃ w x : Fin 4 → ℤ, (u : ℤ) = (∑ i, w i ^ 4) + 5 * ∑ i, x i ^ 4)
    (hv : ∃ w x : Fin 4 → ℤ, ((25*v+r : ℕ) : ℤ) = (∑ i, w i ^ 4) + 5 * ∑ i, x i ^ 4) :
    ∃ w x y z : Fin 4 → ℤ, ((25*m+r : ℕ) : ℤ) =
      (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4) + 125*(∑ i, z i ^ 4) := by
  obtain ⟨y,z,hy⟩ := hu
  obtain ⟨w,x,hw⟩ := hv
  refine ⟨w,x,y,z,?_⟩
  subst m
  push_cast at hw ⊢
  linarith only [hy,hw]

lemma initial (m r : ℕ) (hm : m < 75) (hr : r < 25) (hd : ¬ 5 ∣ r) :
    ∃ w x y z : Fin 4 → ℤ, ((25*m+r : ℕ) : ℤ) =
      (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4) + 125*(∑ i, z i ^ 4) := by
  by_cases lo : m < 25
  · exact glue m r m 0 rfl (digits m lo) (by simpa using digits r hr)
  by_cases mid : m < 50
  · exact glue m r (m-25) 25 (by omega) (digits _ (by omega)) (middle r hr hd)
  exact glue m r (m-50) 50 (by omega) (digits _ (by omega)) (upper r hr hd)

lemma density (h₁ : H1) (h₂ : H2) (m r : ℕ)
    (hm : 75 ≤ m) (hr : r < 25) (hd : ¬ 5 ∣ r) :
    ∃ w x y z : Fin 4 → ℤ, ((25*m+r : ℕ) : ℤ) =
      (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4) + 125*(∑ i, z i ^ 4) := by
  obtain ⟨U,hu,huc,ru⟩ := h₁ m hm
  obtain ⟨V,hv,hvc,rv⟩ := h₂ m hm r hr hd
  obtain ⟨u,hu,v,hv,heq⟩ := meet m U V hu hv (by omega)
  exact glue m r u v heq (ru u hu) (rv v hv)

/-- The rotation of the parent reduction, iterated down to a unit. -/
lemma descend (n : ℕ) (hn : 0 < n)
    (unit : ∀ m r : ℕ, 25*m+r ≤ n → r < 25 → ¬ 5 ∣ r →
      ∃ w x y z : Fin 4 → ℤ, ((25*m+r : ℕ) : ℤ) =
        (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4) + 125*(∑ i, z i ^ 4)) :
    ∃ w x y z : Fin 4 → ℤ, (n : ℤ) =
      (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4) + 125*(∑ i, z i ^ 4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 5 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      obtain ⟨w,x,y,z,hk⟩ := ih k (by omega) (by omega)
        (fun m r hle => unit m r (by omega))
      refine ⟨fun i => 5*z i,w,x,y,?_⟩
      push_cast
      rw [hk]
      simp only [mul_pow, ← Finset.mul_sum]
      ring
    · have h := unit (n/25) (n%25) (by omega) (by omega) (by omega)
      rwa [Nat.div_add_mod] at h

theorem small_range (n : ℕ) (hn : 0 < n) (hlt : n < 1875) :
    ∃ w x y z : Fin 4 → ℤ, (n : ℤ) =
      (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4) + 125*(∑ i, z i ^ 4) := by
  exact descend n hn fun m r hle => initial m r (by omega)

theorem universal (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) :
    ∃ w x y z : Fin 4 → ℤ, (n : ℤ) =
      (∑ i, w i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4) + 125*(∑ i, z i ^ 4) := by
  refine descend n hn ?_
  intro m r _ hr hd
  rcases lt_or_ge m 75 with hm|hm
  · exact initial m r hm hr hd
  · exact density h₁ h₂ m r hm hr hd

theorem main : H1 → H2 → OMA.R_mo_74932_R1.H2 := by
  intro h₁ h₂
  exact ⟨1, fun n _ hn _ => universal h₁ h₂ n hn⟩

end OMA.R_mo_74932_R1_H2_R1
