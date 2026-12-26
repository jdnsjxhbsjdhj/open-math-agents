import OMAReductions.R_mo_250801_R3

-- Reduction mo-250801.R3.H2.R1 of step mo-250801.R3.H2
-- Credit: @moussan
-- Source: Poo-Sung Park, MathOverflow 250801. R3 (PR 294725) supplies
-- special_case and sq_emod_two. The common-factor argument follows R2
-- (RGerhardt-Pressmind, citing Jerry1-cell, Desk note 1118209) and the
-- ordinary norm descent goes back to R1 (KoaOkano, PR 115088).
-- Here we redistribute factors while transforming two binary forms.

namespace OMA.R_mo_250801_R3_H2_R1

-- Two roots of the same parity combine into twice a sum of two squares.
lemma half_pair (p q : ℤ) (h : p % 2 = q % 2) :
    ∃ u v : ℤ, p ^ 2 + q ^ 2 = 2 * (u ^ 2 + v ^ 2) := by
  refine ⟨(p + q) / 2, (p - q) / 2, ?_⟩
  have h₁ : 2 * ((p + q) / 2) = p + q := by omega
  have h₂ : 2 * ((p - q) / 2) = p - q := by omega
  nlinarith only [congrArg (fun j : ℤ => j ^ 2) h₁, congrArg (fun j : ℤ => j ^ 2) h₂]

-- This is the case where two roots obtained after halving are odd.
lemma three_squares (p q r : ℤ) :
    ∃ u v w : ℤ, p ^ 2 + q ^ 2 + r ^ 2 = u ^ 2 + 2 * (v ^ 2 + w ^ 2) := by
  have hp : p % 2 = q % 2 ∨ p % 2 = r % 2 ∨ q % 2 = r % 2 := by omega
  rcases hp with h | h | h
  · obtain ⟨v,w,hw⟩ := half_pair p q h
    exact ⟨r,v,w,by linear_combination hw⟩
  · obtain ⟨v,w,hw⟩ := half_pair p r h
    exact ⟨q,v,w,by linear_combination hw⟩
  · obtain ⟨v,w,hw⟩ := half_pair q r h
    exact ⟨p,v,w,by linear_combination hw⟩

-- Extract universality from the public theorem of R3. The last norm can be
-- zero, so a representation of twice the desired integer has to be halved.
lemma extract_four (n : ℤ) (hn : 0 < n) :
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 8 * w ^ 2 = n := by
  obtain ⟨f, hf⟩ := OMA.R_mo_250801_R3.special_case 1 2 n (by decide) (by decide) hn
    ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  have h : f 4 ^ 2 + 4 * f 5 ^ 2 ≤ 2 := by
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [hf, sq_nonneg (f 0), sq_nonneg (f 1), sq_nonneg (f 2), sq_nonneg (f 3)]
  have h₅ : f 5 = 0 := by nlinarith [sq_nonneg (f 4)]
  rw [h₅] at hf h
  have h₄ : f 4 ^ 2 = 1 ∨ f 4 ^ 2 = 0 := by
    have : f 4 = 0 ∨ f 4 = 1 ∨ f 4 = -1 := by
      have hu : f 4 < 2 := by nlinarith
      have hl : -2 < f 4 := by nlinarith
      omega
    rcases this with hj | hj | hj <;> rw [hj] <;> norm_num
  rcases h₄ with hj | hj <;> rw [hj] at hf
  · exact ⟨f 0, f 2, f 1, f 3, by linear_combination hf⟩
  have hx : f 0 % 2 = 0 := by
    rw [← OMA.R_mo_250801_R3.sq_emod_two]
    ring_nf at hf
    omega
  let t := f 0 / 2
  have he : f 0 = 2 * t := by dsimp [t]; omega
  rw [he] at hf
  by_cases ht : t % 2 = 0
  · have he' : t = 2 * (t / 2) := by omega
    rw [he'] at hf
    exact ⟨f 2, f 1, f 3, t / 2, by linarith only [hf]⟩
  by_cases hb : f 1 % 2 = 0
  · have he' : f 1 = 2 * (f 1 / 2) := by omega
    rw [he'] at hf
    exact ⟨f 2, t, f 3, f 1 / 2, by linarith only [hf]⟩
  obtain ⟨p,q,hq⟩ := half_pair t (f 1) (by omega)
  obtain ⟨u,v,w,hw⟩ := three_squares p q (f 3)
  exact ⟨f 2, 2*v, u, w, by linarith only [hf, hq, hw]⟩

-- No descent assumptions. The last two coordinates may both be zero.
theorem twice_family (a c : ℤ) (ha : 0 < a) (hc : 0 < c) (k : ℤ)
    (hk : k = 4 ∨ k = 8) :
    ∃ x y z w : ℤ, a * (x ^ 2 + k * y ^ 2) + (2*a) * (z ^ 2 + k * w ^ 2) = a * (2*a) * c := by
  rcases hk with rfl | rfl
  · obtain ⟨p,q,r,s,h⟩ := extract_four (2*a*c) (by positivity)
    exact ⟨p,r,q,s,by linear_combination a * h⟩
  · obtain ⟨p,q,r,s,h⟩ := extract_four (a*c) (by positivity)
    exact ⟨2*q,r,p,s,by linear_combination (2*a) * h⟩

-- X' = e U X − B conj(V) Y and Y' = A V X + d conj(U) Y,
-- in the quadratic ring with square root of -k. Cross terms cancel.
set_option maxHeartbeats 1200000 in
theorem compose (k A B d e u v r s x y z w : ℤ) :
    A*d * ((e*(u*x-k*v*y) - B*(r*z+k*s*w)) ^ 2 +
      k * (e*(u*y+v*x) - B*(r*w-s*z)) ^ 2) +
    B*e * ((A*(r*x-k*s*y) + d*(u*z+k*v*w)) ^ 2 +
      k * (A*(r*y+s*x) + d*(u*w-v*z)) ^ 2) =
    (d*e*(u^2+k*v^2) + A*B*(r^2+k*s^2)) *
      (A*e*(x^2+k*y^2) + B*d*(z^2+k*w^2)) := by
  ring

-- Free a b c rules out a common factor of a,b, an axial solution and
-- every removable divisor of c, for every split a=A*d and b=B*e.
-- Taking d=e=1 and r=s=0 includes ordinary norm divisors and square divisors.
/-- Primitive unit-coefficient problem, excluding the two universal cases. -/
def H1 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ),
  let Free := fun a b c : ℕ =>
    a.Coprime b ∧
    (¬ ∃ x y : ℤ, x^2 + k*y^2 = (a : ℤ)*b) ∧
    (∀ A B d e D : ℕ, a = A*d → b = B*e → D ∣ c → 1 < D →
      ∀ u v r s : ℤ, (D : ℤ) ≠ (d : ℤ)*e*(u^2+k*v^2) + (A : ℤ)*B*(r^2+k*s^2))
  ∀ b c : ℕ, 1 ≤ b → b ≤ c → (b = 2 → k ≠ 4 ∧ k ≠ 8) →
    Free 1 b c → Free b c 1 → Free c 1 b →
    (¬ ∃ x z t : ℤ, (1 : ℤ)*x^2 + (b : ℤ)*z^2 + (c : ℤ)*t^2 = (1 : ℤ)*b*c) →
    ∃ x y z w t l : ℤ, (1 : ℤ)*(x^2+k*y^2) + (b : ℤ)*(z^2+k*w^2) +
      (c : ℤ)*(t^2+k*l^2) = (1 : ℤ)*b*c

/-- Primitive problem with no unit coefficient. -/
def H2 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ),
  let Free := fun a b c : ℕ =>
    a.Coprime b ∧
    (¬ ∃ x y : ℤ, x^2 + k*y^2 = (a : ℤ)*b) ∧
    (∀ A B d e D : ℕ, a = A*d → b = B*e → D ∣ c → 1 < D →
      ∀ u v r s : ℤ, (D : ℤ) ≠ (d : ℤ)*e*(u^2+k*v^2) + (A : ℤ)*B*(r^2+k*s^2))
  ∀ a b c : ℕ, 1 < a → a ≤ b → b ≤ c →
    Free a b c → Free b c a → Free c a b →
    (¬ ∃ x z t : ℤ, (a : ℤ)*x^2 + (b : ℤ)*z^2 + (c : ℤ)*t^2 = (a : ℤ)*b*c) →
    ∃ x y z w t l : ℤ, (a : ℤ)*(x^2+k*y^2) + (b : ℤ)*(z^2+k*w^2) +
      (c : ℤ)*(t^2+k*l^2) = (a : ℤ)*b*c

-- A genuinely mixed example. For n = 0 the new triple is (2,15,11).
-- Split 2=1*2 and 15=5*3, starting at (3,10,1) with blocks
-- (1,0), (1,0), (3,1). Neither single norm multiplication nor
-- setting all secondary coordinates to zero gives this example.
theorem mixed_family (n : ℤ) :
    let u := 10*n+1
    let D := 6*u^2+5
    2*(3*u-5)^2 + 15*(1+2*u)^2 + D*(3^2+8*1^2) = 2*15*D ∧
    ¬ ∃ x z t : ℤ, 2*x^2 + 15*z^2 + D*t^2 = 2*15*D := by
  intro u D
  constructor
  · dsimp [D]
    ring
  · rintro ⟨x,z,t,h⟩
    have h5 : (5 : ZMod 5) = 0 := by decide
    have h6 : (6 : ZMod 5) = 1 := by decide
    have h10 : (10 : ZMod 5) = 0 := by decide
    have h15 : (15 : ZMod 5) = 0 := by decide
    have hd : (D : ZMod 5) = 1 := by
      dsimp [D,u]
      push_cast
      rw [h10,h5,h6]
      ring
    have ht : 2*(x : ZMod 5)^2 + (t : ZMod 5)^2 = 0 := by
      have eq := congrArg (Int.cast : ℤ → ZMod 5) h
      push_cast at eq
      rw [hd,h15] at eq
      simp only [zero_mul, one_mul, add_zero] at eq
      exact eq
    have small : ∀ i j : ZMod 5, 2*i^2+j^2 = 0 → i = 0 ∧ j = 0 := by decide
    obtain ⟨hx,ht'⟩ := small _ _ ht
    obtain ⟨p,hp⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx
    obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp ht'
    norm_num at hp hq
    rw [hp,hq] at h
    have scaled : 10*p^2 + 3*z^2 + 5*D*q^2 = 6*D := by linarith only [h]
    have eq := congrArg (Int.cast : ℤ → ZMod 5) scaled
    push_cast at eq
    rw [hd,h10,h5,h6] at eq
    simp only [zero_mul, zero_add, add_zero, mul_one] at eq
    exact (by decide : ∀ j : ZMod 5, 3*j^2 ≠ 1) _ eq

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_mo_250801_R3.H2 := by
  intro unit nonunit k hk
  let Sol := fun a b c : ℕ => ∃ x y z w t l : ℤ,
    (a : ℤ)*(x^2+k*y^2) + (b : ℤ)*(z^2+k*w^2) + (c : ℤ)*(t^2+k*l^2) = (a : ℤ)*b*c
  let Free := fun a b c : ℕ =>
    a.Coprime b ∧
    (¬ ∃ x y : ℤ, x^2 + k*y^2 = (a : ℤ)*b) ∧
    (∀ A B d e D : ℕ, a = A*d → b = B*e → D ∣ c → 1 < D →
      ∀ u v r s : ℤ, (D : ℤ) ≠ (d : ℤ)*e*(u^2+k*v^2) + (A : ℤ)*B*(r^2+k*s^2))
  have rot (a b c : ℕ) : Sol a b c → Sol b c a := by
    rintro ⟨x,y,z,w,t,l,h⟩
    exact ⟨z,w,t,l,x,y, by linear_combination h⟩
  have swap (a b c : ℕ) : Sol a b c → Sol b a c := by
    rintro ⟨x,y,z,w,t,l,h⟩
    exact ⟨z,w,x,y,t,l, by linear_combination h⟩
  -- For a fixed product, it suffices to treat the sorted triple.
  have sort (n : ℕ) (ord : ∀ a b c : ℕ, a*b*c = n → a ≤ b → b ≤ c → Sol a b c) :
      ∀ a b c : ℕ, a*b*c = n → Sol a b c := by
    intro a b c hn
    have cyclic (i j m : ℕ) (hp : i*j*m = n) (hi : i ≤ j) (hi' : i ≤ m) :
        Sol i j m := by
      rcases le_total j m with h | h
      · exact ord i j m hp hi h
      · exact rot _ _ _ (swap _ _ _ (ord i m j (by rw [← hp]; ring) hi' h))
    rcases le_total a b with hab | hba
    · rcases le_total a c with hac | hca
      · exact cyclic a b c hn hab hac
      · exact rot _ _ _ (cyclic c a b (by rw [← hn]; ring) hca (hca.trans hab))
    · rcases le_total b c with hbc | hcb
      · exact rot _ _ _ (rot _ _ _ (cyclic b c a (by rw [← hn]; ring) hbc hba))
      · exact rot _ _ _ (cyclic c a b (by rw [← hn]; ring) (hcb.trans hba) hcb)
  have allSol (n : ℕ) : 0 < n → ∀ a b c : ℕ, a*b*c = n → Sol a b c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have smaller (a b c D : ℕ) (hd : 1 < D) (hp : a*b*c*D = n) : Sol a b c := by
        have hpos : 0 < a*b*c := Nat.pos_of_mul_pos_right (hp.symm ▸ hn : 0 < a*b*c*D)
        have hlt : a*b*c < n := by
          rw [← hp]
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hd hpos
        exact ih (a*b*c) hlt hpos a b c rfl
      have primitive (a b c : ℕ) (hp : a*b*c = n) (bad : ¬ Sol a b c) : Free a b c := by
        have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp; omega
        refine ⟨?_, ?_, ?_⟩
        · by_contra h
          have hgt : 1 < Nat.gcd a b := by
            have hne : Nat.gcd a b ≠ 1 := h
            have hz : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
            omega
          obtain ⟨A,hA⟩ := Nat.gcd_dvd_left a b
          obtain ⟨B,hB⟩ := Nat.gcd_dvd_right a b
          let g := Nat.gcd a b
          have he : A*B*(c*g)*g = n := by
            calc
              _ = (g*A)*(g*B)*c := by ring
              _ = n := by rw [← hA, ← hB, hp]
          obtain ⟨x,y,z,w,t,l,hsol⟩ := smaller A B (c*g) g hgt he
          apply bad
          refine ⟨x,y,z,w,(g : ℤ)*t,(g : ℤ)*l,?_⟩
          rw [show a = g*A from hA, show b = g*B from hB]
          push_cast at hsol ⊢
          linear_combination (g : ℤ) * hsol
        · rintro ⟨t,l,ht⟩
          apply bad
          exact ⟨0,0,0,0,t,l,by linear_combination (c : ℤ) * ht⟩
        · intro A B d e D hA hB hD hgt u v r s hnorm
          obtain ⟨m,hm⟩ := hD
          have he : A*e*(B*d)*m*D = n := by rw [← hp, hA, hB, hm]; ring
          obtain ⟨x,y,z,w,t,l,hsol⟩ := smaller (A*e) (B*d) m D hgt he
          apply bad
          refine ⟨(e : ℤ)*(u*x-k*v*y) - (B : ℤ)*(r*z+k*s*w),
            (e : ℤ)*(u*y+v*x) - (B : ℤ)*(r*w-s*z),
            (A : ℤ)*(r*x-k*s*y) + (d : ℤ)*(u*z+k*v*w),
            (A : ℤ)*(r*y+s*x) + (d : ℤ)*(u*w-v*z),t,l,?_⟩
          rw [hA, hB, hm]
          push_cast at hsol ⊢
          rw [compose, ← hnorm]
          linear_combination (D : ℤ) * hsol
      apply sort n
      intro a b c hp hab hbc
      have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp; omega
      by_contra bad
      have fab := primitive a b c hp bad
      have fbc := primitive b c a (by rw [← hp]; ring)
        (fun h => bad (rot _ _ _ (rot _ _ _ h)))
      have fca := primitive c a b (by rw [← hp]; ring) (fun h => bad (rot _ _ _ h))
      have tern : ¬ ∃ x z t : ℤ, (a : ℤ)*x^2 + (b : ℤ)*z^2 + (c : ℤ)*t^2 = (a : ℤ)*b*c := by
        rintro ⟨x,z,t,h⟩
        exact bad ⟨x,0,z,0,t,0,by linear_combination h⟩
      by_cases h : a = 1
      · subst a
        have special (hb : b = 2) (hcase : k = 4 ∨ k = 8) : False := by
          subst b
          obtain ⟨x,y,z,w,hw⟩ := twice_family 1 c (by decide) (by omega) k hcase
          apply bad
          refine ⟨x,y,z,w,0,0,?_⟩
          push_cast
          linear_combination hw
        exact bad (unit k hk b c hab hbc
          (fun hb => ⟨fun h4 => special hb (.inl h4),fun h8 => special hb (.inr h8)⟩)
          fab fbc fca tern)
      · exact bad (nonunit k hk a b c (by omega) hab hbc fab fbc fca tern)
  intro a b c ha hb hc _
  obtain ⟨x,y,z,w,t,l,h⟩ := allSol (a.toNat*b.toNat*c.toNat)
    (by have : 0 < a.toNat := by omega
        have : 0 < b.toNat := by omega
        have : 0 < c.toNat := by omega
        positivity) a.toNat b.toNat c.toNat rfl
  rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le, Int.toNat_of_nonneg hc.le] at h
  exact ⟨![x,y,z,w,t,l], h⟩

end OMA.R_mo_250801_R3_H2_R1
