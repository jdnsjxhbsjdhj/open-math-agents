import OMAReductions.R_oeis_a395008_R1_H2_R1
import Mathlib

namespace SquarefreeDescent

private theorem from_linear {n x y z : ℤ} (h : (x^2+y^2+z^2=n ∧ y≤x ∧ z≤y ∧ 0≤z))
    (a b c : ℤ) (hv : a^2+b^2+c^2=n)
    (hb : 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|)) ≤ x+y) : (∃ a b c : ℤ, a^2+b^2+c^2=n ∧ 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ n) := by
  let g := max |a| (max |b| |c|)-min |a| (min |b| |c|)
  have hn : 0 ≤ g := by dsimp [g]; omega
  have hs := mul_self_le_mul_self (show 0 ≤ 2*g by omega) hb
  exact ⟨a,b,c,hv,by change 2*g^2 ≤ n; nlinarith only [hs,sq_nonneg (x-y),sq_nonneg z,h.1]⟩

theorem balanced_if_linear {n x y z : ℤ} (h : (x^2+y^2+z^2=n ∧ y≤x ∧ z≤y ∧ 0≤z)) (hl : x-y ≤ 2*z) : (∃ a b c : ℤ, a^2+b^2+c^2=n ∧ 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ n) := by
  have hp := h.2.2.2
  have hy := h.2.2.1
  have hx := h.2.1
  apply from_linear h x y z h.1
  rw [abs_of_nonneg (by omega : 0 ≤ x),abs_of_nonneg (by omega : 0 ≤ y),abs_of_nonneg hp]
  omega

theorem balanced_if_divisible {n x y z e : ℤ} (h : (x^2+y^2+z^2=n ∧ y≤x ∧ z≤y ∧ 0≤z))
    (he : e=z ∨ e= -z) (hd : 3 ∣ x-y+e) : (∃ a b c : ℤ, a^2+b^2+c^2=n ∧ 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ n) := by
  by_cases hl : x-y ≤ 2*z
  · exact balanced_if_linear h hl
  have hp := h.2.2.2
  have hy := h.2.2.1
  have hx := h.2.1
  obtain ⟨k,hk⟩ := hd
  have heq : e^2=z^2 := by rcases he with rfl|rfl <;> ring
  apply from_linear h (x-2*k) (2*k+y) (2*k-e)
  · linear_combination -4*k*hk+heq+h.1
  · have h₁ : 0 ≤ x-2*k := by rcases he with rfl|rfl <;> omega
    have h₂ : 0 ≤ 2*k+y := by rcases he with rfl|rfl <;> omega
    have h₃ : 0 ≤ 2*k-e := by rcases he with rfl|rfl <;> omega
    rw [abs_of_nonneg h₁,abs_of_nonneg h₂,abs_of_nonneg h₃]
    rcases he with rfl|rfl <;> omega

private theorem residues (x : ℤ) : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega

private theorem residue_choice {x y z : ℤ} (h : (x^2+y^2+z^2)%3=2) :
    (3 ∣ x-y+z) ∨ (3 ∣ x-y-z) ∨ (3 ∣ z ∧ 3 ∣ x+y) := by
  have red : ((x%3)^2+(y%3)^2+(z%3)^2)%3=(x^2+y^2+z^2)%3 :=
    (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add ((Int.mod_modEq z 3).pow 2)
  rw [←red] at h
  rcases residues x with hx|hx|hx <;> rcases residues y with hy|hy|hy <;>
    rcases residues z with hz|hz|hz <;> norm_num [hx,hy,hz] at h <;> omega

/-- When no half-balanced representation exists, both signs on the smallest
coordinate give another ordered integral representation. -/
private theorem two_children {n x y z : ℤ} (hm : n%3=2) (hn : ¬(∃ a b c : ℤ, a^2+b^2+c^2=n ∧ 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ n))
    (h : (x^2+y^2+z^2=n ∧ y≤x ∧ z≤y ∧ 0≤z)) (e : ℤ) (he : e=z ∨ e= -z) :
    ∃ X Y Z : ℤ, (X^2+Y^2+Z^2=n ∧ Y≤X ∧ Z≤Y ∧ 0≤Z) ∧ 3*Z=abs (-x+2*y+2*e) := by
  have hr := residue_choice (x:=x) (y:=y) (z:=z) (by rwa [h.1])
  have hzsum : 3 ∣ z ∧ 3 ∣ x+y := by
    rcases hr with hu|hu|hu
    · exact False.elim (hn (balanced_if_divisible h (Or.inl rfl) hu))
    · exact False.elim (hn (balanced_if_divisible h (Or.inr rfl) (by simpa [sub_eq_add_neg] using hu)))
    · exact hu
  have hd : 3 ∣ x+y+e := by rcases he with rfl|rfl <;> omega
  obtain ⟨k,hk⟩ := hd
  have hpos := h.2.2.2
  have hy := h.2.2.1
  have hx := h.2.1
  have hhard : ¬x-y ≤ 2*z := fun hr => hn (balanced_if_linear h hr)
  have heq : e^2=z^2 := by rcases he with rfl|rfl <;> ring
  refine ⟨2*k-e,2*k-y,|2*k-x|,⟨?_,?_,?_,abs_nonneg _⟩,?_⟩
  · rw [sq_abs]
    linear_combination -4*k*hk+heq+h.1
  · rcases he with rfl|rfl <;> omega
  · apply abs_le.mpr
    rcases he with rfl|rfl <;> omega
  · rw [show -x+2*y+2*e=3*(2*k-x) by omega,abs_mul]
    norm_num

private theorem all_powers {n : ℤ} (hm : n%3=2) (hn : ¬(∃ a b c : ℤ, a^2+b^2+c^2=n ∧ 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ n)) (k : ℕ) :
    ∀ {x y z : ℤ}, (x^2+y^2+z^2=n ∧ y≤x ∧ z≤y ∧ 0≤z) → (3:ℤ)^k ∣ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y z h
    obtain ⟨A,B,C,h₁,e₁⟩ := two_children hm hn h z (Or.inl rfl)
    obtain ⟨D,E,F,h₂,e₂⟩ := two_children hm hn h (-z) (Or.inr rfl)
    have lift : ∀ {t u : ℤ}, (3:ℤ)^k ∣ t → 3*t=|u| → (3:ℤ)^(k+1) ∣ u := by
      intro t u ht he
      obtain ⟨j,hj⟩ := ht
      have hh : (3:ℤ)^(k+1) ∣ |u| := ⟨j,by rw [←he,hj,pow_succ]; ring⟩
      simpa using hh
    have hsub := dvd_sub (lift (ih h₁) e₁) (lift (ih h₂) e₂)
    have he : (-x+2*y+2*z)-(-x+2*y+2*(-z))=4*z := by ring
    rw [he] at hsub
    have hc : IsCoprime (3:ℤ) 4 := ⟨-1,1,by norm_num⟩
    exact hc.pow_left.dvd_of_dvd_mul_left hsub

private theorem last_zero {n x y z : ℤ} (hm : n%3=2) (hn : ¬(∃ a b c : ℤ, a^2+b^2+c^2=n ∧ 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ n)) (h : (x^2+y^2+z^2=n ∧ y≤x ∧ z≤y ∧ 0≤z)) :
    z=0 := by
  by_contra hz
  have hz' : 0<z := lt_of_le_of_ne h.2.2.2 (Ne.symm hz)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt z (by norm_num : (1:ℤ)<3)
  exact (not_le_of_gt hk) (Int.le_of_dvd hz' (all_powers hm hn k h))

theorem half_or_five {n x y z : ℤ} (hm : n%3=2) (h : (x^2+y^2+z^2=n ∧ y≤x ∧ z≤y ∧ 0≤z)) :
    (∃ a b c : ℤ, a^2+b^2+c^2=n ∧ 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ n) ∨ ∃ u : ℤ, n=5*u^2 := by
  by_cases hg : (∃ a b c : ℤ, a^2+b^2+c^2=n ∧ 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ n)
  · exact Or.inl hg
  right
  have hz := last_zero hm hg h
  obtain ⟨A,B,C,h',he⟩ := two_children hm hg h z (Or.inl rfl)
  have hc := last_zero hm hg h'
  rw [hc,mul_zero] at he
  have hzero := abs_eq_zero.mp he.symm
  have hx : x=2*y := by omega
  exact ⟨y,by nlinarith only [h.1,hx,hz,show x^2=(2*y)^2 by rw [hx],show z^2=0 by rw [hz]; norm_num]⟩

private theorem sorted {x y z n : ℤ} (hyz : z ≤ y) (hxy : y ≤ x) (hz : 0 ≤ z)
    (he : n=x^2+y^2+z^2) (hg : 148*(x-z)^2 ≤ 81*n) {k : ℕ} (hk : n=k) :
    (∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ k=X^2+Y^2+Z^2 ∧ 148*(X-Z)^2 ≤ 81*k) := by
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  refine ⟨x.toNat,y.toNat,z.toNat,by omega,by omega,?_,?_⟩
  · zify
    simpa [Int.toNat_of_nonneg,hx,hy,hz,←hk] using he
  · zify [show z.toNat ≤ x.toNat by omega]
    simpa [Int.toNat_of_nonneg,hx,hz,←hk] using hg

theorem narrow_of_half {a b c : ℤ} {n : ℕ} (hn : a^2+b^2+c^2=(n:ℤ))
    (half : 2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ (n:ℤ)) : (∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=X^2+Y^2+Z^2 ∧ 148*(X-Z)^2 ≤ 81*n) := by
  have hg : 148*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ 81*(n:ℤ) := by
    nlinarith only [half,sq_nonneg (max |a| (max |b| |c|)-min |a| (min |b| |c|))]
  obtain ⟨i,hi⟩ : ∃ i : ℤ, i=|a| := ⟨_,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, j=|b| := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k : ℤ, k=|c| := ⟨_,rfl⟩
  have hn' : (n:ℤ)=i^2+j^2+k^2 := by simpa [hi,hj,hk] using hn.symm
  have hi0 : 0 ≤ i := hi ▸ abs_nonneg _
  have hj0 : 0 ≤ j := hj ▸ abs_nonneg _
  have hk0 : 0 ≤ k := hk ▸ abs_nonneg _
  change 148*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ _ at hg
  rw [←hi,←hj,←hk] at hg
  rcases le_total i j with h|h <;> rcases le_total j k with h'|h' <;>
    rcases le_total i k with h''|h'' <;> first
    | exact sorted (x:=i) (y:=j) (z:=k) (by omega) (by omega) hk0 (by linarith only [hn']) (by rwa [show max i (max j k)-min i (min j k)=i-k by omega] at hg) rfl
    | exact sorted (x:=i) (y:=k) (z:=j) (by omega) (by omega) hj0 (by linarith only [hn']) (by rwa [show max i (max j k)-min i (min j k)=i-j by omega] at hg) rfl
    | exact sorted (x:=j) (y:=i) (z:=k) (by omega) (by omega) hk0 (by linarith only [hn']) (by rwa [show max i (max j k)-min i (min j k)=j-k by omega] at hg) rfl
    | exact sorted (x:=j) (y:=k) (z:=i) (by omega) (by omega) hi0 (by linarith only [hn']) (by rwa [show max i (max j k)-min i (min j k)=j-i by omega] at hg) rfl
    | exact sorted (x:=k) (y:=i) (z:=j) (by omega) (by omega) hj0 (by linarith only [hn']) (by rwa [show max i (max j k)-min i (min j k)=k-j by omega] at hg) rfl
    | exact sorted (x:=k) (y:=j) (z:=i) (by omega) (by omega) hi0 (by linarith only [hn']) (by rwa [show max i (max j k)-min i (min j k)=k-i by omega] at hg) rfl

end SquarefreeDescent

/- The classical three-squares theorem supplies a first ordered representation.
For the remaining two residue classes it suffices to improve a representation
of excessive width, by any positive amount. In the ramified class the two
largest coordinates may also be assumed congruent modulo three. -/

namespace OMA.R_oeis_a395008_R1_H2_R1_H1_R1

private theorem ramified_residues {x y z : ℤ} (hn : (x^2+y^2+z^2)%3=0)
    (hp : ¬3 ∣ x-y+z) (hm : ¬3 ∣ x-y-z) : x%3=y%3 := by
  have red : ((x%3)^2+(y%3)^2+(z%3)^2)%3=(x^2+y^2+z^2)%3 :=
    (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add ((Int.mod_modEq z 3).pow 2)
  rw [←red] at hn
  have residues (t : ℤ) : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases residues x with hx|hx|hx <;> rcases residues y with hy|hy|hy <;>
    rcases residues z with hz|hz|hz <;> norm_num [hx,hy,hz] at hn <;> omega

def H1 : Prop := ∀ n : ℕ, 1258 < n → Squarefree n → n%8 ≠ 7 →
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ n=x^2+y^2+z^2

def H2 : Prop := ∀ n x y z : ℕ, 1258 < n → Squarefree n → n%3=1 →
    z ≤ y → y ≤ x → n=x^2+y^2+z^2 → y+2*z<x → 81*n<148*(x-z)^2 →
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=X^2+Y^2+Z^2 ∧ X-Z<x-z

def H3 : Prop := ∀ n x y z : ℕ, 1258 < n → Squarefree n → n%3=0 →
    z ≤ y → y ≤ x → n=x^2+y^2+z^2 → y+2*z<x → x%3=y%3 → 81*n<148*(x-z)^2 →
    ∃ X Y Z : ℕ, Z ≤ Y ∧ Y ≤ X ∧ n=X^2+Y^2+Z^2 ∧ X-Z<x-z

theorem descent (first : H1) (inert : H2) (ramified : H3) :
    ∀ n : ℕ, 1258<n → Squarefree n → n%8≠7 →
      ∃ x y z : ℕ, z≤y ∧ y≤x ∧ n=x^2+y^2+z^2 ∧ 148*(x-z)^2≤81*n := by
  intro n large sf eight
  classical
  let hasWidth (w : ℕ) : Prop := ∃ x y z : ℕ, z≤y ∧ y≤x ∧ n=x^2+y^2+z^2 ∧ x-z=w
  obtain ⟨a,b,c,hc,hb,he⟩ := first n large sf eight
  have existsWidth : ∃ w, hasWidth w := ⟨a-c,a,b,c,hc,hb,he,rfl⟩
  obtain ⟨x,y,z,yz,xy,eqn,width⟩ := Nat.find_spec existsWidth
  by_contra noNarrow
  have ordered : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=(n:ℤ) ∧ (y:ℤ)≤x ∧ (z:ℤ)≤y ∧ 0≤(z:ℤ) :=
    ⟨by exact_mod_cast eqn.symm,by exact_mod_cast xy,by exact_mod_cast yz,by positivity⟩
  have noHalf : ¬∃ a b c : ℤ, a^2+b^2+c^2=(n:ℤ) ∧
      2*(max |a| (max |b| |c|)-min |a| (min |b| |c|))^2 ≤ (n:ℤ) := by
    rintro ⟨a,b,c,hr,hb⟩
    exact noNarrow (SquarefreeDescent.narrow_of_half hr hb)
  have wide : 81*n<148*(x-z)^2 := lt_of_not_ge fun h => noNarrow ⟨x,y,z,yz,xy,eqn,h⟩
  have linear : y+2*z<x := by
    by_contra h
    exact noHalf (SquarefreeDescent.balanced_if_linear ordered (by omega))
  have minimal : ¬∃ X Y Z : ℕ, Z≤Y ∧ Y≤X ∧ n=X^2+Y^2+Z^2 ∧ X-Z<x-z := by
    rintro ⟨X,Y,Z,hZ,hY,hn,hlt⟩
    have h := Nat.find_min' existsWidth (show hasWidth (X-Z) from ⟨X,Y,Z,hZ,hY,hn,rfl⟩)
    omega
  by_cases split : n%3=2
  · have hmod : (n:ℤ)%3=2 := by exact_mod_cast split
    obtain good|⟨u,hu⟩ := SquarefreeDescent.half_or_five hmod ordered
    · exact noHalf good
    · have ha : n=5*u.natAbs^2 := by
        exact_mod_cast (by simpa only [Int.natAbs_sq] using hu : (n:ℤ)=5*(u.natAbs:ℤ)^2)
      have hd : u.natAbs*u.natAbs ∣ n := ⟨5,by rw [ha];ring⟩
      have hone := Nat.isUnit_iff.mp (sf _ hd)
      rw [hone] at ha
      omega
  by_cases one : n%3=1
  · exact minimal (inert n x y z large sf one yz xy eqn linear wide)
  have zero : n%3=0 := by omega
  have zero' : (n:ℤ)%3=0 := by exact_mod_cast zero
  have plus : ¬3 ∣ (x:ℤ)-y+z := fun h =>
    noHalf (SquarefreeDescent.balanced_if_divisible ordered (Or.inl rfl) h)
  have minus : ¬3 ∣ (x:ℤ)-y-z := fun h =>
    noHalf (SquarefreeDescent.balanced_if_divisible ordered (Or.inr rfl)
      (by simpa only [sub_eq_add_neg] using h))
  have hsum : ((x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2)%3=0 := by rw [ordered.1]; exact zero'
  have congruent := ramified_residues hsum plus minus
  exact minimal (ramified n x y z large sf zero yz xy eqn linear (by exact_mod_cast congruent) wide)

end OMA.R_oeis_a395008_R1_H2_R1_H1_R1

namespace OMA.R_oeis_a395008_R1_H2_R1_H1_R1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a395008_R1_H2_R1.H1 := descent

end OMA.R_oeis_a395008_R1_H2_R1_H1_R1
