import OMAStatements.S_oeis_a347824
import Mathlib

-- Reduction oeis-a347824.R2
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A347824 (the denominator 16 assertion)

/-!
# Two fourth powers and the norm z²+23w²

A direct bitset proof supplies a representation with w at most 77 for
every nonnegative n below 2^23. The bitsets split z into residue classes
modulo eight and build the square offsets by a balanced recursion.

Scaling a solution by (2,2,4,4) takes n to 16n. It therefore suffices to
study large inputs not divisible by 16. The two remaining tasks separate
the arithmetic of the binary form from the search for two fourth powers.
-/
namespace OMA.R_oeis_a347824_R2
open OMA.S_oeis_a347824

/- A sufficient search region. Every mark below 2^23 is obtained with
w at most 77. Split z into its residue mod 8 and a binary tree of
quotients, so that no scan over z is repeated in each row. -/
set_option maxHeartbeats 25000000 in
set_option maxRecDepth 25000 in
theorem finite_band (n : ℕ) (hn : n < 8388608) :
    ∃ x y z w : ℕ, w ≤ 77 ∧ x ≤ y ∧ x^4+y^4+(z^2+23*w^2)/16=n ∧ 16 ∣ z^2+23*w^2 := by
  let ones (w : ℕ) := (1 <<< w)-1
  let uni (f : ℕ → ℕ) (l : List ℕ) :=
    l.foldr (fun i s => f i ||| s) 0

  let squares : ℕ → ℕ → ℕ :=
    Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1) (fun h f a =>
      let u := 2^h
      f a ||| (f (a+8*u) <<< (a*u+4*u^2)))

  let zed (r : ℕ) :=
    (uni (fun a => if (a^2+r)%16=0 then squares 11 a <<< ((a^2+r)/16) else 0)
       (List.range 8)) &&& ones 8388608
  let mask (r : ℕ) :=
    if r=0 then zed 0 else if r=7 then zed 7 else
    if r=12 then zed 12 else if r=15 then zed 15 else 0

  let quad :=
    uni (fun w => mask (23*w^2%16) <<< (23*w^2/16)) (List.range 78) &&& ones 8388608

  let add4 (s n : ℕ) :=
    uni (fun i => s <<< (i^4)) (List.range n) &&& ones 8388608
  let terms := add4 quad 54
  have cert : add4 terms 54=ones 8388608 := by decide +kernel
  have or_iff (f : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
      (uni f l).testBit i=true ↔ ∃ j∈l,(f j).testBit i=true := by
    induction l with
    | nil => simp [uni]
    | cons j l ih =>
      change (f j ||| uni f l).testBit i=true ↔ _
      rw [Nat.testBit_or,Bool.or_eq_true,ih]
      simp
  have sq_ok (h a i : ℕ) (q : (squares h a).testBit i=true) :
      ∃ j, i=a*j+4*j^2 := by
    induction h generalizing a i with
    | zero =>
      change (1:ℕ).testBit i=true at q
      exact ⟨0,by simpa using Nat.testBit_one_eq_true_iff_self_eq_zero.mp q⟩
    | succ h ih =>
      let u := 2^h
      change (squares h a ||| (squares h (a+8*u) <<< (a*u+4*u^2))).testBit i=true at q
      rw [Nat.testBit_or,Bool.or_eq_true] at q
      rcases q with q|q
      · exact ih a i q
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at q
      obtain ⟨j,hj⟩ := ih _ _ q.2
      refine ⟨j+u,?_⟩
      rw [show i=i-(a*u+4*u^2)+(a*u+4*u^2) by omega,hj];ring
  have z_ok (r i : ℕ) (v : (mask r).testBit i=true) :
      ∃ z : ℕ, z^2+r=16*i := by
    have h : (zed r).testBit i=true := by
      unfold mask at v
      split_ifs at v <;> subst_vars <;> first | exact v | simp at v
    unfold zed at h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨a,_,bit⟩ := (or_iff _ _ _).mp h.1
    split at bit
    next hmod =>
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
      obtain ⟨j,hj⟩ := sq_ok 11 a (i-(a^2+r)/16) bit.2
      refine ⟨a+8*j,?_⟩
      have : (a+8*j)^2=a^2+16*(a*j+4*j^2) := by ring
      omega
    next => simp at bit
  have quad_ok (i : ℕ) (v : quad.testBit i=true) :
      ∃ z w : ℕ, w ≤ 77 ∧ z^2+23*w^2=16*i := by
    unfold quad at v
    rw [Nat.testBit_and,Bool.and_eq_true] at v
    obtain ⟨w,hw,b⟩ := (or_iff _ _ _).mp v.1
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at b
    obtain ⟨z,g⟩ := z_ok _ _ b.2
    rw [List.mem_range] at hw
    exact ⟨z,w,by omega,by omega⟩
  have peel (s i : ℕ) (h : (add4 s 54).testBit i=true) :
      ∃ x v : ℕ, x^4+v=i ∧ s.testBit v=true := by
    unfold add4 at h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨x,_,b⟩ := (or_iff _ _ _).mp h.1
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at b
    exact ⟨x,_,Nat.add_sub_of_le b.1,b.2⟩
  have bit : (add4 terms 54).testBit n=true := by
    rw [cert]
    have mark (m j : ℕ) (lj : j < m) : (ones m).testBit j=true := by
      unfold ones
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true lj]
    exact mark _ _ hn
  obtain ⟨x,u,hx,q⟩ := peel _ _ bit
  obtain ⟨y,v,hy,e⟩ := peel quad _ q
  obtain ⟨z,w,l,eq⟩ := quad_ok _ e
  have div : 16 ∣ z^2+23*w^2 := ⟨v,eq⟩
  rcases le_total x y with h|h
  · exact ⟨x,y,z,w,l,h,by omega,div⟩
  · exact ⟨y,x,z,w,l,h,by omega,div⟩

private theorem count_pos {n x y z w : ℕ} (h : P n x y z w) : 0 < a n := by
  let S : Set (ℕ × ℕ × ℕ × ℕ) := {q | P n q.1 q.2.1 q.2.2.1 q.2.2.2}
  let M := 16*n
  have sub : S ⊆ (Set.Iic M) ×ˢ ((Set.Iic M) ×ˢ ((Set.Iic M) ×ˢ (Set.Iic M))) := by
    rintro ⟨u,v,r,s⟩ hp
    change P n u v r s at hp
    obtain ⟨_,hd,eq⟩ := hp
    have div := Nat.mul_div_cancel' hd
    have xu : u ≤ u^4 := Nat.le_self_pow (by decide) _
    have xv : v ≤ v^4 := Nat.le_self_pow (by decide) _
    have xr : r ≤ r^2 := Nat.le_self_pow (by decide) _
    have xs : s ≤ s^2 := Nat.le_self_pow (by decide) _
    exact ⟨show u ≤ M by unfold M;omega,show v ≤ M by unfold M;omega,
      show r ≤ M by unfold M;omega,show s ≤ M by unfold M;omega⟩
  have f := Set.finite_Iic M
  exact (Set.ncard_pos ((f.prod (f.prod (f.prod f))).subset sub)).mpr ⟨(x,y,z,w),h⟩

private theorem package {n x y z w : ℕ}
    (e : 16*x^4+16*y^4+z^2+23*w^2=16*n) : ∃ a b c d, P n a b c d := by
  have div : 16 ∣ z^2+23*w^2 := ⟨n-(x^4+y^4),by omega⟩
  rcases le_total x y with h|h
  · exact ⟨x,y,z,w,h,div,by omega⟩
  · exact ⟨y,x,z,w,h,div,by omega⟩

theorem scale {n : ℕ} (h : ∃ x y z w, P n x y z w) :
    ∃ x y z w, P (16*n) x y z w := by
  obtain ⟨x,y,z,w,_,div,eq⟩ := h
  have add : 16*x^4+16*y^4+z^2+23*w^2=16*n := by
    have := Nat.mul_div_cancel' div
    omega
  apply package (x:=2*x) (y:=2*y) (z:=4*z) (w:=4*w)
  nlinarith only [add]

theorem scaled_band (k r : ℕ) (hr : r<8388608) :
    ∃ x y z w, P (16^k*r) x y z w := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    obtain ⟨x,y,z,w,_,xy,h,div⟩ := finite_band r hr
    exact ⟨x,y,z,w,xy,div,h⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact scale ih

/-- A binary-form lemma independent of the two fourth powers. -/
def H1 : Prop :=
  ∀ d r : ℕ, 0 < d → d ∣ r^2+23 → ∃ z w : ℕ, z^2+23*w^2=16*d

/-- A shift need only leave a square times a modulus admitting a root of -23. -/
def H2 : Prop :=
  ∀ n : ℕ, 8388608 ≤ n → ¬16 ∣ n →
    ∃ x y g d r : ℕ, x^4+y^4+g^2*d=n ∧ 0 < d ∧ d ∣ r^2+23

theorem represent (h1 : H1) (h2 : H2) (n : ℕ) : ∃ x y z w, P n x y z w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : n<8388608
    · simpa using scaled_band 0 n hr
    by_cases h : 16 ∣ n
    · have v := scale (ih (n/16) (by omega))
      rwa [Nat.mul_div_cancel' h] at v
    obtain ⟨x,y,g,d,r,e,hd,hr⟩ := h2 n (by omega) h
    obtain ⟨z,w,b⟩ := h1 d r hd hr
    apply package (x:=x) (y:=y) (z:=g*z) (w:=g*w)
    rw [← e]
    nlinarith only [congrArg (fun s : ℕ => g^2*s) b]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347824.main := by
  intro h1 h2 n
  obtain ⟨x,y,z,w,h⟩ := represent h1 h2 n
  exact count_pos h

end OMA.R_oeis_a347824_R2
