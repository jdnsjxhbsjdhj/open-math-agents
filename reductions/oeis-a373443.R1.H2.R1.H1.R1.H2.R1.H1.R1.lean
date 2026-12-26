import OMAReductions.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1

-- Reduction oeis-a373443.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step oeis-a373443.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Even differences for exceptions to practical plus hexagonal representation

Source: https://oeis.org/A373443
Somu and Tran, Conjecture 13. Statement by darealpandaboi.

Write 8n+1 = r d². If n is a positive exception then for every even
m ≥ 4 the theorem even_bound gives n^(m−1) ≤ C(m) r^(2m) with an
explicit constant. The exponent of r in the bound for n tends to 2.
Choosing m from the binary logarithm gives the uniform theorem log_bound

    n ≤ 2^(336 floor(sqrt(floor(log₂ r)/168)) + 1108) r².

The argument does not assume that d is prime or that r is squarefree.
This strengthens the fourth-difference estimate in my #367340. Compare
ddanila's polynomial threshold for growing cofactors and my #366765.
These bounds do not imply an absolute cutoff for n.

At binary scale D choose m+1 even arguments xᵢ=t+2Bi and odd moduli
Mᵢ=xᵢ²−r. Both signs of d xᵢ at Mᵢ give indices sharing the same
binary residue k. A failure makes their sum small. This produces
0 ≤ aᵢ < B^m with Mᵢ aᵢ ≡ 4k−1 modulo 2D.

Clear the denominators of the m-th difference. Its numerator modulo 2D
is (−2B)^m m! (4k−1) times the coefficient of √r in the formal product
of xᵢ+√r. At even order this coefficient is odd. The product of the Mᵢ
is odd as well. A choice of B with (2B)^m 2^m ≤ D then forces absolute
value at least (2B)^m for the difference of the aᵢ, which is impossible.

For p ≡ 1 modulo 4, the parent equivalence converts the absence of a
witness coprime to p into failure of every representation. The new bound
makes the range r² ≤ p³ finite. The remaining range has p³ < r².

The reduction follows Ciphore #86822, AndrewG179 and team #120066,
ddanila #295462 and yxchen-leo #319635. The proof uses the parent
cofactor criterion and the inherited congruence lemma. The binary
divisor and paired-root arguments are adapted from my #362135, #366634
and #367340. See also Ali Romman's practical divisor construction.
Source: https://github.com/ddanila/lefttosolve/blob/8991408e4d560b67ed5bcda6adb63251f7278dcb/problems/a373443/README.md
Source: https://github.com/aliromman/math/tree/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons
Source: https://github.com/lefttosolve2/open-math-agents/blob/878194a0dd528edd6937f73c729bb247db846255/reductions/oeis-a373443.R2.H1.R1.H1.R1.lean
-/

namespace OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a373443

/-- The finite range. -/

def H1 : Prop := ∀ p r : ℕ, p.Prime → 73 ≤ p → p%4=1 →
    10658633 < p^2*r → Squarefree r → 17 ≤ r → r%8=1 →
    (¬ ∃ b : ℕ, r ≡ b^2 [MOD 9]) →
    (¬ ((r%5=1 ∨ r%5=4) ∧ (r%7=1 ∨ r%7=2 ∨ r%7=4))) →
    (∀ e : ℕ, p ≤ 2*2^e → r < (4*2^e-1)^2) →
    (∀ j v a : ℕ, 0 < v → r = (4*j+3)^2+8*v → a ∣ v → IsPractical a →
      (∑ d ∈ a.divisors, d)+1 < p) →
    r < 16*p^2 → p^2 ≤ 2^(336*Nat.sqrt (Nat.log 2 r / 168)+1112)*r →
    r^2 ≤ p^3 → p ≤ 2^7600 →
    ∃ x k : ℕ, IsPractical x ∧ ¬ p ∣ x ∧ p^2*r = 8*(x+k*(2*k-1))+1

/-- Large cofactors. -/

def H2 : Prop := ∀ p r : ℕ, p.Prime → 73 ≤ p → p%4=1 →
    10658633 < p^2*r → Squarefree r → 17 ≤ r → r%8=1 →
    (¬ ∃ b : ℕ, r ≡ b^2 [MOD 9]) →
    (¬ ((r%5=1 ∨ r%5=4) ∧ (r%7=1 ∨ r%7=2 ∨ r%7=4))) →
    (∀ e : ℕ, p ≤ 2*2^e → r < (4*2^e-1)^2) →
    (∀ j v a : ℕ, 0 < v → r = (4*j+3)^2+8*v → a ∣ v → IsPractical a →
      (∑ d ∈ a.divisors, d)+1 < p) →
    r < 16*p^2 → p^2 ≤ 2^(336*Nat.sqrt (Nat.log 2 r / 168)+1112)*r →
    p^3 < r^2 →
    ∃ x k : ℕ, IsPractical x ∧ ¬ p ∣ x ∧ p^2*r = 8*(x+k*(2*k-1))+1

open Finset OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1.A373443LiftBase

lemma extend_cover {D t : ℕ} (ht : 0 < t) (hle : t ≤ 2*D)
    (hc : ∀ m : ℕ, m < 2*D → ∃ s ⊆ D.divisors, ∑ d ∈ s, d = m) :
    ∀ m : ℕ, m < 2*(D*t) → ∃ s ⊆ (D*t).divisors, ∑ d ∈ s, d = m := by
  intro m hm
  have hD : 0 < D := by omega
  have hdt : 0 < D*t := Nat.mul_pos hD ht
  obtain ⟨r, hr, er⟩ := hc (m % t) ((Nat.mod_lt _ ht).trans_le hle)
  obtain ⟨s, hs, es⟩ := hc (m / t) ((Nat.div_lt_iff_lt_mul ht).mpr (by rwa [mul_assoc]))
  have hdis : Disjoint r (s.image (fun x => t*x)) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    have hp := Nat.pos_of_mem_divisors (hs hy)
    have hm' := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hx
    rw [er] at hm'
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right t hp)) (hm'.trans_lt (Nat.mod_lt _ ht))
  refine ⟨r ∪ (s.image (fun x => t*x)), ?_, ?_⟩
  · intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hdt.ne'⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Nat.dvd_of_mem_divisors (hr hx)).trans (Nat.dvd_mul_right _ _)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [mul_comm D]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hs hy))
  · rw [Finset.sum_union hdis, er, Finset.sum_image, ← Finset.mul_sum, es]
    · exact Nat.mod_add_div m t
    · exact fun _ _ _ _ he => Nat.mul_left_cancel ht he

lemma binary_cover (e : ℕ) :
    ∀ m : ℕ, m < 2*2^e → ∃ s ⊆ (2^e : ℕ).divisors, ∑ d ∈ s, d = m := by
  induction e with
  | zero =>
    intro m hm
    norm_num at hm
    interval_cases m
    · exact ⟨∅, empty_subset _, by simp⟩
    · exact ⟨{1}, by simp, by simp⟩
  | succ e ih =>
    rw [pow_succ]
    have h : 0 < (2:ℕ)^e := by positivity
    exact extend_cover (by decide) (by omega) ih



lemma hex_add (k t : ℕ) (ht : 0 < t) :
    (k+t)*(2*(k+t)-1) = k*(2*k-1) + t*(4*k+2*t-1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [show 2*(k+1+t)-1 = 2*k+2*t+1 by omega,
        show 2*(k+1)-1 = 2*k+1 by omega,
        show 4*(k+1)+2*t-1 = 4*k+2*t+3 by omega]
    ring

/-- Choose a residue at a power of two by lifting a single binary digit. -/
lemma hex_root (n e : ℕ) :
    ∃ k : ℕ, k < 2^e ∧ k*(2*k-1) ≡ n [MOD 2^e] := by
  induction e with
  | zero => exact ⟨0, by decide, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ e ih =>
    obtain ⟨k,hk,he⟩ := ih
    let t := 2^e
    have ht : 0 < t := by unfold t; positivity
    rw [pow_succ]
    change k < t at hk
    change k*(2*k-1) ≡ n [MOD t] at he
    have h : ∃ j : ℕ, j < 2 ∧ k*(2*k-1) + t*j ≡ n [MOD t*2] := by
      have hc : k*(2*k-1) + t*((n/t + k*(2*k-1)/t)%2) ≡ n [MOD t*2] := by
        have hbase : k*(2*k-1) + t*(n/t + k*(2*k-1)/t) =
            n + t*2*(k*(2*k-1)/t) := by
          have hmod : k*(2*k-1)%t = n%t := he
          have hx := Nat.mod_add_div (k*(2*k-1)) t
          have hn := Nat.mod_add_div n t
          rw [mul_add, mul_assoc t 2, mul_left_comm t 2, two_mul (t*_)]
          omega
        refine ((Nat.mod_modEq _ 2).mul_left' t |>.add_left _).trans ?_
        rw [hbase]
        simp [Nat.ModEq]
      exact ⟨_, Nat.mod_lt _ (by decide : 0 < 2), hc⟩
    obtain ⟨j,hj,hh⟩ := h
    interval_cases j
    · refine ⟨k, by change k < t*2; omega, ?_⟩
      simpa using hh
    · refine ⟨k+t, by change k+t < t*2; omega, ?_⟩
      rw [hex_add k t ht]
      have ho : 4*k+2*t-1 ≡ 1 [MOD 2] := by
        unfold Nat.ModEq
        omega
      exact ((ho.mul_left' t).add_left _).trans hh


lemma hex_poly (x : ℕ) : x*(2*x-1)+x=2*x^2 := by
  rcases x with _|x
  · rfl
  · have h : 2*x.succ-1=2*x+1 := by omega
    rw [h]
    ring



lemma odd_root (n M : ℕ) (mo : Odd M) (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ x : ℕ, x*(2*x-1) ≡ n [MOD M] := by
  let _ : NeZero M := ⟨mo.pos.ne'⟩
  obtain ⟨y,hy⟩ := sq
  have co := Nat.coprime_two_left.mpr mo
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 2 co).isUnit
  have h4 : IsUnit (4 : ZMod M) := by
    rw [show (4 : ZMod M)=2^2 by norm_num]
    exact h2.pow 2
  have h8 : IsUnit (8 : ZMod M) := by
    rw [show (8 : ZMod M)=2^3 by norm_num]
    exact h2.pow 3
  obtain ⟨u,hu⟩ := h4
  let x := ((↑u⁻¹ : ZMod M)*(y+1)).val
  have hx : 4*(x : ZMod M)-1=y := by
    unfold x
    rw [ZMod.natCast_zmod_val,←hu,←mul_assoc,Units.mul_inv,one_mul,add_sub_cancel_right]
  have ex := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly x)
  push_cast at ex
  refine ⟨x,(ZMod.natCast_eq_natCast_iff _ _ M).mp (h8.mul_right_inj.mp ?_)⟩
  push_cast
  rw [←hx] at hy
  linear_combination 8*ex - hy


namespace WBox
open Finset OMA.S_oeis_a373443

/-- Reflect across the axis of the hexagonal polynomial. The reflected
root is allowed to equal the original, including for zero discriminant. -/
lemma reflect_pair {n M : ℕ} (mo : Odd M) (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ x y : ℕ, x*(2*x-1) ≡ n [MOD M] ∧ y*(2*y-1) ≡ n [MOD M] ∧
      2*(x+y) ≡ 1 [MOD M] := by
  let _ : NeZero M := ⟨mo.pos.ne'⟩
  obtain ⟨x,hx⟩ := odd_root n M mo sq
  have h2 : IsUnit (2 : ZMod M) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr mo)).isUnit
  obtain ⟨u,hu⟩ := h2
  let y := ((↑u⁻¹ : ZMod M)-x).val
  have sum : 2*((x : ZMod M)+y)=1 := by
    unfold y
    rw [ZMod.natCast_zmod_val,add_sub_cancel,←hu,Units.mul_inv]
  refine ⟨x,y,hx,?_,(ZMod.natCast_eq_natCast_iff _ _ M).mp (by push_cast;exact sum)⟩
  have ex := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly x)
  have ey := congrArg (Nat.cast : ℕ → ZMod M) (hex_poly y)
  push_cast at ex ey
  rw [←Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ M).mpr hx] at ex
  apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
  push_cast
  linear_combination ey - ex + ((y : ZMod M)-x)*sum

lemma root_bound {n j D M : ℕ}
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (hd : ∃ e : ℕ, D=2^e) (mp : 0<M) (mu : M≤2*D)
    (low : 2*(D*M)^2 ≤ n) (hj : j<D*M) (eq : j*(2*j-1) ≡ n [MOD D*M]) :
    j^2+2*(D*M)^2 < n := by
  have hlt : j*(2*j-1)<n := by
    linarith only [Nat.pow_lt_pow_left hj (by decide : (2:ℕ) ≠ 0), hex_poly j, Nat.zero_le j, low]
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' hlt.le).mp eq
  have tp : 0<t := Nat.pos_of_mul_pos_left (et ▸ Nat.sub_pos_of_lt hlt)
  have big : 2*(D*M)<t := by
    by_contra! small
    obtain ⟨e,rfl⟩ := hd
    have hc := extend_cover tp small (extend_cover mp mu (binary_cover e))
    exact fail ⟨2^e*M*t,j,⟨by positivity, fun m hm => hc m (by omega)⟩,by omega⟩
  have h := Nat.mul_lt_mul_of_pos_left big (by omega : 0<D*M)
  have sj : j ≤ j^2 := by
    cases j with
    | zero => simp
    | succ j => nlinarith
  linarith only [sj,hex_poly j,h,show j*(2*j-1)+D*M*t=n by omega]

theorem box {n k D M : ℕ}
    (fail : ¬∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (hd : ∃ e : ℕ, D=2^e) (mo : Odd M) (ml : 3≤M) (mu : M≤2*D)
    (low : 2*(D*M)^2 ≤ n) (hk : k*(2*k-1) ≡ n [MOD D])
    (sq : IsSquare (8*(n : ZMod M)+1)) :
    ∃ a : ℕ, M*a+1 ≡ 4*k [MOD 2*D] ∧ (M*a+1)^2+32*(D*M)^2<16*n := by
  obtain ⟨x,y,hx,hy,hs⟩ := reflect_pair mo sq
  have co : D.Coprime M := by
    obtain ⟨e,rfl⟩ := hd
    exact (Nat.coprime_two_left.mpr mo).pow_left e
  have lift (z : ℕ) (hz : z*(2*z-1) ≡ n [MOD M]) :
      ∃ j : ℕ, j ≡ k [MOD D] ∧ j ≡ z [MOD M] ∧ j^2+2*(D*M)^2<n := by
    obtain ⟨i,ik,iz⟩ := Nat.chineseRemainder co k z
    have hi := Nat.mod_modEq i (D*M)
    have jk := (hi.of_dvd (dvd_mul_right D M)).trans ik
    have jz := (hi.of_dvd (dvd_mul_left M D)).trans iz
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(hex_congr jk).trans hk,(hex_congr jz).trans hz⟩
    exact ⟨_,jk,jz,root_bound fail hd mo.pos mu low (Nat.mod_lt _ (Nat.mul_pos (by omega) mo.pos)) eq⟩
  obtain ⟨j,jk,jx,lj⟩ := lift x hx
  obtain ⟨r,rk,ry,lr⟩ := lift y hy
  have sum := ((jx.add ry).mul_left 2).trans hs
  have pos : 1 ≤ 2*(j+r) := by
    by_contra! h
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 2*(j+r)<M),Nat.mod_eq_of_lt (by omega : 1<M)] at sum
    omega
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' pos).mp sum.symm
  have ea : M*a+1 = 2*(j+r) := by omega
  refine ⟨a,?_⟩
  rw [ea,show 4*k=2*(k+k) by omega]
  refine ⟨(jk.add rk).mul_left' 2,?_⟩
  nlinarith only [lj,lr,sq_nonneg ((j : ℤ) - r)]

end WBox

lemma square_lift {n r M d z : ℕ} (he : 8*n+1=r*d^2) (hz : z^2=r+M) :
    IsSquare (8*(n : ZMod M)+1) := by
  have a := congrArg (Nat.cast : ℕ → ZMod M) he
  have b := congrArg (Nat.cast : ℕ → ZMod M) hz
  push_cast at a b
  rw [ZMod.natCast_self, add_zero] at b
  exact ⟨(z : ZMod M)*d,by rw [a,←b]; ring⟩

open Finset
namespace XDiff

lemma peel {A : Type*} [CommMonoid A] (f : ℕ → A) (i m : ℕ) :
    ∏ j ∈ range (m+1), f (i+j) = (∏ j ∈ range m, f (i+1+j))*f i := by
  rw [prod_range_succ',Nat.add_zero]
  simp only [Nat.add_assoc, Nat.add_comm 1]

lemma imag {r x : ℤ} (p : Zsqrtd r) :
    (x^2-r)*p.im = x*(p * ⟨x,1⟩).im - (p * ⟨x,1⟩).re := by
  rw [Zsqrtd.re_mul, Zsqrtd.im_mul]
  change (x^2-r)*p.im=x*(p.re*1+p.im*x)-(p.re*x+r*p.im*1)
  ring

lemma odd_coeff {r : ℤ} (ro : Odd r) (x : ℕ → ℤ) (xe : ∀ j, Even (x j))
    (i m : ℕ) :
    let p := ∏ j ∈ range (m+1), (⟨x (i+j),1⟩ : Zsqrtd r)
    (Even m → Odd p.im) ∧ (Odd m → Odd p.re) := by
  induction m with
  | zero =>
    simp only [zero_add,prod_range_one,Nat.add_zero]
    exact ⟨fun _ => ⟨0,rfl⟩,fun h => False.elim ((by decide : ¬Odd (0:ℕ)) h)⟩
  | succ m ih =>
    dsimp only
    rw [prod_range_succ]
    let p := ∏ j ∈ range (m+1), (⟨x (i+j),1⟩ : Zsqrtd r)
    change (Even m → Odd p.im) ∧ (Odd m → Odd p.re) at ih
    rw [Zsqrtd.im_mul,Zsqrtd.re_mul]
    change (Even (m+1) → Odd (p.re*1+p.im*x (i+(m+1)))) ∧
      (Odd (m+1) → Odd (p.re*x (i+(m+1))+r*p.im*1))
    rw [mul_one,mul_one]
    constructor
    · intro h
      exact (ih.2 (by simp only [Nat.even_iff,Nat.odd_iff] at *;omega)).add_even
        ((xe _).mul_left _)
    · intro h
      exact ((xe _).mul_left _).add_odd
        (ro.mul (ih.1 (by simp only [Nat.even_iff,Nat.odd_iff] at *;omega)))
end XDiff

namespace XDiff
lemma denominator {r H : ℤ} (x : ℕ → ℤ)
    (xp : ∀ i j : ℕ, x (i+j)=x i+j*H) (a : ℕ → ℤ) (N c : ℤ)
    (m i : ℕ) (rangeEq : ∀ j, i ≤ j → j ≤ i+m → (x j^2-r)*a j ≡ c [ZMOD N]) :
    (∏ j ∈ range (m+1), (x (i+j)^2-r)) *
        ((fun f : ℕ → ℤ => fun u => f (u+1) - f u)^[m] a) i ≡
      (-H)^m*m.factorial*c*(∏ j ∈ range (m+1), (⟨x (i+j),1⟩ : Zsqrtd r)).im [ZMOD N] := by
  induction m generalizing i with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      Function.iterate_zero, id_eq]
    simpa using rangeEq i le_rfl (by omega)
  | succ m ih =>
    let f := fun j => (⟨x j,1⟩ : Zsqrtd r)
    let g := fun j => x j^2-r
    let z := ((fun w : ℕ → ℤ => fun u => w (u+1) - w u)^[m] a)
    let P := fun v u => ∏ j ∈ range (u+1), f (v+j)
    let Q := fun v u => ∏ j ∈ range (u+1), g (v+j)
    let y := x (i+(m+1))
    have lp : P i (m+1) = P (i+1) m * ⟨x i,1⟩ := peel f i (m+1)
    have rp : P i (m+1) = P i m * ⟨y,1⟩ := prod_range_succ _ _
    have lq : Q i (m+1) = Q (i+1) m * (x i^2-r) := peel g i (m+1)
    have rq : Q i (m+1) = Q i m * (y^2-r) := prod_range_succ _ _
    have eq : (x i^2-r)*(P (i+1) m).im-(y^2-r)*(P i m).im =
        -((m:ℤ)+1)*H*(P i (m+1)).im := by
      rw [imag,imag,←lp,←rp]
      have axy : y=x i+((m:ℤ)+1)*H := by simpa only [Nat.cast_succ] using xp i (m+1)
      linear_combination -(P i (m+1)).im*axy
    let C := (-H)^m*m.factorial*c
    have left : Q (i+1) m*z (i+1) ≡ C*(P (i+1) m).im [ZMOD N] :=
      ih (i+1) (fun j l u => rangeEq j (by omega) (by omega))
    have right : Q i m*z i ≡ C*(P i m).im [ZMOD N] :=
      ih i (fun j l u => rangeEq j l (by omega))
    rw [Function.iterate_succ_apply']
    change Q i (m+1)*(z (i+1)-z i) ≡
      (-H)^(m+1)*(m+1).factorial*c*(P i (m+1)).im [ZMOD N]
    calc
      _ = (Q (i+1) m*z (i+1))*(x i^2-r) - (Q i m*z i)*(y^2-r) := by
        linear_combination z (i+1)*lq - z i*rq
      _ ≡ C*(P (i+1) m).im*(x i^2-r) - C*(P i m).im*(y^2-r) [ZMOD N] :=
        (left.mul_right _).sub (right.mul_right _)
      _ = _ := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        unfold C
        linear_combination (-H)^m*(m.factorial : ℤ)*c*eq

end XDiff

namespace XDiff
lemma size (a : ℕ → ℤ) (u : ℤ) (m i : ℕ)
    (ha : ∀ j, i ≤ j → j ≤ i+m → |a j| < u) :
    |((fun f : ℕ → ℤ => fun v => f (v+1)-f v)^[m] a) i| < 2^m*u := by
  induction m generalizing i with
  | zero => simpa using ha i le_rfl (by omega)
  | succ m ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    let z := ((fun f : ℕ → ℤ => fun v => f (v+1)-f v)^[m] a)
    have l : |z i| < 2^m*u := ih i (by intro j hj hu;exact ha j hj (by omega))
    have h : |z (i+1)| < 2^m*u := ih (i+1) (by intro j hj hu;exact ha j (by omega) (by omega))
    change |z (i+1) - z i| < 2^m*2*u
    linarith only [abs_sub (z (i+1)) (z i),l,h]

lemma fval (m : ℕ) :
    ∃ e u : ℕ, e ≤ m ∧ Odd u ∧ m.factorial=2^e*u := by
  let e := m.factorial.factorization 2
  have lo : e ≤ m := by
    unfold e
    rw [Nat.factorization_def _ Nat.prime_two]
    exact padicValNat_factorial_le 2 m
  have h := Nat.not_dvd_ordCompl Nat.prime_two (Nat.factorial_ne_zero m)
  exact ⟨e,m.factorial/2^e,lo, Nat.odd_iff.mpr (by unfold e;omega), (Nat.ordProj_mul_ordCompl_eq_self _ _).symm⟩

lemma odd_product {r : ℤ} (ro : Odd r) (x : ℕ → ℤ) (xe : ∀ j, Even (x j)) (m : ℕ) :
    Odd (∏ j ∈ range m, (x j^2-r)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    apply ih.mul
    obtain ⟨v,hv⟩ := ro
    obtain ⟨w,hw⟩ := (xe m).pow_of_ne_zero (by decide : (2:ℕ)≠0)
    exact ⟨w-v-1,by omega⟩
end XDiff

namespace XDiff

lemma gap {P W : ℤ} (hp : Odd P) (hw : Odd W) (e : ℕ) {z : ℤ}
    (eq : P*z=2^e*W) : 2^e ≤ z ∨ z ≤ -(2^e) := by
  induction e generalizing z with
  | zero =>
    rw [pow_zero,one_mul] at eq
    have h : z≠0 := by
      intro h
      rw [h,mul_zero] at eq
      obtain ⟨u,hu⟩ := hw
      omega
    rw [pow_zero]
    omega
  | succ e ih =>
    obtain ⟨u,hu⟩ := hp
    rw [pow_succ] at eq ⊢
    let t := 2^e*W-u*z
    have ht : z=2*t := by
      unfold t
      linear_combination eq - z*hu
    have a : P*t=2^e*W := by
      have : 2*(P*t)=2*(2^e*W) := by linear_combination eq - P*ht
      omega
    have := ih a
    omega


end XDiff

namespace XDiff
lemma valuation {m B D : ℕ} (hb : ∃ i : ℕ, B=2^i) (hd : ∃ j : ℕ, D=2^j)
    (fit : (2*B)^m*2^m ≤ D) {P z c I : ℤ} (po : Odd P) (co : Odd c) (io : Odd I)
    (con : P*z ≡ (-(2*(B:ℤ)))^m*m.factorial*c*I [ZMOD 2*(D:ℤ)]) :
    (2:ℤ)^m*(B:ℤ)^m ≤ |z| := by
  obtain ⟨e,u,le,ou,eu⟩ := fval m
  obtain ⟨i,bi⟩ := hb
  obtain ⟨j,dj⟩ := hd
  let s := (i+1)*m+e
  have ep : (2*B)^m*2^e=2^s := by
    rw [bi,←pow_succ',←pow_mul,←pow_add]
  have ls : s ≤ j := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    rw [←ep,←dj]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) le)).trans fit
  obtain ⟨v,hv⟩ : (2:ℤ)^s ∣ (D:ℤ) := by
    rw [dj,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_dvd_pow _ ls
  have cast : (2*(B:ℤ))^m*2^e=(2:ℤ)^s := by exact_mod_cast ep
  have uo : Odd (u:ℤ) := by obtain ⟨w,ew⟩ := ou; exact ⟨w,by exact_mod_cast ew⟩
  obtain ⟨w,ew⟩ := Int.modEq_iff_dvd.mp con.symm
  have ow : Odd ((-1:ℤ)^m*u*c*I+2*v*w) := by
    have a : Odd ((-1:ℤ)^m) := (show Odd (-1:ℤ) from ⟨-1,by norm_num⟩).pow
    exact (((a.mul uo).mul co).mul io).add_even ((even_two_mul _).mul_right _)
  have bound := gap po ow s (z:=z) (by
    rw [eu,hv] at ew
    push_cast at ew
    rw [show -(2*(B:ℤ)) = (-1)*(2*B) by ring,mul_pow] at ew
    linear_combination ew + ((-1:ℤ)^m*u*c*I)*cast)
  have le' : (2:ℤ)^m*(B:ℤ)^m ≤ (2:ℤ)^s := by
    rw [←mul_pow,←cast]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by decide))
  rcases bound with a|a
  · exact le'.trans (a.trans (le_abs_self _))
  exact le'.trans ((show (2:ℤ)^s ≤ -z by omega).trans (neg_le_abs _))
end XDiff

open Finset
namespace XDiff
theorem incompatible {m B D r k t : ℕ} (me : Even m)
    (hb : ∃ i : ℕ, B=2^i) (hd : ∃ j : ℕ, D=2^j)
    (fit : (2*B)^m*2^m ≤ D) (te : Even t) (ro : Odd r)
    (data : ∀ i : ℕ, i ≤ m → ∃ M a : ℕ, (t+i*(2*B))^2=r+M ∧
      M*a+1 ≡ 4*k [MOD 2*D] ∧ a<B^m) : False := by
  let x : ℕ → ℤ := fun i => t+i*(2*(B:ℤ))
  have hx : ∀ i j : ℕ, x (i+j)=x i+j*(2*(B:ℤ)) := by
    intros
    unfold x
    push_cast
    ring
  have xo : ∀ i, Even (x i) := by
    intro i
    have he : Even (t:ℤ) := by obtain ⟨u,hu⟩ := te; exact ⟨u,by exact_mod_cast hu⟩
    exact he.add ((even_two_mul _).mul_left _)
  have or' : Odd (r:ℤ) := by obtain ⟨v,hv⟩ := ro; exact ⟨v,by exact_mod_cast hv⟩
  have ob : 0<B := by obtain ⟨u,rfl⟩ := hb; positivity
  have ex : ∀ i : ℕ, ∃ a : ℤ, |a| < (B:ℤ)^m ∧
      (i ≤ m → (x i^2-r)*a ≡ 4*k-1 [ZMOD 2*(D:ℤ)]) := by
    intro i
    by_cases le : i ≤ m
    · obtain ⟨M,a,eq,h,al⟩ := data i le
      obtain ⟨w,ew⟩ := Nat.modEq_iff_dvd.mp h
      have e := congrArg (Nat.cast : ℕ → ℤ) eq
      push_cast at e ew
      refine ⟨a,by rw [abs_of_nonneg (Int.natCast_nonneg a)];exact_mod_cast al,?_⟩
      intro _
      rw [Int.modEq_iff_dvd]
      refine ⟨w,?_⟩
      unfold x
      linear_combination ew - (a:ℤ)*e
    exact ⟨0,by rw [abs_zero];positivity,fun h => False.elim (le h)⟩
  choose a ha ea using ex
  have con := denominator (r:=(r:ℤ)) x hx a (2*(D:ℤ)) (4*k-1) m 0 (fun j _ h => ea j (by omega))
  have oddP : Odd (∏ j ∈ range (m+1), (x (0+j)^2-r)) := by
    simpa only [zero_add] using odd_product or' x xo (m+1)
  have oddI := (odd_coeff or' x xo 0 m).1 me
  have oddc : Odd (4*(k:ℤ)-1) := ⟨2*k-1,by ring⟩
  have l := valuation hb hd fit oddP oddc oddI con
  exact (not_lt_of_ge l) (size a ((B:ℤ)^m) m 0 (fun j _ _ => ha j))
end XDiff

namespace XNear

private lemma band {D n : ℕ} (ld : 8 ≤ D) (low : D^4 ≤ 2*n) (high : n < 8*D^4) :
    ∃ T : ℕ, D < 2*(T+1) ∧ T < 2*D ∧ 2*(D*T)^2 ≤ n ∧ n < 2*(D*(T+1))^2 := by
  let E := 2*D^2
  have ep : 0 < E := by unfold E; positivity
  let T := Nat.sqrt (n/E)
  have tl : T^2*E ≤ n :=
    (Nat.le_div_iff_mul_le ep).mp (by rw [pow_two]; exact Nat.sqrt_le _)
  have tu : n < (T+1)^2*E :=
    (Nat.div_lt_iff_lt_mul ep).mp (by rw [pow_two]; exact Nat.lt_succ_sqrt _)
  unfold E at tl tu
  refine ⟨T, ?_, ?_, by linarith only [tl], by linarith only [tu]⟩
  · by_contra! h
    have sc := Nat.mul_le_mul_left (D^2) (Nat.pow_le_pow_left h 2)
    linarith only [low, tu, sc]
  · by_contra! h
    have sc := Nat.mul_le_mul_left (D^2) (Nat.pow_le_pow_left h 2)
    linarith only [high, tl, sc]

/-- The square root of T+r controls the error of all m+1 shifted squares.
The nonnegative gap b is measured from T+1, so it absorbs the floor error. -/
private lemma close {H m D C r T : ℕ}
    (lh : 1 ≤ H) (ld : 8 ≤ D) (lc : 1 ≤ C)
    (lt : D < 2*(T+1)) (ut : T < 2*D)
    (small : (4096*C^2*(m+2))^2*H^2*(r+2*D) ≤ D^2) :
    ∃ t : ℕ, Even t ∧ ∀ i : ℕ, i ≤ m → ∃ M b : ℕ, (t+i*H)^2 = r+M ∧
      3 ≤ M ∧ M ≤ T ∧ T+1 = M+b ∧ b ≤ M ∧ 96*(C^2*b) ≤ M := by
  let w := Nat.sqrt (T+r)
  have wl : w^2 ≤ T+r := by rw [pow_two]; exact Nat.sqrt_le _
  have wu : T+r < (w+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt _
  have wp : 1 ≤ w := by
    by_contra! h
    rw [show w=0 by omega] at wu
    norm_num at wu
    omega
  have bound : 4096*C^2*(m+2)*H*w ≤ D := by
    by_contra! h
    have sq := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow, mul_pow (4096*C^2*(m+2)) H] at sq
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _
      (show w^2 ≤ r+2*D by omega)).trans small)) sq
  have cp : 1 ≤ C^2 := by simpa using Nat.pow_le_pow_left lc 2
  have mb : m*H ≤ w := by
    by_contra! h
    have hw := Nat.pow_le_pow_left (show w+1 ≤ 2*w by omega) 2
    have cl := Nat.mul_le_mul_right ((m+2)*H*w) cp
    have mw := Nat.mul_le_mul_right w (show w ≤ (m+2)*H by
      rw [add_mul]; omega)
    have ww : 1 ≤ w^2 := by simpa using Nat.pow_le_pow_left wp 2
    linarith only [lt, Nat.succ_le_of_lt wu, Nat.zero_le r, hw, cl, mw, bound, ww]
  let t := 2*((w-m*H)/2)
  refine ⟨t, ⟨(w-m*H)/2, by unfold t; omega⟩, ?_⟩
  intro i hi
  let z := t+i*H
  have iz := Nat.mul_le_mul_right H hi
  have zw : z ≤ w := by unfold z t; omega
  have wz : w+1 ≤ z+(m+2)*H := by rw [add_mul]; unfold z t; omega
  have zl := (Nat.pow_le_pow_left zw 2).trans wl
  let b := T+r+1-z^2
  have eb : z^2+b = T+r+1 := by unfold b; omega
  have gap : b ≤ 3*(m+2)*H*w := by
    have h₁ := Nat.mul_le_mul_right (w+1+z) wz
    have h₂ := Nat.mul_le_mul_left ((m+2)*H) (show w+1+z ≤ 3*w by omega)
    linarith only [h₁,h₂,eb,Nat.succ_le_of_lt wu]
  have err : 1024*(C^2*b) ≤ D := by
    have h := Nat.mul_le_mul_left (C^2) gap
    linarith only [h,bound,Nat.zero_le (C^2*b)]
  have bp : b ≤ C^2*b := by simpa using Nat.mul_le_mul_right b cp
  exact ⟨z^2-r,b,by change z^2 = _; omega,by omega,by omega,by omega,by omega,by omega⟩

/-- A single even starting point works at every index through m.
In applications D may be A*H^m. No parity condition on m is needed here. -/
theorem near {H m D B C r n : ℕ} (lh : 1 ≤ H) (ld : 8 ≤ D) (lc : 1 ≤ C)
    (cmp : D ≤ C*B) (low : D^4 ≤ 2*n) (high : n < 8*D^4)
    (small : (4096*C^2*(m+2))^2*H^2*(r+2*D) ≤ D^2) :
    ∃ t : ℕ, Even t ∧ ∀ i : ℕ, i ≤ m → ∃ M : ℕ, (t+i*H)^2=r+M ∧ 3 ≤ M ∧ M ≤ 2*D ∧
      2*(D*M)^2 ≤ n ∧ 16*n ≤ (M*B)^2+32*(D*M)^2 := by
  obtain ⟨T,lt,ut,tl,tu⟩ := band ld low high
  obtain ⟨t,et,fit⟩ := close lh ld lc lt ut small
  refine ⟨t,et,?_⟩
  intro i hi
  obtain ⟨M,b,eq,ml,mt,eb,bm,err⟩ := fit i hi
  refine ⟨M,eq,ml,by omega,?_,?_⟩
  · exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left D mt) 2)).trans tl
  · have sc : 32*D^2*b*(2*M+b) ≤ (M*B)^2 := by
      calc
        _ ≤ 32*(C*B)^2*b*(3*M) := Nat.mul_le_mul
          (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left cmp 2)))
          (by omega)
        _ = 96*(C^2*b)*(M*B^2) := by ring
        _ ≤ M*(M*B^2) := Nat.mul_le_mul_right _ err
        _ = _ := by ring
    rw [eb] at tu
    linarith only [tu,sc]

end XNear

namespace XScale

/-- Take the largest dyadic scale whose fourth power does not exceed 2n. -/
theorem choose {n : ℕ} (hn : 0<n) :
    ∃ D : ℕ, (∃ e : ℕ, D=2^e) ∧ D^4≤2*n ∧ n<8*D^4 := by
  obtain ⟨e,lo,hi⟩ := exists_nat_pow_near (show 1≤2*n by omega)
    (by decide : 1 < (2:ℕ)^4)
  have eq : (2^4)^e=(2^e)^4 := by rw [←pow_mul,←pow_mul,mul_comm 4]
  rw [pow_succ,eq] at hi
  rw [eq] at lo
  exact ⟨2^e,⟨e,rfl⟩,lo,by omega⟩

/-- Take the largest binary B such that the m-th power of 4B fits D. -/
theorem base {D m : ℕ} (hd : ∃ e : ℕ, D=2^e) (lo : 4^m≤D) (hm : 4 ≤ m) :
    ∃ B : ℕ, (∃ e : ℕ, B=2^e) ∧ (4*B)^m≤D ∧ D<8^m*B^m ∧ (2*B)^m*2^m≤D := by
  obtain ⟨e,rfl⟩ := hd
  rw [show (4:ℕ)=2^2 by decide,←pow_mul] at lo
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp lo
  have div : 2 ≤ e/m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr h
  let B := 2^(e/m-2)
  have lb : (4*B)^m ≤ 2^e := by
    unfold B
    rw [show (4:ℕ)=2^2 by decide,←pow_add,show 2+(e/m-2)=e/m by omega,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  refine ⟨B,⟨_,rfl⟩,lb,?_,?_⟩
  · unfold B
    rw [←mul_pow,show (8:ℕ)=2^3 by decide,←pow_add,
      show 3+(e/m-2)=e/m+1 by omega,←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp
      (Nat.lt_succ_self (e/m)))
  · rw [←mul_pow,show 2*B*2=4*B by ring]
    exact lb

/-- Eliminate the scales H and D. When r is small the bound is
on D^(m−2), and 4(m−1) ≤ 6(m−2) for m≥4. -/
theorem absolute {n D H r m K : ℕ} (hK : 4096≤K) (hH : H^m≤D)
    (hm : 4 ≤ m) (hr : 0<r) (big : D^2<K^2*H^2*(r+2*D)) (up : n<8*D^4) :
    n^(m-1) ≤ 8^m*(K^(2*m)*4^m)^6*r^(2*m) := by
  have dp : 0 < D := Nat.pos_of_ne_zero (by intro h; simp [h] at up)
  have kp : 0 < K := by omega
  let C := K^(2*m)*4^m
  have cp : 0 < C := by unfold C; positivity
  have main : D^(2*(m-1)) < K^(2*m)*(r+2*D)^m := by
    apply (Nat.mul_lt_mul_right (pow_pos dp 2)).mp
    calc
      D^(2*(m-1))*D^2 = (D^2)^m := by
        rw [←pow_add,←pow_mul,show 2*(m-1)+2=2*m by omega]
      _ < (K^2*H^2*(r+2*D))^m := Nat.pow_lt_pow_left big (by omega)
      _ = K^(2*m)*(r+2*D)^m*(H^m)^2 := by
        rw [mul_pow,mul_pow,←pow_mul K,←pow_mul H,←pow_mul H,mul_comm m 2]
        ring
      _ ≤ K^(2*m)*(r+2*D)^m*D^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH 2)
  have limit : D^(4*(m-1)) ≤ C^6*r^(2*m) := by
    rcases le_total (2*D) r with low | high
    · have bound : D^(2*(m-1)) ≤ C*r^m := by
        unfold C
        rw [mul_assoc,←mul_pow]
        exact main.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m))
      calc
        D^(4*(m-1)) = (D^(2*(m-1)))^2 := by
          rw [←pow_mul,show 2*(m-1)*2=4*(m-1) by ring]
        _ ≤ (C*r^m)^2 := Nat.pow_le_pow_left bound 2
        _ = C^2*r^(2*m) := by rw [mul_pow,←pow_mul,mul_comm m 2]
        _ ≤ C^6*r^(2*m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right cp (by decide))
    · have bound : D^(m-2) ≤ C := by
        apply Nat.le_of_mul_le_mul_right _ (pow_pos dp m)
        unfold C
        rw [←pow_add,show m-2+m=2*(m-1) by omega,mul_assoc,←mul_pow]
        exact main.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m))
      calc
        D^(4*(m-1)) ≤ D^((m-2)*6) := Nat.pow_le_pow_right dp (by omega)
        _ = (D^(m-2))^6 := pow_mul _ _ _
        _ ≤ C^6 := Nat.pow_le_pow_left bound 6
        _ ≤ C^6*r^(2*m) := Nat.le_mul_of_pos_right _ (pow_pos hr _)
  calc
    n^(m-1) ≤ (8*D^4)^(m-1) := Nat.pow_le_pow_left up.le _
    _ = 8^(m-1)*D^(4*(m-1)) := by rw [mul_pow,←pow_mul]
    _ ≤ 8^m*(C^6*r^(2*m)) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) limit
    _ = _ := (mul_assoc _ _ _).symm

end XScale

open OMA.S_oeis_a373443
namespace XDiff
lemma window {n m B D r d : ℕ} (me : Even m)
    (hb : ∃ i : ℕ, B=2^i) (hd : ∃ j : ℕ, D=2^j)
    (fit : (2*B)^m*2^m ≤ D) (cmp : D ≤ 8^m*B^m) (ld : 8≤D)
    (low : D^4 ≤ 2*n) (high : n < 8*D^4)
    (eq : 8*n+1=r*d^2)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    D^2 < (4096*(8^m)^2*(m+2))^2*(2*B)^2*(r+2*D) := by
  by_contra! small
  have he : Even (2*B) := even_two_mul _
  have hp : 1≤2*B := by obtain ⟨u,rfl⟩ := hb;exact Nat.succ_le_of_lt (by positivity)
  have ro : Odd r := by
    have o : Odd (8*n+1) := ⟨4*n,by ring⟩
    rw [eq] at o
    exact (Nat.odd_mul.mp o).1
  obtain ⟨t,te,near⟩ := XNear.near hp ld (Nat.one_le_pow _ _ (by decide)) cmp low high small
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,_,hk⟩ := hex_root n j
  rw [←hj] at hk
  apply incompatible (k:=k) me hb ⟨j,hj⟩ fit te ro
  intro i hi
  obtain ⟨M,hm,ml,mu,lower,top⟩ := near i hi
  have mo : Odd M := by
    have z := (te.add (he.mul_left i)).pow_of_ne_zero (by decide : (2:ℕ) ≠ 0)
    rw [hm] at z
    have e := Nat.even_iff.mp z
    have o := Nat.odd_iff.mp ro
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨a,ea,ua⟩ := WBox.box fail ⟨j,hj⟩ mo ml mu lower hk (square_lift eq hm)
  refine ⟨M,a,hm,ea,?_⟩
  by_contra! ge
  have b := Nat.pow_le_pow_left ((Nat.mul_le_mul_left M ge).trans (Nat.le_add_right _ 1)) 2
  exact (not_lt_of_ge (top.trans (Nat.add_le_add_right b _))) ua
end XDiff

/-- Every even order gives an effective bound on the exceptional set.
The exponent of the cofactor is 2m/(m−1). -/
theorem even_bound {n r d : ℕ} (pos : 0<n) (eq : 8*n+1=r*d^2)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1))
    (m : ℕ) (hm : 4 ≤ m) (me : Even m) :
    n^(m-1) ≤ 8^m*((4096*(8^m)^2*(m+2))^(2*m)*4^m)^6*r^(2*m) := by
  have hr : 0<r := Nat.pos_of_mul_pos_right (by rw [←eq];omega : 0<r*d^2)
  obtain ⟨D,hd,dl,du⟩ := XScale.choose pos
  let K := 4096*(8^m)^2*(m+2)
  have hK : 4096≤K := by
    unfold K
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  by_cases le : 4^m≤D
  · have ld : 8≤D := (le_trans (by decide : 8≤4^4)
        (Nat.pow_le_pow_right (by decide : 0<4) hm)).trans le
    obtain ⟨B,hb,_,cmp,fit⟩ := XScale.base hd le hm
    have hh : (2*B)^m≤D := (Nat.le_mul_of_pos_right _ (by positivity)).trans fit
    exact XScale.absolute hK hh hm hr
      (XDiff.window me hb hd fit cmp.le ld dl du eq fail) du
  have dp : 0<D := by obtain ⟨i,rfl⟩ := hd; positivity
  have dk : D<K := by
    apply lt_of_lt_of_le (lt_of_not_ge le)
    calc
      4^m ≤ 8^m := Nat.pow_le_pow_left (by decide) _
      _ ≤ (8^m)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ K := by unfold K; exact (Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have big : D^2<K^2*1^2*(r+2*D) := by
    rw [one_pow,mul_one]
    exact (Nat.pow_lt_pow_left dk (by decide : (2:ℕ)≠0)).trans_le
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact XScale.absolute hK (by rw [one_pow];exact dp) hm hr big du

open OMA.S_oeis_a373443

lemma constants (m : ℕ) (hm : 4 ≤ m) :
    8^m*((4096*(8^m)^2*(m+2))^(2*m)*4^m)^6 ≤ (2:ℕ)^(159*m+84*m^2) := by
  have a : m+2 ≤ 2^m := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ];omega
  calc
    _ ≤ 8^m*((4096*(8^m)^2*2^m)^(2*m)*4^m)^6 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ a) _)) _)
    _ = _ := by
      rw [show (8:ℕ)=2^3 by decide, show (4096:ℕ)=2^12 by decide, show (4:ℕ)=2^2 by decide]
      simp only [←pow_mul,←pow_add]
      congr 1
      ring

/-- Explicit bound with the even order chosen on the scale of the square
root of the binary logarithm of the cofactor. -/
theorem log_bound {n r d : ℕ} (pos : 0<n) (eq : 8*n+1=r*d^2)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    n ≤ 2^(336*Nat.sqrt (Nat.log 2 r / 168)+1108)*r^2 := by
  have hr : 0<r := Nat.pos_of_mul_pos_right (by rw [←eq];omega : 0<r*d^2)
  let s := Nat.sqrt (Nat.log 2 r / 168)
  let m := 2*(s+2)
  have hm : 4 ≤ m := by unfold m;omega
  have u : r < 2^(42*m^2) := by
    have a : Nat.log 2 r /168 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    have b := (Nat.div_lt_iff_lt_mul (by decide : 0<168)).mp a
    have c : Nat.log 2 r < 42*m^2 := by
      unfold m
      nlinarith only [b,Nat.zero_le s]
    exact (Nat.log_lt_iff_lt_pow (by decide : 1<2) hr.ne').mp c
  have h := even_bound pos eq fail m hm (even_two_mul _)
  have ex : 159*m+84*m^2+42*m^2*2 ≤ (168*m+436)*(m-1) := by
    have := Nat.sub_add_cancel (show 1 ≤ m by omega)
    nlinarith only [hm,this,congrArg (fun t => m*t) this]
  change n ≤ 2^(336*s+1108)*r^2
  rw [show 336*s+1108=168*m+436 by unfold m;omega]
  apply (Nat.pow_le_pow_iff_left (by omega : m-1 ≠ 0)).mp
  calc
    _ ≤ 2^(159*m+84*m^2)*r^(2*m) := h.trans (Nat.mul_le_mul_right _ (constants m hm))
    _ = (2^(159*m+84*m^2)*r^2)*(r^2)^(m-1) := by
      rw [←pow_mul,mul_assoc,←pow_add,show 2+2*(m-1)=2*m by omega]
    _ ≤ (2^(159*m+84*m^2)*(2^(42*m^2))^2)*(r^2)^(m-1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u.le 2))
    _ ≤ _ := by
      rw [←pow_mul 2 (42*m^2) 2,←pow_add 2 (159*m+84*m^2),mul_pow (2^(168*m+436)) (r^2),
        ←pow_mul 2 (168*m+436) (m-1)]
      exact Nat.mul_le_mul_right ((r^2)^(m-1)) (Nat.pow_le_pow_right (by decide : 0<2) ex)

open OMA.S_oeis_a373443

namespace XRatio
/-- Ratio bound when the discriminant has a large square divisor. -/
lemma ratio {p r n : ℕ} (pos : 0<n) (hr : 0<r) (eq : 8*n+1=p^2*r)
    (fail : ¬ ∃ a b : ℕ, IsPractical a ∧ n=a+b*(2*b-1)) :
    p^2 ≤ 2^(336*Nat.sqrt (Nat.log 2 r / 168)+1112)*r := by
  have h := log_bound pos (d:=p) (r:=r) (by rw [eq,mul_comm]) fail
  let s := Nat.sqrt (Nat.log 2 r / 168)
  change p^2 ≤ 2^(336*s+1112)*r
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [←eq,show 336*s+1112=4+(336*s+1108) by omega,pow_add 2 4]
  calc
    8*n+1 ≤ 2^4*n := by omega
    _ ≤ 2^4*(2^(336*s+1108)*r^2) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [pow_two r,mul_assoc,mul_assoc]

lemma short {p r : ℕ} (hp : 0<p) (hr : 0<r)
    (bound : p^2 ≤ 2^(336*Nat.sqrt (Nat.log 2 r / 168)+1112)*r)
    (low : r^2 ≤ p^3) : p ≤ 2^7600 := by
  let s := Nat.sqrt (Nat.log 2 r / 168)
  let A := 336*s+1112
  have pl : p ≤ 2^(2*A) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 3)
    calc
      p*p^3 = (p^2)^2 := by ring
      _ ≤ (2^A*r)^2 := Nat.pow_le_pow_left bound 2
      _ = 2^(2*A)*r^2 := by rw [mul_pow,←pow_mul,mul_comm A 2]
      _ ≤ _ := Nat.mul_le_mul_left _ low
  have rl : r ≤ 2^(3*A) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    calc
      r^2 ≤ p^3 := low
      _ ≤ (2^(2*A))^3 := Nat.pow_le_pow_left pl 3
      _ = (2^(3*A))^2 := by rw [←pow_mul,←pow_mul,show 2*A*3=3*A*2 by ring]
  have al : 168*s^2 ≤ Nat.log 2 r := by
    rw [mul_comm]
    apply (Nat.le_div_iff_mul_le (by decide : 0<168)).mp
    rw [pow_two]
    exact Nat.sqrt_le _
  have sl : s≤8 := by
    have g : Nat.log 2 r < 3*A+1 := by
      apply (Nat.log_lt_iff_lt_pow (by decide : 1<2) hr.ne').mpr
      exact rl.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))
    unfold A at g
    by_contra! h
    nlinarith only [al,g,h]
  apply pl.trans
  apply Nat.pow_le_pow_right (by decide : 0<2)
  unfold A
  omega
end XRatio

namespace XRatio
lemma dyadic {p r : ℕ} (pl : 29≤p)
    (cut : ∀ e : ℕ, p ≤ 2*2^e → r < (4*2^e-1)^2) :
    r < 16*p^2 := by
  obtain ⟨e,low,high⟩ := exists_nat_pow_near (by omega : 1≤p) (by decide : 1 < (2:ℕ))
  rw [pow_succ'] at high
  have u := cut e (by omega)
  have h := Nat.pow_le_pow_left (show 4*2^e-1 ≤ 4*p by omega) 2
  linarith only [u,h]

lemma necessary {p r n : ℕ} (hp : p.Prime) (pl : 29≤p) (pc : p%4=1)
    (eq : 8*n+1=p^2*r) (ub : r<16*p^2)
    (forbid : ∀ j v a : ℕ, 0 < v → r = (4*j+3)^2+8*v → a ∣ v → IsPractical a →
      (∑ d ∈ a.divisors, d)+1 < p)
    (miss : ¬∃ x k : ℕ, IsPractical x ∧ ¬ p ∣ x ∧ p^2*r = 8*(x+k*(2*k-1))+1) :
    ¬∃ x k : ℕ, IsPractical x ∧ n=x+k*(2*k-1) := by
  rintro ⟨x,k,hx,en⟩
  have dv : p ∣ x := by
    by_contra ne
    exact miss ⟨x,k,hx,ne,by rw [←en,eq]⟩
  obtain ⟨y,v,hy,hv,ey,a,ha,pa,ls⟩ :=
    (OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1.cofactor_iff hp (by omega) eq ub).mp
      ⟨x,k,hx,dv,en⟩
  rw [Nat.mul_mod,pc,one_mul,Nat.mod_mod] at hy
  have ys : 4*(y/4)+3=y := by omega
  exact (not_lt_of_ge ls) (forbid (y/4) v a hv (by rw [ys];exact ey) ha pa)
end XRatio

namespace XSmall
open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1
open OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1 A373443Bridge


-- Verify a bounded universal statement with primitive recursion, so each
-- candidate index is a numeral during kernel reduction.
private lemma all_i {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (h : Nat.rec (motive := fun _ => Bool) true
      (fun a ok => ok && decide (P a)) n = true) : ∀ i, i < n → P i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl|lt
    · exact h.2
    · exact ih h.1 i lt

private lemma avoid {p r : ℕ} (hpu : p ≤ 61)
    (miss : ∀ j v a : ℕ, 0 < v → r = (4*j+3)^2+8*v → a ∣ v → IsPractical a →
      (∑ d ∈ a.divisors, d)+1 < p)
    (a : ℕ) (ha : IsPractical a) (hs : 61 ≤ (∑ d ∈ a.divisors, d)+1)
    (j : ℕ) (lt : (4*j+3)^2 < r) : (r-(4*j+3)^2)%(8*a) ≠ 0 := by
  intro eq
  obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero eq
  rw [Nat.mul_assoc] at hb
  have := miss j (a*b) a (by omega) (by omega) (dvd_mul_right _ _) ha
  omega

-- Four selections of j suffice. The octal digits of 4603207, read from
-- the right, give the j mod 8 at which (4j+3)^2 agrees with 8i+1 mod 64.
-- No completeness property of the selection is needed.
private lemma sweep {p r : ℕ} (hp : p.Prime) (hpl : 29 ≤ p) (hpu : p ≤ 61) (pc : p%4=1)
    (bound : 10658633 < p^2*r) (rc : r%8 = 1)
    (nr : ¬ ∃ b : ℕ, r ≡ b^2 [MOD 9])
    (n57 : ¬ ((r%5 = 1 ∨ r%5 = 4) ∧ (r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 4)))
    (cut : ∀ e : ℕ, p ≤ 2*2^e → r < (4*2^e-1)^2)
    (miss : ∀ j v a : ℕ, 0 < v → r = (4*j+3)^2+8*v → a ∣ v → IsPractical a →
      (∑ d ∈ a.divisors, d)+1 < p)
    (cert : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ)
    (checked : ∀ i : ℕ, i < 2016 →
      let r := 8*i+1
      (r%9≠0 ∧ r%9≠1 ∧ r%9≠4 ∧ r%9≠7) →
      (¬ ((r%5 = 1 ∨ r%5 = 4) ∧ (r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 4))) →
      (∀ l : Fin 4, let j := ((4603207 : ℕ) >>> (3*(i%8)))%8+8*l.val
                    let z := (4*j+3)^2
                    z<r → (r-z)%192≠0 ∧ (r-z)%256≠0 ∧ (r-z)%320≠0 ∧ (r-z)%448≠0) →
      ∀ u : Fin 9, let p := 29+4*u.val
                   p.Prime → 10658633 < p^2*r →
                   let (k,e,a,c) := cert p r
                   let x := 2^e*a*c
                   0<a ∧ a≤2*2^e ∧ 0<c ∧ c≤2^e*a ∧ x%p≠0 ∧
                   p^2*r = 8*(x+k*(2*k-1))+1) :
    ∃ x k : ℕ, IsPractical x ∧ ¬ p ∣ x ∧ p^2*r = 8*(x+k*(2*k-1))+1 := by
  have h9 (b : ℕ) : r%9 ≠ b^2%9 := fun e => nr ⟨b,e⟩
  have h : r < 16129 := cut 5 (by omega)
  have check := checked (r/8) (by omega)
  dsimp only at check
  rw [show 8*(r/8)+1 = r by omega] at check
  have pass : ∀ j : ℕ,
      let z := (4*j+3)^2
      z<r → (r-z)%192≠0 ∧ (r-z)%256≠0 ∧ (r-z)%320≠0 ∧ (r-z)%448≠0 := by
    intro j
    dsimp only
    intro lt
    have p24 : IsPractical 24 := pracMul (n:=3) (twoPrac 3) (by decide) (by decide +kernel)
    have p40 : IsPractical 40 := pracMul (n:=5) (twoPrac 3) (by decide) (by decide +kernel)
    have p56 : IsPractical 56 := pracMul (n:=7) (twoPrac 3) (by decide) (by decide +kernel)
    exact ⟨avoid hpu miss 24 p24 (by decide +kernel) j lt,
           avoid hpu miss 32 (twoPrac 5) (by decide +kernel) j lt,
           avoid hpu miss 40 p40 (by decide +kernel) j lt,
           avoid hpu miss 56 p56 (by decide +kernel) j lt⟩
  have ok := check ⟨h9 0,h9 1,h9 2,h9 4⟩ n57 (fun _ => pass _) ⟨(p-29)/4, by omega⟩
  dsimp only at ok
  rw [show 29+4*((p-29)/4)=p by omega] at ok
  specialize ok hp bound
  obtain ⟨k,e,a,c,hcert⟩ : ∃ k e a c, cert p r = (k,e,a,c) :=
    ⟨(cert p r).1, (cert p r).2.1, (cert p r).2.2.1, (cert p r).2.2.2, rfl⟩
  rw [hcert] at ok
  dsimp only at ok
  obtain ⟨ha,hA,hc,hC,ng,eq⟩ := ok
  have hs2 : (∑ d ∈ (2^e).divisors, d)+1 = 2*2^e := by
    have h2 := sigmaScale e 0
    simp only [pow_zero, mul_one] at h2
    have hsum : ∑ d ∈ (2^e).divisors, d = 2^(e+1)-1 := by simpa using h2
    rw [hsum, pow_succ']
    omega
  have pa := pracMul (twoPrac e) ha (by rw [hs2]; exact hA)
  exact ⟨2^e*a*c, k, pracMul pa hc (by have := self_le_sigma pa.1; omega),
    fun d => ng (Nat.mod_eq_zero_of_dvd d), eq⟩

-- Each row stores (p,r,k,e,a,c) with practical witness x = 2^e*a*c.
-- Grouping by (r/8) mod 16 shortens the kernel's lookups.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem low {p r : ℕ} (hp : p.Prime) (hpl : 29 ≤ p) (hpu : p ≤ 61) (pc : p%4=1)
    (bound : 10658633 < p^2*r) (rc : r%8 = 1)
    (nr : ¬ ∃ b : ℕ, r ≡ b^2 [MOD 9])
    (n57 : ¬ ((r%5 = 1 ∨ r%5 = 4) ∧ (r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 4)))
    (cut : ∀ e : ℕ, p ≤ 2*2^e → r < (4*2^e-1)^2)
    (miss : ∀ j v a : ℕ, 0 < v → r = (4*j+3)^2+8*v → a ∣ v → IsPractical a →
      (∑ d ∈ a.divisors, d)+1 < p) :
    ∃ x k : ℕ, IsPractical x ∧ ¬ p ∣ x ∧ p^2*r = 8*(x+k*(2*k-1))+1 := by
  refine sweep hp hpl hpu pc bound rc nr n57 cut miss (fun p r =>
    let rows : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :=
      [[(61,2945,193,7,29,349), (61,3585,49,8,15,433), (61,3713,65,5,43,1249),
        (53,5633,179,7,19,787), (61,5633,49,11,1,1277), (37,7937,23,7,23,461),
        (41,7937,22,8,17,383), (53,7937,147,9,23,233), (61,7937,145,8,53,269),
        (37,8705,55,7,67,173), (41,8705,54,7,11,1295), (53,8705,51,7,31,769),
        (61,8705,49,7,71,445), (37,11777,55,8,47,167), (41,11777,182,7,31,607),
        (53,11777,51,8,13,1241), (61,11777,305,14,1,323), (29,13313,25,5,37,1181),
        (37,13313,119,8,11,799), (41,13313,54,6,53,823), (53,13313,115,8,67,271),
        (61,13313,49,6,47,2057)],
       [(53,3977,120,6,43,497), (61,3977,62,10,7,257)],
       [(53,4241,1,5,41,1135), (61,4241,79,8,13,589), (53,4497,1,11,1,771),
        (61,4497,47,7,23,709), (53,5777,161,6,67,461), (61,5777,15,7,139,151),
        (53,6033,1,6,33,1003), (61,6033,111,7,31,701), (41,7313,28,7,67,179),
        (53,7313,289,8,83,113), (61,7313,79,7,29,913)],
       [(61,3353,84,6,31,779), (41,6425,45,9,11,239), (53,6425,94,6,25,1399),
        (61,6425,20,7,17,1373), (41,7193,77,9,29,101), (53,7193,190,7,29,661),
        (61,7193,52,11,1,1631), (37,9497,306,9,53,53), (41,9497,77,5,47,1319),
        (53,9497,30,8,47,277), (61,9497,20,10,19,227), (37,10265,50,5,43,1273),
        (41,10265,13,6,31,1087), (53,10265,318,7,19,1399), (61,10265,52,7,19,1961),
        (29,14873,156,9,11,269), (37,14873,18,7,103,193), (41,14873,141,8,17,709),
        (53,14873,62,6,59,1381), (61,14873,116,9,43,313)],
       [(61,3617,221,8,41,151), (53,5921,63,5,59,1097), (61,5921,93,5,55,1555),
        (41,7457,82,7,53,229), (53,7457,95,6,41,991), (61,7457,61,6,41,1319),
        (37,8993,131,5,59,797), (41,8993,18,8,47,157), (53,8993,95,7,19,1291),
        (61,8993,317,7,53,587), (37,11297,3,7,11,1373), (41,11297,114,7,13,1411),
        (53,11297,63,11,1,1933), (61,11297,29,8,17,1207)],
       [(53,4265,20,6,91,257), (61,4265,154,5,49,1235), (53,5033,180,6,37,719),
        (61,5033,90,7,41,443), (41,6569,27,6,31,695), (53,6569,52,8,89,101),
        (61,6569,26,9,5,1193), (37,8105,40,7,19,569), (41,8105,27,8,17,391),
        (53,8105,84,5,55,1609), (61,8105,26,6,53,1111), (37,11177,8,5,59,1013),
        (41,11177,123,5,53,1367), (53,11177,116,7,37,823), (61,11177,90,7,19,2131),
        (37,11945,8,6,109,293), (41,11945,699,9,5,599), (53,11945,20,7,181,181),
        (61,11945,250,7,151,281)],
       [(61,2993,59,8,7,773)],
       [(61,3513,0,6,121,211), (53,4025,106,6,103,211), (61,4025,0,8,71,103),
        (53,4793,202,12,1,391), (61,4793,160,8,67,127), (41,7097,41,6,67,347),
        (53,7097,106,6,47,821), (61,7097,0,7,17,1517), (37,10937,30,11,1,913),
        (41,10937,9,7,13,1381), (53,10937,138,6,121,491), (61,10937,160,11,2459,1)],
       [(61,3137,9,8,41,139), (53,3905,43,6,23,929), (61,3905,105,6,23,1219),
        (53,4673,107,5,59,857), (61,4673,9,6,29,1171), (41,6977,78,7,37,307),
        (53,6977,43,6,37,1033), (61,6977,41,7,19,1333), (41,7745,174,6,59,415),
        (53,7745,11,9,47,113), (61,7745,137,6,53,1051), (37,8513,111,6,23,973),
        (41,8513,14,9,7,499), (53,8513,43,9,7,833), (61,8513,297,6,31,1907)],
       [(61,3401,6,8,37,167), (41,6473,279,9,13,181), (53,6473,64,7,13,1361),
        (61,6473,6,7,43,547), (41,7241,23,5,43,1105), (53,7241,32,6,85,467),
        (61,7241,38,8,11,1195), (37,8777,20,11,1,733), (41,8777,375,8,31,197),
        (53,8777,352,6,67,661), (61,8777,486,7,67,421)],
       [(61,2897,23,7,67,157), (61,3153,23,5,41,1117), (53,4433,105,7,19,631),
        (61,4433,119,5,49,1297), (53,5201,9,8,7,1019), (61,5201,247,9,7,641),
        (41,6737,100,10,29,47), (53,6737,265,6,29,1199), (61,6737,55,8,19,643),
        (37,8273,45,7,41,269), (41,8273,36,7,71,191), (53,8273,73,6,41,1103),
        (61,8273,119,8,43,347), (37,10577,429,5,47,959), (41,10577,4,7,97,179),
        (53,10577,233,10,7,503), (61,10577,215,8,109,173), (37,12113,13,6,47,689),
        (41,12113,100,5,53,1489), (53,12113,41,8,13,1277), (61,12113,663,7,53,701)],
       [(53,4697,182,6,29,853), (61,4697,12,5,59,1157), (53,5465,22,10,1873,1),
        (61,5465,76,7,53,373), (53,6233,310,7,19,821), (61,6233,108,9,41,137)],
       [(53,4193,23,8,7,821), (61,4193,181,8,37,199), (53,4961,87,5,43,1255),
        (61,4961,213,10,5,433)],
       [(61,3305,306,7,11,959), (53,4073,44,7,11,1013), (61,4073,18,6,127,233),
        (41,6377,51,5,59,707), (53,6377,204,6,59,571), (61,6377,50,8,43,269)],
       [(53,3953,85,6,127,169), (61,3953,99,9,11,323), (53,6257,53,6,97,353),
        (61,6257,3,6,37,1229), (41,7025,32,6,31,743), (53,7025,21,13,1,301),
        (61,7025,99,7,25,1015), (37,10097,121,7,23,577), (41,10097,96,11,1,1027),
        (53,10097,149,10,13,263), (61,10097,35,6,71,1033)],
       [(61,3065,56,7,13,853), (53,3833,66,7,31,337), (61,3833,24,6,41,679),
        (53,4857,66,10,1657,1), (61,4857,120,5,47,1483)]]
    let group := (rows[(r/8)%16]?).getD []
    ((group.find? (fun row => row.1 == p && row.2.1 == r)).getD (0,0,0,0,0,0)).2.2) ?_
  apply all_i
  decide +kernel

end XSmall


theorem main : H1 → H2 → OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ p r hp pl pc bot sf lr mr no9 joint cut forbid
  by_cases low : p≤61
  · exact XSmall.low hp pl low pc bot mr no9 joint cut forbid
  have big : 73 ≤ p := by
    clear * - low hp pc
    by_contra! up
    rcases (show p=65 ∨ p=69 by omega) with e|e <;> rw [e] at hp <;> revert hp <;> decide
  let n := (p^2*r)/8
  have eq : 8*n+1=p^2*r := by
    have a : p^2%8=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases (show p%8=1 ∨ p%8=5 by omega) with e|e <;> rw [e]
    have b : (p^2*r)%8=1 := by rw [Nat.mul_mod,a,mr]
    unfold n
    omega
  have pos : 0<n := by omega
  have ub := XRatio.dyadic pl cut
  by_contra miss
  have fail := XRatio.necessary hp pl pc eq ub forbid miss
  have hr : 0<r := by omega
  have ratio := XRatio.ratio pos hr eq fail
  apply miss
  rcases le_or_gt (r^2) (p^3) with h|h
  · exact h₁ p r hp big pc bot sf lr mr no9 joint cut forbid ub ratio h
      (XRatio.short hp.pos hr ratio h)
  exact h₂ p r hp big pc bot sf lr mr no9 joint cut forbid ub ratio h

end OMA.R_oeis_a373443_R1_H2_R1_H1_R1_H2_R1_H1_R1
