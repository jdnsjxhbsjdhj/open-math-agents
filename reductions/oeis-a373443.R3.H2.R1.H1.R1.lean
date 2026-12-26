import OMAReductions.R_oeis_a373443_R3_H2_R1

-- Reduction oeis-a373443.R3.H2.R1.H1.R1 of step oeis-a373443.R3.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Two tests for the finite sieve in OEIS A373443

Source: https://oeis.org/A373443
Source: https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf
Source: https://github.com/lefttosolve2/open-math-agents/pull/368903
Source: https://github.com/lefttosolve2/open-math-agents/pull/370144
Source: https://github.com/ddanila/lefttosolve/blob/8991408e4d560b67ed5bcda6adb63251f7278dcb/problems/a373443/README.md
Source: https://github.com/aliromman/math/blob/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons/Practicals.lean#L18-L66

Somu and Tran, Conjecture 13 (hexagonal case). OEIS entry by Duc Van
Khanh Tran and Lean statement by darealpandaboi. This follows the binary
congruence method of ddanila and the divisor multiplier argument of
Ali Romman. See also ordinarybob's small-range work and the original
certificate of Blueteeth0711 after ehsanmok and Ciphore.

The first test eliminates the binary root from a whole row by reflecting
two lifts and using a second modulus at half the scale. The second test
would force a progression of values to consist entirely of small multiples
of large primes. Both tests avoid the search over ordered lists of factors.
No external computation is used to discharge either of the two hypotheses.
-/

namespace OMA.R_oeis_a373443_R3_H2_R1_H1_R1
open OMA.R_oeis_a373443_R3.HexLift

/-- Cover the first band by ordinary residue classes. On each interval
[2L²,2U²] one residue modulo the odd p suffices. The same parameters
may cover an entire subinterval of q's. -/
def H1 : Prop :=
  ∀ n : ℕ, 2^33 ≤ n → n < 2^35 →
    ∃ L U A s p q : ℕ, (∃ a : ℕ, A = 2^a) ∧ 65536 = 2*A*s ∧ 0 < s ∧
      Odd p ∧ p ≤ 2*(2*A) ∧ 2*q ≤ p ∧ 2*L^2 ≤ n ∧ n ≤ 2*U^2 ∧ U ≤ 2*A*p ∧
      (2*A*p ≤ L+2*A*q ∨
        p ≤ 2*A ∧ A*p ≤ L ∧
        2*U^2 ≤ (L+2*A*q-A*p)*(2*(L+2*A*q-A*p)-1) + 2*(A*p)^2) ∧
      (2*(2*A)*q)^2 ≡ 8*n+1 [MOD p]

/-- On later bands, exclude simultaneous factorizations along a quadratic
progression. The bound on s permits s=32,64,128,256 starting at
e=17,19,22,25 respectively. -/
def H2 : Prop :=
  ∀ e B n k t : ℕ, 17 ≤ e → e ≤ 27 → B = 2^e →
    2*B^2 ≤ n → n < 8*B^2 → k < B → n = k*(2*k-1) + B*(2*t+1) →
    (2*t+1).Prime → B ≤ t → t < 2*k+B →
    ∃ D s : ℕ, (∃ a : ℕ, D = 2^a) ∧ B = D*s ∧ 0 < s ∧ 2*s^2 ≤ D ∧
      ¬ (∀ j : ℕ, j < 2*B → j ≡ k [MOD D] → j*(2*j-1) < n →
        ∃ c p : ℕ, 0 < c ∧ c < 2*s ∧ p.Prime ∧
          2*D*c < p ∧ n = j*(2*j-1)+D*c*p)

/-- The signed filter rules out a small divisible remainder for either
order of j and k. The polynomial identity is the one used in R3.H2.R1. -/
lemma pass_cut {n B k t D s p j : ℕ}
    (pass : ∀ (D s p j : ℕ) (i : ℤ), (∃ a : ℕ, D = 2^a) → B = D*s → 0 < s →
      0 < p → p ≤ 2*D → (j : ℤ) = k + D*i →
      j*(2*j-1) < n → n ≤ j*(2*j-1) + 2*(D*p)^2 →
      ¬ (p : ℤ) ∣ 2*(s : ℤ)*t - (i*(4*k-1+2*(D : ℤ)*i)-s))
    (en : n = k*(2*k-1) + B*(2*t+1))
    (hd : ∃ a : ℕ, D = 2^a) (hb : B = D*s) (hs : 0 < s)
    (hp : 0 < p) (up : p ≤ 2*D) (jk : j ≡ k [MOD D])
    (cong : j*(2*j-1) ≡ n [MOD D*p])
    (low : j*(2*j-1) < n) (high : n ≤ j*(2*j-1) + 2*(D*p)^2) : False := by
  obtain ⟨i, hi⟩ := Nat.modEq_iff_dvd.mp jk.symm
  have ej : (j : ℤ) = k + D*i := sub_eq_iff_eq_add'.mp hi
  obtain ⟨w, hw⟩ := Nat.modEq_iff_dvd.mp cong
  apply pass D s p j i hd hb hs hp up ej low high
  refine ⟨w, ?_⟩
  have dn : (D : ℤ) ≠ 0 := by
    obtain ⟨a, rfl⟩ := hd
    positivity
  apply mul_left_cancel₀ dn
  have pol (u : ℕ) : ((u*(2*u-1) : ℕ) : ℤ) = 2*(u : ℤ)^2-u := by
    apply eq_sub_of_add_eq
    exact_mod_cast OMA.R_oeis_a373443_R3.HexLift.hex_poly u
  rw [en, hb, Nat.cast_add, pol, pol, ej] at hw
  push_cast at hw
  linear_combination hw

/-- Lift the two signed roots to a common residue modulo D.
The second index is displaced by D*q before reduction modulo D*p. -/
lemma sieve_root {k D p q n : ℕ} (hd : ∃ e : ℕ, D = 2^e) (hp : Odd p)
    (hq : 2*q ≤ p) (hk : k*(2*k-1) ≡ n [MOD D]) (hs : (2*D*q)^2 ≡ 8*n+1 [MOD p]) :
    ∃ j r : ℕ, j < D*p ∧ r < D*p ∧ j ≡ k [MOD D] ∧ r ≡ k [MOD D] ∧
      j*(2*j-1) ≡ n [MOD D*p] ∧ r*(2*r-1) ≡ n [MOD D*p] ∧
      (j+D*q = r ∨ r+D*q ≤ j) := by
  let _ : NeZero p := ⟨hp.pos.ne'⟩
  have co := Nat.coprime_two_left.mpr hp
  have cop : D.Coprime p := by
    obtain ⟨e,rfl⟩ := hd
    exact co.pow_left e
  have pos : 0 < D*p := by
    obtain ⟨e,rfl⟩ := hd
    exact Nat.mul_pos (by positivity) hp.pos
  -- As in HexLift.odd_root, use only invertibility of 2.
  have h2 : IsUnit (2 : ZMod p) := by
    simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using (ZMod.unitOfCoprime 2 co).isUnit
  have h4 : IsUnit (4 : ZMod p) := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    exact h2.pow 2
  have h8 : IsUnit (8 : ZMod p) := by
    rw [show (8 : ZMod p) = 2^3 by norm_num]
    exact h2.pow 3
  have lift (y : ℕ) (yk : y ≡ k [MOD D])
      (hy : (4*(y : ZMod p)-1)^2 = 8*n+1) : y*(2*y-1) ≡ n [MOD D*p] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨(hex_congr yk).trans hk, ?_⟩
    have ey := congrArg (Nat.cast : ℕ → ZMod p) (hex_poly y)
    push_cast at ey
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    apply h8.mul_right_inj.mp
    push_cast
    linear_combination 8*ey + hy
  obtain ⟨u,hu⟩ := h4
  obtain ⟨i,ik,iz⟩ := Nat.chineseRemainder cop k
    ((↑u⁻¹ : ZMod p)*(1-2*D*q)).val
  let j := i % (D*p)
  let r := (j+D*q) % (D*p)
  have jl : j < D*p := Nat.mod_lt _ pos
  have jk : j ≡ k [MOD D] := ((Nat.mod_modEq i (D*p)).of_dvd (dvd_mul_right D p)).trans ik
  have jp := ((Nat.mod_modEq i (D*p)).of_dvd (dvd_mul_left p D)).trans iz
  have rd : r ≡ j+D*q [MOD D*p] := Nat.mod_modEq _ _
  have rk : r ≡ k [MOD D] := by
    refine (rd.of_dvd (dvd_mul_right D p)).trans ?_
    simpa using jk.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D q))
  have sq := (ZMod.natCast_eq_natCast_iff ..).mpr hs
  push_cast at sq
  have ej : 4*(j : ZMod p)-1 = -(2*D*q) := by
    unfold j
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr jp, ZMod.natCast_zmod_val, ← hu,
      ← mul_assoc, Units.mul_inv, one_mul]
    ring
  have er : 4*(r : ZMod p)-1 = 2*D*q := by
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr (rd.of_dvd (dvd_mul_left p D))]
    push_cast
    linear_combination ej
  refine ⟨j, r, jl, Nat.mod_lt _ pos, jk, rk, lift j jk ?_, lift r rk ?_, ?_⟩
  · rw [ej, neg_sq, sq]
  · rw [er, sq]
  · by_cases lt : j+D*q < D*p
    · exact Or.inl (Nat.mod_eq_of_lt lt).symm
    · have twice : 2*(D*q) ≤ D*p := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left D hq
      right
      unfold r
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- All the signed roots in a row that survives both binary scales lie
in one short interval. This uses only the first filter. -/
lemma root_window {n B k t A s p L U q j : ℕ}
    (pass : ∀ (D s p j : ℕ) (i : ℤ), (∃ a : ℕ, D = 2^a) → B = D*s → 0 < s →
      0 < p → p ≤ 2*D → (j : ℤ) = k + D*i →
      j*(2*j-1) < n → n ≤ j*(2*j-1) + 2*(D*p)^2 →
      ¬ (p : ℤ) ∣ 2*(s : ℤ)*t - (i*(4*k-1+2*(D : ℤ)*i)-s))
    (en : n = k*(2*k-1) + B*(2*t+1))
    (ha : ∃ a : ℕ, A = 2^a) (hb : B = 2*A*s) (hs : 0 < s)
    (hp : 0 < p) (up : p ≤ 2*(2*A))
    (low : 2*L^2 ≤ n) (high : n ≤ 2*U^2) (top : U ≤ 2*A*p)
    (gap : 2*A*p ≤ L+2*A*q ∨
      p ≤ 2*A ∧ A*p ≤ L ∧
      2*U^2 ≤ (L+2*A*q-A*p)*(2*(L+2*A*q-A*p)-1) + 2*(A*p)^2)
    (short : j < 2*A*p) (jk : j ≡ k [MOD 2*A])
    (jj : j*(2*j-1) ≡ n [MOD 2*A*p]) :
    L ≤ j ∧ j < L+2*A*q := by
  have hd : ∃ a : ℕ, 2*A = 2^a := by
    obtain ⟨e,rfl⟩ := ha
    exact ⟨e+1, (pow_succ' 2 e).symm⟩
  have below (w : ℕ) (wl : w < L) : w*(2*w-1) < n := by
    have sq := Nat.pow_lt_pow_left wl (by decide : 2 ≠ 0)
    have := hex_poly w
    omega
  have lj : L ≤ j := by
    by_contra! e
    have h := Nat.pow_le_pow_left top 2
    exact pass_cut pass en hd hb hs hp up jk jj (below j e) (by omega)
  refine ⟨lj, ?_⟩
  by_contra! large
  rcases gap with e | ⟨pa,pl,fit⟩
  · omega
  have twice : 2*A*p = 2*(A*p) := mul_assoc _ _ _
  let w := j - A*p
  have wlt : w < L := by unfold w; omega
  have lj' : L+2*A*q-A*p ≤ w := by unfold w; omega
  have wj : w ≡ j [MOD A*p] := by
    apply (Nat.modEq_iff_dvd' (show w ≤ j by unfold w; omega)).mpr
    rw [show j-w=A*p by unfold w; omega]
  have wk := (wj.of_dvd (dvd_mul_right A p)).trans
    (jk.of_dvd (dvd_mul_left A 2))
  have ww := (hex_congr wj).trans (jj.of_dvd (by
    rw [twice]; exact dvd_mul_left _ _))
  have wh : n ≤ w*(2*w-1) + 2*(A*p)^2 := by
    exact (high.trans fit).trans (Nat.add_le_add_right
      (Nat.mul_le_mul lj' (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 lj') 1)) _)
  exact pass_cut pass en ha (show B = A*(2*s) by rw [hb]; ring)
    (by positivity) hp pa wk ww (below w wlt) wh

/-- A congruence on n alone eliminates a row, even for composite odd p.
The distance between the two lifts cannot fit in the surviving window. -/
lemma reflect_cut {n B k t A s p L U q : ℕ}
    (pass : ∀ (D s p j : ℕ) (i : ℤ), (∃ a : ℕ, D = 2^a) → B = D*s → 0 < s →
      0 < p → p ≤ 2*D → (j : ℤ) = k + D*i →
      j*(2*j-1) < n → n ≤ j*(2*j-1) + 2*(D*p)^2 →
      ¬ (p : ℤ) ∣ 2*(s : ℤ)*t - (i*(4*k-1+2*(D : ℤ)*i)-s))
    (en : n = k*(2*k-1) + B*(2*t+1))
    (ha : ∃ a : ℕ, A = 2^a) (hb : B = 2*A*s) (hs : 0 < s)
    (hp : Odd p) (up : p ≤ 2*(2*A)) (hq : 2*q ≤ p)
    (low : 2*L^2 ≤ n) (high : n ≤ 2*U^2) (top : U ≤ 2*A*p)
    (gap : 2*A*p ≤ L+2*A*q ∨
      p ≤ 2*A ∧ A*p ≤ L ∧
      2*U^2 ≤ (L+2*A*q-A*p)*(2*(L+2*A*q-A*p)-1) + 2*(A*p)^2)
    (eq : (2*(2*A)*q)^2 ≡ 8*n+1 [MOD p]) : False := by
  have hd : ∃ a : ℕ, 2*A = 2^a := by
    obtain ⟨e,rfl⟩ := ha
    exact ⟨e+1, (pow_succ' 2 e).symm⟩
  have hk : k*(2*k-1) ≡ n [MOD 2*A] := by
    rw [en, hb]
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨j,r,jb,rb,jk,rk,jj,rr,g⟩ := sieve_root hd hp hq hk eq
  have hj := root_window pass en ha hb hs hp.pos up low high top gap jb jk jj
  have hr := root_window pass en ha hb hs hp.pos up low high top gap rb rk rr
  omega

/-- Any divisor at most twice the binary scale is below 2s. The least
larger divisor must therefore be prime, and its cofactor is small. -/
lemma large_divisor_bound {D V s : ℕ} (hd : 2*s^2 ≤ D) (dp : 0 < D)
    (hv : 0 < V) (ub : V < 8*s^2*D)
    (avoid : ∀ c : ℕ, 0 < c → c ≤ 2*D → c ∣ V → 2*D*c^2 < V) :
    ∃ c p : ℕ, 0 < c ∧ c < 2*s ∧ p.Prime ∧ 2*D*c < p ∧ V = c*p := by
  have scale : (2*s)^2 ≤ 2*D := by linarith only [hd]
  have ub' : V < 2*D*((2*s)^2) := by
    rw [show 2*D*((2*s)^2) = 8*s^2*D by ring]
    exact ub
  have small (a : ℕ) (ap : 0 < a) (al : a ≤ 2*D) (ad : a ∣ V) : a < 2*s := by
    have h : a^2 < (2*s)^2 := Nat.lt_of_mul_lt_mul_left (a := 2*D)
      ((avoid a ap al ad).trans ub')
    by_contra! hge
    exact h.not_ge (Nat.pow_le_pow_left hge 2)
  have exists_big : ∃ p : ℕ, 2*D < p ∧ p ∣ V := by
    have h := avoid 1 (by decide) (by omega) (one_dvd V)
    exact ⟨V, by simpa using h, dvd_refl V⟩
  let p := Nat.find exists_big
  have spec : 2*D < p ∧ p ∣ V := Nat.find_spec exists_big
  have proper (a : ℕ) (ap : 0 < a) (lt : a < p) (dv : a ∣ p) : a < 2*s := by
    have av := dvd_trans dv spec.2
    exact small a ap (le_of_not_gt fun h => Nat.find_min exists_big lt ⟨h,av⟩) av
  have prime : p.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
    intro a ha al dv
    have asmall := proper a (by omega) al dv
    obtain ⟨b, eq⟩ := dv
    have bp : 0 < b := Nat.pos_of_mul_pos_left (show 0 < a*b by omega)
    have bl : b < p := by nlinarith only [eq, ha, bp]
    have bsmall := proper b bp bl (by rw [eq]; exact Nat.dvd_mul_left b a)
    have prod := Nat.mul_le_mul asmall.le bsmall.le
    rw [← sq] at prod
    omega
  obtain ⟨c, eq⟩ := spec.2
  have cp : 0 < c := Nat.pos_of_mul_pos_left (show 0 < p*c by omega)
  have cl : c < (2*s)^2 := Nat.lt_of_mul_lt_mul_left (a := 2*D)
    ((Nat.mul_lt_mul_of_pos_right spec.1 cp).trans (by rw [← eq]; exact ub'))
  have cv : c ∣ V := ⟨p, eq.trans (mul_comm p c)⟩
  have lim : c ≤ 2*D := by omega
  refine ⟨c, p, cp, small c cp lim cv, prime, ?_, eq.trans (mul_comm p c)⟩
  apply Nat.lt_of_mul_lt_mul_right (a := c)
  rw [mul_assoc (2*D) c c, ← sq, ← eq]
  exact avoid c cp lim cv

/-- Every eligible index at the same binary scale must leave a large
prime times a small cofactor. Thus the scale can be chosen to put all
of these factorizations under pressure at the same time. -/
lemma prime_obstruction {n B k t D s : ℕ}
    (pass : ∀ (D s p j : ℕ) (i : ℤ), (∃ a : ℕ, D = 2^a) → B = D*s → 0 < s →
      0 < p → p ≤ 2*D → (j : ℤ) = k + D*i →
      j*(2*j-1) < n → n ≤ j*(2*j-1) + 2*(D*p)^2 →
      ¬ (p : ℤ) ∣ 2*(s : ℤ)*t - (i*(4*k-1+2*(D : ℤ)*i)-s))
    (en : n = k*(2*k-1) + B*(2*t+1))
    (hd : ∃ a : ℕ, D = 2^a) (hb : B = D*s) (sp : 0 < s)
    (big : 2*s^2 ≤ D) (hi : n < 8*B^2) :
    ∀ j : ℕ, j < 2*B → j ≡ k [MOD D] → j*(2*j-1) < n →
      ∃ c p : ℕ, 0 < c ∧ c < 2*s ∧ p.Prime ∧
        2*D*c < p ∧ n = j*(2*j-1)+D*c*p := by
  intro j _ jk jl
  have dp : 0 < D := by obtain ⟨a,rfl⟩ := hd; positivity
  have hn : j*(2*j-1) ≡ n [MOD D] := by
    have dvd : D ∣ B*(2*t+1) := dvd_mul_of_dvd_left ⟨s,hb⟩ _
    rw [en]
    simpa using (hex_congr jk).add (Nat.modEq_zero_iff_dvd.mpr dvd).symm
  obtain ⟨W, hW⟩ := (Nat.modEq_iff_dvd' jl.le).mp hn
  have nw : n = j*(2*j-1)+D*W := by omega
  have wp : 0 < W := Nat.pos_of_mul_pos_left (hW ▸ Nat.sub_pos_of_lt jl)
  have wu : W < 8*s^2*D := by
    apply Nat.lt_of_mul_lt_mul_left
    calc
      D*W ≤ n := by omega
      _ < 8*B^2 := hi
      _ = D*(8*s^2*D) := by rw [hb]; ring
  have avoid (c : ℕ) (cp : 0<c) (cu : c ≤ 2*D) (dv : c ∣ W) :
      2*D*c^2 < W := by
    by_contra! e
    have ws : j*(2*j-1) ≡ n [MOD D*c] := by
      rw [nw]
      apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      rw [Nat.add_sub_cancel_left]
      exact Nat.mul_dvd_mul_left D dv
    have high : n ≤ j*(2*j-1)+2*(D*c)^2 := by
      rw [nw]
      exact Nat.add_le_add_left (by
        calc
          _ ≤ D*(2*D*c^2) := Nat.mul_le_mul_left _ e
          _ = 2*(D*c)^2 := by ring) _
    have gap := Nat.mul_pos dp wp
    exact pass_cut (j := j) pass en hd hb sp
      cp cu jk ws (by omega) high
  obtain ⟨c,p,cp,cu,pr,pl,eq⟩ := large_divisor_bound big dp wp wu avoid
  exact ⟨c,p,cp,cu,pr,pl,by rw [nw,eq,mul_assoc D c p]⟩

theorem main : H1 → H2 → OMA.R_oeis_a373443_R3_H2_R1.H1 := by
  intro first later e B n k t elo ehi hb lo hi hk en pr tl tu pass
  exfalso
  by_cases small : e = 16
  · subst e
    subst B
    obtain ⟨L,U,A,s,p,q,ha,hs,sp,hp,up,hq,hl,hu,top,gap,r⟩ :=
      first n lo hi
    exact reflect_cut pass.1 en ha hs sp hp up hq hl hu top gap r
  · obtain ⟨D,s,hd,hs,sp,big,no⟩ :=
      later e B n k t (by omega) ehi hb lo hi hk en pr tl tu
    exact no (prime_obstruction pass.1 en hd hs sp big hi)

end OMA.R_oeis_a373443_R3_H2_R1_H1_R1
